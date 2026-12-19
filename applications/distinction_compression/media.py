"""Reversible image / PCM transforms with a bounded-error input quantizer.

Each tile has 1,024 addresses. Choosing the zero, one or neither orientation
of the binary zeta transform at each address bit costs one 10-trit integer.
The transform is shared across all value bitplanes of that tile.
"""

from array import array
from functools import cache
from itertools import accumulate
import lzma
import struct
import sys
import zlib

import prediction
import profiles

IMAGE, AUDIO = b"PIM1", b"PAU1"
HEADER = struct.Struct("<4sIIHB")
FRAME = struct.Struct("<IIB")
BLOCK = 65536
FLAT, PLANES, PARTIAL, PROFILES = range(4)
LZMA = [{"id": lzma.FILTER_LZMA2, "preset": 3, "dict_size": 1 << 20}]


def _words(values, lane):
    if lane == 1:
        return bytes(values)
    words = array("H", values)
    if sys.byteorder != "little":
        words.byteswap()
    return words.tobytes()


def _values(raw, lane, *, signed=False):
    if lane == 1:
        return list(raw)
    words = array("h" if signed else "H")
    words.frombytes(raw)
    if sys.byteorder != "little":
        words.byteswap()
    return words.tolist()


@cache
def _masks(lane):
    """Masks for each address axis and for the exact bit-matrix transpose."""
    value_bits = 3 if lane == 1 else 4
    total = value_bits + 10
    ones = (1 << (1 << total)) - 1
    low = [ones // ((1 << (1 << i)) + 1) for i in range(total)]
    axes = [(1 << i, low[i]) for i in range(value_bits, total)]
    positions = list(range(total))
    swaps = []
    for i, wanted in enumerate(positions[value_bits:] + positions[:value_bits]):
        j = positions.index(wanted)
        if j != i:
            shift = (1 << j) - (1 << i)
            swaps.append((shift, low[j] & ~low[i]))
            positions[j], positions[i] = positions[i], positions[j]
    return axes, swaps


def _transpose(word, swaps):
    for shift, mask in swaps:
        difference = (word ^ (word >> shift)) & mask
        word ^= difference | (difference << shift)
    return word


def _polarize(word, axes):
    """Greedily reduce joint coefficient weight. The 10 choices are reversible."""
    code, power = 0, 1
    weight = word.bit_count()
    for shift, low in axes:
        lower = word & low
        upper = (word >> shift) & low
        # Both orientations use the same XOR. Retain the lighter half.
        lo, hi = lower.bit_count(), upper.bit_count()
        trial = (lower ^ upper).bit_count() + min(lo, hi)
        if trial < weight:
            if lo < hi:
                word ^= lower << shift
                code += 2 * power
            else:
                word ^= upper
                code += power
            weight = trial
        power *= 3
    return word, code


def _unpolarize(word, axes, code):
    for shift, low in axes:
        code, trit = divmod(code, 3)
        if trit == 1:
            word ^= (word >> shift) & low
        elif trit == 2:
            word ^= (word & low) << shift
    if code:
        raise ValueError("invalid axis selector")
    return word


def _tiles(raw, lane, width):
    if not width:
        for i in range(0, len(raw), 1024 * lane):
            yield int.from_bytes(raw[i:i + 1024 * lane], "little")
        return
    stride = width * lane
    block = 32 * lane
    for y in range(0, len(raw), 32 * stride):
        for x in range(0, stride, block):
            length = min(block, stride - x)
            rows = (
                raw[i+x:i+x+length].ljust(block, b"\0")
                for i in range(y, min(len(raw), y + 32 * stride), stride)
            )
            yield int.from_bytes(b"".join(rows), "little")


def _tile_count(n, width):
    if width:
        return ((width + 31) // 32) * ((n // width + 31) // 32)
    return (n + 1023) // 1024


def _pack(raw, lane, bits, width, partial):
    axes, swaps = _masks(lane)
    codes, planes = bytearray(), [bytearray() for _ in range(bits)]
    for word in _tiles(raw, lane, width):
        if partial:
            word, code = _polarize(word, axes)
            codes.extend(code.to_bytes(2, "little"))
        data = _transpose(word, swaps).to_bytes(bits * 128, "little")
        for i, plane in enumerate(planes):
            plane.extend(data[128*i:128*(i+1)])
    return bytes(codes) + b"".join(planes)


def _unpack(raw, n, lane, bits, width, partial):
    axes, swaps = _masks(lane)
    count = _tile_count(n, width)
    start = 2 * count if partial else 0
    out = bytearray(lane * n)
    for i in range(count):
        data = b"".join(
            raw[j:j+128] for j in range(start + 128*i, len(raw), 128*count)
        )
        word = _transpose(int.from_bytes(data, "little"), reversed(swaps))
        if partial:
            code = int.from_bytes(raw[2*i:2*i+2], "little")
            word = _unpolarize(word, axes, code)
        tile = word.to_bytes(1024 * lane, "little")
        if not width:
            pos = i * 1024 * lane
            out[pos:pos+len(tile)] = tile[:len(out)-pos]
            continue
        y, x = divmod(i, (width + 31) // 32)
        size = lane * min(32, width - x*32)
        for row in range(min(32, n // width - y*32)):
            pos = ((y*32 + row)*width + x*32)*lane
            at = row * 32 * lane
            out[pos:pos+size] = tile[at:at+size]
    return bytes(out)


def _lift(planes, mask, inverse=False):
    """Reversible modular colour differences or stereo midpoint and side."""
    half = (mask + 1) >> 1
    if len(planes) == 3:
        a, green, b = planes
        sign = 1 if inverse else -1
        return [
            [(x + sign * g + half) & mask for x, g in zip(a, green)],
            green,
            [(x + sign * g + half) & mask for x, g in zip(b, green)],
        ]
    a, b = planes
    if not inverse:
        side = [(x - y) & mask for x, y in zip(a, b)]
        mid = [(y + ((((d + half) & mask) - half) >> 1)) & mask for y, d in zip(b, side)]
        return [mid, side]
    right = [(x - ((((d + half) & mask) - half) >> 1)) & mask for x, d in zip(a, b)]
    return [[(y + d) & mask for y, d in zip(right, b)], right]


def _median(left, top, diagonal):
    if diagonal >= max(left, top):
        return min(left, top)
    if diagonal <= min(left, top):
        return max(left, top)
    return left + top - diagonal


def _residuals(values, width):
    if not width:
        # Signed audio itself and its first four finite differences.
        for order in range(5):
            yield values
            if order < 4:
                values = [x - y for x, y in zip(values, [0] + values)]
        return
    left = [0] + values[:-1]
    left[::width] = [0] * (len(values) // width)
    top = [0] * width + values[:-width]
    diagonal = [0] * width + left[:-width]
    yield [x - l for x, l in zip(values, left)]
    yield [x - u for x, u in zip(values, top)]
    yield [x - l - u + d for x, l, u, d in zip(values, left, top, diagonal)]
    yield [x - _median(l, u, d) for x, l, u, d in zip(values, left, top, diagonal)]
    yield [x - ((l + u + 1) >> 1) for x, l, u in zip(values, left, top)]


def _predict(values, width, mask, lane):
    half = (mask + 1) >> 1
    best, mode, raw = None, 0, None
    for i, residual in enumerate(_residuals(values, width), 1):
        zigzag = [((x << 1) & mask) ^ (mask if x & half else 0) for x in residual]
        candidate = _words(zigzag, lane)
        size = len(zlib.compress(candidate, 1))
        if best is None or size < best:
            best, mode, raw = size, i, candidate
    if not width and mask >= 127:
        residual, metadata = prediction.predict(values, mask)
        candidate = _words([((x << 1) & mask) ^ (mask if x & half else 0) for x in residual], lane)
        if len(zlib.compress(candidate, 1)) + len(metadata) < best:
            return 6, candidate, metadata
    return mode, raw, b""


def _reconstruct(values, width, mask, mode, coeff):
    if mode == 0:
        return values
    if mode > (5 if width else 6):
        raise ValueError("invalid predictor")
    residual = [(x >> 1) ^ -(x & 1) for x in values]
    if mode == 6:
        return prediction.reconstruct(residual, mask, coeff)
    if not width:
        for _ in range(mode - 1):
            residual = [v & mask for v in accumulate(residual)]
        return [v & mask for v in residual]
    out = []
    for i, v in enumerate(residual):
        left = out[i-1] if i % width else 0
        top = out[i-width] if i >= width else 0
        if mode == 1:
            pred = left
        elif mode == 2:
            pred = top
        elif mode == 5:
            pred = (left + top + 1) >> 1
        else:
            diagonal = out[i-width-1] if i > width and i % width else 0
            pred = left + top - diagonal if mode == 3 else _median(left, top, diagonal)
        out.append((v + pred) & mask)
    return out


def _precision(image, near):
    step = 2 * near + 1
    if image:
        return max(1, ((255 + near) // step).bit_length())
    lo, hi = (-32768 + near) // step, (32767 + near) // step
    return 1 + max((~lo).bit_length(), hi.bit_length())


def _restore(planes, image, near, mask):
    step, half = 2 * near + 1, (mask + 1) >> 1
    channels = len(planes)
    merged = [0] * (len(planes[0]) * channels)
    for i, plane in enumerate(planes):
        if image:
            merged[i::channels] = [min(255, x * step) for x in plane]
        else:
            merged[i::channels] = [
                min(32767, max(-32768, (((x + half) & mask) - half) * step)) & 65535
                for x in plane
            ]
    return _words(merged, 1 if image else 2)


def _compress(data):
    yield 0, zlib.compress(data, 9)
    yield 1, lzma.compress(data, format=lzma.FORMAT_RAW, filters=LZMA)


def _decompress(data, backend, size):
    try:
        if backend == 0:
            decoder = zlib.decompressobj()
        else:
            decoder = lzma.LZMADecompressor(format=lzma.FORMAT_RAW, filters=LZMA)
        raw = decoder.decompress(data, size + 1)
    except (zlib.error, lzma.LZMAError) as exc:
        raise ValueError("invalid entropy stream") from exc
    if len(raw) != size or not decoder.eof or decoder.unused_data:
        raise ValueError("invalid entropy stream length")
    return raw


def _encode_frame(data, width, channels, near, geometry):
    image = bool(width)
    bits = _precision(image, near)
    mask, lane = (1 << bits) - 1, 1 if bits <= 8 else 2
    values = _values(data, 1 if image else 2, signed=not image)
    quantized = [((v + near) // (2 * near + 1)) & mask for v in values]
    planes = [quantized[i::channels] for i in range(channels)]
    checksum = zlib.crc32(_restore(planes, image, near, mask))
    lifted = _lift(planes, mask) if channels > 1 else planes
    modes, predicted, coefficient_sets = zip(*(_predict(p, width, mask, lane) for p in lifted))
    metadata = b"".join(coefficient_sets)
    signals = [
        (False, bytes(channels), [_words(p, lane) for p in planes]),
        (channels > 1, bytes(modes), predicted),
    ]
    best = None
    for transformed, predictors, streams in signals:
        for layout in range(3 if geometry else 2):
            if layout == FLAT:
                raw = b"".join(streams)
            else:
                raw = b"".join(_pack(p, lane, bits, width, layout == PARTIAL) for p in streams)
            for backend, compressed in _compress(raw):
                flag = (backend << 3) | (layout << 1) | transformed
                if 6 in predictors:
                    compressed = metadata + compressed
                if best is None or len(compressed) < len(best[2]):
                    best = flag, predictors, compressed
    coded = bytearray(metadata)
    for plane in predicted:
        payload = profiles.encode(_values(plane, lane), width, bits, geometry)
        coded.extend(len(payload).to_bytes(4, "little"))
        coded.extend(payload)
    if len(coded) < len(best[2]):
        best = (PROFILES << 1) | (channels > 1), bytes(modes), coded
    flag, predictors, compressed = best
    return FRAME.pack(len(compressed), checksum, flag) + predictors + compressed


def _decode_frame(data, n, width, channels, near, flag, predictors):
    if flag >= 16 or (flag & 1 and channels == 1):
        raise ValueError("invalid frame flags")
    layout = (flag >> 1) & 3
    image = bool(width)
    bits = _precision(image, near)
    mask, lane = (1 << bits) - 1, 1 if bits <= 8 else 2
    coefficients = [None] * channels
    pos = 0
    for i, mode in enumerate(predictors):
        if mode == 6:
            if width:
                raise ValueError("invalid image predictor")
            coefficients[i], pos = prediction.parse(data, pos, n)
    data = data[pos:]
    if layout == PROFILES:
        if flag >> 3:
            raise ValueError("invalid profile flags")
        pos, planes = 0, []
        for i, mode in enumerate(predictors):
            size = int.from_bytes(data[pos:pos+4], "little")
            pos += 4
            values = profiles.decode(data[pos:pos+size], n, width, bits)
            planes.append(_reconstruct(values, width, mask, mode, coefficients[i]))
            pos += size
        if pos != len(data):
            raise ValueError("profile payload length mismatch")
    else:
        length = n * lane if layout == FLAT else _tile_count(n, width) * (128 * bits + 2 * (layout == PARTIAL))
        raw = _decompress(data, flag >> 3, length * channels)
        planes = []
        for i, mode in enumerate(predictors):
            signal = raw[i*length:(i+1)*length]
            if layout != FLAT:
                signal = _unpack(signal, n, lane, bits, width, layout == PARTIAL)
            values = _values(signal, lane)
            if max(values) > mask:
                raise ValueError("invalid coefficient")
            planes.append(_reconstruct(values, width, mask, mode, coefficients[i]))
    if flag & 1:
        planes = _lift(planes, mask, True)
    return _restore(planes, image, near, mask)


def _shape(kind, first, length, channels, near):
    if kind == IMAGE:
        if not (1 <= first <= BLOCK and 1 <= length < 2**32 and channels in (1, 3) and 0 <= near <= 255):
            raise ValueError("invalid image dimensions, channels or error bound")
        return first, max(1, BLOCK // first), first * channels
    if not (1 <= first < 2**32 and 0 <= length < 2**32 and channels in (1, 2) and 0 <= near <= 32767):
        raise ValueError("invalid sample rate, channels or error bound")
    return 0, BLOCK, 2 * channels


def _encode(kind, data, first, length, channels, near, geometry):
    width, step, stride = _shape(kind, first, length, channels, near)
    if len(data) != length * stride:
        raise ValueError("incorrect input byte count")
    out = bytearray(HEADER.pack(kind, first, length, near, channels))
    for i in range(0, length, step):
        out.extend(_encode_frame(data[i*stride:(i+step)*stride], width, channels, near, geometry))
    return bytes(out)


def _decode(blob, kind):
    if len(blob) < HEADER.size:
        raise ValueError("truncated header")
    magic, first, length, near, channels = HEADER.unpack_from(blob)
    if magic != kind:
        raise ValueError("incorrect media type")
    width, step, stride = _shape(kind, first, length, channels, near)
    out, pos = bytearray(), HEADER.size
    for i in range(0, length, step):
        if pos + FRAME.size + channels > len(blob):
            raise ValueError("truncated frame header")
        size, checksum, flag = FRAME.unpack_from(blob, pos)
        pos += FRAME.size
        predictors = blob[pos:pos+channels]
        pos += channels
        if pos + size > len(blob):
            raise ValueError("truncated frame")
        n = min(step, length - i) * (width or 1)
        decoded = _decode_frame(blob[pos:pos+size], n, width, channels, near, flag, predictors)
        if len(decoded) != min(step, length - i) * stride or zlib.crc32(decoded) != checksum:
            raise ValueError("incorrect media length or checksum")
        out.extend(decoded)
        pos += size
    if pos != len(blob):
        raise ValueError("trailing bytes")
    return bytes(out), first, length, channels


def encode_image(pixels: bytes, width: int, height: int, channels: int,
                 near: int = 0, *, geometry: bool = True) -> bytes:
    """Row-major interleaved 8-bit grayscale or RGB. near bounds channel error."""
    return _encode(IMAGE, pixels, width, height, channels, near, geometry)


def decode_image(blob: bytes) -> tuple[bytes, int, int, int]:
    return _decode(blob, IMAGE)


def encode_audio(pcm: bytes, sample_rate: int, channels: int,
                 near: int = 0, *, geometry: bool = True) -> bytes:
    """Interleaved signed PCM16LE. near bounds sample error in PCM units."""
    if channels not in (1, 2):
        raise ValueError("audio requires one or two channels")
    return _encode(AUDIO, pcm, sample_rate, len(pcm) // (2 * channels), channels, near, geometry)


def decode_audio(blob: bytes) -> tuple[bytes, int, int]:
    pcm, rate, _, channels = _decode(blob, AUDIO)
    return pcm, rate, channels
