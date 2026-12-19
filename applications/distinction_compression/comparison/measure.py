"""Measure complete encoded streams against their own decoded samples.

One input per row group. No inferred distortion from nominal quality settings.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import math
import struct
import subprocess
import sys
import time
from pathlib import Path

import imagecodecs as ic
import imageio_ffmpeg
import numpy as np
import soundfile as sf
from PIL import Image

from fixtures import MANIFEST

IMAGE_NEAR = (0, 1, 3, 7, 15, 31)
AUDIO_NEAR = (0, 16, 64, 256, 1024, 4096)
FFMPEG = imageio_ffmpeg.get_ffmpeg_exe()


def quality(samples, decoded):
    if samples.shape != decoded.shape or samples.dtype != decoded.dtype:
        raise ValueError(f"disagreement in decoded shape or precision {decoded.shape} {decoded.dtype}")
    s = samples.astype(np.int64)
    error = decoded.astype(np.int64) - s
    peak = int(np.abs(error).max())
    sse = int((error**2).sum())
    # The numerator is full-scale for image PSNR and signal energy for audio SNR.
    reference = samples.size * 255**2 if samples.dtype == np.uint8 else int((s**2).sum())
    db = 10 * math.log10(reference / sse) if sse and reference else math.inf if not sse else -math.inf
    return peak, sse, round(db, 6)


def load(work, stem):
    for ext in (".pgm", ".ppm", ".wav"):
        path = work / "fixtures" / (stem + ext)
        if path.exists():
            if ext == ".wav":
                return sf.read(path, dtype="int16", always_2d=True)
            return np.array(Image.open(path), dtype=np.uint8), 0
    raise FileNotFoundError(f"Run fixtures.py first. Missing {stem}")


def experiment(name, setting, samples, encode, decode, *, cap=None):
    start = time.perf_counter()
    blob = encode(samples)
    middle = time.perf_counter()
    decoded = decode(blob)
    stop = time.perf_counter()
    peak, sse, db = quality(samples, decoded)
    if cap is not None and peak > cap:
        raise ValueError(f"{name} at {setting} violated its bound {cap} with {peak}")
    return dict(
        codec=name, setting=setting, bytes=len(blob), peak=peak, squared_error=sse, dB=db,
        encoded_ms=round((middle-start)*1000, 3), decoded_ms=round((stop-middle)*1000, 3),
        decoded_sha256=hashlib.sha256(decoded.tobytes()).hexdigest(),
    )


def images(x, sweep):
    gray = x.ndim == 2

    def webp(quality, exact=False):
        # WebP requires three components. A single input plane is expanded losslessly.
        def encode(a):
            rgb = np.repeat(a[:, :, None], 3, axis=2) if gray else a
            return ic.webp_encode(rgb, level=quality, lossless=exact, method=6, numthreads=1)

        def decode(b):
            y = ic.webp_decode(b)
            return np.asarray(Image.fromarray(y).convert("L")) if gray else y

        return experiment("WebP", "exact" if exact else f"q{quality}", x, encode, decode,
                          cap=0 if exact else None)

    def avif(quality):
        options = {"level": quality, "speed": 4, "numthreads": 1}
        if not gray:
            options["pixelformat"] = ic.AVIF.PIXEL_FORMAT.YUV444
            if quality == 100:
                options["matrix"] = ic.AVIF.MATRIX_COEFFICIENTS.IDENTITY
        return experiment("AVIF", "exact" if quality == 100 else f"q{quality}", x,
                          lambda a: ic.avif_encode(a, **options),
                          lambda b: ic.avif_decode(b, numthreads=1),
                          cap=0 if quality == 100 else None)

    def jxl(distance):
        options = {"effort": 8 if distance else 9, "numthreads": 1, "lossless": not distance}
        if distance:
            options["distance"] = distance
        return experiment("JPEG XL", f"d{distance}" if distance else "exact", x,
                          lambda a: ic.jpegxl_encode(a, **options),
                          lambda b: ic.jpegxl_decode(b, numthreads=1),
                          cap=None if distance else 0)

    yield experiment("PNG", "exact", x, lambda a: ic.png_encode(a, level=9), ic.png_decode, cap=0)
    yield webp(100, True)
    yield avif(100)
    yield jxl(0)
    for d in IMAGE_NEAR:
        yield experiment("JPEG-LS", f"near{d}" if d else "exact", x,
                         lambda a: ic.jpegls_encode(a, level=d), ic.jpegls_decode, cap=d)
    if not sweep:
        return
    for q in (1, 5, 10, 20, 30, 45, 60, 70, 80, 85, 90, 95, 98, 99):
        yield webp(q)
        yield avif(q)
    for d in (0.05, 0.1, 0.2, 0.3, 0.5, 0.8, 1, 1.5, 2, 3, 4, 6, 8, 12, 18):
        yield jxl(d)


def flac(x, rate):
    output = io.BytesIO()
    sf.write(output, x, rate, format="FLAC", subtype="PCM_16", compression_level=1.0)
    return output.getvalue()


def unflac(b, rate):
    data, sr = sf.read(io.BytesIO(b), dtype="int16", always_2d=True)
    if sr != rate:
        raise ValueError("FLAC changed sample rate")
    return data


def wv(x, rate, bits):
    # imagecodecs assumes 44.1kHz for a raw array. A 4-byte prefix carries the real rate.
    values = x if x.shape[1] == 2 else x[:, 0].copy()
    return struct.pack("<I", rate) + ic.wavpack_encode(values, level=4, bitrate=bits, numthreads=1)


def unwv(b, rate):
    if struct.unpack("<I", b[:4])[0] != rate:
        raise ValueError("WavPack changed sample rate")
    y = ic.wavpack_decode(b[4:], numthreads=1)
    return y[:, None] if y.ndim == 1 else y


def ffmpeg(raw, args):
    return subprocess.run([FFMPEG, "-hide_banner", "-nostdin", "-loglevel", "error", "-threads",
                           "1", *args, "pipe:1"], input=raw, stdout=subprocess.PIPE,
                          check=True, timeout=45).stdout


def opus(x, rate, kbps):
    # Record the original rate and duration. Decode the wide-band stream back on this grid.
    header = struct.pack("<II", rate, len(x))
    args = ["-f", "s16le", "-ar", str(rate), "-ac", str(x.shape[1]), "-i", "pipe:0",
            "-map_metadata", "-1", "-c:a", "libopus", "-ar", "48000", "-compression_level", "10",
            "-b:a", f"{kbps}k", "-vbr", "on", "-f", "opus"]
    return header + ffmpeg(x.tobytes(), args)


def unopus(b, expected_rate):
    rate, n = struct.unpack("<II", b[:8])
    if rate != expected_rate:
        raise ValueError("Opus wrapper changed sample rate")
    raw = ffmpeg(b[8:], ["-i", "pipe:0", "-ar", str(rate), "-f", "s16le"])
    # Integer resampling to a different clock can round a duration up one frame.
    channels = round(len(raw)/(2*n))
    y = np.frombuffer(raw, dtype="<i2").reshape(-1, channels)
    if len(y) not in (n, n+1):
        raise ValueError(f"Unexpected Opus duration {len(y)} vs {n}")
    return y[:n]


def quantized(x, near):
    return ((x.astype(np.int32) + near) // (2 * near + 1)).astype(x.dtype)


def restored(x, near):
    info = np.iinfo(x.dtype)
    a = x.astype(np.int32) * (2 * near + 1)
    return a.clip(info.min, info.max).astype(x.dtype)


def controlled(x, rate):
    """Choose identical reconstruction levels for every competing entropy coder."""
    for d in (AUDIO_NEAR if rate else IMAGE_NEAR)[1:]:
        # A two-byte field gives the bound. Codec choice is fixed per row.
        def encode(a, write):
            return struct.pack("<H", d) + write(quantized(a, d))

        def decode(b, read):
            return restored(read(b[2:]), struct.unpack("<H", b[:2])[0])

        options = [
            ("Q+FLAC", lambda a: flac(a, rate), lambda b: unflac(b, rate)),
            ("Q+WavPack", lambda a: wv(a, rate, 0), lambda b: unwv(b, rate)),
        ] if rate else [
            ("Q+JPEG XL", lambda a: ic.jpegxl_encode(a, lossless=True, effort=9, numthreads=1),
             lambda b: ic.jpegxl_decode(b, numthreads=1)),
            ("Q+JPEG-LS", lambda a: ic.jpegls_encode(a, level=0), ic.jpegls_decode),
            ("Q+PNG", lambda a: ic.png_encode(a, level=9), ic.png_decode),
        ]
        for name, writer, reader in options:
            yield experiment(name, f"near{d}", x, lambda a: encode(a, writer),
                             lambda b: decode(b, reader), cap=d)


def audio(x, rate, sweep):
    yield experiment("FLAC", "exact", x, lambda a: flac(a, rate), lambda b: unflac(b, rate), cap=0)
    yield experiment("WavPack", "exact", x, lambda a: wv(a, rate, 0), lambda b: unwv(b, rate), cap=0)
    if sweep:
        for bits in (2.5, 3, 3.5, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13):
            yield experiment("WavPack hybrid", f"b{bits}", x, lambda a: wv(a, rate, bits),
                             lambda b: unwv(b, rate))
        for rate_per_channel in (12, 20, 32, 48, 64, 96, 128, 160, 192, 224, 248):
            kbps = rate_per_channel * x.shape[1]
            yield experiment("Opus", f"k{kbps}", x, lambda a: opus(a, rate, kbps),
                             lambda b: unopus(b, rate))


def research(x, rate, *, caps=None):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import media

    def compress(a):
        if rate:
            return media.encode_audio(a.tobytes(), rate, a.shape[1], near=d, geometry=enabled)
        h, w = a.shape[:2]
        return media.encode_image(a.tobytes(), w, h, 1 if a.ndim == 2 else a.shape[2],
                                  near=d, geometry=enabled)

    def decompress(b):
        if rate:
            raw, sr, channels = media.decode_audio(b)
            if sr != rate:
                raise ValueError("Changed sample rate")
            return np.frombuffer(raw, dtype="<i2").reshape(-1, channels)
        raw, w, h, channels = media.decode_image(b)
        return np.frombuffer(raw, dtype=np.uint8).reshape((h, w) if channels == 1 else (h, w, channels))

    for d in caps if caps is not None else (AUDIO_NEAR if rate else IMAGE_NEAR):
        for enabled in (False, True):
            codec = "Pooled" if enabled else "Ablation"
            yield experiment(codec, f"near{d}" if d else "exact", x, compress, decompress, cap=d)


def run(work, folder, record, group, smoke):
    stem = Path(record["name"]).stem
    dest = folder / (stem + "." + group + ".csv")
    samples, rate = load(work, stem)
    digest = hashlib.sha256(samples.tobytes()).hexdigest()
    generator = research(samples, rate) if group == "model" else (
        controlled(samples, rate) if group == "control" else
        audio(samples, rate, not smoke) if rate else images(samples, not smoke))
    results = []
    for result in generator:
        row = dict(source=stem, split=record["split"], medium="audio" if rate else "image",
                   rate=rate, width=0 if rate else samples.shape[1], length=len(samples),
                   channels=samples.shape[1] if rate else 1 if samples.ndim == 2 else samples.shape[2],
                   raw_bytes=samples.nbytes, source_sha256=digest, **result)
        results.append(row)
        if not result["peak"] and result["decoded_sha256"] != digest:
            raise AssertionError("Inconsistent exactness check")
    with dest.open("w", newline="") as f:
        writer = csv.DictWriter(f, results[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print(stem, group, len(results), {r["codec"] + '/' + r["setting"]: r["bytes"] for r in results
                                     if r["setting"] in ("exact", "near1", "near16")}, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--results", type=Path, default=Path("measured"))
    parser.add_argument("--groups", nargs="+", choices=["standard", "control", "model"],
                        default=["standard", "control", "model"])
    parser.add_argument("--sources", nargs="+", choices=[Path(r["name"]).stem for r in MANIFEST])
    parser.add_argument("--smoke", action="store_true", help="Skip the lossy quality sweeps")
    args = parser.parse_args()
    args.results.mkdir(exist_ok=True, parents=True)
    for record in MANIFEST:
        if args.sources and Path(record["name"]).stem not in args.sources:
            continue
        for group in args.groups:
            run(args.work, args.results, record, group, args.smoke)


if __name__ == "__main__":
    main()
