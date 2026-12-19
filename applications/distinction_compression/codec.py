#!/usr/bin/env python3
"""Encode or decode packed Boolean query tables with an optional bit-error cap."""

import argparse
import io
import struct
import zlib
from pathlib import Path
from typing import BinaryIO

from geometry import ORDERED
from tiles import TILE, allocate, decode_tiles, encode_tile, frontier, with_prediction

MAGIC, NESTED = b"PFX1", b"PFX2"
FRAME = 4096
HEADER = struct.Struct("<4sQ")
PREFIX = struct.Struct("<HI")
PLAIN, DEFLATE, TILES, DEFLATED_TILES = range(4)
CONDITIONS = ("none", "within", "across")
VARIANTS = ("full", "prefix", "points", "antichain", "layered", "transform", "canonical", *ORDERED)


def distance(a: bytes, b: bytes) -> int:
    if len(a) != len(b):
        raise ValueError("length mismatch")
    return (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).bit_count()


def nested_close(data: bytes, levels: int, outer: bool) -> bytes:
    """Restore nesting across equal-sized groups ordered from weak to strict."""
    if levels == 1:
        return data
    if levels not in (2, 4, 8, 16, 32) or len(data) % (levels * TILE):
        raise ValueError("invalid threshold group size")
    out = bytearray()
    for start in range(0, len(data), levels * TILE):
        rows = [
            int.from_bytes(data[i:i+TILE], "little")
            for i in range(start, start + levels * TILE, TILE)
        ]
        if outer:
            for j in range(1, levels):
                rows[j] &= rows[j - 1]
        else:
            for j in reversed(range(levels - 1)):
                rows[j] |= rows[j + 1]
        for row in rows:
            out.extend(row.to_bytes(TILE, "little"))
    return bytes(out)


def encode_frame(
    raw: bytes, cap: int, variant: str, *, uniform: bool = False, wrap: bool = True,
    context: bool = True, levels: int = 1, condition: str = "none"
) -> tuple[bytes, int]:
    """Each stronger condition retains the complete weaker wire alternatives."""
    options = CONDITIONS[:CONDITIONS.index(condition) + 1]
    return min(
        (_plan_frame(raw, cap, variant, uniform, wrap, context, levels, c) for c in options),
        key=lambda item: (len(item[0]), item[1]),
    )


def _plan_frame(raw, cap, variant, uniform, wrap, context, levels, condition):
    """Choose shortest actual frame. Minimize error on byte ties."""
    if levels > 1 and nested_close(raw, levels, variant == "outer") != raw:
        raise ValueError("input threshold tables must be nested from weak to strict")
    tiles = [raw[i : i + TILE] for i in range(0, len(raw), TILE)]
    budgets = [
        cap * (i * TILE + len(t)) // len(raw) - cap * (i * TILE) // len(raw)
        for i, t in enumerate(tiles)
    ]
    cache = {}

    def choices(data, budget, previous=None):
        key = data, budget, previous
        if key not in cache:
            cache[key] = frontier(data, budget, variant,
                                  condition=condition != "none", previous=previous)
        return cache[key]

    columns = []
    for i, (tile, local) in enumerate(zip(tiles, budgets)):
        budget = local if uniform else cap
        direct = choices(tile, budget)
        anchored = direct
        if i and condition == "across" and direct[0].size > 2:
            anchored = choices(tile, budget, int.from_bytes(tiles[i - 1], "little"))
        if i and context and variant not in ORDERED and direct[0].size > 2:
            delta = bytes(a ^ b for a, b in zip(tile, tiles[i - 1]))
            anchored = with_prediction(anchored, choices(delta, budget))
        columns.append((direct, anchored))
    # Compression across tile boundaries is not additive. Keep the lossless
    # plan too, since it can give a shorter DEFLATE stream than the DP winner.
    plans = [tuple(anchored[0] for _, anchored in columns)]
    if cap:
        local = [
            ([p for p in a if p.error <= budget], [p for p in b if p.error <= budget])
            for (a, b), budget in zip(columns, budgets)
        ]
        plans.append(allocate(local, cap))
        if not uniform:
            plans.append(allocate(columns, cap))
    options = [(PLAIN, raw, raw, 0)]
    if wrap:
        options.append((DEFLATE, zlib.compress(raw, 9), raw, 0))
    for selected in dict.fromkeys(plans):
        payloads, decoded = zip(*(
            encode_tile(t, p, tiles[i-1] if i else b"")
            for i, (t, p) in enumerate(zip(tiles, selected))
        ))
        body, result = b"".join(payloads), b"".join(decoded)
        errors = distance(raw, result)
        if errors != sum(p.error for p in selected) or errors > cap:
            raise AssertionError("incorrect allocation")
        options.append((TILES, body, result, errors))
        if wrap:
            options.append((DEFLATED_TILES, zlib.compress(body, 9), result, errors))
            if errors:
                options.append((DEFLATE, zlib.compress(result, 9), result, errors))
    if levels > 1:
        for index, (mode, compressed, result, original_errors) in enumerate(options):
            closed = nested_close(result, levels, variant == "outer")
            errors = distance(raw, closed)
            if errors > original_errors:
                raise AssertionError("nesting increased error")
            options[index] = mode, compressed, closed, errors
    kind, payload, output, error = min(options, key=lambda c: (len(c[1]), c[3], c[0]))
    tag = kind << 14 | len(payload)
    return PREFIX.pack(tag, zlib.crc32(output)) + payload, error


def inflate(data: bytes, limit: int) -> bytes:
    stream = zlib.decompressobj()
    try:
        result = stream.decompress(data, limit + 1)
    except zlib.error as exc:
        raise ValueError("invalid DEFLATE data") from exc
    if len(result) > limit or not stream.eof or stream.unused_data:
        raise ValueError("invalid DEFLATE length")
    return result


def read_exact(stream: BinaryIO, size: int) -> bytes:
    data = stream.read(size)
    if len(data) != size:
        raise ValueError("truncated input")
    return data


def encode_stream(
    src: BinaryIO,
    dst: BinaryIO,
    size: int,
    errors: int = 0,
    *,
    variant: str = "full",
    uniform: bool = False,
    wrap: bool = True,
    context: bool = True,
    levels: int = 1,
    condition: str = "none",
) -> int:
    if not 0 <= errors <= 8 * size:
        raise ValueError("error cap must lie between zero and input bit count")
    if variant not in VARIANTS:
        raise ValueError("unknown model variant")
    if condition not in CONDITIONS:
        raise ValueError("unknown layer conditioning")
    if levels == 1:
        dst.write(HEADER.pack(MAGIC, size))
    else:
        if variant not in ("inner", "outer") or levels not in (2, 4, 8, 16, 32):
            raise ValueError("threshold groups require inner or outer mode and 2, 4, 8, 16 or 32 levels")
        if size % (levels * TILE):
            raise ValueError("incomplete threshold group")
        dst.write(HEADER.pack(NESTED, size))
        dst.write(bytes([levels | ((variant == "outer") << 7)]))
    total = 0
    for start in range(0, size, FRAME):
        end = min(size, start + FRAME)
        cap = errors * end // size - errors * start // size
        frame, err = encode_frame(read_exact(src, end - start), cap, variant, uniform=uniform,
                                  wrap=wrap, context=context, levels=levels, condition=condition)
        dst.write(frame)
        total += err
    if src.read(1):
        raise ValueError("input length changed")
    return total


def decode_stream(src: BinaryIO, dst: BinaryIO) -> None:
    magic, size = HEADER.unpack(read_exact(src, HEADER.size))
    levels, outer = 1, False
    if magic == NESTED:
        descriptor = read_exact(src, 1)[0]
        levels, outer = descriptor & 127, bool(descriptor & 128)
        if levels not in (2, 4, 8, 16, 32) or size % (levels * TILE):
            raise ValueError("invalid threshold descriptor")
    elif magic != MAGIC:
        raise ValueError("unrecognized file format")
    for start in range(0, size, FRAME):
        expected = min(FRAME, size - start)
        tag, check = PREFIX.unpack(read_exact(src, PREFIX.size))
        kind, length = tag >> 14, tag & 16383
        if not 0 < length <= expected:
            raise ValueError("invalid frame length")
        body = read_exact(src, length)
        if kind in (DEFLATE, DEFLATED_TILES):
            body = inflate(body, expected + (expected + TILE - 1) // TILE)
        result = decode_tiles(body, expected) if kind in (TILES, DEFLATED_TILES) else body
        result = nested_close(result, levels, outer)
        if len(result) != expected or zlib.crc32(result) != check:
            raise ValueError("incorrect decoded length or checksum")
        dst.write(result)
    if src.read(1):
        raise ValueError("trailing input")


def encode(raw: bytes, errors: int = 0, **kwargs) -> bytes:
    out = io.BytesIO()
    encode_stream(io.BytesIO(raw), out, len(raw), errors, **kwargs)
    return out.getvalue()


def decode(encoded: bytes) -> bytes:
    out = io.BytesIO()
    decode_stream(io.BytesIO(encoded), out)
    return out.getvalue()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    enc = commands.add_parser("encode")
    dec = commands.add_parser("decode")
    for sub in (enc, dec):
        sub.add_argument("src", type=Path)
        sub.add_argument("dst", type=Path, help="new file, must not exist")
    enc.add_argument("--errors", type=int, default=0, help="maximum number of changed bits (default zero)")
    enc.add_argument("--variant", choices=VARIANTS, default="full",
                     help="ordered, inner and outer require downward-closed 1024-bit tables")
    enc.add_argument("--no-context", action="store_true", help="skip XOR prediction from the previous tile")
    enc.add_argument("--levels", type=int, default=1,
                     help="group nested threshold tables in inner or outer mode")
    enc.add_argument("--condition", choices=CONDITIONS, default="none",
                     help="exclude comparable labels within the tile or also use an exact preceding tile")
    args = parser.parse_args()
    try:
        with args.src.open("rb") as src, args.dst.open("xb") as dst:
            try:
                if args.command == "encode":
                    actual = encode_stream(src, dst, args.src.stat().st_size, args.errors,
                                           variant=args.variant, context=not args.no_context,
                                           levels=args.levels, condition=args.condition)
                    print(f"{dst.tell()} bytes, {actual} changed bits")
                else:
                    decode_stream(src, dst)
            except BaseException:
                args.dst.unlink(missing_ok=True)
                raise
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
