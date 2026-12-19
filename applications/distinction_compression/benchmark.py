#!/usr/bin/env python3
"""Whole-file baselines and matched Boolean codec ablations. Python 3.14+."""

import argparse
import bz2
from compression import zstd
import csv
import functools
import lzma
import os
from pathlib import Path
import struct
import sys
import time
import zlib

import codec
from corpus import datasets
from geometry import DOWN, UP, spectrum
import profiles

COLUMNS = ("source", "split", "raw_bytes", "input_crc32", "cap_bits", "method",
           "bytes", "errors", "encode_cpu_ms", "decode_cpu_ms")
STANDARD = {
    "zlib9": (lambda x: zlib.compress(x, 9), zlib.decompress),
    "bzip2": (lambda x: bz2.compress(x, 9), bz2.decompress),
    "xz6": (lambda x: lzma.compress(x, preset=6), lzma.decompress),
    "zstd19": (lambda x: zstd.compress(x, level=19), zstd.decompress),
}
ABLATIONS = {
    "points": {"variant": "points", "context": False},
    "antichain": {"variant": "antichain", "context": False},
    "transform": {"variant": "transform", "context": False},
    "canonical": {"variant": "canonical", "context": False},
    "prefix": {"variant": "prefix"},
    "no_context": {"context": False},
    "no_wrap": {"wrap": False},
    "uniform": {"uniform": True},
    "full": {},
}


def zeta(data, kind):
    chunks = []
    for i in range(0, len(data), 128):
        block = data[i:i+128]
        word = spectrum(int.from_bytes(block, "little"), kind)
        chunks.append(word.to_bytes(128, "little")[:len(block)])
    return b"".join(chunks)


def delta(data, inverse=False):
    out = bytearray(data[:128])
    source = out if inverse else data
    for i in range(128, len(data)):
        out.append(data[i] ^ source[i-128])
    return bytes(out)


def unpack(data):
    return [(x >> i) & 1 for x in data for i in range(8)]


def pack(bits):
    return bytes(sum(x << j for j, x in enumerate(bits[i:i+8])) for i in range(0, len(bits), 8))


def profile_bits(data):
    """Pure profile control. The input is a sequence of individual bits."""
    out = bytearray(struct.pack("<4sQ", b"PRF1", len(data)))
    for i in range(0, len(data), 8192):
        block = data[i:i+8192]
        body = profiles.encode(unpack(block), 0, 1, True)
        out.extend(struct.pack("<II", len(body), zlib.crc32(block)))
        out.extend(body)
    return bytes(out)


def profile_inverse(blob):
    magic, size = struct.unpack_from("<4sQ", blob)
    assert magic == b"PRF1"
    pos, out = 12, bytearray()
    for i in range(0, size, 8192):
        length, check = struct.unpack_from("<II", blob, pos)
        pos += 8
        block = pack(profiles.decode(blob[pos:pos+length], min(8192, size-i)*8, 0, 1))
        assert zlib.crc32(block) == check
        out.extend(block)
        pos += length
    assert pos == len(blob)
    return bytes(out)


def remove_short_runs(data, cap):
    """Remove short nonadjacent runs. Standard decoders need no side information."""
    bits = unpack(data)
    starts = [0] + [i for i in range(1, len(bits)) if bits[i] != bits[i-1]] + [len(bits)]
    runs = sorted((b-a, j) for j, (a, b) in enumerate(zip(starts, starts[1:])))
    occupied = set()
    for length, j in runs:
        if length > cap:
            break
        if j in occupied:
            continue
        start = starts[j]
        bits[start:start+length] = [1 - bits[start]] * length
        occupied.update((j-1, j+1))
        cap -= length
    return pack(bits)


def majority(data, cap):
    """Replace the least expensive 32-bit windows by their constant majority."""
    out = bytearray(data)
    options = []
    for i in range(0, len(data), 4):
        block = data[i:i+4]
        n = len(block) * 8
        hits = int.from_bytes(block, "little").bit_count()
        options.append((min(hits, n-hits), i, 255 if 2*hits > n else 0))
    for cost, i, byte in sorted(options):
        if cost > cap:
            break
        out[i:i+4] = bytes([byte]) * min(4, len(out)-i)
        cap -= cost
    return bytes(out)


def candidates(cap):
    if cap == 0:
        yield "profile_bits", profile_bits, profile_inverse
    identity = lambda x: x
    if not cap:
        transforms = {
            "plain": (identity, identity),
            "upper": (lambda x: zeta(x, DOWN), lambda x: zeta(x, DOWN)),
            "lower": (lambda x: zeta(x, UP), lambda x: zeta(x, UP)),
            "delta": (delta, lambda x: delta(x, True)),
        }
    else:
        transforms = {
            "runs": (lambda x: remove_short_runs(x, cap), identity),
            "majority": (lambda x: majority(x, cap), identity),
        }
    for tag, (pre, post) in transforms.items():
        for label, (compress, decompress) in STANDARD.items():
            yield (f"{tag}/{label}",
                   lambda x, f=pre, g=compress: g(f(x)),
                   lambda x, f=decompress, g=post: g(f(x)))
    for name, kwargs in ABLATIONS.items():
        if not cap and name == "uniform":
            continue
        yield name, functools.partial(codec.encode, errors=cap, **kwargs), codec.decode


def run(split, target):
    writer = csv.writer(target, lineterminator="\n")
    writer.writerow(COLUMNS)
    for name, data in datasets(split):
        print(name, len(data), file=sys.stderr, flush=True)
        for cap in (0, len(data) * 8 // 100, len(data) * 8 // 20):
            for method, encode, decode in candidates(cap):
                start = time.process_time_ns()
                blob = encode(data)
                encoded = time.process_time_ns()
                result = decode(blob)
                decoded = time.process_time_ns()
                errors = codec.distance(data, result)
                if errors > cap:
                    raise AssertionError((name, method, cap, errors))
                writer.writerow([name, split, len(data), f"{zlib.crc32(data):08x}", cap,
                                 method, len(blob), errors,
                                 f"{(encoded-start)/1e6:.3f}", f"{(decoded-encoded)/1e6:.3f}"])
            target.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--split", choices=("dev", "test"), default="test")
    args = parser.parse_args()
    if hasattr(os, "nice"):
        os.nice(10)
    with args.output.open("w", newline="") as handle:
        run(args.split, handle)
