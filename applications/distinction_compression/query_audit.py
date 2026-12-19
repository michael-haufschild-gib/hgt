#!/usr/bin/env python3
"""Measure one-sided errors, query order violations and matched bitmap baselines."""

from collections import defaultdict
import csv
import os
from pathlib import Path
import sys
import time

from benchmark import STANDARD, delta, zeta
from codec import decode, encode
from corpus import queries
from geometry import ALL, DOWN, FILTER, IDEAL, STEPS, UP, ZEROS, boundary, closure
from tiles import TILE

PANEL = (
    ("diagnostic", "ArithmeticHarmonicAnalysis", 15881),
    ("diagnostic", "ArithmeticCastelnuovoSeveri", 30713),
    ("confirmation", "BezoutValuationIncidence", 19919),
    ("confirmation", "ArithmeticHodgeTheoryOfDegenerations", 26831),
)
HEADER = ("source", "split", "raw_bytes", "cap_bits", "mode", "bytes", "positives",
          "false_positives", "false_negatives", "cube_violations", "threshold_violations",
          "plain_bytes", "plain_method", "mapped_bytes", "mapped_method",
          "boundary_bytes", "boundary_method", "encode_cpu_ms", "decode_cpu_ms")


def tables(data):
    return [int.from_bytes(data[i:i+TILE], "little") for i in range(0, len(data), TILE)]


def violations(words, levels):
    edges = sum(
        ((x >> step) & zero & ~x).bit_count() for x in words for step, zero in zip(STEPS, ZEROS)
    )
    levels_lost = sum(
        (words[i] & ~words[i-1]).bit_count() for i in range(len(words)) if i % levels
    )
    return edges, levels_lost


def boundary_map(data, kind, inverse=False):
    def transform(word):
        if inverse:
            return closure(word, kind) ^ (ALL if kind == FILTER else 0)
        return boundary(word ^ (ALL if kind == FILTER else 0), kind)
    return b"".join(transform(x).to_bytes(TILE, "little") for x in tables(data))


def references(data, ordered):
    """Each alternative decodes to these very same query answers."""
    values = defaultdict(list)
    transforms = [
        ("plain", "raw", data, lambda x: x),
        ("mapped", "delta", delta(data), lambda x: delta(x, True)),
        ("mapped", "upper", zeta(data, DOWN), lambda x: zeta(x, DOWN)),
        ("mapped", "lower", zeta(data, UP), lambda x: zeta(x, UP)),
    ]
    if ordered:
        for name, kind in (("max", IDEAL), ("min_false", FILTER)):
            transforms.append(("boundary", name, boundary_map(data, kind),
                               lambda x, k=kind: boundary_map(x, k, True)))
    for category, label, raw, inverse in transforms:
        for codec, (compress, decompress) in STANDARD.items():
            blob = compress(raw)
            answer = inverse(decompress(blob))
            if answer != data:
                raise AssertionError(f"mismatched reference {label} {codec}")
            values[category].append((len(blob), f"{label}/{codec}"))
    return [v for key in ("plain", "mapped", "boundary")
            for v in min(values[key], default=("", ""))]


def rows(split, name, data, frozen):
    original = int.from_bytes(data, "little")
    levels = 8 if name.endswith("/nested") else 1
    reference_cache = {}
    for cap in (0, 327, 1638):
        for mode in ("full", "layered", "ordered", "inner", "outer"):
            nested = levels if mode in ("inner", "outer") else 1
            t = time.process_time_ns()
            blob = encode(data, cap, variant=mode, context=(mode == "full"), levels=nested)
            u = time.process_time_ns()
            result = decode(blob)
            v = time.process_time_ns()
            output = int.from_bytes(result, "little")
            fp, fn = (output & ~original).bit_count(), (original & ~output).bit_count()
            edges, lost = violations(tables(result), levels)
            if len(data) != len(result) or fp + fn > cap:
                raise AssertionError("error cap exceeded")
            if mode in ("ordered", "inner", "outer") and edges:
                raise AssertionError("order violation")
            if mode == "inner" and (fp or lost):
                raise AssertionError("invalid inner answer")
            if mode == "outer" and (fn or lost):
                raise AssertionError("invalid outer answer")
            if mode == "full" and split == "diagnostic":
                if frozen[name, cap] != (len(blob), fp + fn):
                    raise AssertionError("frozen benchmark changed")
            if result not in reference_cache:
                reference_cache[result] = references(result, edges == 0)
            yield [name, split, len(data), cap, mode, len(blob), original.bit_count(),
                   fp, fn, edges, lost, *reference_cache[result], f"{(u-t)/1e6:.3f}", f"{(v-u)/1e6:.3f}"]


def run(path):
    with Path(__file__).with_name("tables.csv").open() as handle:
        frozen = {(r["source"], int(r["cap_bits"])): (int(r["bytes"]), int(r["errors"]))
                  for r in csv.DictReader(handle) if r["method"] == "full"}
    with path.open("w", newline="") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(HEADER)
        for split, module, seed in PANEL:
            for name, data in queries(module, seed):
                if name.endswith(("/exists", "/frequent", "/nested")):
                    print(name, file=sys.stderr, flush=True)
                    writer.writerows(rows(split, name, data, frozen))
                    handle.flush()


if __name__ == "__main__":
    if hasattr(os, "nice"):
        os.nice(10)
    run(Path(sys.argv[1]))
