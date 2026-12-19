#!/usr/bin/env python3
"""Separate layer-conditioning audit. All rates count complete files."""

import csv
import os
from pathlib import Path
import sys
import time

import codec
from corpus import queries
from query_audit import PANEL, references, tables, violations

FRESH = (("BiScaleUncertainty", 9283), ("ExceptionalLayerTheory", 68191))
COLUMNS = ("source", "split", "raw_bytes", "cap_bits", "mode", "condition", "bytes",
           "positives", "false_positives", "false_negatives", "cube_violations",
           "threshold_violations", "matched_bytes", "matched_method", "encode_cpu_ms", "decode_cpu_ms")


def lines(split, name, data):
    levels = 8 if name.endswith("/nested") else 1
    target = int.from_bytes(data, "little")
    cache = {}
    for mode, cap in (("layered", 0), ("ordered", 327), ("inner", 327), ("outer", 327),
                      ("inner", 1638), ("outer", 1638)):
        group = levels if mode in ("inner", "outer") else 1
        previous_size = float("inf")
        for condition in codec.CONDITIONS:
            t = time.process_time_ns()
            wire = codec.encode(data, cap, variant=mode, levels=group,
                                condition=condition, context=False)
            u = time.process_time_ns()
            result = codec.decode(wire)
            v = time.process_time_ns()
            output = int.from_bytes(result, "little")
            fp, fn = (output & ~target).bit_count(), (target & ~output).bit_count()
            edges, lost = violations(tables(result), levels)
            if (len(result) != len(data) or fp + fn > cap or len(wire) > previous_size or edges
                    or mode == "inner" and (fp or lost) or mode == "outer" and (fn or lost)):
                raise AssertionError((name, cap, mode, condition))
            previous_size = len(wire)
            if result not in cache:
                refs = references(result, True)
                cache[result] = min(zip(refs[::2], refs[1::2]))
            yield [name, split, len(data), cap, mode, condition, len(wire),
                   target.bit_count(), fp, fn, edges, lost, *cache[result],
                   f"{(u-t)/1e6:.3f}", f"{(v-u)/1e6:.3f}"]


def run(target):
    panel = [("diagnostic", m, seed) for _, m, seed in PANEL]
    panel += [("confirmation", m, seed) for m, seed in FRESH]
    with target.open("w", newline="") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(COLUMNS)
        for split, module, seed in panel:
            for name, data in queries(module, seed):
                if name.endswith(("/exists", "/frequent", "/nested")):
                    print(name, file=sys.stderr, flush=True)
                    writer.writerows(lines(split, name, data))
                    handle.flush()


if __name__ == "__main__":
    if hasattr(os, "nice"):
        os.nice(10)
    run(Path(sys.argv[1]))
