#!/usr/bin/env python3
"""Independent incidence workloads. Compare coders on identical reconstructions."""

import argparse
import csv
import json
import os
from pathlib import Path
import time
from zipfile import ZipFile

import antichain_baseline as kt
import codec
from geometry import N
from query_audit import references, tables, violations

ROOT = Path(__file__).resolve().parent
COLUMNS = ("source", "query", "transactions", "unique_transactions", "features",
           "positive_bits", "unique_tiles", "all_true_tiles", "all_false_tiles",
           "within_1pct_constant", "within_5pct_constant", "mode", "cap_bits",
           "false_positives", "false_negatives", "output_positives", "bytes",
           "plain", "mapped", "boundary", "flat_colex", "independent_grades",
           "grouped_KT", "excluded_KT", "best_method", "best_bytes",
           "encode_cpu_ms", "decode_cpu_ms", "KT_both_search_ms")


def competitors(data):
    """Charge every method for its actual wire bytes, including selector fields."""
    ref = references(data, True)
    scores = dict(zip(ref[1::2], ref[::2]))
    results = list(ref[::2])
    for name, variant in (("flat_colex", "antichain"), ("independent_grades", "layered")):
        packet = codec.encode(data, variant=variant, context=False)
        if codec.decode(packet) != data:
            raise AssertionError(name)
        scores[name] = len(packet)
        results.append(len(packet))
    t = time.process_time_ns()
    encoded = list(kt.alternatives(data))
    elapsed = (time.process_time_ns() - t) / 1e6
    for name, packet in zip(("grouped_KT", "excluded_KT"), encoded):
        if kt.decode(packet) != data:
            raise AssertionError(name)
        scores[name] = len(packet)
        results.append(len(packet))
    best = min(scores, key=scores.get)
    return results + [best, scores[best]], elapsed


def audit(data, source, query, meta):
    words = tables(data)
    nlevels = 8 if query == "nested" else 1
    if len(data) != 4096 or violations(words, nlevels) != (0, 0):
        raise AssertionError((source, query, "invalid input"))
    target = int.from_bytes(data, "little")
    minorities = [min(x.bit_count(), N - x.bit_count()) for x in words]
    description = [meta["rows"], meta["distinct"], len(meta["features"])] if meta else ["", "", ""]
    info = [source, query, *description,
            target.bit_count(), len(set(words)), words.count((1 << N) - 1), words.count(0),
            sum(100*n <= N for n in minorities), sum(20*n <= N for n in minorities)]
    for variant, cap in (("layered", 0), ("inner", 327), ("outer", 327)):
        levels = nlevels if cap else 1
        start = time.process_time_ns()
        wire = codec.encode(data, cap, variant=variant, context=False, condition="across", levels=levels)
        mid = time.process_time_ns()
        result = codec.decode(wire)
        end = time.process_time_ns()
        output = int.from_bytes(result, "little")
        fp, fn = (output & ~target).bit_count(), (target & ~output).bit_count()
        if (len(data) != len(result) or violations(tables(result), nlevels) != (0, 0)
                or fp + fn > cap or variant == "inner" and fp or variant == "outer" and fn):
            raise AssertionError((source, query, variant))
        refs, elapsed = competitors(result)
        yield [*info, variant, cap, fp, fn, output.bit_count(), len(wire), *refs,
               f"{(mid-start)/1e6:.3f}", f"{(end-mid)/1e6:.3f}", f"{elapsed:.3f}"]


def run(inputs, output):
    with ZipFile(inputs) as archive, output.open("w", newline="") as target:
        sources = json.loads(archive.read("manifest.json"))["sources"]
        writer = csv.writer(target, lineterminator="\n")
        writer.writerow(COLUMNS)
        for source, meta in sources.items():
            for query in ("exists", "onepct", "tenpct", "nested"):
                print(source, query, flush=True)
                data = archive.read(f"{source}/{query}.bits")
                writer.writerows(audit(data, source, query, meta))
                target.flush()


def lean_diagnostic(output):
    from condition_audit import FRESH, PANEL
    from corpus import queries
    panel = [(module, seed) for _, module, seed in PANEL] + list(FRESH)
    with (ROOT / "layers.csv").open() as handle:
        frozen = {(r["source"], r["mode"], int(r["cap_bits"])): r
                  for r in csv.DictReader(handle) if r["condition"] == "across"}
    with output.open("w", newline="") as target:
        writer = csv.writer(target, lineterminator="\n")
        writer.writerow(COLUMNS)
        for module, seed in panel:
            for name, data in queries(module, seed):
                if not name.endswith(("/exists", "/frequent", "/nested")):
                    continue
                print(name, flush=True)
                for row in audit(data, *name.split("/"), None):
                    r = dict(zip(COLUMNS, row))
                    original = frozen[name, r["mode"], r["cap_bits"]]
                    if any(int(original[k]) != r[k] for k in ("bytes", "false_positives", "false_negatives")):
                        raise AssertionError(f"reconstruction changed for {name}")
                    writer.writerow(row)
                target.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--inputs", type=Path, default=ROOT / "incidence.zip")
    parser.add_argument("--lean", action="store_true", help="check KT coders against the six Lean modules")
    args = parser.parse_args()
    if hasattr(os, "nice"):
        os.nice(10)
    if args.lean:
        lean_diagnostic(args.output)
    else:
        run(args.inputs, args.output)
