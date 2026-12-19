"""Audit all comparisons, write rate tables, and report test results separately."""

import argparse
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median

from fixtures import MANIFEST

ROOT = Path(__file__).resolve().parent


def read(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def collect(folder):
    samples = []
    for record in MANIFEST:
        stem = Path(record["name"]).stem
        image = record["name"].endswith(".png")
        expected = {"model": 12, "standard": 53 if image else 26, "control": 15 if image else 10}
        if not image:
            expected["effort"] = 30
        for group, n in expected.items():
            rows = read(folder / f"{stem}.{group}.csv")
            if len(rows) != n:
                raise ValueError(f"{stem}/{group} expected {n} samples")
            samples.extend(rows)
    return samples


def audit(rows):
    by_source = defaultdict(list)
    meta = {Path(a["name"]).stem: a for a in MANIFEST}
    for raw in rows:
        r = raw.copy()
        for name in ("bytes", "rate", "length", "width", "channels", "peak", "squared_error", "raw_bytes"):
            r[name] = int(r[name])
        stem = r["source"]
        if r["split"] != meta[stem]["split"] or r["bytes"] <= 0:
            raise ValueError(f"incorrect source or size for {stem}")
        if (r["source_sha256"] == r["decoded_sha256"]) != (r["peak"] == r["squared_error"] == 0):
            raise ValueError("inconsistent lossless flag")
        if r["setting"] == "exact" and r["peak"] != 0:
            raise ValueError("lossless sample mismatch")
        if r["setting"].startswith("near") and r["peak"] > int(r["setting"][4:]):
            raise ValueError("error bound exceeded")
        by_source[stem].append(r)
    if by_source.keys() != meta.keys():
        raise ValueError("incomplete suite")

    for stem, series in by_source.items():
        if len({r["source_sha256"] for r in series}) != 1:
            raise ValueError("inconsistent input arrays")
        keyed = {(r["codec"], r["setting"]): r for r in series}
        if len(keyed) != len(series):
            raise ValueError("duplicate record")
        image = series[0]["medium"] == "image"
        if len(series) != (80 if image else 78):
            raise ValueError(f"missing results for {stem}")
        expected = (0, 1, 3, 7, 15, 31) if image else (0, 16, 64, 256, 1024, 4096)
        refs = [r for r in series if r["codec"] not in ("Pooled", "Ablation")]
        for cap in expected:
            key = f"near{cap}" if cap else "exact"
            ours, ablation = keyed["Pooled", key], keyed["Ablation", key]
            digest = ours["decoded_sha256"]
            equal = [r for r in refs if r["setting"] == key and
                     (not cap or r["codec"].startswith("Q+"))]
            if any(r["decoded_sha256"] != digest for r in [ablation, *equal]):
                raise ValueError(f"matching quantizers produced different arrays on {stem}/{key}")
            if len(equal) != ((3 if image else 7) if cap else (5 if image else 7)):
                raise ValueError(f"missing matched controls for {stem}/{key}")
            smallest = min(equal, key=lambda r: r["bytes"])
            # Independent envelope per source, never an interpolated codec result.
            by_size = [r for r in refs if r["bytes"] <= ours["bytes"]]
            best = min(by_size, key=lambda r: (r["squared_error"], r["bytes"])) if by_size else None
            by_error = [r for r in refs if r["squared_error"] <= ours["squared_error"]]
            shortest = min(by_error, key=lambda r: (r["bytes"], r["squared_error"]))
            units = ours["length"] * (ours["width"] if image else ours["channels"])
            yield dict(
                source=stem, split=ours["split"], medium=ours["medium"], cap=cap,
                size=ours["bytes"], bits_per_unit=round(8 * ours["bytes"] / units, 5),
                peak=ours["peak"], dB=ours["dB"], no_pool=ablation["bytes"],
                matched=smallest["bytes"], matched_method=smallest["codec"],
                at_least_as_accurate=shortest["bytes"], accurate_method=shortest["codec"],
                accurate_setting=shortest["setting"],
                budget_ref=best["codec"] if best else "", budget_setting=best["setting"] if best else "",
                budget_bytes=best["bytes"] if best else "", budget_dB=best["dB"] if best else "",
                encode_ms=ours["encoded_ms"], decode_ms=ours["decoded_ms"],
            )


def summarize(points):
    for medium in ("image", "audio"):
        selected = [p for p in points if p["medium"] == medium and p["split"] == "test"]
        for cap in sorted({r["cap"] for r in selected}):
            block = [r for r in selected if r["cap"] == cap]
            counts = [sum(p["size"] < p[k] for p in block)
                      for k in ("no_pool", "matched", "at_least_as_accurate")]
            totals = [sum(p[k] for p in block)
                      for k in ("size", "no_pool", "matched", "at_least_as_accurate")]
            db = median(float(p["dB"]) for p in block)
            yield dict(medium=medium, cap=cap, files=len(block), pooled=totals[0], no_pool=totals[1],
                       matched=totals[2], at_least_as_accurate=totals[3],
                       saves_vs_ablation=counts[0], saves_vs_matched=counts[1],
                       saves_vs_similar_or_better=counts[2], median_dB=round(db, 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-parts", type=Path)
    parser.add_argument("--out", type=Path, default=ROOT)
    args = parser.parse_args()
    source = args.out / "measurements.csv"
    rows = collect(args.from_parts) if args.from_parts else read(source)
    points = list(audit(rows))
    summary = list(summarize(points))
    if args.from_parts:
        args.out.mkdir(parents=True, exist_ok=True)
        write(source, rows)
    write(args.out / "comparisons.csv", points)
    write(args.out / "summary.csv", summary)
    print((args.out / "summary.csv").read_text(), end="")
    for p in points:
        if not p["cap"] and p["split"] == "test":
            print(p["source"], p["size"], p["matched_method"], p["matched"])


if __name__ == "__main__":
    main()
