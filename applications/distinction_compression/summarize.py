"""Check the three recorded Boolean experiments and print aggregate wire sizes."""

from collections import defaultdict
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load(name, expected):
    with (ROOT / (name + ".csv")).open() as data:
        rows = list(csv.DictReader(data))
    assert len(rows) == expected, (name, len(rows))
    for row in rows:
        for key in ("bytes", "raw_bytes", "cap_bits", "errors", "false_positives",
                    "false_negatives", "cube_violations", "threshold_violations", "matched_bytes"):
            if key in row:
                row[key] = int(row[key])
        if "errors" not in row:
            row["errors"] = row["false_positives"] + row["false_negatives"]
            if row["mode"] in ("ordered", "inner", "outer"):
                assert not row["cube_violations"]
            if row["mode"] in ("inner", "outer"):
                assert not row["threshold_violations"]
                assert not row["false_positives" if row["mode"] == "inner" else "false_negatives"]
        assert 0 <= row["errors"] <= row["cap_bits"]
    return rows


def primary():
    groups = defaultdict(list)
    rows = load("tables", 1239)
    for row in rows:
        name = row["source"]
        group = name.split("/")[0] if name.startswith(("BMP", "control")) else (
            "text" if name.endswith("/text") else "queries")
        groups[group, name].append(row)
    assert len(groups) == 21 and all(len(g) == 59 for g in groups.values())
    print("group      cap%    raw   full   std+maps   errors")
    for group in ("queries", "text", "BMP", "control", "all"):
        for percent in (0, 1, 5):
            raw = total = reference = errors = 0
            for (key, _), records in groups.items():
                if group not in (key, "all"):
                    continue
                size = records[0]["raw_bytes"]
                cap = 8 * size * percent // 100
                full, = (r for r in records if r["method"] == "full" and r["cap_bits"] == cap)
                raw += size
                total += full["bytes"]
                errors += full["errors"]
                reference += min(r["bytes"] for r in records if "/" in r["method"] and r["cap_bits"] <= cap)
            print(f"{group:9} {percent:4} {raw:7} {total:6} {reference:10} {errors:8}")
    return {(r["source"], r["cap_bits"]): r for r in rows if r["method"] == "full"}


def followup(primary_rows):
    queries = load("queries", 180)
    for row in queries:
        if row["mode"] == "full" and row["split"] == "diagnostic":
            old = primary_rows[row["source"], row["cap_bits"]]
            assert (old["bytes"], old["errors"]) == (row["bytes"], row["errors"])
    reference = {(r["source"], r["cap_bits"], r["mode"]): r for r in queries}
    trials = defaultdict(dict)
    for r in load("layers", 324):
        key = r["source"], r["cap_bits"], r["mode"]
        trials[key][r["condition"]] = r
        if key in reference and r["condition"] == "none":
            assert r["bytes"] == reference[key]["bytes"] and r["errors"] == reference[key]["errors"]
    assert len(trials) == 108
    summary = defaultdict(lambda: [0] * 7)
    for (_, cap, mode), variants in trials.items():
        a, b, c = (variants[k] for k in ("none", "within", "across"))
        assert c["bytes"] <= b["bytes"] <= a["bytes"]
        row = summary[c["split"], cap, mode]
        values = (a["bytes"], b["bytes"], c["bytes"], c["matched_bytes"],
                  c["false_positives"], c["false_negatives"], c["bytes"] < c["matched_bytes"])
        for i, value in enumerate(values):
            row[i] += value
    print("split         cap   mode       plain  within  across  matched    FP      FN   wins")
    for key, totals in summary.items():
        split, cap, mode = key
        print(f"{split:12} {cap:4}   {mode:8}" + "".join(f"{n:8}" for n in totals))


if __name__ == "__main__":
    followup(primary())
