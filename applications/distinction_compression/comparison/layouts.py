"""Trace which transformations the frozen media codec actually used."""

import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

from fixtures import MANIFEST

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import media_cli


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--results", type=Path, default=Path("measured"))
    args = parser.parse_args()
    rows = []
    for record in MANIFEST:
        stem = Path(record["name"]).stem
        file, = (args.work / "fixtures").glob(stem + ".*")
        with (args.results / (stem + ".model.csv")).open() as f:
            targets = [r for r in csv.DictReader(f) if r["codec"] == "Pooled"]
        for trial in targets:
            setting = trial["setting"]
            near = 0 if setting == "exact" else int(setting[4:])
            blob = media_cli.encode(file, near, True)
            if len(blob) != int(trial["bytes"]):
                raise ValueError(f"{stem}/{setting} encoder changed")
            info = media_cli.describe(blob)
            layouts = Counter(frame["layout"] for frame in info["frames"])
            rows.append(dict(source=stem, split=record["split"], medium=trial["medium"],
                             setting=setting, bytes=len(blob), frames=len(info["frames"]),
                             flat=layouts["flat"], planes=layouts["planes"], **info["totals"]))
        print(stem, flush=True)
    with (args.results / "layouts.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
