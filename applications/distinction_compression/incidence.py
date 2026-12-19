"""Derive query tables from six non-Lean sources using only local data."""

import argparse
import ast
from collections import Counter
from datetime import datetime
import json
from pathlib import Path
import random
import string
import sys
import sysconfig
import unicodedata
import wave
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from zoneinfo import ZoneInfo

from corpus import K, N, packed
from media import _values
from media_cli import read_pnm

SEEDS = {"words": 7113, "zones": 7127, "syntax": 7151,
         "unicode": 7159, "camera": 7177, "speech": 7193}
LEVELS = (1, 2, 3, 5, 8, 13, 21, 34)


def mask(flags):
    return sum(1 << i for i, active in enumerate(flags) if active)


def dictionary(path):
    with path.open("rb") as f:
        rows = Counter(sum(1 << (c - 97) for c in set(word.lower()) if 97 <= c <= 122)
                       for word in f)
    return rows, list(string.ascii_lowercase)


def zones(path):
    years = range(1900, 2026)
    rows = Counter()
    for line in path.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        zone = ZoneInfo(line.split("\t")[2])
        flags = []
        previous = datetime(1899, 12, 15, 12, tzinfo=zone).utcoffset()
        for year in years:
            changed = False
            for month in range(1, 13):
                value = datetime(year, month, 15, 12, tzinfo=zone).utcoffset()
                changed |= value != previous
                previous = value
            flags.append(changed)
        rows[mask(flags)] += 1
    return rows, list(years)


def syntax():
    root = Path(sysconfig.get_path("stdlib"))
    trees = []
    for source in sorted(root.glob("*.py")):
        tree = ast.parse(source.read_bytes(), filename=source.name)
        trees.append({type(node).__name__ for node in ast.walk(tree)})
    counts = Counter(k for observed in trees for k in observed)
    features = sorted(k for k, n in counts.items() if len(trees) <= 20*n <= 19*len(trees))
    rows = Counter(mask(k in observed for k in features) for observed in trees)
    return rows, features


def unicode_flags():
    features = ("alpha", "alnum", "decimal", "numeric", "digit", "lower", "upper",
                "title", "space", "identifier", "printable", "mirrored", "combining",
                "wide", "left_to_right", "punctuation", "symbol", "decomposition", "case")
    rows = Counter()
    for code in range(65536):
        c = chr(code)
        flags = (c.isalpha(), c.isalnum(), c.isdecimal(), c.isnumeric(), c.isdigit(),
                 c.islower(), c.isupper(), c.istitle(), c.isspace(), c.isidentifier(),
                 c.isprintable(), unicodedata.mirrored(c), unicodedata.combining(c),
                 unicodedata.east_asian_width(c) in ("W", "F"),
                 unicodedata.bidirectional(c) == "L", unicodedata.category(c).startswith("P"),
                 unicodedata.category(c).startswith("S"), unicodedata.decomposition(c),
                 c.upper() != c.lower())
        rows[mask(flags)] += 1
    return rows, features


def camera(path):
    with path.open("rb") as f:
        pixels, w, h, channels = read_pnm(f)
    if channels != 1:
        raise ValueError("expected gray camera image")
    positions = [i*w + j for i in range(4) for j in range(4)]
    rows = Counter()
    for y in range(0, h - 3, 4):
        for x in range(0, w - 3, 4):
            patch = [pixels[y*w + x + i] for i in positions]
            total = sum(patch)
            rows[mask(16*v > total for v in patch)] += 1
    return rows, list(range(16))


def speech(path):
    with wave.open(str(path), "rb") as f:
        if f.getnchannels() != 1 or f.getsampwidth() != 2:
            raise ValueError("expected mono PCM16")
        samples = _values(f.readframes(f.getnframes()), 2, signed=True)
    rows = Counter(mask(samples[j+1] > samples[j] for j in range(i, i+16))
                   for i in range(0, len(samples)-16, 16))
    return rows, list(range(16))


def generate(rows, features, seed):
    """Count all conjunctions of ten sampled features, preserving multiplicities."""
    rng, n = random.Random(seed), sum(rows.values())
    tables = {k: [] for k in ("exists", "onepct", "tenpct", "nested")}
    panels = []
    for panel in range(32):
        chosen = rng.sample(range(len(features)), K)
        panels.append(chosen)
        counts = [0] * N
        for row, multiplicity in rows.items():
            s = sum(((row >> bit) & 1) << j for j, bit in enumerate(chosen))
            counts[s] += multiplicity
        # Integer upper zeta counts, independently cross-checked on panel 0.
        for j in range(K):
            for s in range(N):
                if not (s >> j) & 1:
                    counts[s] += counts[s | (1 << j)]
        if panel == 0:
            for s in (0, 1, 3, 149, 441, 1023):
                requested = sum(1 << bit for j, bit in enumerate(chosen) if s >> j & 1)
                direct = sum(n for r, n in rows.items() if r & requested == requested)
                if counts[s] != direct:
                    raise AssertionError("support count mismatch")
        tables["exists"].append(packed(c > 0 for c in counts))
        tables["onepct"].append(packed(100*c >= n for c in counts))
        tables["tenpct"].append(packed(10*c >= n for c in counts))
        if panel < 4:
            tables["nested"].extend(packed(100*c >= q*n for c in counts) for q in LEVELS)
    details = dict(rows=n, distinct=len(rows), features=features, seed=seed, panels=panels)
    return details, {name: b"".join(data) for name, data in tables.items()}


def build(archive, dictionary_file, zone_tab, fixtures):
    sources = dict(words=lambda: dictionary(dictionary_file), zones=lambda: zones(zone_tab),
                   syntax=syntax, unicode=unicode_flags, camera=lambda: camera(fixtures / "camera.pgm"),
                   speech=lambda: speech(fixtures / "libri1.wav"))
    manifest = dict(python=sys.version.split()[0], unicode=unicodedata.unidata_version,
                    sources={})
    with ZipFile(archive, "x") as out:
        for name, read in sources.items():
            rows, features = read()
            print(name, sum(rows.values()), len(rows), len(features), flush=True)
            details, data = generate(rows, features, SEEDS[name])
            manifest["sources"][name] = details
            for query, raw in data.items():
                out.writestr(ZipInfo(f"{name}/{query}.bits"), raw, compress_type=ZIP_DEFLATED)
        out.writestr(ZipInfo("manifest.json"), json.dumps(manifest), compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("fixtures", type=Path, help="directory containing camera.pgm and libri1.wav")
    parser.add_argument("--dictionary", type=Path, default=Path("/usr/share/dict/web2"))
    parser.add_argument("--zone-tab", type=Path, default=Path("/usr/share/zoneinfo/zone.tab"))
    args = parser.parse_args()
    build(args.output, args.dictionary, args.zone_tab, args.fixtures)
