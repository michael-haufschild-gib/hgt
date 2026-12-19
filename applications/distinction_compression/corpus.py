"""Versioned real sources and controlled Boolean-table workloads for the codec."""

import io
import random
import re
import subprocess
import tarfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COMMIT = "0c0654793608585eb8cc5497e0ef6237f03a956e"
PANELS = 32
K = 10
N = 1 << K
FEATURES = re.compile(rb"[A-Za-z][A-Za-z0-9_]{2,}")


def lean_sources(module):
    directory = f"formal/GaloisForLFunctions/{module}/"
    archive = subprocess.check_output(["git", "archive", COMMIT, directory], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tar:
        for entry in tar:
            if entry.isfile() and entry.name.endswith(".lean"):
                yield tar.extractfile(entry).read()


def packed(values):
    return sum(1 << i for i, flag in enumerate(values) if flag).to_bytes(N // 8, "little")


def queries(module, seed):
    """Boolean conjunctions on real file-term incidence data, no codec calls."""
    files = list(lean_sources(module))
    yield f"{module}/text", files[0]
    documents = [set(FEATURES.findall(data)) for data in files]
    frequency = Counter(token for row in documents for token in row)
    pool = sorted(t for t, n in frequency.items() if len(files) <= 4 * n <= 3 * len(files))
    rng = random.Random(seed)
    panels = {"exists": [], "frequent": [], "odd": [], "nested": []}
    for _ in range(PANELS):
        terms = rng.sample(pool, K)
        masks = [
            sum(1 << j for j, word in enumerate(terms) if word in document)
            for document in documents
        ]
        # Count directly from the incidence rows, independently of the codec.
        counts = [sum(s & row == s for row in masks) for s in range(N)]
        panels["exists"].append(packed(c > 0 for c in counts))
        panels["frequent"].append(packed(10 * c >= len(files) for c in counts))
        panels["odd"].append(packed(c % 2 for c in counts))
        if len(panels["nested"]) < PANELS:
            panels["nested"].extend(
                packed(100 * c >= q * len(files) for c in counts)
                for q in (1, 2, 3, 5, 8, 13, 21, 34)
            )
    for name, blocks in panels.items():
        yield f"{module}/{name}", b"".join(blocks)


def unicode_bitmap(predicate):
    return b"".join(
        packed(predicate(chr(i)) for i in range(start, start + N))
        for start in range(0, 65536, N)
    )


def controls(seed):
    rng = random.Random(seed)

    def points(count):
        return sum(1 << i for i in rng.sample(range(N), count))

    def mixed():
        value = 0
        for _ in range(rng.randint(2, 10)):
            axes = sum(1 << i for i in rng.sample(range(K), rng.randint(2, 5)))
            selected = rng.randrange(N) & axes
            value ^= sum(1 << s for s in range(N) if s & axes == selected)
        return value

    def sample(name):
        if name == "random":
            return rng.getrandbits(N)
        if name == "sparse":
            return points(12)
        if name == "runs":
            boundaries = set(rng.sample(range(N), 12))
            flag = False
            table = 0
            for i in range(N):
                flag ^= i in boundaries
                table |= flag << i
            return table
        if name == "downsets":
            terms = rng.sample(range(N), rng.randint(2, 12))
            return sum(1 << s for s in range(N) if sum(s & t == s for t in terms) % 2)
        if name == "faces":
            return mixed()
        if name == "noisy_faces":
            return mixed() ^ points(10)
        if name == "noisy_affine":
            axes = rng.randrange(N)
            return sum(1 << s for s in range(N) if (s & axes).bit_count() % 2) ^ points(10)
        raise ValueError(name)

    for name in ("random", "sparse", "runs", "downsets", "faces", "noisy_faces", "noisy_affine"):
        data = b"".join(sample(name).to_bytes(N // 8, "little") for _ in range(PANELS))
        yield f"control/{name}", data


def datasets(split):
    if split == "dev":
        yield from queries("HilbertMetric", 4703)
        for flag in (str.isdecimal, str.isprintable):
            yield f"BMP/{flag.__name__}", unicode_bitmap(flag)
        yield from controls(3557)
    elif split == "test":
        yield from queries("ArithmeticHarmonicAnalysis", 15881)
        yield from queries("ArithmeticCastelnuovoSeveri", 30713)
        for flag in (str.isalpha, str.isidentifier, str.islower, str.isupper):
            yield f"BMP/{flag.__name__}", unicode_bitmap(flag)
        yield from controls(75431)
    else:
        raise ValueError(split)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="Write a deterministic 4,096-byte development table.")
    parser.add_argument("output", type=Path, help="new file")
    parser.add_argument("--query", choices=("nested", "exists", "frequent", "odd"), default="nested")
    args = parser.parse_args()
    name, data = next((n, x) for n, x in queries("HilbertMetric", 4703)
                      if n.endswith("/" + args.query))
    with args.output.open("xb") as target:
        target.write(data)
    print(f"{name}  {len(data)} bytes  {int.from_bytes(data, 'little').bit_count()} true answers")
