"""Independent geometric, wire-cost, allocation and CLI checks."""

from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
import zlib

import codec
import geometry as g
import tiles


def walsh_errors(table, masks, n):
    """Direct histogram and Walsh butterfly, independent of the Gray walk."""
    size = 1 << len(masks)
    counts = [0] * size
    for x in range(n):
        key = sum(((m >> x) & 1) << i for i, m in enumerate(masks))
        counts[key] += 1 - 2 * ((table >> x) & 1)
    step = 1
    while step < size:
        for j in range(0, size, 2 * step):
            for k in range(j, j + step):
                a, b = counts[k], counts[k + step]
                counts[k], counts[k + step] = a + b, a - b
        step *= 2
    return [(n - x) // 2 for x in counts]


class GeometryTests(unittest.TestCase):
    def test_canonical(self):
        terms = (0, 5, 42, 335, 839, 999)
        support = sum(1 << i for i in terms)
        for kind in (g.DOWN, g.UP):
            word = g.spectrum(support, kind)
            for s in range(g.N):
                expected = sum(s & t == (s if kind == g.DOWN else t) for t in terms) % 2
                self.assertEqual(expected, (word >> s) & 1)
            self.assertEqual(g.spectrum(word, kind), support)

    def test_antichain(self):
        for kind in (g.IDEAL, g.FILTER):
            seed = Random(81).getrandbits(g.N)
            closed = g.closure(seed, kind)
            self.assertEqual(g.closure(g.boundary(closed, kind), kind), closed)
            labels = tuple(g.support(g.boundary(closed, kind)))
            self.assertTrue(all(a & b not in (a, b) for a, b in combinations(labels, 2)))

    def test_packed_face_maximum(self):
        word = Random(810).getrandbits(g.N)
        if word.bit_count() > g.N // 2:
            word ^= g.ALL
        label, chosen = g.best_face(word)
        self.assertEqual(chosen, g.face(label))
        score = (word ^ chosen).bit_count()
        self.assertEqual(score, min((word ^ g.face(i)).bit_count() for i in range(3**g.K)))

    def test_subset_search_with_dependencies_and_partial_tile(self):
        labels = (1, 2, 3, 6, 8, 14, 18, 56, 104)
        masks = [g.face(x) for x in labels]
        for n in (248, g.N):
            valid = (1 << n) - 1
            table = (masks[2] ^ masks[4] ^ masks[7] ^ masks[8] ^ 153) & valid
            errors = walsh_errors(table, masks, n)
            for model in g.subset_models(table, valid, g.FACE, labels):
                count = len(model.labels)
                best = min(min(e, n-e) for x, e in enumerate(errors) if x.bit_count() == count)
                self.assertEqual(best, model.residual.bit_count())
                decoded = g.synthesize(model.kind, model.labels, model.inverted)
                self.assertEqual(table, (decoded ^ model.residual) & valid)


class OrderTests(unittest.TestCase):
    def test_antichain_exclusions(self):
        rng = Random(814)
        for kind in (g.IDEAL, g.FILTER):
            for _ in range(15):
                seeds = rng.sample(range(g.N), 37)
                closed = g.closure(sum(1 << x for x in seeds), kind)
                labels = tuple(g.support(g.boundary(closed, kind)))
                histogram = tiles.counts(labels)
                full = tiles.grade_cost(histogram)
                # Any known universe that contains the labels suffices.
                domain = rng.getrandbits(g.N) | sum(1 << x for x in labels)
                for order in (tiles.ASC, tiles.DESC):
                    local, _ = tiles.conditioned_rank(labels, order)
                    bits, value = tiles.conditioned_rank(labels, order, domain)
                    raw = value.to_bytes((bits + 7) // 8, "little")
                    reader = tiles.LayerReader(tiles.Reader(raw))
                    out = tiles.conditioned_unrank(reader, histogram, order, domain)
                    self.assertEqual(out, labels)
                    self.assertLessEqual(bits, local)
                    self.assertLessEqual(local, full)
                    self.assertEqual(reader.bits, 0)
        with self.assertRaises(ValueError):
            tiles.conditioned_rank((1, 3), tiles.ASC)

    def test_conditioned_previous(self):
        prior = g.spectrum(1 << 255)
        labels = [i for i in range(256) if i.bit_count() == 4]
        current = g.closure(sum(1 << i for i in labels), g.IDEAL)
        for kind, word in ((g.IDEAL, current), (g.FILTER, current ^ g.ALL)):
            peaks = g.boundary(word, kind)
            self.assertFalse(peaks & ~tiles.universe(kind, prior))
        data = prior.to_bytes(128, "little") + current.to_bytes(128, "little")
        sizes = []
        for condition in codec.CONDITIONS:
            wire = codec.encode(data, variant="layered", condition=condition, context=False, wrap=False)
            self.assertEqual(codec.decode(wire), data)
            sizes.append(len(wire))
        self.assertLess(sizes[-1], sizes[0])

    def test_ordered_every_retained_rate(self):
        rng = Random(602)
        values = [x for x in range(g.N) if x.bit_count() == 5]
        target = g.closure(sum(1 << x for x in rng.sample(values, 25)), g.IDEAL)
        raw = target.to_bytes(128, "little")
        for variant in g.ORDERED:
            for choice in tiles.frontier(raw, 1024, variant, condition=True):
                packet, decoded = tiles.encode_tile(raw, choice)
                self.assertEqual(decoded, tiles.decode_tiles(packet, 128))
                x = int.from_bytes(decoded, "little")
                self.assertEqual(x, g.closure(x, g.IDEAL))
                self.assertEqual((x ^ target).bit_count(), choice.error)
                if variant == "inner":
                    self.assertFalse(x & ~target)
                if variant == "outer":
                    self.assertFalse(target & ~x)

    def test_nested_streams_and_bad_inputs(self):
        rng = Random(191)
        seeds = rng.sample(range(1024), 27)
        tables = [
            g.closure(sum(1 << x for x in seeds[:n]), g.IDEAL)
            for n in (27, 18, 10, 3)
        ]
        source = b"".join(x.to_bytes(128, "little") for x in tables)
        for variant in ("inner", "outer"):
            for cap in (0, 150):
                sizes = []
                for condition in codec.CONDITIONS:
                    wire = codec.encode(source, cap, variant=variant, levels=4, condition=condition)
                    sizes.append(len(wire))
                    result = codec.decode(wire)
                    estimate = int.from_bytes(result, "little")
                    target = int.from_bytes(source, "little")
                    self.assertLessEqual(codec.distance(source, result), cap)
                    self.assertEqual(result, codec.nested_close(result, 4, variant == "outer"))
                    self.assertFalse(estimate & ~target if variant == "inner" else target & ~estimate)
                self.assertEqual(sizes, sorted(sizes, reverse=True))
        for invalid in (b"a", bytes(128) + b"\xff" * 128, b"\x02" + bytes(255)):
            with self.assertRaises(ValueError):
                codec.encode(invalid, variant="inner", levels=2)
        with self.assertRaises(ValueError):
            codec.encode(source, levels=4)
        with self.assertRaises(ValueError):
            codec.encode(source, condition="unknown")


class CodingTests(unittest.TestCase):
    def test_colex(self):
        for n in range(10):
            for r in range(n + 1):
                codes = set()
                for labels in combinations(range(n), r):
                    code = tiles.rank(labels)
                    codes.add(code)
                    self.assertEqual(labels, tiles.unrank(n, r, code))
                self.assertEqual(codes, set(range(comb(n, r))))
                with self.assertRaises(ValueError):
                    tiles.unrank(n, r, comb(n, r))
        rng = Random(872)
        for n, r in ((59049, 12), (1024, 500), (1024, 1024)):
            labels = tuple(sorted(rng.sample(range(n), r)))
            self.assertEqual(labels, tiles.unrank(n, r, tiles.rank(labels)))

    def test_layered_rank(self):
        rng = Random(51)
        for n in (0, 1, 15, 128, 511, 1023):
            labels = tuple(sorted(rng.sample(range(g.N), n)))
            shape, width, code = tiles.grade_rank(labels)
            counts = tiles.grade_counts(n, int.from_bytes(shape, "little"))
            self.assertEqual(tiles.counts(labels), counts)
            self.assertEqual(tiles.grade_cost(counts), width)
            self.assertEqual(labels, tiles.grade_unrank(counts, code))

    def test_declared_cost_at_every_frontier_point(self):
        for table in (g.face(74) ^ g.face(103) ^ 129, g.affine_masks()[519] ^ 13,
                      g.spectrum(Random(214).getrandbits(g.N)), g.closure(1 << 767, g.IDEAL)):
            raw = table.to_bytes(128, "little")
            options = tiles.frontier(raw, 512, "full")
            for choice in options:
                wire, output = tiles.encode_tile(raw, choice)
                self.assertEqual(len(wire), choice.size)
                self.assertEqual(tiles.decode_tiles(wire, len(raw)), output)
                self.assertEqual(codec.distance(raw, output), choice.error)
            for a, b in zip(options, options[1:]):
                self.assertLess(a.error, b.error)
                self.assertGreater(a.size, b.size)

    def test_allocation_with_exact_predecessor(self):
        # The choice of a lossless tile can affect the next tile's rate.
        rng = Random(115)
        columns = []
        for _ in range(5):
            direct = [tiles.Choice(d, 15 - d + rng.randrange(4), None) for d in (0, 2, 4)]
            predicted = [tiles.Choice(d, 9 - d + rng.randrange(4), None, predicted=True)
                         for d in (0, 2, 4)]
            columns.append((direct, predicted))
        for cap in (0, 1, 4, 9, 20):
            actual = tiles.allocate(columns, cap)
            candidates = []
            for indices in product(range(3), repeat=len(columns)):
                exact, total, errors = False, 0, 0
                for column, i in zip(columns, indices):
                    choice = column[exact][i]
                    exact = choice.error == 0
                    total += choice.size
                    errors += choice.error
                if errors <= cap:
                    candidates.append((total, errors))
            self.assertEqual(min(candidates), (sum(p.size for p in actual), sum(p.error for p in actual)))

    def test_predictor_and_odd_tail(self):
        seed = Random(77).randbytes(128)
        raw = seed * 3 + seed[:31]
        blob = codec.encode(raw, wrap=False)
        self.assertLess(len(blob), 170)
        self.assertEqual(codec.decode(blob), raw)
        for cap in (3, 29, 320):
            blob = codec.encode(raw, cap)
            self.assertLessEqual(codec.distance(raw, codec.decode(blob)), cap)

    def test_frame_edges_and_invalid_data(self):
        rng = Random(78)
        for data in (b"", b"\0", b"\xff", rng.randbytes(127), b"\x55" * 129, b"\xab" * 4137):
            encoded = codec.encode(data)
            self.assertEqual(data, codec.decode(encoded))
            with self.assertRaises(ValueError):
                codec.decode(encoded[:-1])
            with self.assertRaises(ValueError):
                codec.decode(encoded + b"\0")
            if data:
                bad = bytearray(encoded)
                bad[codec.HEADER.size + 2] ^= 1
                with self.assertRaises(ValueError):
                    codec.decode(bad)
            cap = len(data) * 8 // 20
            lossy = codec.encode(data, cap)
            self.assertLessEqual(len(lossy), len(encoded))
            self.assertLessEqual(codec.distance(codec.decode(lossy), data), cap)
        for invalid in (-1, 9):
            with self.assertRaises(ValueError):
                codec.encode(b"a", invalid)
        with self.assertRaises(ValueError):
            tiles.decode_tiles(bytes([tiles.PREDICT, 64]), 128)
        with self.assertRaises(ValueError):
            codec.inflate(zlib.compress(bytes(4096)), 32)

    def test_cli(self):
        cli = [sys.executable, str(Path(codec.__file__))]
        with TemporaryDirectory() as root:
            src, dest, out = [Path(root) / f for f in ("in", "compressed", "back")]
            src.write_bytes(b"\x88\xf0" * 128)
            for extra in ([], ["--errors", "15"]):
                subprocess.run([*cli, "encode", src, dest, *extra], check=True, capture_output=True)
                subprocess.run([*cli, "decode", dest, out], check=True, capture_output=True)
                self.assertLessEqual(codec.distance(src.read_bytes(), out.read_bytes()), 15 if extra else 0)
                dest.unlink()
                out.unlink()
            dest.write_bytes(b"bad")
            run = subprocess.run([*cli, "decode", dest, out], capture_output=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertFalse(out.exists())
            run = subprocess.run([*cli, "encode", src, dest], capture_output=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertEqual(dest.read_bytes(), b"bad")


if __name__ == "__main__":
    unittest.main()
