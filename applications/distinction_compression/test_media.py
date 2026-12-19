"""Check media transforms, profile coder, absolute error bounds and file adapters."""

from io import BytesIO
from math import factorial, log
from pathlib import Path
from random import Random
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
import wave
import zlib

import media
import media_cli
import prediction
import profiles


class TransformTests(unittest.TestCase):
    def test_bit_transpose_and_axis_inverse(self):
        rng = Random(572)
        for lane in (1, 2):
            values = [rng.getrandbits(8 * lane) for _ in range(1024)]
            word = int.from_bytes(media._words(values, lane), "little")
            axes, swaps = media._masks(lane)
            packed = media._transpose(word, swaps)
            for bit in range(8 * lane):
                expected = sum(((x >> bit) & 1) << i for i, x in enumerate(values))
                self.assertEqual((packed >> (bit * 1024)) & ((1 << 1024) - 1), expected)
            self.assertEqual(media._transpose(packed, reversed(swaps)), word)
            reduced, code = media._polarize(word, axes)
            self.assertLessEqual(reduced.bit_count(), word.bit_count())
            self.assertEqual(media._unpolarize(reduced, axes, code), word)
            for trit in (1, 2):
                value = media._unpolarize(word, axes, trit)
                target = values.copy()
                for j in range(trit - 1, 1024, 2):
                    target[j] ^= values[j ^ 1]
                self.assertEqual(value, int.from_bytes(media._words(target, lane), "little"))

    def test_partial_spatial_and_temporal_tiles(self):
        rng = Random(12)
        for width, count in ((1, 5), (31, 93), (33, 1122), (0, 2111)):
            for bits in (1, 7, 12, 16):
                lane = 1 if bits <= 8 else 2
                raw = media._words([rng.getrandbits(bits) for _ in range(count)], lane)
                for partial in (False, True):
                    packed = media._pack(raw, lane, bits, width, partial)
                    self.assertEqual(media._unpack(packed, count, lane, bits, width, partial), raw)

    def test_cross_channel_lifts(self):
        rng = Random(100)
        for bits in (1, 7, 8, 16):
            mask = (1 << bits) - 1
            for channels in (2, 3):
                values = [[rng.getrandbits(bits) for _ in range(32)] for _ in range(channels)]
                self.assertEqual(media._lift(media._lift(values, mask), mask, True), values)

    def test_covariance_predictor(self):
        rng = Random(955)
        for n in (22, 4097):
            values = [((i * 23) + rng.randrange(-2, 3)) & 65535 for i in range(n)]
            residual, side = prediction.predict(values, 65535)
            blocks, pos = prediction.parse(side, 0, n)
            self.assertEqual(pos, len(side))
            self.assertEqual(prediction.reconstruct(residual, 65535, blocks), values)
            if n > 64:
                self.assertTrue(any(blocks))

    def test_profile_cut_objective(self):
        histogram = [[11, 3, 0, 0], [9, 2, 1, 0], [0, 1, 5, 1], [0, 2, 1, 21]]
        def score(mask):
            cost = 0.0
            counts = [0] * 4
            for i, row in enumerate(histogram):
                counts = [x + y for x, y in zip(row, counts)]
                if (mask >> i) & 1 or i + 1 == len(histogram):
                    numerator = factorial(3)
                    for x in counts:
                        numerator *= factorial(x)
                    cost -= log(numerator / factorial(sum(counts) + 3))
                    counts = [0] * 4
            return cost
        cost, selected = profiles.partition(histogram)
        self.assertAlmostEqual(cost, score(selected))
        self.assertAlmostEqual(cost, min(score(mask) for mask in range(8)))

    def test_rans_and_occupancy(self):
        rng = Random(174)
        for bits in range(1, 17):
            n = 65536 if bits == 16 else 512
            values = [rng.getrandbits(bits if i % 150 < 50 else 1) for i in range(n)]
            for geometry in (True, False):
                raw = profiles.encode(values, 0, bits, geometry)
                self.assertEqual(profiles.decode(raw, n, 0, bits), values)
                with self.assertRaises(ValueError):
                    profiles.decode(raw[:-1], n, 0, bits)
        values = [1, 9, 7, 3]
        self.assertEqual(profiles.level(values, 4, 0, 1), 4)
        self.assertEqual(profiles.level(values, 4, 0, 2), 7)


class MediaTests(unittest.TestCase):
    def test_images(self):
        rng = Random(9)
        for w, h, c in ((1, 1, 3), (37, 61, 1), (65, 48, 3), (257, 256, 1)):
            raw = rng.randbytes(w * h * c)
            for d in ((0, 3, 255) if h < 256 else (7,)):
                encoded = media.encode_image(raw, w, h, c, d)
                result, width, height, channels = media.decode_image(encoded)
                self.assertEqual((width, height, channels, len(result)), (w, h, c, len(raw)))
                self.assertLessEqual(max(abs(a-b) for a, b in zip(raw, result)), d)
                with self.assertRaises(ValueError):
                    media.decode_image(encoded + bytes(1))

    def test_audio(self):
        samples = [-32768, -32767, -1024, -1, 0, 1, 1024, 32767] * 145
        fmt = f"<{len(samples)}h"
        raw = struct.pack(fmt, *samples)
        for n in (1, 2):
            for d in (0, 1, 16, 64, 256, 4096, 32767):
                packet = media.encode_audio(raw, 44100, n, d, geometry=d != 1)
                restored, rate, channels = media.decode_audio(packet)
                self.assertEqual((rate, channels), (44100, n))
                actual = struct.unpack(fmt, restored)
                self.assertLessEqual(max(abs(x-y) for x, y in zip(samples, actual)), d)
        self.assertEqual(media.decode_audio(media.encode_audio(b"", 8000, 1)), (b"", 8000, 1))
        for bad in (b"", packet[:-1], packet + bytes(1)):
            with self.assertRaises(ValueError):
                media.decode_audio(bad)

    def test_partial_zeta_selection_on_affine_tables(self):
        for lane in (1, 2):
            rng = Random(72)
            values = [rng.getrandbits(8 * lane)]
            for _ in range(10):
                term = rng.getrandbits(8 * lane)
                values.extend([v ^ term for v in values])
            raw = media._words(values, lane)
            encode = media.encode_image if lane == 1 else media.encode_audio
            args = (raw, 32, 32, 1) if lane == 1 else (raw, 16000, 1)
            direct = encode(*args, geometry=False)
            selected = encode(*args)
            self.assertLess(len(selected), len(direct))
            report = media_cli.describe(selected)
            self.assertEqual(report["frames"][0]["layout"], "partial zeta")

    def test_profile_inspection(self):
        rng = Random(87)
        values = [rng.getrandbits(12) if i % 200 < 100 else rng.getrandbits(4) for i in range(8192)]
        raw = media._words(values, 2)
        payload = profiles.encode(values, 0, 16, True)
        header = media.HEADER.pack(media.AUDIO, 16000, len(values), 0, 1)
        frame = media.FRAME.pack(4 + len(payload), zlib.crc32(raw), media.PROFILES << 1)
        packet = header + frame + b"\x00" + len(payload).to_bytes(4, "little") + payload
        report = media_cli.describe(packet)
        self.assertEqual(report["samples_per_channel"], len(values))
        self.assertTrue(report["frames"][0]["contexts"])

    def test_invalid_shapes(self):
        for data, w, h, c, near in ((b"", 1, 1, 1, 0), (b"x", 1, 1, 1, -1),
                                   (b"xy", 1, 1, 2, 0), (b"x", 1, 1, 1, 256)):
            with self.assertRaises(ValueError):
                media.encode_image(data, w, h, c, near)
        with self.assertRaises(ValueError):
            media.encode_audio(b"x", 8000, 1)
        with self.assertRaises(ValueError):
            media.encode_audio(b"", 8000, 0)

    def test_file_adapters(self):
        image = b"P5\n# Original metadata\n2 2\n255\n\n \x00\xff"
        wav_data = BytesIO()
        with wave.open(wav_data, "wb") as wav:
            wav.setsampwidth(2)
            wav.setnchannels(1)
            wav.setframerate(16000)
            wav.writeframes(struct.pack("<4h", -32768, 0, 78, 32767))
        with TemporaryDirectory() as root:
            for extension, data in (("pgm", image), ("wav", wav_data.getvalue())):
                src, dest, out = [Path(root) / f"{f}.{extension}" for f in ("src", "p", "out")]
                src.write_bytes(data)
                cli = [sys.executable, media_cli.__file__]
                subprocess.run([*cli, "encode", src, dest], check=True, capture_output=True)
                subprocess.run([*cli, "decode", dest, out], check=True, capture_output=True)
                if extension == "pgm":
                    self.assertEqual(out.read_bytes(), b"P5\n2 2\n255\n" + image[-4:])
                else:
                    self.assertEqual(out.read_bytes(), data)


if __name__ == "__main__":
    unittest.main()
