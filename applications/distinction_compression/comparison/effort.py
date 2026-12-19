"""High-effort reference encoders. All sizes include payload and container."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import soundfile as sf

from fixtures import MANIFEST
from measure import AUDIO_NEAR, FFMPEG, experiment, ffmpeg, load, quantized, restored


def call(args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, check=True, timeout=90).stdout


def encode(x, rate, name):
    with TemporaryDirectory() as folder:
        p = Path(folder)
        source = p / "sample.wav"
        sf.write(source, x, rate, subtype="PCM_16")
        if name == "WavPack hhx6":
            dest = p / "encoded.wv"
            call(["wavpack", "-q", "-hhx6", "-r", source, "-o", dest])
        elif name == "FLAC 8ep":
            dest = p / "encoded.flac"
            call(["flac", "--silent", "-8", "-e", "-p", "--no-padding", "--no-seektable",
                  source, "--output-name", dest])
        else:
            codec, level, ext = {
                "FFmpeg FLAC 12": ("flac", 12, "flac"),
                "FFmpeg WavPack 8": ("wavpack", 8, "wv"),
                "ALAC": ("alac", 2, "m4a"),
            }[name]
            dest = p / ("encoded." + ext)
            call([FFMPEG, "-hide_banner", "-loglevel", "error", "-i", source,
                  "-map_metadata", "-1", "-metadata_header_padding", "0", "-c:a", codec,
                  "-compression_level", str(level), "-fflags", "+bitexact", "-flags:a", "+bitexact",
                  "-threads", "1", dest])
        return dest.read_bytes()


def decode(blob, rate, name):
    if name == "WavPack hhx6":
        with TemporaryDirectory() as folder:
            source = Path(folder) / "packed.wv"
            dest = Path(folder) / "decoded.wav"
            source.write_bytes(blob)
            call(["wvunpack", "-q", source, "-o", dest])
            data, sr = sf.read(dest, dtype="int16", always_2d=True)
    elif name == "FLAC 8ep":
        data, sr = sf.read(io.BytesIO(blob), dtype="int16", always_2d=True)
    else:
        # ALAC may need a seekable file to find atoms at the end of its container.
        with TemporaryDirectory() as folder:
            source = Path(folder) / "input"
            source.write_bytes(blob)
            raw = ffmpeg(b"", ["-i", str(source), "-c:a", "pcm_s16le", "-f", "wav"])
            data, sr = sf.read(io.BytesIO(raw), dtype="int16", always_2d=True)
    if sr != rate:
        raise ValueError("Sample rate changed")
    return data


def high_effort(samples, rate, caps=AUDIO_NEAR):
    for name in ("WavPack hhx6", "FLAC 8ep", "FFmpeg FLAC 12", "FFmpeg WavPack 8", "ALAC"):
        def encoder(a):
            if not d:
                return encode(a, rate, name)
            return d.to_bytes(2, "little") + encode(quantized(a, d), rate, name)

        def decoder(b):
            if not d:
                return decode(b, rate, name)
            return restored(decode(b[2:], rate, name), int.from_bytes(b[:2], "little"))

        for d in caps:
            yield experiment(("Q+" if d else "") + name, f"near{d}" if d else "exact",
                             samples, encoder, decoder, cap=d)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--results", type=Path, default=Path("measured"))
    parser.add_argument("--sources", nargs="+")
    args = parser.parse_args()
    args.results.mkdir(exist_ok=True, parents=True)
    for program in ("flac", "wavpack", "wvunpack"):
        print(call([program, "--version"]).decode().strip())
    for record in MANIFEST:
        stem = Path(record["name"]).stem
        if record["name"].endswith(".png") or args.sources and stem not in args.sources:
            continue
        samples, rate = load(args.work, stem)
        rows = []
        digest = hashlib.sha256(samples.tobytes()).hexdigest()
        for result in high_effort(samples, rate):
            rows.append(dict(source=stem, split=record["split"], medium="audio", rate=rate,
                             width=0, length=len(samples), channels=samples.shape[1],
                             raw_bytes=samples.nbytes, source_sha256=digest, **result))
        with (args.results / (stem + ".effort.csv")).open("w", newline="") as f:
            writer = csv.DictWriter(f, rows[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        print(stem, {r["codec"]: r["bytes"] for r in rows if r["setting"] == "exact"}, flush=True)


if __name__ == "__main__":
    main()
