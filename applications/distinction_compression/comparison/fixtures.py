"""Public benchmarks. Convert source files to exact reference pixel and PCM arrays."""

import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

import soundfile as sf
from PIL import Image

ROOT = Path(__file__).resolve().parent
MANIFEST = json.loads((ROOT / "sources.json").read_text())


def get_source(src: Path, record: dict) -> Path:
    """Refuse to measure a changed fixture, even if its upstream URL is unchanged."""
    file = src / record["name"]
    data = file.read_bytes() if file.exists() else urlopen(record["url"], timeout=45).read()
    if hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise ValueError(f"Source bytes changed for {file}")
    if not file.exists():
        file.write_bytes(data)
    return file


def prepare(work: Path) -> None:
    src, dst = work / "originals", work / "fixtures"
    for folder in src, dst:
        folder.mkdir(parents=True, exist_ok=True)
    for record in MANIFEST:
        file = get_source(src, record)
        if file.suffix == ".png":
            im = Image.open(file)
            rgb = im.mode == "RGB"
            # Horse uses the intensity image, with its alpha plane discarded.
            out = dst / (file.stem + (".ppm" if rgb else ".pgm"))
            im.convert("RGB" if rgb else "L").save(out)
        else:
            info = sf.info(file)
            width = min(4 * info.samplerate, info.frames)
            frame = (info.frames - width) // 2
            data, rate = sf.read(file, dtype="int16", always_2d=True, start=frame, frames=width)
            out = dst / (file.stem + ".wav")
            sf.write(out, data, rate, subtype="PCM_16")
        print(out.name, out.stat().st_size, record["split"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="Local directory for originals and decoded fixtures")
    prepare(parser.parse_args().work)
