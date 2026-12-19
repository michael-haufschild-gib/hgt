#!/usr/bin/env python3
"""Compress image samples from binary PGM/PPM or audio samples from PCM16 WAV."""

import argparse
import json
from pathlib import Path
import wave

import media
import prediction
import profiles


def read_pnm(handle):
    """Read P5/P6 headers without swallowing whitespace-valued first samples."""
    def token():
        while True:
            ch = handle.read(1)
            if not ch:
                raise ValueError("truncated PNM header")
            if ch == b"#":
                handle.readline()
            elif not ch.isspace():
                break
        result = bytearray()
        while ch and not ch.isspace():
            result.extend(ch)
            ch = handle.read(1)
        if not ch:
            raise ValueError("missing PNM data")
        if ch == b"\r" and handle.peek(1)[:1] == b"\n":
            handle.read(1)
        return bytes(result)

    magic = token()
    width, height, limit = (int(token()) for _ in range(3))
    if magic not in (b"P5", b"P6") or limit != 255:
        raise ValueError("expected binary PGM or PPM with maxval 255")
    return handle.read(), width, height, 1 if magic == b"P5" else 3


def encode(path, near, geometry):
    with path.open("rb") as handle:
        if handle.peek(4)[:4] == b"RIFF":
            with wave.open(handle, "rb") as wav:
                if wav.getsampwidth() != 2 or wav.getcomptype() != "NONE":
                    raise ValueError("expected uncompressed PCM16 WAV")
                rate, channels = wav.getframerate(), wav.getnchannels()
                pcm = wav.readframes(wav.getnframes())
                if len(pcm) != wav.getnframes() * 2 * channels:
                    raise ValueError("truncated PCM samples")
            return media.encode_audio(pcm, rate, channels, near, geometry=geometry)
        return media.encode_image(*read_pnm(handle), near, geometry=geometry)


def decode(blob, handle):
    if blob.startswith(media.AUDIO):
        pcm, rate, channels = media.decode_audio(blob)
        with wave.open(handle, "wb") as wav:
            wav.setnchannels(channels)
            wav.setsampwidth(2)
            wav.setframerate(rate)
            wav.writeframes(pcm)
    else:
        pixels, width, height, channels = media.decode_image(blob)
        magic = "P5" if channels == 1 else "P6"
        handle.write(f"{magic}\n{width} {height}\n255\n".encode("ascii"))
        handle.write(pixels)


def describe(blob):
    """Validate before reading the selected transform and profile metadata."""
    if blob.startswith(media.AUDIO):
        media.decode_audio(blob)
    else:
        media.decode_image(blob)
    kind, first, length, near, channels = media.HEADER.unpack_from(blob)
    width, step, _ = media._shape(kind, first, length, channels, near)
    totals = {"partial_zeta_frames": 0, "profile_frames": 0, "pooled_channels": 0,
              "previous_only_channels": 0}
    report = {"bytes": len(blob), "near": near, "channels": channels,
              "totals": totals, "frames": []}
    if width:
        report.update(width=first, height=length)
    else:
        report.update(sample_rate=first, samples_per_channel=length)
    pos = media.HEADER.size
    for i in range(0, length, step):
        size, _, flag = media.FRAME.unpack_from(blob, pos)
        pos += media.FRAME.size
        modes = list(blob[pos:pos+channels])
        pos += channels
        payload = blob[pos:pos+size]
        pos += size
        layout = (flag >> 1) & 3
        frame = {
            "payload_bytes": size,
            "channel_lift": bool(flag & 1),
            "predictors": modes,
            "layout": ("flat", "planes", "partial zeta", "profiles")[layout],
            "coder": "rANS" if layout == media.PROFILES else ("zlib", "LZMA2")[flag >> 3],
        }
        totals["partial_zeta_frames"] += int(layout == media.PARTIAL)
        if layout == media.PROFILES:
            totals["profile_frames"] += 1
            offset = 0
            for mode in modes:
                if mode == 6:
                    _, offset = prediction.parse(payload, offset, min(step, length - i))
            frame["contexts"] = []
            for _ in modes:
                count = int.from_bytes(payload[offset:offset+4], "little")
                family, cuts, _ = profiles.HEADER.unpack_from(payload, offset + 4)
                totals["pooled_channels" if family else "previous_only_channels"] += 1
                frame["contexts"].append({
                    "profile": ("previous", "maximum", "top two", "mean occupancy")[family],
                    "groups": cuts.bit_count() + 1,
                })
                offset += 4 + count
        report["frames"].append(frame)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    enc = commands.add_parser("encode", help="encode sample values, discarding container metadata")
    dec = commands.add_parser("decode", help="write canonical PGM/PPM or WAV")
    inspect = commands.add_parser("inspect", help="verify stream and print frame choices")
    inspect.add_argument("src", type=Path)
    for sub in (enc, dec):
        sub.add_argument("src", type=Path)
        sub.add_argument("dst", type=Path, help="new file, must not exist")
    enc.add_argument("--near", type=int, default=0, help="maximum absolute channel or PCM error")
    enc.add_argument("--no-geometry", action="store_true", help="disable pooled contexts and axis transforms")
    args = parser.parse_args()
    try:
        if args.command == "inspect":
            print(json.dumps(describe(args.src.read_bytes()), indent=2))
            return
        with args.dst.open("xb") as handle:
            try:
                if args.command == "encode":
                    handle.write(encode(args.src, args.near, not args.no_geometry))
                else:
                    decode(args.src.read_bytes(), handle)
                print(f"{handle.tell()} bytes")
            except BaseException:
                args.dst.unlink(missing_ok=True)
                raise
    except (EOFError, OSError, ValueError, wave.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
