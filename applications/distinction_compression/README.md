# Distinction compression

Experimental Python codecs for Boolean query tables, images and PCM audio.
Python 3.12 or later. Encoding and decoding use the standard library.
Outputs must be new files. [Benchmarks](RESULTS.md) include full headers, negative
controls, time and measured distortion. [Format](FORMAT.md) describes the bitstreams.

## Boolean tables

One 128-byte tile holds the answers to all subsets of ten features.
Bit `i` of the little-endian tile is the answer for subset mask `i`.
A downward-closed table stays true when requirements are removed.

**Exact downward-closed tables** benefit most from `layered` coding. The example
writes four groups of eight nested frequency thresholds from real Lean files.
Run from the repository root.

```sh
app=applications/distinction_compression
python3 scripts/run_guarded.py --timeout 120 -- python3 "$app/corpus.py" /tmp/query.bits
python3 "$app/codec.py" encode /tmp/query.bits /tmp/query.pfx --variant layered --no-context --condition across
python3 "$app/codec.py" decode /tmp/query.pfx /tmp/restored.bits
cmp /tmp/query.bits /tmp/restored.bits
```

**Lossy tables** accept an absolute file-wide cap on changed bits.
For the 32,768 answers above, 327 errors fit below 1%. To forbid false positives
and preserve the original threshold order, use

```sh
python3 "$app/codec.py" encode /tmp/query.bits /tmp/inner.pfx --errors 327 --variant inner --levels 8 --condition across
python3 "$app/codec.py" decode /tmp/inner.pfx /tmp/inner.bits
```

| Variant | Use |
|---|---|
| `full` (default) | General byte streams. Tries sparse points, parity masks, subcubes and antichains. |
| `layered` | Fast exact coding of antichains by Hamming weight. Lossy use has no order guarantee. |
| `ordered` | Keeps every tile downward closed. Can introduce both error directions. |
| `inner` | Only true answers can be lost. No false positives. |
| `outer` | Only false answers can be lost. No false negatives. |

The last three modes validate complete downward-closed tiles. In `inner`
and `outer`, `--levels 2|4|8|16|32` also validates and enforces nested groups
from weakest to strictest threshold. Other variants support arbitrary tails.
With any variant, omitting `--errors` requires byte-exact recovery.

`--condition within` excludes comparable labels when encoding an antichain.
`--condition across` also tries a smaller universe from the preceding exact tile.
Both retain the complete weaker streams as candidates. `--no-context` disables
the independent XOR predictor, which cost time and saved no bytes on the eight
primary query files. Ordered modes skip it automatically.

## Images and audio

```sh
python3 "$app/media_cli.py" encode input.ppm image.pim --near 3
python3 "$app/media_cli.py" inspect image.pim
python3 "$app/media_cli.py" decode image.pim output.ppm
python3 "$app/media_cli.py" encode input.wav sound.pau --near 64
python3 "$app/media_cli.py" decode sound.pau output.wav
```

Binary PGM/PPM accepts 8-bit grayscale or RGB. WAV accepts signed 16-bit
mono or stereo PCM. `--near d` bounds absolute error per sample and channel
in the original integer units. At zero, all sample values, dimensions, channel
count and sampling rate are exact. Decoding writes a canonical container and
discards input comments, tags and ancillary chunks. Use the general byte codec
for file identity. Large absolute tolerances can erase quiet audio.

`--no-geometry` disables pooled residual profiles and partial zeta transforms.
`inspect` verifies the stream and reports per-frame choices and totals.
The [media comparison](comparison/summary.csv) covers modern image and audio
codecs and separately compares compressors on identical quantized samples.

## Verification

```sh
python3 scripts/run_guarded.py --timeout 120 -- python3 -m unittest discover -s "$app"
python3 "$app/summarize.py"
```

The tests exercise real decoders, rank inverses, Walsh scores, predictor state,
absolute error bounds, order, invalid data and both file interfaces. The
[Lean error identity](../../formal/GaloisForLFunctions/HTGeometry/Distinctions/TheErrorOfEveryParityPrediction.lean)
and [repair law](../../formal/GaloisForLFunctions/HTGeometry/Distinctions/WhatOneRepairBuys.lean)
cover mathematical components. Python programs and empirical rates are separate.
