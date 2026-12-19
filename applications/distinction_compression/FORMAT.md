# Codec formats

All words and packed bits use little-endian order. CRC-32 covers reconstructed
bytes of each frame. Every predictor resets at the frame boundary.

## Packed Boolean tables

`PFX1` plus a 64-bit original byte count precedes frames of at most 4096 source
bytes. `PFX2` adds a byte holding the number of nested thresholds in the low
seven bits and an outer-approximation flag in bit 7. A 16-bit frame field
stores the byte count in its low 14 bits and one of raw, zlib, tiles, or
zlib-compressed tiles in its high two bits. A 32-bit CRC precedes the payload.

Each tile is 1024 bits, with the last tile shortened to the remaining bytes.
A zero tag introduces literal data. Optional tag 2 predicts by XOR with the
preceding tile. Other prefixes select one of these label encodings.

| Prefix | Combination and label ranks |
|---|---|
| absent | XOR, one flat rank |
| 3 | union, one flat rank |
| 4 | XOR, independent grades |
| 5 | union, independent grades |
| 6, 7 | union, ascending or descending conditional grades |
| 8, 9 | same with the preceding table restricting the universe |

The model byte has two family bits, a complement bit, a repair flag and a
four-bit label count. The family is affine, principal downsets, principal
upsets or ternary faces. Affine uses count one and a 10-bit coordinate mask.
A ternary digit selects free, fixed zero or fixed one. Count 15 adds the
unsigned LEB128 excess. Repairs add a positive LEB128 count.

For a sorted set of indices `x₁ < … < xₜ`, colex rank is
`∑ choose(xᵢ,i)`. It occupies `ceil(log₂ choose(M,t))` bits in a universe of
size `M`. A graded model first sends the 11 counts as a weak composition
rank over `choose(t+10,10)`, rounded up to bytes. Within every grade,
order by integer address. Write the label ranks, then the position rank
of repaired bits in the actual tile length. Pad the combined ranks once.

Conditional grades remove subsets and supersets of earlier selected labels.
An antichain has no comparable pair. The decoder therefore knows the same
admissible set and field width. Cross-table mode starts from the preceding
true entries for maximal labels, or those entries plus their minimal false
boundary for minimal labels. The encoder checks actual label membership.
Prefixes 5–9 all cost exactly one byte.

### Search and distortion

The general model scores all 59,049 ternary faces by twice their overlap
with errors minus area. Greedy descent proposes at most twelve faces.
A Gray walk evaluates every subset of this list, including cancellations.
Separate lists use the largest principal masks present in either orientation
of the binary zeta transform. Tests compare all subset distances with an
independent Walsh butterfly.

An inner model deletes maximal generators. An outer model deletes minimal
generators of the complementary upset. Each deletion minimizes newly uncovered
points. Restore missing truths from low addresses or remove excess truths from
high addresses. Integer order extends inclusion. On nested inputs the decoder
combines stricter inner approximations by union, or weaker outer approximations
by intersection, before checking the CRC.

The file error budget is split proportionally across frames by differences
of rounded-down cumulative quotas. Within each frame a dynamic program
minimizes additive tile bytes among offered choices under its Hamming quota.
The state remembers whether the predecessor was exact. Inter-tile references
require this state. Raw, compressed, uniform-quota and exact alternatives
compete by actual byte count. The proposal lists, deletion order, outer
compression and final nesting step limit the scope of optimality.

## Sample formats

`PIM1` carries 32-bit width and height. `PAU1` carries 32-bit sample rate
and samples per channel. Both add a 16-bit tolerance and 8-bit channel count.
Frames hold at most 65,536 values per channel, using complete image rows.
Each starts with a 32-bit payload length, 32-bit CRC, flags byte and one
predictor byte per channel.

For tolerance `d`, encode `floor((x+d)/(2d+1))` and reconstruct by multiplying
by `2d+1` and clipping. Prediction works modulo the effective precision.
Flag bit 0 enables a reversible green-difference or stereo mid/side lift.
Image predictors use left, above, gradient, median edge or rounded average.
Audio uses finite differences of orders zero through four, or 2048-sample
covariance prediction with up to 16 signed coefficients. A linear predictor
sends one order byte and signed 16-bit coefficients in units of 1/2048 per
block. Prediction residuals are zigzag mapped.

Flag bits 1–2 select flat words, bitplanes, partial zeta bitplanes or profile
coding. The first three use zlib or raw LZMA2 according to bit 3. A 32×32
image tile or 1024-sample audio tile has ten address bits. Partial zeta chooses
identity, upward XOR or downward XOR independently at each axis by joint bit
weight. Each tile sends a 16-bit ternary selector.

Profile coding sends channel lengths and adaptive rANS streams. Each
channel header has an 8-bit neighborhood choice, 32-bit cut mask and 32-bit
initial state. The model uses the previous residual bit length or pooled
threshold levels from causal neighbors. Choices are maximum, sum of two
largest, or rounded mean occupancy at half-level resolution. The latter uses
16 previous audio samples or four spatial neighbors. A partition dynamic
program scores consecutive groups with ideal add-one likelihood using
floating-point log factorials. rANS uses 17-bit cumulative frequencies and
uniform low bits. Final layout choice uses measured payload size.
