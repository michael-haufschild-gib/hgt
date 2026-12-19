"""Entropy coding from profiles of preceding residuals.

The thresholds crossed by a magnitude form an initial segment. Their union
has length equal to the largest observed bit length. The model chooses which
cuts between lengths to keep. The decoder reconstructs each context from
previously decoded residuals, without a context label per sample.
"""

from math import lgamma
import struct

HEADER = struct.Struct("<BII")
PRECISION = 17
SCALE = 1 << PRECISION
LOW = 1 << 23
RENORM = (LOW >> PRECISION) << 8


def level(values, i, width, pooled):
    """Threshold profile of the previous value or a causal neighborhood."""
    if not i:
        return 0
    if not pooled:
        return values[i - 1].bit_length()
    if not width:
        if pooled == 3:
            # Two bins per level of mean threshold occupancy over 16 samples.
            recent = values[max(0, i - 16):i]
            return (sum(map(int.bit_length, recent)) + 4) // 8
        a, b, c, d = (values[i-j] if i >= j else 0 for j in (1, 2, 3, 4))
    else:
        col, top = i % width, i - width
        a = values[i - 1] if col else 0
        b = values[top] if top >= 0 else 0
        c = values[top - 1] if top > 0 and col else 0
        d = values[top + 1] if top >= 0 and col + 1 < width else 0
    if pooled == 1:
        return (a | b | c | d).bit_length()
    # Count threshold levels observed at least once and at least twice.
    # The result is the sum of the two largest bit lengths.
    a, b, c, d = a.bit_length(), b.bit_length(), c.bit_length(), d.bit_length()
    if pooled == 3:
        return (a + b + c + d + 1) // 2
    return max(a + b, c + d, max(a, b) + max(c, d))


def partition(histogram):
    """Minimum ideal add-one code length over all contiguous level partitions.

    For an alphabet of size A, the product of successive symbol probabilities
    is (A-1)! times the product of symbol factorials, divided by (A+n-1)!.
    Every partition needs the same fixed-width mask.
    """
    alphabet = len(histogram[0])
    costs, cuts = [0.0], [0]
    for end in range(len(histogram)):
        merged = [0] * alphabet
        best = float("inf")
        for start in range(end, -1, -1):
            merged = [x + y for x, y in zip(merged, histogram[start])]
            cost = (costs[start] + lgamma(sum(merged) + alphabet) - lgamma(alphabet)
                    - sum(lgamma(x + 1) for x in merged))
            if cost <= best:
                best = cost
                mask = cuts[start] | (1 << (start - 1) if start else 0)
        costs.append(best)
        cuts.append(mask)
    return costs[-1], cuts[-1]


def _groups(mask, bits):
    return [(mask & ((1 << k) - 1)).bit_count() for k in range(bits + 1)]


def _symbol(x):
    """Exact labels below four, then length and second leading bit."""
    if x < 4:
        return x
    k = x.bit_length()
    return 2 * k - 2 + ((x >> (k - 2)) & 1)


def _model(values, symbols, width, bits, pooled):
    levels = [level(values, i, width, pooled) for i in range(len(values))]
    last = 2 * bits if pooled >= 2 else bits
    histogram = [[0] * (2 * bits) for _ in range(last + 1)]
    for k, symbol in zip(levels, symbols):
        histogram[k][symbol] += 1
    cost, mask = partition(histogram)
    groups = _groups(mask, last)
    counts = [[1] * (2 * bits) for _ in range(groups[-1] + 1)]
    for group, row in zip(groups, histogram):
        counts[group] = [a + b for a, b in zip(counts[group], row)]
    return cost, pooled, mask, [groups[k] for k in levels], counts


def encode(values, width, bits, geometry):
    """Adaptive rANS with exact uniform low bits. Input has at most 65,536 values."""
    symbols = [_symbol(x) for x in values]
    model = _model(values, symbols, width, bits, False)
    if geometry:
        for family in (1, 2, 3):
            pooled = _model(values, symbols, width, bits, family)
            if pooled[0] < model[0]:
                model = pooled
    _, pooled, mask, groups, counts = model
    totals = list(map(sum, counts))
    state, out = LOW, bytearray()
    for i in reversed(range(len(values))):
        x, symbol, group = values[i], symbols[i], groups[i]
        shift = max(0, symbol // 2 - 1)
        if shift:
            while state >= (LOW << 8) >> shift:
                out.append(state & 255)
                state >>= 8
            state = (state << shift) | (x & ((1 << shift) - 1))
        # Rewind to the counts just before this symbol was observed.
        row = counts[group]
        row[symbol] -= 1
        totals[group] -= 1
        total = totals[group]
        before = sum(row[:symbol])
        start = (before << PRECISION) // total
        freq = ((before + row[symbol]) << PRECISION) // total - start
        while state >= RENORM * freq:
            out.append(state & 255)
            state >>= 8
        state = ((state // freq) << PRECISION) + state % freq + start
    out.reverse()
    return HEADER.pack(pooled, mask, state) + out


def decode(blob, n, width, bits):
    if len(blob) < HEADER.size:
        raise ValueError("missing profile header")
    pooled, mask, state = HEADER.unpack_from(blob)
    last = 2 * bits if pooled >= 2 else bits
    if pooled > 3 or mask >> last or not LOW <= state < LOW << 8:
        raise ValueError("invalid profile header")
    groups = _groups(mask, last)
    counts = [[1] * (2 * bits) for _ in range(groups[-1] + 1)]
    totals = list(map(sum, counts))
    values, pos = [], HEADER.size
    for i in range(n):
        group = groups[level(values, i, width, pooled)]
        row, total = counts[group], totals[group]
        slot = state & (SCALE - 1)
        target = (((slot + 1) * total) - 1) >> PRECISION
        before = symbol = 0
        while before + row[symbol] <= target:
            before += row[symbol]
            symbol += 1
        start = (before << PRECISION) // total
        freq = ((before + row[symbol]) << PRECISION) // total - start
        row[symbol] += 1
        totals[group] += 1
        state = (state >> PRECISION) * freq + slot - start
        while state < LOW:
            if pos >= len(blob):
                raise ValueError("truncated profile stream")
            state = (state << 8) | blob[pos]
            pos += 1
        if symbol < 4:
            values.append(symbol)
            continue
        shift = symbol // 2 - 1
        values.append(((2 | (symbol & 1)) << shift) | (state & ((1 << shift) - 1)))
        state >>= shift
        while state < LOW:
            if pos >= len(blob):
                raise ValueError("truncated low bits")
            state = (state << 8) | blob[pos]
            pos += 1
    if state != LOW or pos != len(blob):
        raise ValueError("invalid profile stream end")
    return values
