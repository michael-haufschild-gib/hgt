"""Enumerative tile format and exact per-frame Hamming budget allocation."""

from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import islice
from math import comb

from geometry import (
    AFFINE, ALL, DOMAINS, DOWN, FILTER, IDEAL, K, N, ORDERED, RAW, UP,
    Model, boundary, closure, models, support, synthesize,
)

TILE = N // 8
PREDICT, UNION, LAYERS, BOTH = range(2, 6)
ASC, DESC, PREV_ASC, PREV_DESC = range(6, 10)
GRADES = tuple(tuple(i for i in range(N) if i.bit_count() == k) for k in range(K + 1))
INDEX = {label: j for group in GRADES for j, label in enumerate(group)}
GRADE_MASKS = tuple(sum(1 << x for x in group) for group in GRADES)


@lru_cache(maxsize=4096)
def width(n: int, count: int) -> int:
    """Fixed-length combinatorial rank, including the zero-bit singleton case."""
    return (comb(n, count) - 1).bit_length()


def rank(labels: tuple[int, ...]) -> int:
    return sum(comb(x, i) for i, x in enumerate(labels, 1))


def unrank(n: int, count: int, value: int) -> tuple[int, ...]:
    """Inverse colex rank. Use bisection for sparse, wide alphabets."""
    if count > n or value >= comb(n, count):
        raise ValueError("invalid subset rank")
    if count == 0:
        return ()
    descending = []
    if count * 16 < n:
        while count:
            lo, hi = count - 1, n
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if comb(mid, count) <= value:
                    lo = mid
                else:
                    hi = mid
            descending.append(lo)
            value -= comb(lo, count)
            n, count = lo, count - 1
    else:
        x = n - 1
        term = comb(x, count)
        while count:
            if term <= value:
                descending.append(x)
                value -= term
                term = term * count // x if x else 0
                count -= 1
            else:
                term = term * (x - count) // x
            x -= 1
    return tuple(reversed(descending))


def field(value: int) -> bytes:
    """All counts in the format lie in [0, 1024]."""
    if value < 128:
        return bytes([value])
    return bytes([128 | (value & 127), value >> 7])


def counts(labels: tuple[int, ...]) -> tuple[int, ...]:
    histogram = [0] * (K + 1)
    for label in labels:
        histogram[label.bit_count()] += 1
    return tuple(histogram)


def grade_cost(histogram: tuple[int, ...]) -> int:
    return sum(width(len(g), t) for g, t in zip(GRADES, histogram))


def grade_rank(labels: tuple[int, ...]) -> tuple[bytes, int, int]:
    """Rank a weak composition by separators, then each Hamming layer."""
    separators, groups = [], [[] for _ in GRADES]
    for label in labels:
        groups[label.bit_count()].append(INDEX[label])
    total, bits, value = 0, 0, 0
    for grade, positions in zip(GRADES, groups):
        total += len(positions)
        separators.append(total)
        total += 1
        value |= rank(tuple(positions)) << bits
        bits += width(len(grade), len(positions))
    size = (width(len(labels) + K, K) + 7) // 8
    return rank(tuple(separators[:-1])).to_bytes(size, "little"), bits, value


def grade_counts(count: int, code: int) -> tuple[int, ...]:
    separators = (-1,) + unrank(count + K, K, code) + (count + K,)
    histogram = tuple(b - a - 1 for a, b in zip(separators, separators[1:]))
    if any(t > len(g) for t, g in zip(histogram, GRADES)):
        raise ValueError("invalid layer counts")
    return histogram


def grade_unrank(histogram: tuple[int, ...], code: int) -> tuple[int, ...]:
    labels = []
    for grade, t in zip(GRADES, histogram):
        bits = width(len(grade), t)
        labels.extend(grade[i] for i in unrank(len(grade), t, code & ((1 << bits) - 1)))
        code >>= bits
    return tuple(sorted(labels))


@cache
def comparable(x: int) -> int:
    """Every subset or superset of x is excluded by the antichain condition."""
    return closure(1 << x, IDEAL) | closure(1 << x, FILTER)


def universe(kind: int, previous: int) -> int:
    """A previous threshold can certify a smaller universe for the next boundary."""
    if kind == FILTER:
        return previous | boundary(ALL ^ previous, FILTER)
    return previous


def _grade_order(selector: int) -> range:
    return range(K, -1, -1) if selector in (DESC, PREV_DESC) else range(K + 1)


def conditioned_rank(labels, selector, domain=ALL, *, measure=False):
    """Restrict each grade to labels incomparable with earlier grades."""
    groups = [[] for _ in GRADES]
    for x in labels:
        groups[x.bit_count()].append(x)
    bits = value = 0
    for k in _grade_order(selector):
        group = groups[k]
        if not group:
            continue
        available = GRADE_MASKS[k] & domain
        if not measure:
            if any(not ((available >> x) & 1) for x in group):
                raise ValueError("label outside conditioned layer")
            positions = tuple((available & ((1 << x) - 1)).bit_count() for x in group)
            value |= rank(positions) << bits
        bits += width(available.bit_count(), len(group))
        for x in group:
            domain &= ~comparable(x)
    return bits, value


def conditioned_unrank(reader, histogram, selector, domain):
    """Layer widths are known once earlier labels have been reconstructed."""
    labels = []
    for k in _grade_order(selector):
        count = histogram[k]
        if not count:
            continue
        available = tuple(support(GRADE_MASKS[k] & domain))
        if count > len(available):
            raise ValueError("impossible antichain histogram")
        code = reader.take(width(len(available), count))
        for position in unrank(len(available), count, code):
            x = available[position]
            labels.append(x)
            domain &= ~comparable(x)
    return tuple(sorted(labels))


@dataclass(frozen=True, slots=True)
class Choice:
    error: int
    size: int
    model: Model | None
    repairs: int = 0
    predicted: bool = False
    layered: bool = False
    high_first: bool = False
    selector: int = 0


def frontier(raw: bytes, cap: int, variant: str, *, condition=False, previous=None) -> list[Choice]:
    """Non-dominated (distance, bytes) pairs for one tile, best accuracy first."""
    table, length = int.from_bytes(raw, "little"), len(raw) * 8
    best = {0: Choice(0, 1 + len(raw), None)}
    # Before byte rounding, a cheaper model with fewer misses dominates
    # every correction count of a dearer one. Corrections never exceed n/2.
    proposals = {}
    for model in models(table, length, variant):
        t = len(model.labels)
        header = 1 + (len(field(t - 15)) if t >= 15 else 0)
        union = model.kind in (IDEAL, FILTER)
        cost = 8 * (header + union) + width(DOMAINS[model.kind], t)
        residual = model.residual.bit_count()
        layered, selector = False, 0
        stratify = variant in ORDERED or (variant in ("layered", "prefix", "full") and not residual)
        if stratify and t >= 4 and model.kind in (DOWN, UP, IDEAL, FILTER):
            overhead = 1 + (width(t + K, K) + 7) // 8
            alternative = 8 * (header + overhead) + grade_cost(counts(model.labels))
            if alternative < cost:
                cost, layered = alternative, True
            if condition and union:
                # Every branch uses one selector byte, including independent
                # layer ranks. An unavailable universe is never transmitted.
                candidates = [(ASC, ALL), (DESC, ALL)]
                if previous is not None:
                    domain = universe(model.kind, previous)
                    if all((domain >> x) & 1 for x in model.labels):
                        candidates.extend(((PREV_ASC, domain), (PREV_DESC, domain)))
                for order, domain in candidates:
                    size, _ = conditioned_rank(model.labels, order, domain, measure=True)
                    trial = 8 * (header + overhead) + size
                    if trial < cost:
                        cost, layered, selector = trial, True, order
        if cost not in proposals or residual < proposals[cost][0]:
            proposals[cost] = residual, model, layered, selector
    fewest = length + 1
    for cost in sorted(proposals):
        residual, model, layered, selector = proposals[cost]
        if residual >= fewest:
            continue
        fewest = residual
        high = variant in ORDERED and model.inverted
        for error in range(max(0, residual - length // 2), min(cap, residual) + 1):
            r = residual - error
            size = (r > 0) + (r >= 128) + (cost + width(length, r) + 7) // 8
            if size < best.get(error, best[0]).size:
                best[error] = Choice(error, size, model, r, layered=layered,
                                     high_first=high, selector=selector)
    result = []
    for error in sorted(best):
        if not result or best[error].size < result[-1].size:
            result.append(best[error])
    return result


def with_prediction(direct: list[Choice], delta: list[Choice]) -> list[Choice]:
    """Add the one-byte selector and keep the lower envelope for an exact anchor."""
    combined = direct + [
        Choice(p.error, p.size + 1, p.model, p.repairs, True, p.layered, p.high_first, p.selector)
        for p in delta if p.model is not None
    ]
    result = []
    for p in sorted(combined, key=lambda v: (v.error, v.size)):
        if not result or p.size < result[-1].size:
            result.append(p)
    return result


def allocate(
    columns: list[tuple[list[Choice], list[Choice]]], cap: int
) -> tuple[Choice, ...]:
    """Exact additive byte optimum. A preceding exact tile permits prediction."""
    paths = {(0, False): (0, ())}
    for direct, anchored in columns:
        candidates = ({}, {})
        for (error, exact), (size, path) in paths.items():
            for option in anchored if exact else direct:
                distance = error + option.error
                if distance > cap:
                    break
                cost = size + option.size
                slot = candidates[option.error == 0]
                current = slot.get(distance)
                if current is None or cost < current[0]:
                    slot[distance] = (cost, path, option)
        # Future choices depend on whether the current tile was exact.
        paths = {}
        for exact, slot in enumerate(candidates):
            cheapest = None
            for error in sorted(slot):
                size, path, option = slot[error]
                if cheapest is None or size < cheapest:
                    cheapest = size
                    paths[error, bool(exact)] = (size, path + (option,))
    key = min(paths, key=lambda state: (paths[state][0], state[0]))
    return paths[key][1]


def encode_tile(raw: bytes, option: Choice, previous: bytes = b"") -> tuple[bytes, bytes]:
    """Write the model and r corrections, return reconstructed bytes."""
    model = option.model
    if model is None:
        return b'\0' + raw, raw
    count, r = len(model.labels), option.repairs
    header = ((model.kind & 3) << 6) | (model.inverted << 5) | ((r > 0) << 4) | min(count, 15)
    wire = bytes([PREDICT]) if option.predicted else b""
    if model.kind in (IDEAL, FILTER):
        wire += bytes([option.selector or (BOTH if option.layered else UNION)])
    elif option.layered:
        wire += bytes([LAYERS])
    wire += bytes([header])
    if count >= 15:
        wire += field(count - 15)
    if r:
        wire += field(r)
    # Numeric order extends inclusion. Add missing true entries bottom-up
    # or erase excess true entries top-down to preserve downward closure.
    if option.high_first and r:
        positions = tuple(support(model.residual))[-r:]
    else:
        positions = tuple(islice(support(model.residual), r))
    if option.layered:
        shape, bits, value = grade_rank(model.labels)
        if option.selector:
            domain = ALL
            if option.selector in (PREV_ASC, PREV_DESC):
                domain = universe(model.kind, int.from_bytes(previous, "little"))
            bits, value = conditioned_rank(model.labels, option.selector, domain)
        wire += shape
    else:
        bits = width(DOMAINS[model.kind], count)
        value = rank(model.labels)
    value |= rank(positions) << bits
    wire += value.to_bytes((bits + width(8 * len(raw), r) + 7) // 8, "little")
    if len(wire) != option.size:
        raise AssertionError("tile cost mismatch")
    difference = model.residual ^ sum(1 << x for x in positions)
    reconstruction = (int.from_bytes(raw, "little") ^ difference).to_bytes(len(raw), "little")
    return wire, reconstruction


class Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0

    def read(self, size: int) -> bytes:
        end = self.pos + size
        if end > len(self.data):
            raise ValueError("truncated tile")
        b = self.data[self.pos:end]
        self.pos = end
        return b

    def count(self) -> int:
        value = self.read(1)[0]
        if value < 128:
            return value
        high = self.read(1)[0]
        if not 1 <= high <= 8:
            raise ValueError("invalid count")
        return (value & 127) + (high << 7)


class LayerReader:
    """Read variable-width colex ranks from one little-endian bit payload."""
    def __init__(self, source):
        self.source = source
        self.bits = self.available = 0

    def take(self, width):
        if width > self.available:
            n = (width - self.available + 7) // 8
            self.bits |= int.from_bytes(self.source.read(n), "little") << self.available
            self.available += n * 8
        value = self.bits & ((1 << width) - 1)
        self.bits >>= width
        self.available -= width
        return value


def decode_tiles(body: bytes, size: int) -> bytes:
    reader = Reader(body)
    out = bytearray()
    while len(out) < size:
        length = min(TILE, size - len(out))
        tag = reader.read(1)[0]
        predicted = tag == PREDICT
        if predicted:
            if not out:
                raise ValueError("missing predictor")
            tag = reader.read(1)[0]
        selector = tag if ASC <= tag <= PREV_DESC else 0
        union = bool(selector) or tag in (UNION, BOTH)
        layered = bool(selector) or tag in (LAYERS, BOTH)
        if union or layered:
            tag = reader.read(1)[0]
            if tag >> 6 not in (DOWN, UP):
                raise ValueError("invalid layer or closure tag")
        kind = (tag >> 6) + (4 if union else 0)
        if kind == RAW and tag & 15 == 1:
            kind = AFFINE
        if kind == RAW:
            if tag or predicted:
                raise ValueError("invalid literal tag")
            out.extend(reader.read(length))
            continue
        count = tag & 15
        if count == 15:
            count += reader.count()
        r = reader.count() if tag & 16 else 0
        if count > N or r > length * 4 or (tag & 16 and not r):
            raise ValueError("invalid tile cardinality")
        if layered:
            size_bytes = (width(count + K, K) + 7) // 8
            histogram = grade_counts(count, int.from_bytes(reader.read(size_bytes), "little"))
        if selector:
            domain = ALL
            if selector in (PREV_ASC, PREV_DESC):
                if not out:
                    raise ValueError("missing preceding table")
                domain = universe(kind, int.from_bytes(out[-TILE:], "little"))
            ranks = LayerReader(reader)
            labels = conditioned_unrank(ranks, histogram, selector, domain)
            repairs = unrank(8 * length, r, ranks.take(width(8 * length, r)))
            if ranks.bits:
                raise ValueError("nonzero rank padding")
        else:
            bits = grade_cost(histogram) if layered else width(DOMAINS[kind], count)
            total = bits + width(8 * length, r)
            code = int.from_bytes(reader.read((total + 7) // 8), "little")
            low = code & ((1 << bits) - 1)
            labels = grade_unrank(histogram, low) if layered else unrank(DOMAINS[kind], count, low)
            repairs = unrank(8 * length, r, code >> bits)
        table = synthesize(kind, labels, bool(tag & 32))
        if predicted:
            table ^= int.from_bytes(out[-TILE:], "little")
        table ^= sum(1 << x for x in repairs)
        out.extend(table.to_bytes(TILE, "little")[:length])
    if reader.pos != len(body):
        raise ValueError("trailing tile bytes")
    return bytes(out)
