"""Parity models for 1,024-bit query tables. Addresses use little-endian bits."""

from collections.abc import Iterator
from dataclasses import dataclass
from functools import cache

K = 10
N = 1 << K
ALL = (1 << N) - 1
WIDTH = 12  # At most 4,096 subsets per search.
RAW, DOWN, UP, FACE, AFFINE, IDEAL, FILTER = range(7)
DOMAINS = (0, N, N, 3**K, N, N, N)
ORDERED = ("inner", "outer", "ordered")
STEPS = tuple(1 << i for i in range(K))
ZEROS = tuple(ALL // ((1 << step) + 1) for step in STEPS)
LITERALS = tuple((zero, ALL ^ zero, 3**i) for i, zero in enumerate(ZEROS))


def spectrum(table: int, kind: int = DOWN) -> int:
    """Binary upper zeta transform. UP reverses the inclusion order."""
    for step, zero in zip(STEPS, ZEROS):
        if kind == DOWN:
            table ^= (table >> step) & zero
        else:
            table ^= (table & zero) << step
    return table


def closure(table: int, kind: int) -> int:
    """Union of principal downsets (IDEAL) or upsets (FILTER)."""
    for step, zero in zip(STEPS, ZEROS):
        if kind == IDEAL:
            table |= (table >> step) & zero
        else:
            table |= (table & zero) << step
    return table


def boundary(closed: int, kind: int) -> int:
    """Maximal or minimal elements of a closed family."""
    dominated = 0
    for step, zero in zip(STEPS, ZEROS):
        if kind == IDEAL:
            dominated |= (closed >> step) & zero
        else:
            dominated |= (closed & zero) << step
    return closed & ~dominated


def support(word: int) -> Iterator[int]:
    """Indices of set bits from low to high."""
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low


def face(label: int) -> int:
    """Trit i specifies no constraint, x_i = 0 or x_i = 1."""
    result = ALL
    for zero, one, _ in LITERALS:
        label, trit = divmod(label, 3)
        if trit:
            result &= zero if trit == 1 else one
    return result


@cache
def affine_masks() -> tuple[int, ...]:
    words = [0]
    for zero in ZEROS:
        words += [word ^ (ALL ^ zero) for word in words]
    return tuple(words)


def synthesize(kind: int, labels: tuple[int, ...], inverted: bool) -> int:
    """Evaluate the coded family, including its output polarity."""
    word = ALL if inverted else 0
    if kind == AFFINE:
        word ^= affine_masks()[labels[0]]
    elif kind in (IDEAL, FILTER):
        word ^= closure(sum(1 << label for label in labels), kind)
    elif kind == FACE:
        for label in labels:
            word ^= face(label)
    else:
        word ^= spectrum(sum(1 << label for label in labels), kind)
    return word


@dataclass(frozen=True, slots=True)
class Model:
    """An invertible prediction together with the points still in error."""

    kind: int
    labels: tuple[int, ...]
    inverted: bool
    residual: int


def normalized(kind: int, labels: tuple[int, ...], residual: int, valid: int) -> Model:
    residual &= valid
    inverted = 2 * residual.bit_count() > valid.bit_count()
    return Model(kind, labels, inverted, residual ^ (valid if inverted else 0))


def _expand(rows: list[int], levels: range) -> int:
    """Pack counts over all ternary faces into independent 12-bit lanes."""
    for i in levels:
        shift = 12 * 3**i
        # The unconstrained count is the sum of its two restrictions.
        rows = [
            a + b + (a << shift) + (b << (2 * shift))
            for a, b in zip(rows[::2], rows[1::2])
        ]
    return rows[0]


_BYTE_COUNTS = tuple(
    _expand([(byte >> i) & 1 for i in range(8)], range(3)) for byte in range(256)
)


def _hits(word: int) -> int:
    return _expand([_BYTE_COUNTS[b] for b in word.to_bytes(N // 8, "little")], range(3, K))


# N + 2 hits - area lies in [0, 2N]. No carries cross lane boundaries.
_LEADERS = N * (((1 << (12 * DOMAINS[FACE])) - 1) // 4095)
_BIAS = _LEADERS - _hits(ALL)


def best_face(residual: int) -> tuple[int, int]:
    """Find a best face of gain at least four, for a minority residual."""
    scores = _BIAS + 2 * _hits(residual)
    leaders = _LEADERS
    # Filter candidates by descending score bits. The full face has
    # nonpositive gain, so no score can reach 2N.
    for shift in range(K + 1):
        better = leaders & (scores << shift)
        if better:
            leaders = better
    label = ((leaders & -leaders).bit_length() - 1) // 12
    mask = face(label)
    if 2 * (residual & mask).bit_count() - mask.bit_count() < 4:
        return 0, 0
    return label, mask


def proposals(residual: int) -> tuple[int, ...]:
    """Greedy descent proposes labels. Subset search may discard any of them."""
    labels = []
    for _ in range(WIDTH):
        if residual.bit_count() < 4:
            break
        label, mask = best_face(residual)
        if not mask or label in labels:
            break
        labels.append(label)
        residual ^= mask
    return tuple(labels)


def subset_models(
    table: int, valid: int, kind: int, labels: tuple[int, ...], *, prefixes: bool = False
) -> Iterator[Model]:
    """Minimize Hamming distance at each cardinality, allowing a free complement.

    A Gray walk changes one prediction mask per step. This computes the
    distances of every XOR subset without building a dense incidence matrix.
    """
    masks = [
        (face(label) if kind == FACE else spectrum(1 << label, kind)) & valid
        for label in labels
    ]
    residual = table
    best = [(N + 1, 0, 0)] * (len(labels) + 1)
    length = valid.bit_count()
    for i in range(1, (len(labels) + 1) if prefixes else (1 << len(labels))):
        if prefixes:
            subset = (1 << i) - 1
            residual ^= masks[i - 1]
        else:
            subset = i ^ (i >> 1)
            residual ^= masks[(i & -i).bit_length() - 1]
        count = subset.bit_count()
        weight = residual.bit_count()
        error = min(weight, length - weight)
        if error < best[count][0]:
            best[count] = error, subset, residual
    for _, subset, diff in best[1:]:
        selected = tuple(sorted(labels[i] for i in support(subset)))
        yield normalized(kind, selected, diff, valid)


@cache
def large_faces(kind: int) -> tuple[int, ...]:
    """Visit labels by descending size of their principal downset or upset."""
    return tuple(sorted(range(N), key=int.bit_count, reverse=(kind == DOWN)))


def ordered_models(table: int, length: int, variant: str) -> Iterator[Model]:
    """Remove one generator at a time, preserving the most covered points.

    An inner prediction is a union of principal downsets. An outer prediction
    is the complement of a union of principal upsets of false entries.
    """
    if length != N or closure(table, IDEAL) != table:
        raise ValueError("ordered modes require full downward-closed 1024-bit tables")
    if table in (0, ALL):
        yield Model(DOWN, (), table == ALL, 0)
        return
    for outer in (False, True):
        if (variant == "outer" and not outer) or (variant == "inner" and outer):
            continue
        kind = FILTER if outer else IDEAL
        target = ALL ^ table if outer else table
        labels = list(support(boundary(target, kind)))
        cells = [closure(1 << x, kind) for x in labels]
        covered = target
        while labels:
            yield Model(kind, tuple(labels), outer, target ^ covered)
            # Prefix and suffix unions give every leave-one-out coverage
            # without re-evaluating all the other generators for each deletion.
            suffix = [0] * (len(cells) + 1)
            for i in reversed(range(len(cells))):
                suffix[i] = suffix[i + 1] | cells[i]
            prefix, best = 0, -1
            for i, cell in enumerate(cells):
                candidate = prefix | suffix[i + 1]
                hits = candidate.bit_count()
                if hits > best:
                    best, remove, covered = hits, i, candidate
                prefix |= cell
            del labels[remove], cells[remove]
        yield Model(DOWN, (), outer, target)


def models(table: int, length: int, variant: str) -> Iterator[Model]:
    """Offer points, canonical modes, and translated modes on equal terms."""
    if variant in ORDERED:
        yield from ordered_models(table, length, variant)
        return
    valid = (1 << length) - 1
    points = normalized(DOWN, (), table, valid)
    yield points
    if variant == "points" or not points.residual:
        return
    if variant in ("antichain", "layered", "prefix", "full"):
        for kind in (IDEAL, FILTER):
            for word in (table, table ^ valid):
                closed = closure(word, kind)
                if ((closed ^ word) & valid).bit_count() <= length // 8:
                    labels = tuple(support(boundary(closed, kind)))
                    yield normalized(kind, labels, table ^ closed, valid)
        if variant in ("antichain", "layered"):
            return
    if variant in ("prefix", "full"):
        # All degree-one predictions share a cheap K-bit address.
        best, label, diff = length + 1, 0, 0
        for i, mask in enumerate(affine_masks()):
            residual = (table ^ mask) & valid
            weight = residual.bit_count()
            error = min(weight, length - weight)
            if error < best:
                best, label, diff = error, i, residual
        yield normalized(AFFINE, (label,), diff, valid)
    for kind in ((DOWN,) if variant == "canonical" else (DOWN, UP)):
        coefficients = spectrum(table, kind)
        constant = N - 1 if kind == DOWN else 0
        inverted = bool(coefficients & (1 << constant))
        coefficients &= ~(1 << constant)
        labels = tuple(support(coefficients))
        yield Model(kind, labels, inverted, 0)
        if variant == "transform":
            continue
        # Large faces are often still visible when point noise contaminates
        # many small coefficients of the exact spectrum.
        selected = []
        for label in large_faces(kind):
            if (coefficients >> label) & 1:
                selected.append(label)
                if len(selected) == WIDTH:
                    break
        yield from subset_models(table, valid, kind, tuple(selected), prefixes=variant == "prefix")
    if variant in ("full", "prefix"):
        labels = proposals(points.residual)
        yield from subset_models(table, valid, FACE, labels, prefixes=variant == "prefix")
