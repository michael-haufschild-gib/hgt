"""Grouped binary Krichevsky–Trofimov comparator for downward-closed bitmaps.

Each context codes antichain membership with a symmetric half-count prior.
One byte selects the orientation, neighborhood, reset policy and traversal.
All settings below are invertible without training files.
"""

from itertools import product
import struct
import zlib

from geometry import ALL, FILTER, IDEAL, K, boundary, closure, support
from tiles import GRADE_MASKS, TILE, comparable

MAGIC = b"KTA1"
HEADER = struct.Struct("<4sHBII")
REVERSE, PREVIOUS, RESET, SKIP = 4, 8, 16, 32
SCALE = 1 << 16
LOW = 1 << 23
RENORM = (LOW // SCALE) * 256
CONTEXTS = 4 * (K + 1)


def _orientation(mode, side, index):
    if mode & 3 == 2:
        return (side >> index) & 1
    return mode & 1


def _order(min_false, mode):
    upward = bool(min_false) != bool(mode & REVERSE)
    return range(K + 1) if upward else range(K, -1, -1)


def _observations(tables, boundaries, side, mode):
    """Store one bit of outcome, one of preceding context, then grade and kind."""
    events = []
    previous = 0
    for i, word in enumerate(tables):
        low = _orientation(mode, side, i)
        target = boundaries[i][low]
        blocked = 0
        tile = bytearray()
        for grade in _order(low, mode):
            context = (grade + low * (K + 1)) << 2
            for x in support(GRADE_MASKS[grade] & ~blocked):
                active = (target >> x) & 1
                tile.append(context | (((previous >> x) & 1) << 1) | active)
                if active and mode & SKIP:
                    blocked |= comparable(x)
        events.append(tile)
        previous = word
    return events


def _rans(events, mode):
    keep = 255 if mode & PREVIOUS else 254
    symbols = []
    for i, tile in enumerate(events):
        if not i or mode & RESET:
            zero = [1] * CONTEXTS
            total = [2] * CONTEXTS
        for event in tile:
            context, bit = (event >> 1) & keep, event & 1
            cut = (zero[context] << 16) // total[context]
            symbols.append((cut << 1) | bit)
            zero[context] += 2 * (1 - bit)
            total[context] += 2
    state, payload = LOW, bytearray()
    for symbol in reversed(symbols):
        cut = symbol >> 1
        start, freq = (cut, SCALE - cut) if symbol & 1 else (0, cut)
        while state >= RENORM * freq:
            payload.append(state & 255)
            state >>= 8
        state = (state // freq << 16) + state % freq + start
    payload.reverse()
    return state, bytes(payload)


def alternatives(raw):
    """Return the shortest complete stream for each of two fixed model families."""
    if not raw or len(raw) % TILE or len(raw) > TILE * 32:
        raise ValueError("expected one to 32 complete tables")
    tables = [int.from_bytes(raw[i:i+TILE], "little") for i in range(0, len(raw), TILE)]
    if any(closure(x, IDEAL) != x for x in tables):
        raise ValueError("expected downward closure")
    boundaries = [(boundary(x, IDEAL), boundary(ALL ^ x, FILTER)) for x in tables]
    side = sum((b.bit_count() < a.bit_count()) << i for i, (a, b) in enumerate(boundaries))
    checksum = zlib.crc32(raw)
    for skip in (0, SKIP):
        best = None
        # With no exclusions, traversal order has the same ideal KT likelihood.
        for direction, reverse in product(range(3), (0, REVERSE) if skip else (0,)):
            base = direction | reverse | skip
            events = _observations(tables, boundaries, side, base)
            extra = side.to_bytes((len(tables) + 7) // 8, "little") if direction == 2 else b""
            for previous, reset in product((0, PREVIOUS), (0, RESET)):
                mode = base | previous | reset
                state, payload = _rans(events, mode)
                blob = HEADER.pack(MAGIC, len(tables), mode, checksum, state) + extra + payload
                if best is None or len(blob) < len(best):
                    best = blob
        yield best


def decode(blob):
    if len(blob) < HEADER.size:
        raise ValueError("truncated header")
    magic, count, mode, check, state = HEADER.unpack_from(blob)
    if (magic != MAGIC or mode >= 64 or mode & 3 == 3 or not 1 <= count <= 32
            or not LOW <= state < 256 * LOW):
        raise ValueError("invalid antichain header")
    pos, side = HEADER.size, 0
    if mode & 3 == 2:
        n = (count + 7) // 8
        side = int.from_bytes(blob[pos:pos+n], "little")
        pos += n
    previous, result = 0, bytearray()
    for i in range(count):
        if not i or mode & RESET:
            zero = [1] * CONTEXTS
            total = [2] * CONTEXTS
        low = _orientation(mode, side, i)
        positive = blocked = 0
        for grade in _order(low, mode):
            base = (grade + low * (K + 1)) << 1
            for x in support(GRADE_MASKS[grade] & ~blocked):
                context = base | ((previous >> x) & 1 if mode & PREVIOUS else 0)
                cut = (zero[context] << 16) // total[context]
                slot = state & (SCALE - 1)
                if slot >= cut:
                    positive |= 1 << x
                    if mode & SKIP:
                        blocked |= comparable(x)
                    start, freq = cut, SCALE - cut
                else:
                    zero[context] += 2
                    start, freq = 0, cut
                total[context] += 2
                state = freq * (state >> 16) + slot - start
                while state < LOW:
                    if pos >= len(blob):
                        raise ValueError("truncated antichain stream")
                    state = (state << 8) | blob[pos]
                    pos += 1
        previous = ALL ^ closure(positive, FILTER) if low else closure(positive, IDEAL)
        result.extend(previous.to_bytes(TILE, "little"))
    if pos != len(blob) or state != LOW or zlib.crc32(result) != check:
        raise ValueError("invalid antichain stream")
    return bytes(result)
