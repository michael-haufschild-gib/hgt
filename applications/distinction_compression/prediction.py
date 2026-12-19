"""Short-block integer linear prediction for signed audio."""

from math import log2, sqrt
import struct

BLOCK = 2048
MAX_ORDER = 16
SHIFT = 11
ROUND = 1 << (SHIFT - 1)


def _fit(x):
    """Covariance linear prediction, choosing order with a coefficient penalty.

    A shared window of targets lets us form the Gram matrix by shifting
    two lagged columns together and updating just the endpoints. Incremental
    Cholesky steps evaluate every order up to MAX_ORDER.
    """
    n, m = len(x), MAX_ORDER
    if n < 64 or not any(x):
        return ()
    gram = [[0] * (m + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        gram[i][0] = gram[0][i] = sum(a * b for a, b in zip(x[m:], x[m-i:]))
        for j in range(1, i + 1):
            gram[i][j] = gram[j][i] = (gram[i-1][j-1]
                                        + x[m-i] * x[m-j] - x[n-i] * x[n-j])
    variance = gram[0][0]
    ridge = max(n, variance * 1e-8)
    best = 0.5 * n * log2(max(variance, 1))
    chosen, factor, response = (), [], []
    for i in range(m):
        row = []
        for j in range(i):
            inner = sum(a * b for a, b in zip(row, factor[j]))
            row.append((gram[i+1][j+1] - inner) / factor[j][j])
        diagonal = gram[i+1][i+1] + ridge - sum(v * v for v in row)
        if diagonal <= 0:
            break
        root = sqrt(diagonal)
        y = (gram[0][i+1] - sum(a * b for a, b in zip(response, row))) / root
        response.append(y)
        row.append(root)
        factor.append(row)
        variance -= y * y
        cost = 0.5 * n * log2(max(variance, 1)) + 16 * (i + 1)
        if cost < best:
            coeff = [0] * (i + 1)
            for j in reversed(range(i + 1)):
                tail = sum(factor[k][j] * coeff[k] for k in range(j + 1, i + 1))
                coeff[j] = (response[j] - tail) / factor[j][j]
            quantized = tuple(round(c * (1 << SHIFT)) for c in coeff)
            if all(-32768 <= c < 32768 for c in quantized):
                chosen, best = quantized, cost
    return chosen


def _estimate(history, i, coeff):
    total = ROUND
    for j, weight in enumerate(coeff, 1):
        if i < j:
            break
        total += history[i - j] * weight
    return total >> SHIFT


def predict(values, mask):
    half = (mask + 1) >> 1
    signed = [((x + half) & mask) - half for x in values]
    side, residual = bytearray(), []
    for i in range(0, len(values), BLOCK):
        coeff = _fit(signed[i:i + BLOCK])
        side.extend(struct.pack(f"<B{len(coeff)}h", len(coeff), *coeff))
        for j in range(i, min(i + BLOCK, len(values))):
            residual.append(signed[j] - _estimate(signed, j, coeff))
    return residual, bytes(side)


def parse(data, pos, n):
    blocks = []
    for _ in range(0, n, BLOCK):
        if pos >= len(data):
            raise ValueError("missing predictor order")
        order = data[pos]
        pos += 1
        if order > MAX_ORDER or pos + 2 * order > len(data):
            raise ValueError("invalid predictor size")
        blocks.append(struct.unpack_from(f"<{order}h", data, pos))
        pos += 2 * order
    return blocks, pos


def reconstruct(residual, mask, blocks):
    half, values = (mask + 1) >> 1, []
    for j, x in enumerate(residual):
        estimate = _estimate(values, j, blocks[j // BLOCK])
        values.append(((estimate + x + half) & mask) - half)
    return [v & mask for v in values]
