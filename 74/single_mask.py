"""Exact restricted-cycle gap histograms for one mask, without listing cycles."""
from functools import lru_cache
from itertools import combinations
from math import factorial
import numpy as np


@lru_cache(None)
def paths(left, right, zeros, ones):
    """Counts of binary words with 0..4 transitions including both endpoints."""
    if zeros + ones == 0:
        return tuple(int(t == (left != right)) for t in range(5))
    result = [0] * 5
    for bit, available in enumerate((zeros, ones)):
        if available:
            tail = paths(bit, right, zeros - (bit == 0), ones - (bit == 1))
            change = int(left != bit)
            for t in range(5 - change):
                result[t + change] += tail[t]
    return tuple(result)


@lru_cache(None)
def multiplicity(left, right, z, o, zc, oc):
    first = paths(left, right, z, o)
    second = paths(right, left, zc, oc)
    words = sum(v * sum(second[:5-t]) for t, v in enumerate(first))
    return words * factorial(z) * factorial(o) * factorial(zc) * factorial(oc)


def gaps(parts, mask):
    colors = [(mask >> i) & 1 for i in range(len(parts))]
    result = []
    scale = None
    for i, j in combinations(range(len(parts)), 2):
        others = [h for h in range(len(parts)) if h not in (i,j)]
        ones = sum(colors[h] for h in others)
        zeros = len(others) - ones
        hist = [0] * (sum(parts) + 1)
        for size in range(len(others) + 1):
            for arc in combinations(others, size):
                o = sum(colors[h] for h in arc)
                z = size - o
                weight = multiplicity(colors[i], colors[j], z, o, zeros-z, ones-o)
                hist[sum(parts[h] for h in arc)] += weight
        # The original enumerator uses the lower position as the start.
        # Complementary gaps have identical edge vectors. Keep directed gaps.
        count = sum(hist)
        if scale is None:
            scale = 2 * count
        if scale != 2 * count or not count:
            raise ValueError("inconsistent retained cycle count")
        result.append(np.asarray(hist, dtype=np.int64))
    return scale, result
