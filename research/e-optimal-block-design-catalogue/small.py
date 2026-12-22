"""Exact row search for b=12. Column order is immaterial."""

from itertools import combinations
from functools import cache

rows = [sum(1 << j for j in t) for t in combinations(range(12), 6)]


def bits(xs):
    return sum(1 << j for j in xs)


@cache
def compatible(x, t):
    return bits(j for j, y in enumerate(rows) if (x & y).bit_count() == t)


@cache
def ordered(starts):
    return bits(j for j, y in enumerate(rows) if not y & ~(y << 1) & ~starts)


def possible(A):
    def extend(i, starts, choices):
        if i == 10:
            return True
        candidates = choices[0] & ordered(starts)
        while candidates:
            low = candidates & -candidates
            candidates -= low
            x = rows[low.bit_length() - 1]
            new = [
                z & compatible(x, 2 + A[i][j]) for j, z in enumerate(choices[1:], i + 1)
            ]
            if all(new) and extend(i + 1, starts | (x ^ (x << 1)), new):
                return True
        return False

    return extend(0, 1, [(1 << len(rows)) - 1] * 10)
