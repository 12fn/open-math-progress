"""Exhaust symmetric integer row-sum matrices in a contrast spectral window."""

from math import gcd, isqrt
from collections import Counter


def window(n, q, a, d):
    # d positive, t = a/d. Matrix nd(tI - D) + (dq-a)J
    c = d * q - a
    scale = n * d
    diag = n * a + c
    lo = -(a // d)
    hi = (n * a + 2 * c) // scale
    count = Counter()
    D = [[0] * n for i in range(n)]
    seen = []

    def step(h, groups, F, den):
        # Residual on h..n-1 is (den * original + F).
        count[h] += 1
        if h == n:
            seen.append(tuple(tuple(row) for row in D))
            return
        m = n - h
        val = [diag * den + F[i][i] for i in range(m)]
        if min(val) < 0:
            return
        pivot = val[0]
        lower, upper = [], []
        for j in range(1, m):
            r = isqrt(pivot * val[j])
            z = c * den + F[0][j]
            lower.append(max(lo, -((r - z) // (scale * den))))
            upper.append(min(hi, (r + z) // (scale * den)))
        if any(x > y for x, y in zip(lower, upper)):
            return
        # within each prefix group the entries are nondecreasing
        row = D[h]

        def fill(j, rem):
            if j == n:
                if rem:
                    return
                # swap h with any earlier point sharing its preceding entries
                for i in range(h):
                    if (
                        D[i][:i] == row[:i]
                        and D[i][i + 1 : h] + D[i][h + 1 :]
                        > row[i + 1 : h] + row[h + 1 :]
                    ):
                        return
                subgroups = [(groups[i], row[h + i]) for i in range(1, m)]
                if not pivot:
                    step(h + 1, subgroups, [l[1:] for l in F[1:]], den)
                else:
                    p = [
                        c * den + F[0][i] - scale * den * row[h + i]
                        for i in range(1, m)
                    ]
                    R = [
                        [pivot * f - x * y for f, y in zip(L[1:], p)]
                        for L, x in zip(F[1:], p)
                    ]
                    fac = gcd(den * pivot, *(x for l in R for x in l))
                    step(
                        h + 1,
                        subgroups,
                        [[x // fac for x in l] for l in R],
                        den * pivot // fac,
                    )
                return
            i = j - h
            left = max(lower[i - 1], rem - sum(upper[i:]))
            right = min(upper[i - 1], rem - sum(lower[i:]))
            if i > 1 and groups[i] == groups[i - 1]:
                left = max(left, row[j - 1])
            for x in range(left, right + 1):
                row[j] = D[j][h] = x
                fill(j + 1, rem - x)

        fill(h + 1, q - sum(row[:h]))

    step(0, [0] * n, [[0] * n for i in range(n)], 1)
    print(n, q, sorted(count.items()), flush=True)
    return seen
