"""Check Section 5 (effective upper bound) mechanics (audit-opus).
1. exact pairwise independence of the sign-rounded outputs (pair-law level),
2. nonnegativity of sign probabilities over all label triples,
3. maximum displacement of a point vs the claimed max p_i.
"""
from fractions import Fraction as Fr
import math, sys


def setup(v):
    m = math.isqrt(v) - 3
    n = v // m
    extra = v - m * n
    sizes = [n + 1] * extra + [n] * (m - extra)
    return m, n, sizes


def run(v, full=True):
    m, n, sz = setup(v)
    p = [Fr(x, v) for x in sz]
    c = [Fr(0)]
    for x in p:
        c.append(c[-1] + x)
    s = [c[i] + p[i] / 2 for i in range(m)]
    C = lambda i, j: 4 * s[min(i, j)] * (1 - s[max(i, j)])
    def rho(i, j):
        return Fr(v) * (C(i, j) - (p[i] if i == j else 0)) / (sz[i] * (sz[j] - (i == j)))
    R = [[rho(i, j) for j in range(m)] for i in range(m)]
    assert all(R[i][j] >= 0 for i in range(m) for j in range(m))
    worst = Fr(-10)
    for a in range(m):
        for b in range(a, m):
            for d in range(b, m):
                x, y, z = R[a][b], R[a][d], R[b][d]
                worst = max(worst, x + y - z, x + z - y, y + z - x)
    ok_nonneg = worst <= 1
    indep = True
    if full:
        P = [[Fr(sz[i] * (sz[j] - (i == j)), v * (v - 1)) for j in range(m)] for i in range(m)]
        H = lambda i, a: 1 if a < i else (Fr(1, 2) if a == i else 0)
        for i in range(m):
            for j in range(m):
                val = sum(P[a][b] * H(i, a) * H(j, b) for a in range(m) for b in range(m))
                val += P[i][j] * R[i][j] / 4
                if val != s[i] * s[j]:
                    indep = False
    # displacement: point at right end of bin i sent to output i = [s_{i-1}, s_i]
    disp = max(c[i + 1] - (s[i - 1] if i > 0 else 0) for i in range(m))
    disp = max(disp, max((s[i + 1] if i + 1 < m else 1) - c[i] for i in range(m)))
    return m, n, ok_nonneg, float(worst), indep, float(disp * v), max(sz)


if __name__ == '__main__':
    for v in [259, 289, 301, 403, 1003]:
        print(v, run(v, full=(v < 500)), flush=True)
