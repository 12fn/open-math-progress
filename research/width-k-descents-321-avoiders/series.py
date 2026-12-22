"""Exact power-series tests with q specialized at enough integer points."""
from pathlib import Path
from runpy import run_path


def radicals(q, n):
    # The two small roots of t(1-t) = z+(q-1)z^2 and (1-q)z^2.
    a, b, f = [0], [0], [1]
    for i in range(1, n+1):
        a.append((i == 1) + (q-1)*(i == 2) + sum(a[j]*a[i-j] for j in range(1, i)))
        b.append((1-q)*(i == 2) + sum(b[j]*b[i-j] for j in range(1, i)))
        f.append(sum((a[j]+b[j])*f[i-j] for j in range(1, i+1)))
    return f


def plus(a, b):
    return [[x+y for x, y in zip(u, v)] for u, v in zip(a, b)]


def times(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def series(k, q, n):
    m = 2**(k-1)
    zero = [[0]*m for _ in range(m)]
    identity = [[int(i == j) for j in range(m)] for i in range(m)]

    def apply(h, b, degree):
        # Coefficient of R_h [B;I]. Use h=k for the unrestricted weight.
        result = [row.copy() for row in zero]
        for j, row in enumerate(b + (zero if degree else identity)):
            weight = q if j % 2 and j.bit_count() <= h else 1
            for col in range(m):
                result[j//2][col] += weight*row[col]
        return result

    high = max(1, k-1)
    B = {h: [zero] for h in range(1, high+1)}
    for d in range(n):
        for h in range(1, high+1):
            w = apply(k if h == high else h, B[h][d], d)
            for j in range(1, d+1):
                w = plus(w, times(B[min(h+1, high)][j], apply(0, B[h][d-j], d-j)))
            B[h].append(w)
    u = [[[int(i == 0)] for i in range(m)]]
    for d in range(n):
        a = [[0] for _ in range(m)]
        for j in range(d+1):
            v = [[0] for _ in range(m)]
            for i, row in enumerate(u[d-j]):
                v[i//2][0] += row[0]
            a = plus(a, times(B[1][j] if j else identity, v))
        u.append(a)
    return [sum(x[0] for x in v) for v in u]


rows = run_path(str(Path(__file__).with_name('recursion.py')))['rows']
for k, n in [(1, 12), (2, 16), (3, 12), (4, 7)]:
    polys = list(rows(k, n))
    for q in range(n+1):
        expected = [sum(a*q**d for d, a in enumerate(p)) for p in polys]
        assert series(k, q, n) == expected
        if k == 2:
            assert radicals(q, n) == expected
    print('k', k, 'matrix agrees through', n, 'at q = 0 through', n,
          'including radicals' if k == 2 else '')
