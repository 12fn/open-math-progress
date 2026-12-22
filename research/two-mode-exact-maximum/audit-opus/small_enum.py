"""Independent enumeration of all connected bipartite graphs with parts m (root side), n.

Does not import the author's code. A graph is a vector of column-type counts.
Every labelled vector is scored in double precision (LAPACK). Everything within
1e-6 of the best is re-scored with 60-digit arithmetic, checked by two-sided
Collatz-Wielandt quotients, and grouped into orbits of the nonroot rows.
usage: small_enum.py m nmin nmax
"""
import sys
import itertools
import numpy as np
from mpmath import mp, mpf, sqrt

mp.dps = 60


def convert(buf, total, parts):
    b = np.array(buf, dtype=np.int64).reshape(len(buf), parts - 1)
    lo = np.full((len(buf), 1), -1)
    hi = np.full((len(buf), 1), total + parts - 1)
    return np.diff(np.hstack([lo, b, hi]), axis=1) - 1


def compositions(total, parts, chunk=200000):
    it = itertools.combinations(range(total + parts - 1), parts - 1)
    while True:
        buf = list(itertools.islice(it, chunk))
        if not buf:
            return
        yield convert(buf, total, parts)


def batch(m, n, c, inc):
    J = np.einsum('ks,is,js->kij', c.astype(float), inc, inc, optimize=True)
    r = J > 0
    for _ in range(3):
        f = r.astype(float)
        r = (f @ f) > 0
    ok = r.all(axis=(1, 2))
    J, c = J[ok], c[ok]
    if not len(J):
        return np.zeros(0), c
    w, V = np.linalg.eigh(J)
    x = np.abs(V[:, :, -1])
    lam = np.sqrt(w[:, -1])
    d = np.einsum('kii->ki', J)
    return (m + n) * x[:, 0] - (x * (1 + d / lam[:, None])).sum(1), c


def hp(m, n, c, types):
    J = [[sum(int(k) for k, S in zip(c, types) if S >> i & 1 and S >> j & 1)
          for j in range(m)] for i in range(m)]
    w, V = mp.eigsy(mp.matrix(J))
    k = max(range(m), key=lambda i: w[i])
    x = [abs(V[i, k]) for i in range(m)]
    q = [sum(J[i][j] * x[j] for j in range(m)) / x[i] for i in range(m)]
    assert max(q) - min(q) < mpf(10) ** -40
    lam = sqrt(w[k])
    return (m + n) * x[0] - sum(x[i] * (1 + J[i][i] / lam) for i in range(m))


def orbit(m, c, types):
    idx = {S: i for i, S in enumerate(types)}
    out = []
    for p in itertools.permutations(range(1, m)):
        p = (0,) + p
        out.append(tuple(int(c[idx[sum(1 << p[i] for i in range(m) if S >> i & 1)]])
                         for S in types))
    return max(out)


def run(m, n):
    types = list(range(1, 1 << m))
    inc = np.array([[S >> i & 1 for S in types] for i in range(m)], float)
    top, keep, count = -1e9, [], 0
    for c in compositions(n, len(types)):
        D, c = batch(m, n, c, inc)
        count += len(D)
        if not len(D):
            continue
        top = max(top, D.max())
        keep = [(a, b) for a, b in keep if a > top - 1e-6]
        keep += [(D[i], c[i]) for i in np.nonzero(D > top - 1e-6)[0]]
    orb = {}
    for a, b in keep:
        orb.setdefault(orbit(m, b, types), b)
    sc = sorted(((hp(m, n, b, types), o) for o, b in orb.items()), reverse=True)
    win = sc[0][1]
    cols = {''.join(str(S >> i & 1) for i in range(m)): k for S, k in zip(types, win) if k}
    print(m, n, count, mp.nstr(sc[0][0], 14), cols, 'orbits_within_1e-6', len(sc),
          '' if len(sc) == 1 else 'gap ' + mp.nstr(sc[0][0] - sc[1][0], 5), flush=True)


if __name__ == '__main__':
    m, a, b = map(int, sys.argv[1:4])
    for n in range(a, b + 1):
        run(m, n)
