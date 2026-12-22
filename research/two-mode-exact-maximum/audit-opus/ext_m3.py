"""Finite part of extension-three-rows.md (three rows).

kappa = 6/5, R = sqrt(n/3), N = n+3, loss = N-1-D.
(i)   the best path has loss <= R + kappa for 27 <= n <= 1200;
(ii)  7 <= n <= 26: every connected graph is scored, best non-path < best path;
(iii) 27 <= n <= 299: every graph with w01+w02 >= 2 that satisfies the necessary conditions
      d_i < (R+kappa)^2 and E + (w01+w02)/sqrt(tau) <= 3(R+kappa)^2 - n is scored;
(iv)  7 <= n <= nmax: best and second best path over all degree triples with d_i < (R+kappa)^2,
      (for n < 27 over all degree triples), near ties re-scored with 50 digits.
      The winner is compared with the rounding rule of proof.md Section 1.
Double precision eigensolver, a posteriori residual and gap asserted for each graph.
usage: ext_m3.py nmax
"""
import sys
import math
import numpy as np
from mpmath import mp, mpf

mp.dps = 50
K = 1.2


def scores(n, J):
    """D for a stack of 3x3 integer matrices with a rigorous-style a posteriori error check"""
    out = []
    for A in np.array_split(J, max(1, len(J) // 200000 + 1)):
        if not len(A):
            continue
        A = A.astype(float)
        w, V = np.linalg.eigh(A)
        x = np.abs(V[:, :, 2])
        mu = w[:, 2]
        res = np.linalg.norm(np.einsum('kij,kj->ki', A, x) - mu[:, None] * x, axis=1)
        gap = mu - w[:, 1]
        assert (res < 1e-11 * mu).all() and (res / gap * (n + 3) * 4 < 1e-7).all()
        d = np.einsum('kii->ki', A)
        out.append((n + 3) * x[:, 0] - (x * (1 + d / np.sqrt(mu)[:, None])).sum(1))
    return np.concatenate(out)


def mats(d0, d1, d2, w01, w02, w12):
    J = np.zeros((len(d0), 3, 3))
    J[:, 0, 0], J[:, 1, 1], J[:, 2, 2] = d0, d1, d2
    J[:, 0, 1] = J[:, 1, 0] = w01
    J[:, 0, 2] = J[:, 2, 0] = w02
    J[:, 1, 2] = J[:, 2, 1] = w12
    return J


def hp(n, d):
    mu = mpf(max(d)) + 3
    r = None
    f = lambda z: z - d[0] - 1 / (z - d[1] - 1 / (z - d[2]))
    lo, hi = mpf(max(d)) + mpf(10) ** -30, mu
    for _ in range(170):
        h = (lo + hi) / 2
        bad = h - d[1] - 1 / (h - d[2]) <= 0
        if bad or f(h) < 0:
            lo = h
        else:
            hi = h
    t1 = hi - d[0]
    t2 = t1 / (hi - d[2])
    lam = mp.sqrt(hi)
    return (n + 2 - d[0] / lam - (1 + d[1] / lam) * t1 - (1 + d[2] / lam) * t2) / mp.sqrt(1 + t1 ** 2 + t2 ** 2)


def paths(n):
    M = math.floor((math.sqrt(n / 3) + K) ** 2) if n >= 27 else n
    d0, d1 = np.meshgrid(np.arange(1, M + 1), np.arange(2, M + 1), indexing='ij')
    d2 = n + 2 - d0 - d1
    ok = (d2 >= 1) & (d2 <= M)
    d0, d1, d2 = d0[ok], d1[ok], d2[ok]
    D = scores(n, mats(d0, d1, d2, 1, 0, 1))
    o = np.argsort(-D)[:6]
    tr = [(int(d0[i]), int(d1[i]), int(d2[i])) for i in o]
    gap = D[o[0]] - D[o[1]]
    if gap < 1e-6:
        z = sorted(((hp(n, t), t) for t in tr), reverse=True)
        return float(z[0][0]), z[0][1], float(z[0][0] - z[1][0])
    return float(D[o[0]]), tr[0], float(gap)


def nonpath_all(n):
    """every connected graph except those with b01=1,b12=1 (or its mirror) and no other shared column"""
    best = -1e9
    rows = []
    for b01 in range(n + 1):
        for b02 in range(n + 1 - b01):
            for b12 in range(n + 1 - b01 - b02):
                for b3 in range(n + 1 - b01 - b02 - b12):
                    if b3 == 0 and ((b01 > 0) + (b02 > 0) + (b12 > 0) < 2 or
                                    (b01, b02, b12) in ((1, 0, 1), (0, 1, 1))):
                        continue
                    rows.append((b01, b02, b12, b3))
    for b01, b02, b12, b3 in rows:
        r = n - b01 - b02 - b12 - b3
        p0, p1 = np.meshgrid(np.arange(r + 1), np.arange(r + 1), indexing='ij')
        ok = p0 + p1 <= r
        p0, p1 = p0[ok], p1[ok]
        p2 = r - p0 - p1
        D = scores(n, mats(p0 + b01 + b02 + b3, p1 + b01 + b12 + b3, p2 + b02 + b12 + b3,
                           b01 + b3, b02 + b3, b12 + b3))
        best = max(best, D.max())
    return best


def nonpath_pruned(n):
    R = math.sqrt(n / 3)
    cap = (R + K) ** 2
    lim = 3 * cap - n + 1e-9
    Dm = n + 2 - R - K
    tau = 2 * K / Dm + (K / Dm) ** 2
    M = math.floor(cap + 1e-9)
    best, cnt = -1e9, 0
    top = int(lim)
    for b3 in range(top + 1):
        for b01 in range(top + 1):
            for b02 in range(top + 1):
                w = b01 + b02 + 2 * b3
                if w < 2 or b01 + b02 + 2 * b3 + w / math.sqrt(tau) > lim:
                    continue
                for b12 in range(top + 1):
                    E = b01 + b02 + b12 + 2 * b3
                    if E + w / math.sqrt(tau) > lim or b01 + b02 + b12 + b3 > n:
                        break
                    if b3 == 0 and b12 == 0 and (b01 == 0 or b02 == 0):
                        continue
                    lo = [b01 + b02 + b3, b01 + b12 + b3, b02 + b12 + b3]
                    d0, d1 = np.meshgrid(np.arange(lo[0], M + 1), np.arange(lo[1], M + 1), indexing='ij')
                    d2 = n + E - d0 - d1
                    ok = (d2 >= lo[2]) & (d2 <= M)
                    if not ok.any():
                        continue
                    d0, d1, d2 = d0[ok], d1[ok], d2[ok]
                    cnt += len(d0)
                    best = max(best, scores(n, mats(d0, d1, d2, b01 + b3, b02 + b3, b12 + b3)).max())
    return best, cnt


if __name__ == '__main__':
    nmax = int(sys.argv[1])
    worst = (-1e9, None)
    for n in range(27, 1201):
        x = n + 2 - paths(n)[0] - math.sqrt(n / 3)
        worst = max(worst, (x, n))
    print('(i) largest loss-R of the best path, 27<=n<=1200:', worst, flush=True)
    m2 = (1e9, None)
    for n in range(7, 27):
        p = paths(n)[0]
        g = p - nonpath_all(n)
        m2 = min(m2, (g, n))
    print('(ii) least (best path - best other graph), 7<=n<=26:', m2, flush=True)
    m3 = (1e9, None)
    tot = 0
    for n in range(27, 300):
        b, c = nonpath_pruned(n)
        tot += c
        m3 = min(m3, (paths(n)[0] - b, n))
    print('(iii) least (best path - best graph with w01+w02>=2), 27<=n<=299:', m3, 'graphs', tot, flush=True)

    from large_n import optimum, rule, D as path_D
    least, off = (1e9, None), []
    for n in range(7, nmax + 1):
        v, d, g = paths(n)
        least = min(least, (g, n))
        if n >= 13 and (n <= 400 or n % 10 == 0):
            try:
                c, a, L, p, H = optimum(3, n)
                cand = max(rule(3, n, p, a), key=lambda s: path_D(3, n, s))
                if (d[0] - d[1], d[0] - d[2]) != tuple(cand):
                    off.append(n)
            except Exception as e:
                off.append((n, type(e).__name__))
    print('(iv) least winner margin among paths, 7<=n<=%d:' % nmax, least)
    print('     sizes tested where the Section 1 rule (unbounded real optimum) misses the winner:', off)
