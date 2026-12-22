"""Theorem 3 (m=2): all graphs, every n up to a limit, 40-digit closed-form eigenvalues.

A connected graph is (a, b, h): a private to the root, b private to the other row, h>=1 shared.
Compares the brute-force winner with the continuous rule (maximize in s, round both ways).
usage: thm3.py nmax nmax_highprec
"""
import sys
import numpy as np
from mpmath import mp, mpf, sqrt, findroot, diff, cos, sin, acot, pi, floor

mp.dps = 40


def score(n, a, b, h):
    d0, d1 = mpf(a + h), mpf(b + h)
    mu = (d0 + d1 + sqrt((d0 - d1) ** 2 + 4 * h * h)) / 2
    t = (mu - d0) / h
    lam = sqrt(mu)
    return (n + 2 - 1 - d0 / lam - (1 + d1 / lam) * t) / sqrt(1 + t * t)


def cont(n, s):
    th = acot(mpf(s) / 2) / 2
    nu = mpf(n + 1) / 2 + 1 / sin(2 * th)
    return (n + 2) * cos(th) - (cos(th) + sin(th)) * (1 + sqrt(nu) - 1 / sqrt(nu))


def rule(n):
    if n <= 2:
        return n - 1
    lo, hi = mpf(0), mpf(n - 1)   # golden section, objective unimodal in s
    g = (sqrt(5) - 1) / 2
    x, y = hi - g * (hi - lo), lo + g * (hi - lo)
    fx, fy = cont(n, x), cont(n, y)
    for _ in range(70):
        if fx < fy:
            lo, x, fx = x, y, fy
            y = lo + g * (hi - lo)
            fy = cont(n, y)
        else:
            hi, y, fy = y, x, fx
            x = hi - g * (hi - lo)
            fx = cont(n, x)
    p = (lo + hi) / 2
    r = (n - 1) % 2
    k = int(floor((p - r) / 2))
    c = [s for s in (r + 2 * k, r + 2 * k + 2) if 0 <= s <= n - 1]
    return max(c, key=lambda s: cont(n, s))


N1 = int(sys.argv[1])
N2 = int(sys.argv[2])
bad = 0
least = (1e9, None)
for n in range(1, N1 + 1):
    # vectorised doubles over every (d0, h): b = n - d0
    d0, h = np.meshgrid(np.arange(1, n + 1), np.arange(1, n + 1), indexing='ij')
    ok = h <= d0
    d0, h = d0[ok].astype(float), h[ok].astype(float)
    d1 = n - d0 + h
    e = d0 - d1
    rt = np.sqrt(e * e + 4 * h * h)
    mu = (d0 + d1 + rt) / 2
    t = np.where(e > 0, 2 * h / np.maximum(e + rt, 1e-300), (rt - e) / (2 * h))
    lam = np.sqrt(mu)
    D = (n + 1 - d0 / lam - (1 + d1 / lam) * t) / np.sqrt(1 + t * t)
    o = np.argsort(-D)[:4]
    win = (int(d0[o[0]]), int(h[o[0]]))
    s = rule(n)
    if win != ((n + 1 + s) // 2, 1):
        bad += 1
        print('MISMATCH', n, win, s)
    if len(o) > 1:
        gap = D[o[0]] - D[o[1]]
        if gap < least[0]:
            least = (gap, n)
        if gap < 1e-9:
            w = sorted(((score(n, int(d0[i] - h[i]), int(n - d0[i]), int(h[i])), i) for i in o), reverse=True)
            print('close', n, mp.nstr(w[0][0] - w[1][0], 5), 'same order', w[0][1] == o[0])
print('all graphs, n <=', N1, 'mismatches', bad, 'smallest gap to runner-up', least)
bad = 0
for n in range(N1 + 1, N2 + 1, 37):
    s = rule(n)
    r = (n - 1) % 2
    v = {x: cont(n, x) for x in range(max(r, s - 40), min(n - 1, s + 40) + 1, 2)}
    w = sorted(v, key=v.get, reverse=True)
    bad += w[0] != s or v[w[0]] == v[w[1]]
print('trees near the rule, n up to', N2, 'step 37, mismatches', bad)
