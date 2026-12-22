"""Theorem 2 numerics: (a) (19) and the integer degree against explicit trees, both sides growing;
(b) annealing over trees and unicyclic-or-denser graphs at moderate N looking for a violation.
usage: thm2.py seed
"""
import sys
import math
import random
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from mpmath import mp, mpf, sqrt, floor, ceil, findroot, log

mp.dps = 60


def Dinf(N, x):
    return (N - 1 - x - 1 / (x - 1)) * sqrt(1 - x ** -4)


def xstar(N):
    u = mpf(2 * N) ** (mpf(1) / 5)
    f = lambda x: mp.diff(lambda y: Dinf(mpf(N), y), x)
    return u, findroot(f, u + 1 / (5 * u))


def dstar(N):
    u, x = xstar(N)
    k = x * x
    c = {int(floor(k)), int(ceil(k))}
    return u, x, max(c, key=lambda k: Dinf(mpf(N), sqrt(mpf(k)))) + 2


def tree_score(N, d, L, tail):
    """root with d-1 leaves, a path of L edges, and a tail given as parent list hung at its end.
    Solve upward with 60 digits: subtree response f_v = 1/(lam - sum f_children)."""
    # nodes: build children lists for path end + tail
    K = len(tail)
    ch = [[] for _ in range(K + 1)]
    for i, p in enumerate(tail, 1):
        ch[p].append(i)

    def resp(lam):
        f = [None] * (K + 1)
        for i in range(K, -1, -1):
            f[i] = 1 / (lam - sum((f[j] for j in ch[i]), mpf(0)))
        a = [None] * (L + 1)
        a[L] = f[0]
        for i in range(L - 1, 0, -1):
            a[i] = 1 / (lam - a[i + 1])
        return a, f
    lo, hi = sqrt(mpf(d)) * mpf('0.9917'), sqrt(mpf(N))
    for _ in range(200):
        h = (lo + hi) / 2
        a, f = resp(h)
        if min(a[1:] + f) > 0 and h - mpf(d - 1) / h - a[1] > 0:   # all ratios positive: h is above the spectrum of the branches
            hi = h
        else:
            lo = h
    a, f = resp(lo)
    X = [mpf(1)]
    for i in range(1, L + 1):
        X.append(X[-1] * a[i])
    y = [X[L]] + [None] * K
    for i in range(K + 1):
        for j in ch[i]:
            y[j] = y[i] * f[j]
    leaf = 1 / lo
    s1 = sum(X) + sum(y[1:], mpf(0)) + (d - 1) * leaf
    s2 = sum(z * z for z in X) + sum((z * z for z in y[1:]), mpf(0)) + (d - 1) * leaf ** 2
    assert 1 + d - 1 + L + K == N
    return sqrt(2) * (N - s1) / sqrt(s2)


def tail_for(m, n, d, L):
    """remaining vertices: alternating path, then leaves evenly on the smaller side (Section 8.1)"""
    ra, rb = m - 1 - L // 2, n - (d - 1) - L // 2
    k = min(ra, rb)
    par, side = [], []
    for i in range(2 * k):
        par.append(i)          # node i+1 hangs from node i (0 = path end, in A)
        side.append(i % 2)     # 0 -> B, 1 -> A
    small = 1 if ra <= rb else 0
    hosts = [i + 1 for i in range(2 * k) if side[i] == small]
    for e in range(abs(ra - rb)):
        par.append(hosts[e % len(hosts)])
    return par


print('(a) explicit trees: which root degree is best, and the size of the errors in (19)')
for m, n in [(100, 100), (400, 400), (400, 1600), (1600, 400), (1500, 1500), (3000, 3000), (1000, 9000)]:
    N = m + n
    u, x, d = dstar(N)
    vals = {}
    for e in range(max(4, d - 3), d + 4):
        L = 2 * (min(m, n - e) - 12)
        L = min(L, 160)
        vals[e] = tree_score(N, e, L, tail_for(m, n, e, L))
    b = max(vals, key=vals.get)
    A = u
    print(m, n, 'd rule', d, 'best explicit', b, 'D-Dinf', mp.nstr(vals[b] - Dinf(mpf(N), sqrt(mpf(b - 2))), 3),
          'x*^2-u^2', mp.nstr(x * x - u * u, 5),
          'last line error*u^3', mp.nstr((vals[b] - (N - 1 - mpf(5) / 4 * A - 1 / A - A ** -2)) * A ** 3, 4), flush=True)
for e in (6, 9, 12, 18, 24, 40):
    N = 10 ** e
    u, x, d = dstar(N)
    v = Dinf(mpf(N), sqrt(mpf(d - 2)))
    print('N 1e%d' % e, 'd', d, 'x*^2-u^2', mp.nstr(x * x - u * u, 8), 'error*u^3',
          mp.nstr((v - (N - 1 - mpf(5) / 4 * u - 1 / u - u ** -2)) * u ** 3, 6))

print('(b) annealing over connected bipartite graphs')
rng = random.Random(int(sys.argv[1]))


def score(m, n, B):
    w = B @ B.T
    ev, V = np.linalg.eigh(w)
    x = np.abs(V[:, -1])
    return (m + n) * x[0] - x.sum() - (B.sum(1) * x).sum() / math.sqrt(ev[-1])


def conn(B):
    m, n = B.shape
    G = sp.bmat([[None, sp.csr_matrix(B)], [sp.csr_matrix(B.T), None]])
    return sp.csgraph.connected_components(G, directed=False)[0] == 1


def start(m, n):
    B = np.zeros((m, n))
    B[0, 0] = 1
    a, b = 1, 1
    while a < m or b < n:
        if a < m and (b >= n or rng.random() < m / (m + n)):
            B[a, rng.randrange(b)] = 1
            a += 1
        else:
            B[0 if rng.random() < .3 else rng.randrange(a), b] = 1
            b += 1
    return B


def anneal(m, n, iters):
    B = start(m, n)
    cur = score(m, n, B)
    best, Bb = cur, B.copy()
    for it in range(iters):
        T = 1.0 * 1e-6 ** (it / iters)
        C = B.copy()
        z = rng.random()
        e = np.argwhere(C > 0)
        i, j = e[rng.randrange(len(e))]
        if z < .7:                       # move one endpoint
            C[i, j] = 0
            if rng.random() < .5:
                C[rng.randrange(m), j] = 1
            else:
                C[i, rng.randrange(n)] = 1
        elif z < .8:
            C[rng.randrange(m), rng.randrange(n)] = 1
        elif z < .9:
            C[i, j] = 0
        else:                            # move two
            for _ in range(2):
                e = np.argwhere(C > 0)
                i, j = e[rng.randrange(len(e))]
                C[i, j] = 0
                C[rng.randrange(m), j] = 1
        if not conn(C):
            continue
        v = score(m, n, C)
        if v > cur or rng.random() < math.exp((v - cur) / T):
            B, cur = C, v
            if cur > best:
                best, Bb = cur, B.copy()
    return best, Bb


import scipy.sparse.csgraph
for m, n in [(12, 12), (12, 24), (24, 12), (20, 20), (30, 30)]:
    N = m + n
    u, x, d = dstar(N)
    best, B = max((anneal(m, n, 30000) for _ in range(3)), key=lambda z: z[0])
    # explicit prefix-path trees
    ex = (-1e9, 0)
    for e in range(3, n - 1):
        for L in range(2, 2 * min(m - 1, n - e) + 1, 2):
            ra, rb = m - 1 - L // 2, n - (e - 1) - L // 2
            if ra and rb:
                t = tail_for(m, n, e, L)
            elif ra:
                continue
            else:
                t = [0] * rb
            v = float(tree_score(N, e, L, t))
            if v > ex[0]:
                ex = (v, e, L)
    print(m, n, 'D_inf(d) %.8f' % float(Dinf(mpf(N), sqrt(mpf(d - 2)))), 'rule d', d, '| anneal %.8f' % best,
          'root deg', int(B[0].sum()), 'edges-(N-1)', int(B.sum()) - N + 1, '| explicit %.8f' % ex[0], ex[1:], flush=True)
