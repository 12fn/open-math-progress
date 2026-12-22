"""Try to beat the claimed optimum with arbitrary connected bipartite graphs (cycles allowed).

State: dictionary column type (nonempty row subset) -> count. Moves change the type of one
or two columns. Loss N-1-D is evaluated from (J, eigh) and rechecked with 50 digits.
Reference: best path with distinct shared neighbours, by exhaustive descent on degrees.
usage: local_search.py seed
"""
import sys
import math
import random
import itertools
import numpy as np
from mpmath import mp

mp.dps = 50


def Jof(m, cnt):
    J = np.zeros((m, m))
    for S, k in cnt.items():
        idx = [i for i in range(m) if S >> i & 1]
        for i in idx:
            for j in idx:
                J[i, j] += k
    return J


def connected(J):
    m = len(J)
    seen, st = {0}, [0]
    while st:
        i = st.pop()
        for j in range(m):
            if J[i, j] > 0 and j not in seen:
                seen.add(j)
                st.append(j)
    return len(seen) == m


def score(m, n, J):
    w, V = np.linalg.eigh(J)
    x = np.abs(V[:, -1])
    return (m + n) * x[0] - (x * (1 + np.diag(J) / math.sqrt(w[-1]))).sum()


def score_hp(m, n, J):
    w, V = mp.eigsy(mp.matrix(J.astype(int).tolist()))
    k = max(range(m), key=lambda i: w[i])
    x = [abs(V[i, k]) for i in range(m)]
    lam = mp.sqrt(w[k])
    return (m + n) * x[0] - sum(x[i] * (1 + int(J[i, i]) / lam) for i in range(m))


def path_types(m, order):
    return [(1 << order[i]) | (1 << order[i + 1]) for i in range(m - 1)]


def best_path(m, n):
    """steepest descent over private counts of the path 0-1-...-(m-1); start from many points"""
    sh = path_types(m, range(m))
    best = (-1e18, None)
    rng = random.Random(1)
    for rep in range(6):
        priv = [0] * m
        for _ in range(n - m + 1):
            priv[0 if rng.random() < .3 + .1 * rep else rng.randrange(m)] += 1

        def val(pv):
            c = {1 << i: pv[i] for i in range(m) if pv[i]}
            for s in sh:
                c[s] = 1
            return score(m, n, Jof(m, c))
        cur = val(priv)
        step = max(1, n // 4)
        while step:
            moved = False
            for i, j in itertools.permutations(range(m), 2):
                while priv[i] >= step:
                    p2 = priv[:]
                    p2[i] -= step
                    p2[j] += step
                    v = val(p2)
                    if v > cur + 1e-12:
                        priv, cur, moved = p2, v, True
                    else:
                        break
            if not moved:
                step //= 2
        if cur > best[0]:
            best = (cur, tuple(priv))
    return best


def anneal(m, n, rng, iters):
    full = list(range(1, 1 << m))
    # random connected start: path/star/one big column plus noise
    cnt = {}
    style = rng.randrange(3)
    cols = []
    if style == 0:
        o = list(range(1, m))
        rng.shuffle(o)
        cols += path_types(m, [0] + o)
    elif style == 1:
        cols += [1 | 1 << i for i in range(1, m)]
    else:
        cols += [(1 << m) - 1]
    while len(cols) < n:
        cols.append(rng.choice(full) if rng.random() < .1 else 1 << rng.randrange(m))
    cols = cols[:n]
    for c in cols:
        cnt[c] = cnt.get(c, 0) + 1
    J = Jof(m, cnt)
    cur = score(m, n, J)
    best = (cur, dict(cnt))
    T0 = 1.0
    for it in range(iters):
        T = T0 * (1e-6 / T0) ** (it / iters)
        new = dict(cnt)
        for _ in range(rng.choice((1, 1, 2))):
            S = rng.choice(list(new))
            k = 1
            if new[S] > 4 and rng.random() < .4:
                k = rng.randrange(1, max(2, int(new[S] ** rng.random())))
            U = rng.choice(full) if rng.random() < .4 else 1 << rng.randrange(m)
            if rng.random() < .3:
                U = S ^ (1 << rng.randrange(m)) or U
            new[S] -= k
            if not new[S]:
                del new[S]
            new[U] = new.get(U, 0) + k
        J = Jof(m, new)
        if not connected(J):
            continue
        v = score(m, n, J)
        if v > cur or rng.random() < math.exp((v - cur) / T):
            cnt, cur = new, v
            if cur > best[0]:
                best = (cur, dict(cnt))
    return best


def is_path(m, cnt):
    sh = [(S, k) for S, k in cnt.items() if S & (S - 1)]
    if len(sh) != m - 1 or any(k != 1 or bin(S).count('1') != 2 for S, k in sh):
        return False
    deg = [sum(S >> i & 1 for S, _ in sh) for i in range(m)]
    return deg[0] == 1 and max(deg) <= 2   # connected with m-1 edges, degrees <= 2, root an end


from large_n import optimum, rule, D as path_D, box

if __name__ == '__main__':
    seed = int(sys.argv[1])
    rng = random.Random(seed)
    for m, n in [(3, 30), (3, 100), (3, 1000), (4, 12), (4, 30), (4, 200), (4, 3000),
                 (5, 12), (5, 40), (5, 500), (6, 20), (6, 60), (6, 1000)]:
        pv, pp = best_path(m, n)
        src = 'descent'
        if n >= 200:
            c, a, L, p, H = optimum(m, n)
            cand = max(rule(m, n, p, a), key=lambda s: path_D(m, n, s))
            pv, src = max((float(path_D(m, n, cand)), 'rule'), (pv, src))
            if src == 'rule':
                d0 = (n + m - 1 + sum(cand)) // m
                pp = [d0] + [d0 - x for x in cand]
        b = max((anneal(m, n, rng, 25000) for _ in range(5)), key=lambda x: x[0])
        shared = {format(S, '0%db' % m)[::-1]: k for S, k in b[1].items() if S & (S - 1)}
        dg = np.diag(Jof(m, b[1])).astype(int).tolist()
        diff = score_hp(m, n, Jof(m, b[1])) - mp.mpf(pv)
        print(m, n, 'path best %.10f' % pv, src, pp, '| search minus path %.3e' % float(diff),
              'shared', shared, 'deg', dg, 'search winner is itself a path from the root:', is_path(m, b[1]), flush=True)
