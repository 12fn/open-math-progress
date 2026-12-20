#!/usr/bin/env python3
"""Audit: brute force n_k from the definition, by real diagram multiplication.

Uniform block permutation on k: set partition of top {0..k-1} u bottom {k..2k-1}
with every block having equally many top and bottom points.
n_k = # subsets M of U_k with S_k <= M, M closed under product (identity is in S_k).
Since S_k M S_k = M, M is a union of S_k x S_k orbits; orbits found by BFS
(not assuming orbit = type). Closedness checked from orbit product sets computed
by real multiplication x * rho * y for orbit reps x, y and all rho in S_k.
Also returns, per orbit, its block-size type, so we can compare with the
join formula independently.
"""
import itertools, sys


def set_partitions(elems):
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def canon(blocks):
    return frozenset(frozenset(b) for b in blocks)


def all_ubp(k):
    out = set()
    top = list(range(k))
    for P in set_partitions(top):
        for Q in set_partitions(top):
            if sorted(map(len, P)) != sorted(map(len, Q)):
                continue
            for perm in itertools.permutations(range(len(Q))):
                if all(len(P[i]) == len(Q[perm[i]]) for i in range(len(P))):
                    out.add(canon([list(P[i]) + [k + j for j in Q[perm[i]]]
                                   for i in range(len(P))]))
    return out


def mul(x, y, k):
    # x on top of y: x bottom (k..2k-1) identified with y top (0..k-1).
    # vertices: x top 0..k-1, middle k..2k-1, y bottom 2k..3k-1.
    par = list(range(3 * k))

    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    def u(a, b):
        par[f(a)] = f(b)
    for b in x:
        b = list(b)
        for v in b[1:]:
            u(b[0], v)
    for b in y:
        b = [v + k for v in b]
        for v in b[1:]:
            u(b[0], v)
    comp = {}
    for v in list(range(k)) + list(range(2 * k, 3 * k)):
        comp.setdefault(f(v), []).append(v if v < k else v - k)
    return canon(comp.values())


def perm_elt(p, k):
    return canon([[i, k + p[i]] for i in range(k)])


def run(k):
    U = all_ubp(k)
    S = [perm_elt(p, k) for p in itertools.permutations(range(k))]
    gens = [perm_elt(tuple(range(i)) + (i + 1, i) + tuple(range(i + 2, k)), k)
            for i in range(k - 1)]
    orbit = {}
    reps = []
    for x in U:
        if x in orbit:
            continue
        o = len(reps)
        reps.append(x)
        orbit[x] = o
        stack = [x]
        while stack:
            z = stack.pop()
            for g in gens:
                for w in (mul(g, z, k), mul(z, g, k)):
                    if w not in orbit:
                        orbit[w] = o
                        stack.append(w)
    assert len(orbit) == len(U)
    m = len(reps)
    ident = orbit[perm_elt(tuple(range(k)), k)]
    prod = [[set() for _ in range(m)] for _ in range(m)]
    for a in range(m):
        for b in range(m):
            for s in S:
                prod[a][b].add(orbit[mul(mul(reps[a], s, k), reps[b], k)])
    typ = [tuple(sorted((len([v for v in blk if v < k]) for blk in r), reverse=True))
           for r in reps]
    others = [o for o in range(m) if o != ident]
    count = 0
    for mask in range(1 << len(others)):
        M = {ident} | {others[i] for i in range(len(others)) if mask >> i & 1}
        if all(prod[a][b] <= M for a in M for b in M):
            count += 1
    return len(U), m, count, typ, prod, ident


if __name__ == '__main__':
    import json
    res = {}
    for k in range(1, int(sys.argv[1]) + 1):
        nU, m, c, typ, prod, ident = run(k)
        print(f"k={k} |U_k|={nU} orbits={m} n_k={c}", flush=True)
        res[k] = {"types": typ, "ident": ident,
                  "prod": [[sorted(typ[t] for t in prod[a][b]) for b in range(m)]
                           for a in range(m)]}
    json.dump(res, open(sys.argv[2], 'w'))
