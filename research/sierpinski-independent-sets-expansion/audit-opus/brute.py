# Independent check: build SG_d(m) geometrically, count independent sets by brute force,
# and compare to an exact stage recursion over all labelled junction graphs on N vertices.
import sys, itertools
from functools import lru_cache
from fractions import Fraction
sys.setrecursionlimit(100000)

def gasket(d, m):
    N = d + 1
    S = 2 ** m
    base = [tuple(S if i == j else 0 for i in range(N)) for j in range(N)]
    simp = [base]
    for _ in range(m):
        new = []
        for vs in simp:
            for i in range(N):
                new.append([tuple((a + b) // 2 for a, b in zip(vs[i], vs[j])) for j in range(N)])
        simp = new
    verts = sorted({v for vs in simp for v in vs})
    idx = {v: k for k, v in enumerate(verts)}
    adj = [set() for _ in verts]
    for vs in simp:
        for a, b in itertools.combinations(vs, 2):
            adj[idx[a]].add(idx[b]); adj[idx[b]].add(idx[a])
    return verts, adj

def count_is(adj):
    n = len(adj)
    nb = [0] * n
    for i in range(n):
        for j in adj[i]:
            nb[i] |= 1 << j
    memo = {}
    def f(mask):
        if mask == 0:
            return 1
        if mask in memo:
            return memo[mask]
        # component split
        low = mask & -mask
        comp = low; frontier = low
        while frontier:
            v = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            add = nb[v] & mask & ~comp
            comp |= add; frontier |= add
        if comp != mask:
            r = f(comp) * f(mask & ~comp)
        else:
            # branch on max degree vertex
            best, bd = -1, -1
            mm = mask
            while mm:
                v = (mm & -mm).bit_length() - 1; mm &= mm - 1
                dg = bin(nb[v] & mask).count('1')
                if dg > bd: best, bd = v, dg
            v = best
            r = f(mask & ~(1 << v)) + f(mask & ~(1 << v) & ~nb[v])
        memo[mask] = r
        return r
    return f((1 << n) - 1)

def graph_degree_table(N):
    edges = list(itertools.combinations(range(N), 2))
    tab = {}
    for bits in range(1 << len(edges)):
        deg = [0] * N
        b = bits; e = 0
        while b:
            if b & 1:
                i, j = edges[e]; deg[i] += 1; deg[j] += 1
            b >>= 1; e += 1
        t = tuple(deg)
        tab[t] = tab.get(t, 0) + 1
    return tab

def stage_counts(N, mmax, tab):
    # a[k] = # independent sets of SG(m) with a SPECIFIED k-set of corners occupied, others empty
    a = [1, 1] + [0] * (N - 1)
    out = [a]
    for _ in range(mmax):
        b = []
        for k in range(N + 1):
            s = 0
            for deg, c in tab.items():
                p = c
                for i in range(N):
                    x = deg[i] + (1 if i < k else 0)
                    if x > N: p = 0; break
                    p *= a[x]
                    if p == 0: break
                s += p
            b.append(s)
        a = b; out.append(a)
    return out

def total(N, a):
    from math import comb
    return sum(comb(N, k) * a[k] for k in range(N + 1))

if __name__ == '__main__':
    for d, mm in [(2, 3), (3, 2), (4, 2)]:
        N = d + 1
        tab = graph_degree_table(N)
        st = stage_counts(N, mm, tab)
        for m in range(0, mm + 1):
            verts, adj = gasket(d, m)
            bf = count_is(adj)
            rc = total(N, st[m])
            print(f"d={d} m={m} V={len(verts)} (formula {(N**(m+1)+N)//2}) brute={bf} recursion={rc} {'OK' if bf==rc else 'MISMATCH'}")
