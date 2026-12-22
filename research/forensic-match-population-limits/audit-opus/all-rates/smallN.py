"""Second engine: N fixed and small, all monomials in the K_ij of the 2N labels, literal draws. Reaches larger L."""
import sys
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
import mpmath as mp
mp.mp.dps = 50
def engine(N, Lmax, mode):
    D = 2*N; pairs = list(combinations(range(D), 2)); pi = {p: i for i, p in enumerate(pairs)}
    perms = [tuple(pi[tuple(sorted((s[a], s[b])))] for a, b in pairs) for s in permutations(range(D))]
    cache = {}
    def can(e):
        if e not in cache:
            orb = {tuple(e[p[i]] for i in range(len(e))) for p in perms}; b = min(orb)
            for o in orb: cache[o] = b
        return cache[e]
    par = Counter(product(range(D), repeat=2)) if mode == 'U' else Counter((2*i, 2*i+1) for i in range(N))
    def comps(n, k):
        if k == 1: yield (n,); return
        for i in range(n+1):
            for t in comps(n-i, k-1): yield (i,)+t
    res = {}
    for L in range(1, Lmax+1): res[L] = sorted({can(e) for e in comps(L, len(pairs))})
    def polymul(a, b):
        o = Counter()
        for e, x in a.items():
            for f, y in b.items(): o[tuple(i+j for i, j in zip(e, f))] += x*y
        return o
    zero = (0,)*len(pairs)
    draws = Counter()
    for ps in product(list(par), repeat=D):
        # fixed gametes 0..D-1; linear forms for each pair
        fs = []
        for a, b in pairs:
            f = Counter()
            for i, j in product(ps[a], ps[b]):
                e = zero if i == j else tuple(int(q == tuple(sorted((i, j)))) for q in pairs)
                f[e] += 1
            fs.append(tuple(sorted(f.items())))
        draws[tuple(fs)] += 1
    tot = sum(draws.values())
    T = {}
    for L in res:
        for g in res[L]:
            T[g] = Counter()
    pw = {}
    def power(f, n):
        if n == 0: return Counter({zero: 1})
        if (f, n) not in pw: pw[f, n] = polymul(power(f, n-1), dict(f))
        return pw[f, n]
    for g in T:
        used = [i for i, n in enumerate(g) if n]
        proj = Counter()
        for fs, w in draws.items(): proj[tuple(fs[i] for i in used)] += w
        for fs, w in proj.items():
            p = Counter({zero: 1})
            for i, f in zip(used, fs): p = polymul(p, power(f, g[i]))
            for e, x in p.items(): T[g][can(e)] += w*x
        n = sum(g)
        T[g] = {h: Q(x, tot*4**n) for h, x in T[g].items()}
    return res, T, can, pairs, zero
def solve(res, T, r, L, zero, can):
    f = lambda q: mp.mpf(q.numerator)/q.denominator
    m = {zero: mp.mpf(1)}; out = {}
    for k in range(1, L+1):
        gs = res[k]; rk = r**k
        A = mp.matrix(len(gs)); b = mp.matrix(len(gs), 1)
        ix = {g: i for i, g in enumerate(gs)}
        for g in gs:
            A[ix[g], ix[g]] += 1
            for h, w in T[g].items():
                if h in ix: A[ix[g], ix[h]] -= rk*f(w)
                else: b[ix[g]] += rk*f(w)*m[h]
        s = mp.lu_solve(A, b); m.update({g: s[i] for g, i in ix.items()})
        out[k] = m[can((k,)+zero[1:])]
    return out
if __name__ == '__main__':
    N, L = int(sys.argv[1]), int(sys.argv[2])
    EU, EM = engine(N, L, 'U'), engine(N, L, 'M')
    mx = defaultdict(lambda: (0, 0))
    for u in [mp.mpf(10)**-9, mp.mpf(10)**-3]+[mp.mpf(i)/40 for i in range(1, 40)]+[1-mp.mpf(10)**-3, 1-mp.mpf(10)**-9]:
        r = (1-u)**2
        a, b = (solve(E[0], E[1], r, L, E[4], E[2]) for E in (EU, EM))
        for k in range(2, L+1):
            F = b[k]/a[k]; assert F < mp.mpf(2)**(k-1)
            mx[k] = max(mx[k], (F, u))
        if u == mp.mpf(20)/40: print('u=1/2', [mp.nstr(b[k]/a[k], 15) for k in range(1, L+1)])
    print('N', N, 'max F over u grid:', {k: (mp.nstr(v[0], 8), mp.nstr(v[1], 4)) for k, v in mx.items()})
