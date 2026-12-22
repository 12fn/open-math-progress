"""Exact (rational) ratio F for L<=5, any N, u; comparison with the paper's Table 4; intermediate proof bounds."""
import pickle, sys
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
from model import ev, graphs
T = pickle.load(open(sys.argv[1], 'rb'))
nv = lambda g: 1+max([b for a, b in g], default=-1)
@lru_cache(None)
def mats(mode, N):
    c = Q(1, 2*N)
    return {g: {h: ev(p, c) for h, p in o.items()} for g, o in T[mode].items() if nv(g) <= 2*N}
def solve(A, b):
    n = len(A); A = [r[:]+[x] for r, x in zip(A, b)]
    for i in range(n):
        p = next(j for j in range(i, n) if A[j][i]); A[i], A[p] = A[p], A[i]
        for j in range(i+1, n):
            if A[j][i]:
                f = A[j][i]/A[i][i]
                A[j] = [x-f*y if y else x for x, y in zip(A[j], A[i])]
    x = [Q(0)]*n
    for i in reversed(range(n)):
        x[i] = (A[i][n]-sum(A[i][j]*x[j] for j in range(i+1, n) if A[i][j]))/A[i][i]
    return x
def moments(mode, N, u, L, exact=True):
    r = (1-u)**2; M = mats(mode, N); m = {(): Q(1)}
    for k in range(1, L+1):
        gs = [g for g in graphs_(k) if g in M]
        rk = r**k
        A = [[(1 if g == h else 0)-rk*M[g].get(h, 0) for h in gs] for g in gs]
        b = [rk*sum(w*m[h] for h, w in M[g].items() if len(h) < k and w) for g in gs]
        if not exact:
            import mpmath as mp
            mp.mp.dps = 60
            f = lambda q: mp.mpf(q.numerator)/q.denominator if isinstance(q, Q) else mp.mpf(q)
            s = mp.lu_solve(mp.matrix([[f(x) for x in row] for row in A]), mp.matrix([f(x) for x in b])); s = list(s)
            m.update(zip(gs, s))
        else: m.update(zip(gs, solve(A, b)))
    return m
graphs_ = lru_cache(None)(graphs)
E_ = lambda L: ((0, 1),)*L
if __name__ == '__main__':
    print('Paper Table 4 (N=10000):  u, L, R^U, R^M, ratio')
    for u in (Q(1,10), Q(1,40), Q(1,100), Q(1,200), Q(1,1000), Q(1,10000)):
        U, M = moments('U', 10000, u, 4), moments('M', 10000, u, 4); h = U[E_(1)]; assert h == M[E_(1)]
        for L in (2, 3, 4): print(' ', float(u), L, '%.5g %.5g %.5g' % (U[E_(L)]/h**L, M[E_(L)]/h**L, M[E_(L)]/U[E_(L)]))
    worst = {}; n = 0; prev = {}
    Ns = [1, 2, 3, 4, 5, 6, 8, 10, 20, 50, 100, 1000, 10**4, 10**6, 10**9]
    us = [Q(1, 10**12), Q(1, 10**6), Q(1,1000), Q(1,100), Q(1,20), Q(1,10), Q(1,5), Q(3,10), Q(2,5), Q(1,2), Q(3,5), Q(7,10), Q(4,5), Q(9,10), Q(99,100), 1-Q(1,10**6), 1-Q(1,10**12)]
    for N in Ns:
        for u in us+[v for v in (Q(1, 10*N+1), Q(1, 4*N+1), Q(1, N+1), Q(10, 10+N)) if v not in us]:
            r = (1-u)**2; c = Q(1, 2*N); h = r*c/(1-r*(1-c)); x = r*c/(1-r)
            U, M = moments('U', N, u, 4), moments('M', N, u, 4)
            assert U[E_(1)] == M[E_(1)] == h and x == h/(1-h)
            for g, v in U.items(): assert v >= h**len(g)                                  # (5)
            for L in (2, 3, 4):
                F = M[E_(L)]/U[E_(L)]; n += 1
                assert F < 2**(L-1), (N, u, L)
                if u in us:
                    if (u, L) in prev: assert F > prev[u, L], ('monotone in N fails', N, u, L)
                    prev[u, L] = F
                gap = 1-F/2**(L-1); w = worst.get(L)
                if w is None or gap*N < w[0]: worst[L] = (gap*N, N, u)
                if N > 1:                                                                  # exact identity (3) and bounds (6),(9)
                    b = r**L/4**(L-1)
                    Uh = (4/r/(1-h))**L*U[E_(L)]; Mh = 2*(2/r/(1-h))**L*M[E_(L)]
                    lhsU = (1-(1-c)*b)*Uh-4*c*(1+x)**L; lhsM = (1-(1-2*c)*b)*Mh-4*c*(1+x)**L
                    su = sm = 0
                    for k in range(L+1):
                        y = 2**(L-k); t = comb(L, k)*x**(L-k)
                        su += t*(4**L-4 if k == 0 else 4*c*(y*y-1)+6*c*c*y*y*(2**k-2))
                        sm += t*(4*c*(y-1)+3*(y-2) if k == 0 else 4*c*(y-1) if k == 1 else Q(17,2)*c*(y-1)+3*y*c*c*(2**k-1-k+(6*r*r if k == 2 else 2**k-2-k)))
                    assert lhsU >= su > sm >= lhsM, (N, u, L)
    print(n, 'exact cases L=2,3,4: F<2^(L-1), (5), (3)+(6)+(9) all hold; F increasing in N on the grid')
    for L, (g, N, u) in worst.items(): print('  L', L, 'smallest N*(1-F/2^(L-1)) =', float(g), 'at N', N, 'u', float(u))
