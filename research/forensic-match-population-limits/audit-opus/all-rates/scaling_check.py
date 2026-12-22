"""scaling.md: inequality (1), (2) and thresholds against exact values; actual size of N(F-1)."""
import sys, pickle
from fractions import Fraction as Q
from math import comb
from ratio import moments, E_
import geno
G = pickle.load(open(sys.argv[2], 'rb')); G1 = {m: geno.closure(list(geno.target(1)), m, 2) for m in 'UM'}
def vals(m, L, N, u):
    if m == 2:
        a, b = moments('U', N, u, L), moments('M', N, u, L); return a[E_(1)], a[E_(L)], b[E_(L)]
    return geno.prob(G1['U'], geno.target(1), N, u), geno.prob(G['U'], geno.target(L), N, u), geno.prob(G['M'], geno.target(L), N, u)
def eps(m, L, D): return Q(8, D)*comb(m, 2)*comb(L, 2)*(m+m*m*(m-1))
n = 0
for m, Ls in ((2, (2, 3, 4)), (4, (2,))):
    for L in Ls:
        for N in (2, 3, 10, 100, 10**4, 10**6, 10**9):
            for u in (Q(1,100), Q(1,2), Q(9,10), Q(1, 4*N), Q(1, N), Q(1, 40*N)):
                D = 2*N; q = 1-u; p, a, b = vals(m, L, N, u); B = 1/(1+D*(q**-m-1)); e = eps(m, L, D); th = 4*N*u
                assert p >= B**(m-1) and abs(a-p**L) <= e and abs(b-p**L) <= e
                w = 1/(1+m*th)**((m-1)*L)
                if D >= m*th and e <= w/2: assert abs(b/a-1) <= 4*e/w; n += 1
print('(1) holds in all cases; (2) checked where its two conditions hold:', n, 'cases')
print('type L theta | N(F-1) at N=1e4,1e6,1e8 | bound (2)*N | least N allowed by (2)')
for m, L in ((2,2),(2,3),(2,4),(4,2)):
    for th in (Q(1,10), Q(1), Q(4), Q(40)):
        r = []
        for N in (10**4, 10**6, 10**8):
            p, a, b = vals(m, L, N, th/(4*N)); r.append(float(N*(b/a-1)))
        w = 1/(1+m*th)**((m-1)*L); e1 = eps(m, L, 1)
        print(' ', {2:'hap',4:'geno'}[m], L, float(th), ['%.4f' % x for x in r], '%.3g' % float(2*e1/w), '%.3g' % float(max(m*th, 2*e1/w)/2))
