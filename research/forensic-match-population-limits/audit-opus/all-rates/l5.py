"""L=5 with 60-digit arithmetic: paper's Table 4 five-locus column and a scan."""
import sys, mpmath as mp
from fractions import Fraction as Q
from ratio import moments, E_
print('N=10000 L=5')
for u in (Q(1,10), Q(1,40), Q(1,100), Q(1,200), Q(1,1000), Q(1,10000)):
    U, M = moments('U', 10000, u, 5, False), moments('M', 10000, u, 5, False); h = U[E_(1)]
    print(' ', float(u), mp.nstr(U[E_(5)]/h**5, 6), mp.nstr(M[E_(5)]/h**5, 6), mp.nstr(M[E_(5)]/U[E_(5)], 6))
n = 0; best = 0; prev = {}
for N in (1, 2, 3, 4, 5, 7, 10, 30, 100, 1000, 10**5, 10**8):
    for u in (Q(1,10**9), Q(1,10**4), Q(1,100), Q(1,20), Q(1,5), Q(1,2), Q(4,5), Q(99,100), 1-Q(1,10**9)):
        F = moments('M', N, u, 5, False)[E_(5)]/moments('U', N, u, 5, False)[E_(5)]
        assert F < 16; n += 1; best = max(best, F)
        assert u not in prev or F > prev[u]-mp.mpf(10)**-45, (N, u); prev[u] = F
print(n, 'cases, F<16 and nondecreasing in N on the grid, max F', mp.nstr(best, 12))
