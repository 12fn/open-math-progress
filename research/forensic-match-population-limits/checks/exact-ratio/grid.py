"""Exact values of F = P_M/P_U on a grid. Standard library only.

These are samples, not a proof. Each value is an exact fraction. The program
checks F < bound and that F increases with N at each mutation probability u.
"""
from charges import closure, solve
from fractions import Fraction as Fr

RATES = [Fr(1, 10**9), Fr(1, 10**4), Fr(1, 100), Fr(1, 10), Fr(1, 2), Fr(9, 10), 1-Fr(1, 10**6)]
CASES = [(2, 1, (1, 2, 3, 5, 20, 1000, 10**4, 10**8)),
         (3, 1, (1, 2, 3, 5, 20, 1000, 10**4, 10**8)),
         (4, 1, (1, 2, 3, 10**4)),
         (2, 2, (2, 3, 4, 10, 10**4, 10**8))]
if __name__ == '__main__':
    for L, p, sizes in CASES:
        TM, TU = closure(L, p, 'M'), closure(L, p, 'U'); bound = 2**(p*(L-1)); k = 0
        for u in RATES:
            old = None
            for N in sizes:
                F = solve(TM, L, p, 'M', N, 1-u)/solve(TU, L, p, 'U', N, 1-u); k += 1
                assert F < bound and (old is None or F > old), (L, p, N, u)
                old = F
        print(f"{'genotypes' if p == 2 else 'haplotypes'} L={L}: {len(TM)} and {len(TU)} states, "
              f"{k} exact values, all below {bound} and increasing in N", flush=True)
    T = {s: closure(2, 2, s) for s in 'MU'}
    F = solve(T['M'], 2, 2, 'M', 10**4, Fr(99, 100))/solve(T['U'], 2, 2, 'U', 10**4, Fr(99, 100))
    print('genotypes L=2, N=10000, u=0.01: F =', round(float(F), 5), '(the 2007 paper prints 2.840)')
