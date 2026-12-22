"""Exact finite stress tests, separate from the proof.
Compute only the cyclic rule, then verify every one-change inequality.
The omitted expected reward r_0 per time step is common to all policies.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement as lists
from math import prod


def check(n, a, e, discounted, ratio, horizon):
    beta = e if discounted else F(1)
    k = a/2 if discounted else a
    c = k*ratio
    u = a*(1-e)
    s = u+e
    zero = F(0)
    one = F(1)
    def mix(x, uv):
        return uv[0]+x*(uv[1]-uv[0])

    @lru_cache(None)
    def val(t, P):
        if t == 0:
            good, bad = k, zero
        else:
            nxt = val(t-1, tuple(u+e*p for p in P))
            good = k*(1-e*beta)+beta*mix(s, nxt)
            bad = beta*mix(u, nxt)
        if P[-1] > 0:
            bad = max(bad, mix(P[-1],val(t,(zero,)+P[:-1]))-c)
        return bad,good

    grid = sorted(set((zero,one,a,u,s,F(1,3),F(3,4))))
    comparisons = 0
    for t in range(horizon+1):
        for P in lists(grid,n-1):
            v,g = val(t,P)
            if not 0 <= g-v <= k:
                raise ArithmeticError('vertical span')
            options = []
            for j,p in enumerate(P):
                others = P[:j]+P[j+1:]
                lose = mix(p,val(t,others+(one,)))
                paid = mix(p,val(t,(zero,)+others))-c
                if lose > g or paid > v:
                    raise ArithmeticError('impulse')
                options.append(paid)
                comparisons += 2
            if options != sorted(options):
                raise ArithmeticError('destination')
            if P[-1] == 1 and v != val(t,(zero,)+P[:-1])[1]-c:
                raise ArithmeticError('known good')
        for S in lists(grid,n-2):
            for state in (0,1):
                y = [val(t,tuple(sorted(S+(q,))))[state] for q in grid]
                slopes = [(z-w)/(b-a0) for w,z,a0,b in zip(y,y[1:],grid,grid[1:])]
                if not (zero <= min(slopes) and sorted(slopes)==slopes and max(slopes)<=k):
                    raise ArithmeticError('shape')
                if any(mix(q,(y[0]-c,y[-1]))>v for q,v in zip(grid,y)):
                    raise ArithmeticError('chord')
    val.cache_clear()
    return comparisons


def block_test():
    # Independent i.i.d. checks of the moment convention. Integrate the
    # exponential sojourns analytically and enumerate ideal success words.
    for a in (F(1,9), F(1,2), F(8,9)):
        b = 1-a
        for m in range(1,9):
            for j in (1,2):
                weights = (b, a*b/(b+j))
                total = sum(prod(weights[(mask>>i)&1] for i in range(m))
                            for mask in range(2**m))
                if total != (1-j*a/(b+j))**m:
                    raise ArithmeticError('window')
                if j == 1 and total != (2*b/(1+b))**m:
                    raise ArithmeticError('leading base')


if __name__ == '__main__':
    total = 0
    for n in (2,3,4,5):
        for args in ((F(1,2), F(1,3),False,F(1,4)),
                     (F(4,5), F(9,10),False,F(5,6)),
                     (F(1,7), F(2,5), True,F(1,19)),
                     (F(7,8), F(2,3), True,F(2,3))):
            total += check(n,*args,3)
    print('exact grid impulse comparisons',total)
    block_test()
    print('ideal moments checked')
