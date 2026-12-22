"""Exact local inequality certificates, generated and verified in memory.
Run with python3 -B check_local.py. No libraries needed.
"""
from itertools import groupby, product
from fractions import Fraction
from math import lcm
from prices import lp

def check(types, counts, budget, limit, target):
    # LP proposes a packing, only the checked integer inequalities matter.
    solution = lp(types, counts, budget, limit)[2]
    items = [(u, Fraction(z).limit_denominator(10**6)) for u,z in solution if z > 0]
    den = lcm(*(z.denominator for u,z in items))
    used = [0]*len(types)
    earned = 0
    for u,z in items:
        assert len(u) == len(types)
        assert all(type(m) is int and 0<=m<=c for m,c in zip(u,counts))
        assert sum(m*x for m,x in zip(u,types)) > budget
        units = z.numerator*(den//z.denominator)
        assert units >= 0
        earned += units
        for j,m in enumerate(u):
            used[j] += m*units
    assert all(u <= c*den for u,c in zip(used,limit))
    return earned >= target*den

def visit(profile, left, minimum):
    if profile:
        yield profile
    for d in range(minimum,left):
        yield from visit(profile+(d,),left-1-d,d)

def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    total = normal = weaker = marked = 0
    for p in visit((), 38, 1):
        total += 1
        D,C=zip(*((d,len(list(g))) for d,g in groupby(p)))
        A = [max(4,d+2)*c for d,c in zip(D,C)]
        n = sum(p)+len(p)
        # A budget may always be rounded down to an attained subset sum.
        sums = {0}
        for d in p:
            sums |= {s+d for s in sums}
        for b in sorted(sums):
            goal = sum(p) - 2*b
            if n > 35:
                if goal <= 0: continue
                assert check(D,C,b,A,goal), (p,b)
                weaker += 1
            elif goal >= 0:
                normal += 1
                if check(D,C,b,A,goal+1): continue
                # In these exceptional rows check each choice of marked incidence.
                for j,d in enumerate(D):
                    pairs = [(d,1)] + [(x,c-(k==j)) for k,(x,c) in enumerate(zip(D,C))
                                       if c>(k==j)]
                    T,N = zip(*pairs)
                    limits = [max(4,x+2)*c for x,c in pairs]
                    limits[0] += 1
                    assert check(T,N,b,limits,goal+1), (p,b,d)
                    marked += 1
                print("used marked tests",p,b,flush=True)
    print("profiles",total,"rounded rows",normal,"marked reevaluations",marked,
          "unrounded extra rows",weaker)
if __name__=="__main__":
    main()
