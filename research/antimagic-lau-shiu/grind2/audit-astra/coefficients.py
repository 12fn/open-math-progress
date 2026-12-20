"""Check the inclusion-exclusion on the small appendix graph at a=2,m=2.
A five-edge copy gives one term per ordered choice from S, allowing repeats.
Compute all three-colour contributions and one four-colour palette.
"""
from itertools import product, permutations
from collections import defaultdict,Counter
from graph import ROOT

def zeta(values):
    f=[values[i] for i in range(1024)]
    for i in range(10):
        bit=1<<i
        for j in range(1024):
            if j&bit:f[j]+=f[j-bit]
    return sum((-1)**mask.bit_count()*t*t for mask,t in enumerate(f))

def colors(p,a,b,c,d):
    u=p+a+c
    v=p+b+d
    x=a+b
    y=c+d
    if u<v and u not in (x,y) and v not in (x,y):
        return frozenset([u,v,x,y])

def check():
    universe=range(1,11)
    target=frozenset([11,13,17,19])
    tri=defaultdict(Counter)
    quad=Counter()
    for row in product(universe,repeat=5):
        B=colors(*row)
        if not B:continue
        mask=sum(1<<(x-1) for x in set(row))
        if len(B)==3:tri[B][mask]+=1
        if B<=target:quad[mask]+=1
    assert all(zeta(C)==0 for C in tri.values())
    Z=zeta(quad)
    direct=0
    for assignment in permutations(universe):
        A=colors(*assignment[:5])
        if A and A<=target:
            B=colors(*assignment[5:])
            direct+=int(bool(B) and B<=target)
    assert Z==direct and Z>0
    print('Three-colour contributions zero for',len(tri),'nonempty single-copy palettes')
    print('Four-colour count at',sorted(target),'by inclusion-exclusion and literal enumeration',Z)
if __name__=='__main__':check()
