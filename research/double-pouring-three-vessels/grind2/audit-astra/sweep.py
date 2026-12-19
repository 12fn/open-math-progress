"""Additional searches near both ends of the band and across all phases."""
from random import Random
from math import gcd
from collections import Counter
from sys import argv
from large import safe
from phases import inputs,hand4,cases4,cases8
rng=Random(31897)
def check(a):
    scale=4*a
    counts=Counter()
    tab=inputs(a) if a!=2 else {}
    start={2:12,4:30,8:35}[a]
    for M in range(start,21 if a==2 else start+4):
        U=2**M
        u=M%4
        lo=5*U//scale+1
        hi=28*U//(5*scale)
        if a==2:
            exceptional={5*U+8,11*U//2+8} if u%2 else ({21*U//4+8} if u==0 else set())
            points=range(lo,hi+1,2)
        else:
            cases=(cases4+hand4 if a==4 else cases8)
            exceptional={A*U//(a*a)+B for A,B,r in cases if r==u}
            points=set(range(lo,lo+8192,2))|set(range(hi-(1-hi%2),hi-8192,-2))
            points.update(rng.randrange(lo,hi+1,2) for _ in range(2048))
            points.update(n//scale for n in exceptional)
        for q in points:
            if q%5==0:continue
            n=q*scale
            assert q%2 and n>5*U and 5*n<28*U
            choices=tab[q%(5*a),u] if a!=2 else [[0,3,-9,-1,-3][q%5]]
            ok=False
            for h in choices:
                b,r=divmod(12*q+h,5)
                assert not r and b%2
                ok|=safe(M,n,a,b)
                counts['triples']+=1
            if not ok:
                assert n in exceptional,(M,n)
                counts['allowed exceptions encountered']+=1
            counts['sums']+=1
        print('a',a,'M',M,'cumulative',dict(counts),flush=True)
if __name__=='__main__':
    check(int(argv[1]))
