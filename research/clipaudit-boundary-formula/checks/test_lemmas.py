"""Exact exhaustive tests of Theorems A, B and the steps of Theorem C for n<=16, from the definition: all arrangements are listed (rule "at least")."""
import sys
from fractions import Fraction as Fr
from math import comb
from itertools import combinations
if not __debug__: sys.exit("run without -O")
def dist(A,D):
    """list of (max over t of sign*S^2/t as Fraction)  for every arrangement; negative or zero maxima give 0"""
    n=A+D; out={}
    for c in combinations(range(n),A):
        c=set(c); s=0; m=Fr(0)
        for t in range(1,n+1):
            s+=1 if t-1 in c else -1
            if s>0: m=max(m,Fr(s*s,t))
        out[m]=out.get(m,0)+1
    return out
R={}
for n in range(1,17):
    for A in range(0,n+1):
        if abs(2*A-n)<=2: R[n,2*A-n]=(dist(A,n-A),comb(n,A))
def risk(n,x,b2): d,N=R[n,x]; return Fr(sum(v for k,v in d.items() if k>=b2),N)
at=sorted({k for d,_ in R.values() for k in d}); k=0
low={0:None,1:None}
for b2 in at+[x+Fr(1,10**6) for x in at]:
    if b2<1: continue
    for n in range(2,15,2): assert risk(n,0,b2)<=risk(n+2,0,b2); k+=1
    if b2>2:
        for n in range(1,14,2): assert risk(n,1,b2)<=risk(n+2,1,b2); k+=1
    for n in range(1,16,2): assert risk(n,-1,b2)<=risk(n+1,0,b2) and risk(n,-1,b2)<=risk(n,1,b2); k+=1
    for n in range(2,15,2): assert risk(n,0,b2)<=risk(n+1,1,b2) and risk(n,-2,b2)<=risk(n,0,b2); k+=1
print('monotonicity assertions',k,'ok'); print('odd, b=sqrt2:',[str(risk(n,1,Fr(2))) for n in range(3,16,2)])
assert k==1287 and [str(risk(n,1,Fr(2))) for n in range(3,16,2)]==['1/3','3/10','2/7','37/126','145/462','183/572','2107/6435']; print('ALL OK')
