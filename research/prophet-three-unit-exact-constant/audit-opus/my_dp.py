# Independent exact recomputation of V (backward-induction DP) and P (E top-3)
from fractions import Fraction as F
import sys
D=2048; n=2356; m=2758; J=10**6
p=F(1,D); s=1-p
A=1-s**n
B=A-F(n,D)*s**(n+m-1)
assert 0<B<A<1
# instance as a list of (value, prob) in arrival order
inst=[(B,F(1))]*3+[(A,p)]*m+[(F(1),p)]*n+[(F(J),F(1,J))]
K=3
# backward induction: W[r] = optimal expected future sum with r slots left
W=[F(0)]*(K+1)
for (x,q) in reversed(inst):
    new=[F(0)]*(K+1)
    for r in range(K+1):
        rej=W[r]
        acc=x+W[r-1] if r>0 else None
        best=max(rej,acc) if r>0 else rej
        new[r]=q*best+(1-q)*rej
    W=new
V=W[K]
# P via sequential capped-count distributions per value level (layer cake)
# Values sorted: J > 1 > A > B > 0. top3 = sum over levels of (gap)*min(3, #values >= level)
# Do explicit joint DP over capped counts of each type instead: state = sorted top-3 list
from collections import defaultdict
dist={(): F(1)}
for (x,q) in inst:
    nd=defaultdict(F)
    for st,pr in dist.items():
        if q!=1: nd[st]+=pr*(1-q)
        t=tuple(sorted(st+(x,),reverse=True)[:3])
        nd[t]+=pr*q
    dist=nd
P=sum(pr*sum(st) for st,pr in dist.items())
r=V/P
print("states",len(dist))
print("V  =",float(V)); print("P  =",float(P))
from decimal import Decimal,getcontext
getcontext().prec=40
print("V/P=",Decimal(r.numerator)/Decimal(r.denominator))
print("bracket:", F('0.6852488491048')<r<F('0.6852488491049'))
print("closed-form V=1+A+B:", V==1+A+B)
