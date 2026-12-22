"""Exact check of the example without zeros and ones of access.md. Standard library only."""
from fractions import Fraction as F
import itertools
P=F(99,100);d=F(1,100);e=F(9,10);a=F(1,4);b=F(53,250);r=P/2;z=1-a/r;h=a*z/(r*(1-a))
assert P*P*(1-a)*h==F(49,200) and 1-P*(1-z)==1-2*a
G=F(1,4)+e/4*(P*P*(1-a)*h)**2; low=P*(d+(F(4,5)-d)*G); cap=d+(F(4,5)-d)*(1-2*a)**2
print("independent, best over all access vectors:",cap,"< b =",b,"< correlated lower bound",low,float(low)); assert cap<b<low
def law(T,eps):
    L={}
    for u in itertools.product((0,1),repeat=2):
        w=(1+eps*(2*u[0]-1)*(2*u[1]-1))/4
        for lo,hi in ((F(0),d),(d,F(4,5)),(F(4,5),F(1))):
            s3=3 in T and hi<=(d if T&{1,2} else F(4,5))
            W=frozenset([i for i in(1,2) if i in T and u[i-1]]+([3] if s3 else []))
            L[W]=L.get(W,0)+w*(hi-lo)
    return L
mn=1
for T in [set(c) for k in range(1,4) for c in itertools.combinations((1,2,3),k)]:
    A,B=law(T,F(0)),law(T,e)
    for X in (A,B): assert sum(X.values())==1 and len(X)==2**len(T) and all(0<x<1 for x in X.values()); mn=min(mn,min(X.values()))
    for i in T: assert sum(w for W,w in A.items() if i in W)==sum(w for W,w in B.items() if i in W)
print("every cell of (1) strictly in (0,1), smallest",mn,"; all data (25) equal")
