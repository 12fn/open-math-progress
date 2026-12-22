"""Reduced interior supports for bidegree (n1,n2), fixed margins, written from the
rectangle rule, for gfan's mixed volume (tropical homotopy).  Usage: n1 n2 [full]"""
import sys
from itertools import combinations
n1,n2=int(sys.argv[1]),int(sys.argv[2]); R,C=range(n1),range(n2)
full=len(sys.argv)>3
d=n1*n2 if full else (n1-1)*(n2-1)
def ex(I,J):
    if full: return [int(i in I and j in J) for i in R for j in C]
    return [((i in I)-((n1-1) in I))*((j in J)-((n2-1) in J)) for i in range(n1-1) for j in range(n2-1)]
names=list("abcdefghijklmnopqrstuvwxyzABCDEFGHIJ"[:d])   # single letters: gfan misparses x1,x10
def poly(a,b):
    T={tuple(ex(I,J)) for I in combinations(R,a) for J in combinations(C,b)}
    T.add((0,)*d)
    m=[max(0,-min(t[k] for t in T)) for k in range(d)]
    return "+".join("*".join(f"{x}^{e+s}" for x,e,s in zip(names,t,m) if e+s) or "1" for t in sorted(T))
rng=[(a,b) for a in range(1,n1+full) for b in range(1,n2+full)]
print("Q["+",".join(names)+"]\n{"+",\n".join(poly(a,b) for a,b in rng)+"}")
