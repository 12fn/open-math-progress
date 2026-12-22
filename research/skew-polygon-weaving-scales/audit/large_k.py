# how often do random small integer polygons have crossings that are not translated vertices for all large k?
import sys,os,random; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from brute import *; from fractions import Fraction as Fr
def bad_large(P,d):
    B=lattice_basis(d); n=len(P)
    def co(x):
        r=list(x); cs=[]
        for b in B:
            c=next(t for t,v in enumerate(b) if v); t=r[c]//b[c]; cs.append(t); r=[a-t*y for a,y in zip(r,b)]
        return cs
    D=[co(x) for x in d]
    for i in range(n):
        a,b=D[i],D[(i+1)%n]; N=gcd(*cr(a,b))//gcd(*b)   # d_i-components of G∩plane are (1/N)Z d_i
        if any(x%N for x in a): return i,N
    return None
random.seed(2)
for n in (4,5,6,7):
    tot=bad=0; ex=None
    while tot<3000:
        P=[(0,0,0)]+[tuple(random.randint(0,2) for _ in range(3)) for _ in range(n-1)]; a=analyse(P)
        if not a: continue
        tot+=1; r=bad_large(P,a[0]); bad+=bool(r)
    print('edges',n,'polygons',tot,'with non-vertex crossings for every large k',bad)
# direct check of the referee pentagon at k=5 (>M=4)
P=[(0,0,0),(0,2,1),(0,0,2),(1,0,0),(1,1,0)]; d,p,ms=analyse(P); print(ms,'k=5 brute formal violation:',brute(P,d,p,5,3))
