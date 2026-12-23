# referee: a counterexample for EVERY n>=10: replace the inner point 9 by a tiny flat chain of k+1 points (k<=s), one new star colour each
import math, itertools
from seg_check import *
from fractions import Fraction
mn=min(min(sum(o(P0[9],q,p)>0 for p in P0[:9] if p!=q),sum(o(P0[9],q,p)<0 for p in P0[:9] if p!=q)) for q in P0[:9])
print("min number of hull points strictly on a side of a line 9-q:",mn)
def ext(s,k):
    P,C,A=build(s) if s>4 else (list(P0),[sorted(c) for c in cl],list(ap))
    # halving direction through 9: smaller side is the concave side
    p9=P[9]; oth=[q for i,q in enumerate(P) if i!=9]
    best=None
    for v in oth:
        for eps in (1,-1):
            dx,dy=v[0]-p9[0],v[1]-p9[1]
            # rotate slightly
            dd=(dx*10**9-eps*dy,dy*10**9+eps*dx); q=(p9[0]+dd[0],p9[1]+dd[1])
            L=sum(o(p9,q,p)>0 for p in oth)
            if L<=len(oth)-L and (best is None or L>best[0]): best=(L,dd)
    L,dd=best; nd=math.isqrt(dd[0]**2+dd[1]**2); 
    SC=10**24; P=[(x*SC,y*SC) for x,y in P]; c=P[9]
    ux,uy=dd[0]*10**6//nd,dd[1]*10**6//nd   # length 1e6 along the line; left normal (-uy,ux) points to the small side
    M=len(P)
    for t in range(1,k+1):
        h=Fraction(t*t,10**5)
        P.append((c[0]+t*ux*10**6+int(-uy*10**6*h)+t**3%5, c[1]+t*uy*10**6+int(ux*10**6*h)+t**3%7))
    C=[list(x) for x in C]
    for t in range(k): C.append([(a,M+t) for a in range(M+t)])
    return P,[sorted(x) for x in C],L
bad=0
for s in range(4,9):
    for k in range(0,s+1):
        P,C,L=ext(s,k); n=len(P); m=maxconvex(P); g=genpos(P); v=valid(P,C); pr=n-s_of(m)
        print("n",n,"s",s,"k",k,"small side",L,"genpos",g,"valid",v,"colours",len(C),"m",m,"predicted",pr,"REFUTES" if g and v and len(C)<pr else "no",flush=True)
