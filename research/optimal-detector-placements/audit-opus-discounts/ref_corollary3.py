# Corollary 3 straight from the model: P_D=1, individual detectors, every N>=2 incl N<M
from fractions import Fraction as F
from itertools import product
from math import comb
import random
def parts(n,k,cap=None):
    cap=n if cap is None else cap
    if n==0: yield (0,)*k;return
    if k==0: return
    for a in range(min(n,cap),0,-1):
        for r in parts(n-a,k-1,a): yield (a,)+r
def V(v,f,d):
    M=sum(v);t=F(0)
    for y in product(*[range(s+1) for s in v]):
        w=1
        for s,a in zip(v,y): w*=comb(s,a)
        A=sum(y);t+=w*max(f**(A-a)*(1-f)**(M-A-s+a)*d**a*(1-d)**(s-a) for s,a in zip(v,y))
    return t
def maj(a,b):
    s=t=0
    for x,y in zip(a,b):
        s+=x;t+=y
        if s<t: return False
    return True
fs=[F(i,23) for i in range(1,23)]+[F(1,500),F(499,500)];fs.sort();n=0
for M in range(1,8):
    for N in range(2,M+3):
        prev=None;P=list(parts(M,N))
        if N>5 and M>6: continue
        for f in fs:
            x=[V(v,f,F(1)) for v in P];m=max(x);o=[v for v,y in zip(P,x) if y==m]
            assert all(v[-1]==0 for v in o)
            if prev: assert all(maj(a,b) for a in o for b in prev)
            prev=o;n+=1
print("Corollary 3 model brute force",n,"ok")
