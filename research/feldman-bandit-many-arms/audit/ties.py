"""Program of the AI referee. Added for this page: the refusal of python -O and the last line.
When P(i good)=P(k good) under prior (P) but p_i>p_k: is playing k as good? Also: does P(good) order agree with p order?"""
import sys
if sys.flags.optimize: sys.exit("refuses to run under python -O")
import random
from fractions import Fraction as Q
from itertools import product
random.seed(3)
def V(W,F,G,phi,u,n,m):
    if n==0: return sum(W.values())*phi[u],None
    U=[sum(V({S:w*(F if S>>i&1 else G)[x] for S,w in W.items()},F,G,phi,u+x,n-1,m)[0] for x in (0,1)) for i in range(m)]
    return max(U),U
ties=rev=strictbad=0
for t in range(4000):
    m=random.randint(2,4);n=random.randint(1,3);d=random.randint(2,6);a=random.randint(1,d);b=random.randint(0,a)
    c=[random.choice([0,0,1,2]) for _ in range(m+1)];q=4;p=[random.randint(0,q) for _ in range(m)]
    W={}
    for S in range(1<<m):
        w=c[bin(S).count('1')]
        for j in range(m): w*=p[j] if S>>j&1 else q-p[j]
        if w: W[S]=w
    if not W: continue
    phi=[int(u>=random.randint(1,n)) if 0 else 0 for u in range(n+1)];k=random.randint(1,n);phi=[int(u>=k) for u in range(n+1)]
    P=[sum(w for S,w in W.items() if S>>j&1) for j in range(m)]
    v,U=V(W,(d-a,a),(d-b,b),phi,0,n,m)
    for i,j in product(range(m),repeat=2):
        if p[i]>p[j]:
            if P[i]<P[j]: rev+=1
            if P[i]==P[j]:
                ties+=1
                if U[i]!=U[j]: strictbad+=1
print('order reversed',rev,'| equal P(good) with different p:',ties,', of these with different play values:',strictbad)
assert (rev,ties,strictbad)==(0,1732,0)
