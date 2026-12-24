"""Program of the AI referee. Added for this page: the refusal of python -O and the last line.
Three arms, arbitrary weights on all 8 sets of good arms, win/lose, goal k: smallest n where the likeliest arm is not optimal."""
import sys
if sys.flags.optimize: sys.exit("refuses to run under python -O")
import random
random.seed(8)
def V(W,F,G,phi,u,n,m):
    if n==0: return sum(W.values())*phi[u],None
    U=[sum(V({S:w*(F if S>>i&1 else G)[x] for S,w in W.items()},F,G,phi,u+x,n-1,m)[0] for x in (0,1)) for i in range(m)]
    return max(U),U
for n in (2,3):
    N=bad=0;ex=None
    for t in range(20000 if n==2 else 6000):
        d=random.randint(2,6);a=random.randint(1,d);b=random.randint(0,a-1);W={S:random.choice([0,random.randint(1,6)]) for S in range(8)}
        P=[sum(w for S,w in W.items() if S>>j&1) for j in range(3)];k=random.randint(1,n);phi=[int(u>=k) for u in range(n+1)]
        v,U=V(W,(d-a,a),(d-b,b),phi,0,n,3);N+=1
        if any(P[i]==max(P) and U[i]<v for i in range(3)):
            bad+=1;z=(d+sum(W.values()),d,a,b,k,W,P,U);ex=z if ex is None or z[0]<ex[0] else ex
    print('n',n,'cases',N,'bad',bad,'smallest (size,d,a,b,k,W,P,U)',ex)
    assert (n,N,bad) in ((2,20000,125),(3,6000,17))
