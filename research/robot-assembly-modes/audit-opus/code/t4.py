"""Paper Tables 1-3: independent recomputation; real-count scan in r_n."""
from hc import *
from fractions import Fraction as Fr
T={3:([(0,0),(1,0),(-.775,.889)],[2.031,1.890,1.385],[1.087,1.449,2.204]),
4:([(0,0),(1,0),(1.017,-.998),(2.071,-1.056)],[2.196,1.952,1.703,2.186],[1.373,1.606,1.881,2.2]),
5:([(0,0),(1,0),(-1.101,-.0284),(-1.399,-2.088),(-2.201,-.442)],[1.888,2.221,2.131,2.099,1.946],[1.714,2.211,2.049,1.857,2.186])}
def real(sol,C,r):
    k=0
    for z in sol: k+=max(abs(abs(z[i])**2/r[i].real-1) for i in range(len(r)))<1e-6
    return k
for n,(pts,d,l) in T.items():
    C=[(complex(x,y),complex(x,-y)) for x,y in pts];r=[x*x+0j for x in d];t=[x*x+0j for x in l]
    R=solve(n,cyc(n),C,r,t,seed=2)
    print('paper table',n,'torus',R['distinct'],'real',real(R['sols'],C,r),'distinct s',nsep(R['sols'],C,r),flush=True)
    if n==5: continue
    seen=[]
    for q in np.linspace(0,1,400 if n==3 else 700):
        rr=list(r); rr[-1]=(r[-1].real**.5*(1+q*(3.2 if n==3 else 2.6)))**2+0j
        S=solve(n,cyc(n),C,rr,t,seed=2)
        k=real(S['sols'],C,rr) if S['distinct']==2**(n+1)-4 else None
        if k is not None and (not seen or seen[-1]!=k): seen.append(k)
    print('scan of last spoke',n,seen,'set',sorted(set(seen)),flush=True)
