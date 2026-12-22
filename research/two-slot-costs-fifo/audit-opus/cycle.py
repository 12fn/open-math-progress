"""Exact minimum (online cost)/(offline cost) over cycles in the missing-page game = exact
optimal ratio against the missing-page adversary on 3 pages. Cancels cycles until none is better."""
import sys
from fractions import Fraction as F
import numpy as np
from game import build
def solve(w,R):
    L,E=build(3,w,False); N=len(L); E=E[np.lexsort((E[:,2],E[:,0]))]
    dst=E[:,3].reshape(N,2); co=E[:,4].reshape(N,2); of=E[:,5].reshape(N,2)
    best=None
    while True:
        P,Q=R.numerator,R.denominator; wt=Q*co-P*of
        d=np.zeros(N,dtype=np.int64); found=None
        for it in range(1,8*N+50):
            x=wt+d[dst]; a=x.argmin(1); nd=np.minimum(d,x.min(1))
            if (nd==d).all(): break
            ch=nd<d; d=nd
            if it==1: pol=a.copy()
            else: pol[ch]=a[ch]
            if it%25==0 or it>=N:
                # cycles of the policy graph
                col=np.zeros(N,int)
                for s in range(N):
                    path=[];u=s
                    while col[u]==0: col[u]=s+1; path.append(u); u=dst[u,pol[u]]
                    if col[u]==s+1 and u in path:
                        cyc=path[path.index(u):]
                        A=sum(int(co[v,pol[v]]) for v in cyc); O=sum(int(of[v,pol[v]]) for v in cyc)
                        if O>0 and F(A,O)<R and (found is None or F(A,O)<found[0]): found=(F(A,O),''.join('cE'[pol[v]] for v in cyc),A,O)
                if found: break
        else: raise RuntimeError
        if not found: return R,best,N
        R=found[0]; best=found
if __name__=='__main__':
    for s in sys.argv[1:]:
        w=F(s); R,b,N=solve(w,3*(1+w)/4+1)
        # R optimal: Bellman-Ford converged at R, so no cycle has a smaller ratio
        m=b[1]; print(f"w={s} states={N} value={R} ={float(R):.6f} FIFO={float(3*(1+w)/4):.6f} five={float(1+2*w/3):.6f} slope at 3={float((R-3)/(w-3)) if w!=3 else 0:.4f} word={m} on={F(b[2],w.denominator)} off={F(b[3],w.denominator)}",flush=True)
