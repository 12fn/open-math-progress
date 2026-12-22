"""HiGHS, separate formulation: explicit pairwise/clique rows, exact minimum with first level s, last <= s+3."""
import sys,time,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csr_matrix
from bounds import two
def opt(N,s,a_first=1,tl=600):
    # variables: every word of lengths s..s+3 (last level included explicitly, restricted to nothing)
    off={};n=0
    for l in range(s,s+4): off[l]=n; n+=2**l
    T=s+3; rows=[];cols=[];r=0; seen=set()
    for p in range(2**T):
        for i in range(T):
            q=p^(1<<i)
            if q<p: continue
            S=frozenset(off[l]+(z>>(T-l)) for l in range(s,T+1) for z in (p,q))
            if S in seen: continue
            seen.add(S)
            for c in S: rows.append(r);cols.append(c)
            r+=1
    A=csr_matrix((np.ones(len(rows)),(rows,cols)),shape=(r,n))
    cost=np.concatenate([np.full(2**l,l) for l in range(s,T+1)])
    lb=np.zeros(n);ub=np.ones(n); lb[0]=1   # 0^s is a symbol (translation symmetry, first level is s)
    res=milp(cost,constraints=[LinearConstraint(A,-np.inf,1),LinearConstraint(np.ones((1,n)),N,N)],bounds=Bounds(lb,ub),integrality=np.ones(n),options=dict(time_limit=tl))
    return res.status,res.fun,res.mip_dual_bound
if __name__=='__main__':
    lo,hi,s=map(int,sys.argv[1:4])
    for N in range(lo,hi+1):
        t=time.time(); print(N,'s',s,'two',two(N)[0],'highs (status, value, bound)',opt(N,s),round(time.time()-t,1),flush=True)
