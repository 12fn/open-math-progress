# Same enumeration, no inversion of R: E = largest root of det(N'(I x R)N - lam M'M)=0, N = within-block contrasts, M = treatment map.
import numpy as np
from gls import designs,rho,toep,Evals
from scipy.optimize import minimize
def setup(Ds,b,k):
    H=np.linalg.svd(np.ones((1,k)))[2][1:].T; v=b*(k-1)+1; inv=[]
    for D in Ds:
        M=np.zeros((v,b*(k-1)))
        for p in range(b):
            for i in range(k): M[D[p][i],p*(k-1):(p+1)*(k-1)]+=H[i]
        q,r=np.linalg.qr(M); inv.append(np.linalg.inv(r))
    return H,np.array(inv)
def E(R,H,inv,b): J=np.kron(np.eye(b),H.T@R@H); return np.linalg.eigvalsh(np.swapaxes(inv,1,2)@J@inv)[:,-1]
def central(Ds,k):
    m={(k-1)//2,k//2}; o=[]
    for D in Ds:
        c=set(D[0]).intersection(*D[1:]); o.append(len(c)==1 and all(d.index(next(iter(c))) in m for d in D))
    return np.array(o)
if __name__=="__main__":
    tot=0
    for b,k,N in [(2,3,3000),(2,4,3000),(2,5,3000),(2,6,2000),(2,7,2000),(2,8,1000),(2,9,800),(2,10,500),(3,3,2000),(3,4,1500),(3,5,500),(3,6,150),(4,3,300),(4,4,12),(5,3,4)]:
        Ds=list(designs(b,k)); H,inv=setup(Ds,b,k); c=central(Ds,k); w=9; sp=0; ag=0
        for n in range(N):
            r=rho(k,n); R=toep(r); e=E(R,H,inv,b); m=e[c].max(); w=min(w,(e[~c].min()-m)/m); sp=max(sp,np.ptp(e[c])/m); tot+=len(Ds)
            if np.linalg.eigvalsh(R)[0]>1e-3 and n<200: ag=max(ag,abs(e/Evals(Ds,b,k,R)-1).max())
        print(f"b={b} k={k} designs={len(Ds)} trials={N} worst_rel_margin={w:.1e} central_spread={sp:.1e} GLS_agreement={ag:.1e}",flush=True)
    print("design-correlation comparisons",tot)
    # uniqueness probe: every step rho_h - rho_{h+1} at least 0.02 of the total drop; minimise gap to best noncentral design, b=2
    rng=np.random.default_rng(3)
    for k in (3,4,5,6,7):
        Ds=list(designs(2,k)); H,inv=setup(Ds,2,k); c=central(Ds,k); best=(9,)
        def f(x):
            g=np.cumsum(x[1:]**2+.02*(1e-9+(x[1:]**2).sum())); G=toep(np.r_[0,g]); g=g+max(0,np.linalg.eigvalsh(H.T@G@H)[-1])+1e-6*g[-1]
            e=E(-toep(np.r_[0,g/g[-1]]),H,inv,2); j=np.where(~c)[0][e[~c].argmin()]; return (e[j]-e[c].max())/e[c].max()
        for t in range(40):
            r=minimize(f,rng.random(k)**rng.integers(1,6)+1e-3,method='Nelder-Mead',options=dict(maxiter=1500)); best=min(best,(r.fun,))
        print("strict steps, k",k,"smallest relative gap found",f"{best[0]:.2e}",flush=True)
