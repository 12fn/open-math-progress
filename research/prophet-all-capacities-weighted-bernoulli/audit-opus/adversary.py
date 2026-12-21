import numpy as np, sys
from scipy.optimize import minimize
from my_dp import online, prophet_layer
RHO={2:0.62690128124715,3:0.68523537308737,4:0.72157438228418}
def unpack(th,n):
    w=np.exp(np.clip(th[:n],-30,30)); p=1/(1+np.exp(-np.clip(th[n:],-40,40)))
    return sorted(zip(w.tolist(),p.tolist()))
def f(th,n,k):
    offs=unpack(th,n); P=prophet_layer(offs,k)
    return online(offs,k)/P if P>0 else 9
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
for k in [2,3,4]:
    for n in [3,5,8,12,20,30]:
        best=9
        for rs in range(6 if n<20 else 3):
            if rs%2==0:
                th=np.concatenate([rng.normal(0,2,n),rng.normal(0,2,n)])
            else: # structured: jackpot + sure offers + small-p blocks
                w=np.concatenate([[8+rng.normal()], rng.normal(-0.3,0.3,n-1)])
                lp=np.concatenate([[-8], rng.normal(-2,1,n-1)])
                lp[1:1+min(k,n-1)]=6
                th=np.concatenate([w,lp])
            for it in range(3):
                r=minimize(f,th,args=(n,k),method='Powell',options=dict(maxiter=20000,xtol=1e-9,ftol=1e-13))
                r=minimize(f,r.x,args=(n,k),method='Nelder-Mead',options=dict(maxiter=20000,xatol=1e-10,fatol=1e-14))
                th=r.x
            best=min(best,r.fun)
            if r.fun < RHO[k]-1e-10: print("BELOW!!",k,n,r.fun,unpack(r.x,n),flush=True)
        print(f"k={k} n={n} adversarial min V/P={best:.10f} rho={RHO[k]:.10f} gap={best-RHO[k]:.2e}",flush=True)
