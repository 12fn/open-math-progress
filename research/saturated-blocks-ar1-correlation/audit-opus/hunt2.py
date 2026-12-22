import numpy as np,time,sys
from hunt import Ls,subadd
from scipy.linalg import toeplitz
from scipy.optimize import minimize
rng=np.random.default_rng(7);k0,k1,T=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
def dec(x):                                        # nonneg increments summing to <=1
    w=x**2; w=w/w.sum(); return np.r_[1,1-np.cumsum(w[:-1])]   # last weight = rho_{k-1}
def obj(x):
    r=dec(x);R=toeplitz(r);l=np.linalg.eigvalsh(R)[0]
    if l<1e-7: return 1+abs(l)*10
    L=Ls(R);k=len(r);c=(k-1)//2
    o=[L[s] for s in range(c)]
    return min(o)/L[c]-1
for k in range(k0,k1+1):
    t0=time.time();best=(9,None);n=nout=pd=0
    while time.time()-t0<T:
        mode=rng.integers(4)
        x=rng.normal(size=k) if mode==0 else rng.random(k)**rng.choice([1,3,8]) if mode==1 else np.sqrt(np.arange(1,k+1)**rng.uniform(-1,3)*rng.random(k)) if mode==2 else rng.normal(size=k)*(rng.random(k)<.4)
        if not x.any(): continue
        n+=1;f=obj(x)
        if f>=1: continue
        pd+=1; nout+=not subadd(dec(x))
        if f<best[0]: best=(f,dec(x))
        if rng.random()<.15 or f<.01:
            m=minimize(obj,x,method='Nelder-Mead',options=dict(maxiter=400,xatol=1e-9,fatol=1e-13))
            if m.fun<best[0]: best=(m.fun,dec(m.x))
    print(k,"starts",n,"PD",pd,"nonsubadditive",nout,"min(L_s/L_c-1)=%.3e"%best[0],np.round(best[1],8).tolist(),"subadd",subadd(best[1]),"mineig %.2e"%np.linalg.eigvalsh(toeplitz(best[1]))[0],flush=True)
