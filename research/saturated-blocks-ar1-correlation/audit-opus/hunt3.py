"""Directed hunt where the paper's argument is unavailable: centre maximiser has mixed free signs."""
import numpy as np,time,sys
from hunt import Ls,subadd
from hunt2lib import rand_rho
from scipy.linalg import toeplitz
from scipy.optimize import minimize
rng=np.random.default_rng(11);T=float(sys.argv[1])
def mixed(R,c):
    k=len(R);i=[t for t in range(k) if t!=c]
    G=R[np.ix_(i,i)]-R[i,c][:,None]-R[c,i][None,:]+R[c,c];w,V=np.linalg.eigh(G);v=V[:,-1]*np.sign(V[:,-1][np.argmax(abs(V[:,-1]))])
    return -v.min()                                # >0 : mixed sign
def obj(x):
    r=np.r_[1,x]
    viol=max(0,-x.min())+max(0,np.diff(r).max())
    R=toeplitz(r);l=np.linalg.eigvalsh(R)[0]
    if viol>0 or l<1e-9: return 5+viol+max(0,-l)
    c=(len(r)-1)//2;m=mixed(R,c)
    if m<.02: return 2+(.02-m)
    L=Ls(R);return L[:c].min()/L[c]-1
for k in [4,5,6,7,8,9,10,12,14,17,20]:
    t0=time.time();n=0;best=(9,None);valid=0
    while time.time()-t0<T:
        n+=1;r=rand_rho(k,rng);f=obj(r[1:])
        if f<2: valid+=1
        if f<best[0]: best=(f,r)
        if f<2 and (rng.random()<.1 or f<best[0]*1.5):
            m=minimize(obj,r[1:],method='Nelder-Mead',options=dict(maxiter=500,xatol=1e-9,fatol=1e-12))
            if m.fun<best[0]: best=(m.fun,np.r_[1,m.x])
    print(f"k={k} starts={n} mixed-sign admissible={valid} min margin L_s/L_c-1={best[0]:.4e} rho={np.round(best[1],5).tolist()} subadditive={subadd(best[1])}",flush=True)
