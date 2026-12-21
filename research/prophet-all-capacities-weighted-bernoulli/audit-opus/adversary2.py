"""Fix probabilities (near-extremal pattern, perturbed), optimize ALL prices freely
(and then all params). Worst order = ascending sort (verified exactly in test_bruteforce)."""
import numpy as np, sys
from scipy.optimize import minimize
from my_dp import online, prophet_layer
from extremal import build, MU, RHO
k=int(sys.argv[1]); rng=np.random.default_rng(100+k)
def ratio(w,p):
    offs=sorted(zip(w.tolist(),p.tolist())); P=prophet_layer(offs,k)
    return online(offs,k)/P
overall=9
for trial in range(8):
    n=[6,10,16,24][trial%4]; J=[20,50,100,200][trial%4]
    offs,_,_,_=build(k,[(n,m/n) for m in MU[k]],J)
    w0=np.array([o[0] for o in offs]); p=np.array([o[1] for o in offs])
    if trial>=4:  # perturb probabilities heavily
        p=np.clip(p*np.exp(rng.normal(0,0.7,len(p))),1e-6,1.0)
        p[:k]=1.0
    th=np.log(w0)*(1+0.05*rng.normal(size=len(w0)))
    f=lambda th: ratio(np.exp(np.clip(th,-30,30)),p)
    for it in range(3):
        r=minimize(f,th,method='Powell',options=dict(maxiter=40000,xtol=1e-10,ftol=1e-14)); th=r.x
    # then free probabilities too
    g=lambda z: ratio(np.exp(np.clip(z[:len(p)],-30,30)),1/(1+np.exp(-np.clip(z[len(p):],-40,40))))
    z=np.concatenate([th,np.log(np.clip(p,1e-12,1-1e-12)/np.clip(1-p,1e-12,1))])
    r2=minimize(g,z,method='Powell',options=dict(maxiter=40000,xtol=1e-10,ftol=1e-14))
    overall=min(overall,r.fun,r2.fun)
    flag = "BELOW!!" if min(r.fun,r2.fun)<RHO[k]-1e-10 else ""
    print(f"k={k} trial={trial} len={len(p)} start={f(np.log(w0)):.8f} prices-only={r.fun:.10f} all-free={r2.fun:.10f} rho={RHO[k]:.10f} {flag}",flush=True)
print("overall min",overall,"rho",RHO[k])
