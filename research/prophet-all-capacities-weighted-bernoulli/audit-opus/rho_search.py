import numpy as np, sys
from scipy.optimize import minimize, minimize_scalar
from my_formula import *

def sig(x): return 1/(1+np.exp(-x))

def laws_from(theta, k, ns):
    laws=[]; i=0
    for j in range(k-1):
        L = pois(float(np.exp(theta[i])), k); i+=1
        for n in ns[j]:
            L = conv(L, binom(n, float(sig(theta[i])), k), k); i+=1
        laws.append(L)
    return laws

def search(k, ns, restarts, rng):
    dim = (k-1) + sum(len(x) for x in ns)
    best=(9,None)
    for _ in range(restarts):
        x0 = rng.normal(0,1.5,dim)
        f = lambda th: ratio_operator(laws_from(th,k,ns),k)[0]
        r = minimize(f, x0, method='Nelder-Mead', options=dict(maxiter=6000, xatol=1e-12, fatol=1e-15))
        r = minimize(f, r.x, method='Nelder-Mead', options=dict(maxiter=6000, xatol=1e-13, fatol=1e-16))
        if r.fun < best[0]: best=(r.fun, r.x)
    return best

rng=np.random.default_rng(7)
# k=1
print("k=1", ratio_operator([],1)[0])
# k=2 analytic Poisson
f=lambda mu: ratio_operator([pois(mu,2)],2)[0]
r=minimize_scalar(f,bounds=(1e-6,20),method='bounded',options=dict(xatol=1e-12))
print("k=2 pure Poisson", r.fun, "mu", r.x)
for k in [2,3,4,5]:
    resP = search(k, [[]]*(k-1), 12, rng)
    print(f"k={k} one Poisson per block: {resP[0]:.14f}  mus={np.exp(resP[1])}", flush=True)
    rng2 = np.random.default_rng(k)
    bestM = 9
    for trial in range(6 if k<5 else 3):
        ns = [list(rng2.integers(1,6,size=2)) for _ in range(k-1)]
        res = search(k, ns, 4, rng2)
        bestM=min(bestM,res[0])
    print(f"k={k} Poisson+2 binomials per block best: {bestM:.14f}", flush=True)
