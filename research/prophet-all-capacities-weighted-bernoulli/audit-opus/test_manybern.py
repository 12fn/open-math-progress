"""Formula over blocks that are sums of 8 free distinct Bernoullis + a Poisson: must not beat rho_k."""
import numpy as np
from scipy.optimize import minimize
from my_formula import ratio_operator, pois, binom, conv
RHO={2:0.62690128124715,3:0.68523537308737,4:0.72157438228418}
rng=np.random.default_rng(3)
for k in [2,3,4]:
    best=9
    for rs in range(6):
        dim=(k-1)*9
        def laws(th):
            out=[]
            for j in range(k-1):
                L=pois(float(np.exp(np.clip(th[9*j],-20,5))),k)
                for i in range(1,9): L=conv(L,binom(1,float(1/(1+np.exp(-np.clip(th[9*j+i],-40,40)))),k),k)
                out.append(L)
            return out
        f=lambda th: ratio_operator(laws(th),k)[0]
        th=rng.normal(-1,2,dim)
        for _ in range(3):
            r=minimize(f,th,method='Powell',options=dict(maxiter=30000,xtol=1e-10,ftol=1e-15)); th=r.x
        best=min(best,r.fun)
    print(f"k={k} many-Bernoulli formula min {best:.12f} rho {RHO[k]:.12f} diff {best-RHO[k]:.2e}",flush=True)
