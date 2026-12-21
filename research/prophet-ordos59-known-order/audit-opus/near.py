"""Start at the near-extremal Bernoulli block array (Poisson means from the root's deadlines),
then (a) evaluate, (b) inject multi-atom perturbations, (c) locally optimise ALL row coordinates."""
import sys, numpy as np
from scipy.optimize import minimize
from lemmas import root, setup, vs
from rows import block_start, evaluate, to_x, obj, RHO, qmat
k=int(sys.argv[1]); n=int(sys.argv[2]); seed=int(sys.argv[3])
C=root(k); t,F,d=setup(k); v=vs(k,C,0.0,t,F,d); a=C-F
theta={m: t[np.argmax(v[m-1]<=a)] for m in range(1,k)}
x=[0]+[theta[k-j] for j in range(1,k)]
means=[x[j]-x[j-1] for j in range(1,k)]
print('k',k,'deadlines',theta,'block means',means, flush=True)
q=block_start(k,n,means); R=q.shape[0]
x0=to_x(q,k); base=obj(x0,R,k); print('block array R',R,'A/D',base,'rho',RHO[k],'gap',base-RHO[k],flush=True)
rng=np.random.default_rng(seed); best=base
for trial in range(int(sys.argv[4])):
    xs=x0+rng.normal(0,[0.0,0.3,1.0,2.0][trial%4],x0.shape)
    res=minimize(obj,xs,args=(R,k),method='L-BFGS-B',options={'maxiter':int(sys.argv[5])})
    qq=qmat(1/(1+np.exp(-res.x.reshape(R,k-1))),k)
    atoms=((np.diff(qq,axis=1)>1e-4).sum(1)>=3).sum()
    best=min(best,res.fun)
    print(f'trial {trial} -> {res.fun:.12f} gap {res.fun-RHO[k]:+.3e} (vs block {res.fun-base:+.3e}) multiatom rows {atoms}',flush=True)
print('BEST',best,'gap to rho',best-RHO[k])
