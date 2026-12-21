# Local dimension of the maximum set for the continuous rows, by PCA of nearby maximizers
import numpy as np
from scipy.optimize import minimize
from indep import beta, negabs2, grad
rng=np.random.default_rng(5)
for N in [3,6,301,831,1647,15,60,105,857,1632]:
    b=beta(N); pts=[]
    for _ in range(600):
        r=minimize(negabs2,rng.uniform(-np.pi,np.pi,4),args=(b,),jac=grad,method='BFGS',options={'gtol':1e-13}); pts.append((-r.fun,r.x))
    M=max(v for v,_ in pts); X=np.array([np.mod(x+np.pi,2*np.pi)-np.pi for v,x in pts if v>M-1e-10])
    dims=[]
    for x in X[:40]:
        d=np.angle(np.exp(1j*(X-x))); nb=d[np.linalg.norm(d,axis=1)<0.15]
        if len(nb)<8: continue
        sv=np.linalg.svd(nb-nb.mean(0),compute_uv=False); dims.append(int(np.sum(sv>0.05*sv[0])))
    print(N,'M^2=%.10f'%M,'pts',len(X),'local PCA dims',sorted(set(dims)))
