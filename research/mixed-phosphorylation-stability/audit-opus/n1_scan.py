"""Numerical: sign of l1 over the Hopf surface at the Table 1 rates, and at random/realistic rates."""
import numpy as np,sys; from kin import *; from scipy.optimize import brentq
T1=np.array([1,1,1,1,100,1,.9,3,1,100.])
kr=300/0.0727357077229511; ka=np.array([kr,1,.5,.1,7500,1,.5,101/6,1,100.])
print('check theorem A:',l1(ka,steady(ka,1,.01,.001)))
def surface(kr,n,rng,lo=-4,hi=4):
    out=[]
    for _ in range(n):
        q=10**rng.uniform(lo,hi); k=10**rng.uniform(lo,hi)
        fs=np.logspace(-6,4,60); g=[]
        def h(lf,q=q,k=k): return crit(kr,steady(kr,q,k,10**lf))
        lf=np.log10(fs); v=[h(a) for a in lf]
        for a,b,c,d in zip(lf,lf[1:],v,v[1:]):
            if c*d<0:
                r=brentq(h,a,b,xtol=1e-13); x=steady(kr,q,k,10**r)
                L,om,w=l1(kr,x)
                if om>0: out.append((L,om,q,k,10**r,*totals(x)))
    return np.array(out)
if __name__=='__main__':
    rng=np.random.default_rng(1)
    s=surface(T1,3000,rng); print('Table1: hopf points',len(s),'positive l1:',(s[:,0]>0).sum())
    o=s[np.argsort(-s[:,0])][:8]; np.set_printoptions(precision=5,linewidth=160); print(o); print(s[np.argsort(s[:,0])][:3])
