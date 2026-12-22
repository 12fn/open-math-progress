# Adversarial search on min_s (L_s-L_c)/L_c (exact reduction), over admissible rho, plus pointwise test of (5)-(8).
import numpy as np
from scipy.optimize import minimize
from gls import rho,toep
rng=np.random.default_rng(7)
def L(r,s):
    k=len(r);R=toep(r); G=R-R[:,[s]]-R[[s],:]+1; G=np.delete(np.delete(G,s,0),s,1); return np.linalg.eigvalsh(G)[-1]
def param(x):
    # any admissible rho: increments x^2, minimal nugget, then scale
    k=len(x); g=np.cumsum(x[:-1]**2)+0.; g=g if len(g)==k-1 else g
    G=toep(np.r_[0,g]); H=np.linalg.svd(np.ones((1,k)))[2][1:]
    g=g+max(0,np.linalg.eigvalsh(H@G@H.T)[-1])+1e-7+0*x[-1]
    return g/g[-1]
def Lg(g,s): # scale-free: covariance of differences depends only on d
    d=np.r_[0,g]; k=len(d); D=toep(d); G=D[:,[s]]+D[[s],:]-D; G=np.delete(np.delete(G,s,0),s,1); return np.linalg.eigvalsh(G)[-1]
for k in [4,5,6,7,8,10,12,15]:
    c=(k-1)//2; best=9; mono=9
    for tr in range(60 if k<10 else 25):
        x0=rng.random(k)**rng.integers(1,8)*(rng.random(k)<.7)+1e-2
        s=int(rng.integers(0,c)) if c>0 else 0
        f=lambda x:(lambda g:(Lg(g,s)-Lg(g,c))/Lg(g,c) - 0)(param(x))
        r=minimize(f,x0,method='Nelder-Mead',options=dict(maxiter=60*k,xatol=1e-9,fatol=1e-13))
        best=min(best,r.fun)
        g=param(r.x); v=[Lg(g,u) for u in range(c+1)]; mono=min(mono,min((v[i]-v[i+1])/v[-1] for i in range(c)))
    print(f"k={k} optimised min (L_s-L_c)/L_c = {best:.2e}; min consecutive step of (9) at optima = {mono:.2e}",flush=True)
# pointwise test
wq=wf=wsgn=wfold=wab=9.;negB=0
for n in range(40000):
    k=int(rng.integers(3,13)); r=rho(k,n); R=toep(r); u=int(rng.integers(0,(k-1)//2+1)); s=int(rng.integers(0,u+1))
    z=rng.normal(size=k)*rng.random(k)**rng.integers(0,4); z[u]-=z.sum(); Q=lambda y:y@R@y
    for a in range(1,k):
        for b in range(a,k-a):
            A=1-r[a]-r[b]+r[b-a]; B=1-r[a]-r[b]+r[a+b]; wab=min(wab,A-abs(B)); negB+=B<-1e-9
    w=z.copy()
    for a in range(1,u+1):
        p,q=abs(z[u+a]+z[u-a])/2,abs(z[u+a]-z[u-a])/2; w[u+a],w[u-a]=p+q,p-q
    w[2*u+1:]=abs(w[2*u+1:]); w[u]=0; w[u]=-w.sum()
    F=lambda y,s:y@y-y[s]**2
    wfold=min(wfold,(Q(w)-Q(z))/(z@z)); wsgn=min(wsgn,w[u+1:].min()/abs(z).max(),-w[u]/abs(z).max()); assert abs(F(w,u)-F(z,u))<1e-9*(z@z)
    y=w.copy(); M=s+u
    for i in range((M+1)//2): y[i],y[M-i]=min(w[i],w[M-i]),max(w[i],w[M-i])
    wq=min(wq,(Q(y)-Q(w))/(w@w)); wf=min(wf,(F(w,u)-F(y,s))/(w@w))
print(f"pointwise 40000: min A-|B|={wab:.1e} (pairs with B<0: {negB}); fold gain={wfold:.1e}; signs={wsgn:.1e}; sort gain={wq:.1e}; F drop={wf:.1e}")
