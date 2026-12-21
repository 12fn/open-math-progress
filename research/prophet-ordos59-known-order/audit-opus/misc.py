import numpy as np
from scipy.stats import poisson, binom
rng=np.random.default_rng(0)
# (13): with x=r(v): y(x+q)-y(x)-x <= a, q=x/y'(x), and x+q<F
worst=-1
for _ in range(200000):
    F=rng.uniform(0.01,1); a=rng.uniform(1e-3,2); A=1/(4*a)+1/(2*F); x=rng.uniform(0,F*0.999999)
    y=lambda s: A*s*s/(1-s/F); yp=A*x*(2-x/F)/(1-x/F)**2
    q=x/yp if x>0 else 0
    assert x+q<F
    worst=max(worst,(y(x+q)-y(x)-x)-a)
print('(13) max excess (must be <=0):',worst)
# dF r <= 1 numerically
C=1.3; worst=-9
for _ in range(100000):
    F=rng.uniform(0.05,0.999); v=rng.uniform(1e-4,3)
    def r(F):
        a=C-F; A=1/(4*a)+1/(2*F)
        lo,hi=0,F
        for _ in range(80):
            m=(lo+hi)/2
            if A*m*m/(1-m/F)<v: lo=m
            else: hi=m
        return lo
    h=1e-6; worst=max(worst,(r(F+h)-r(F-h))/(2*h))
print('max d_F r (must be <=1):',worst)
# two-time witness at large k: exact expected reward vs eps0*k-1
for k in (100000, 400000, 2000000):
    e0=.45/np.sqrt(k); C0=1+e0; u=int(.19*k); w=5*u
    eh=lambda s: sum((n-k)*poisson.pmf(n,s) for n in range(k+1,k+50))  # negligible
    X=np.arange(max(0,u-8000),u+8000); px=poisson.pmf(X,u)
    first=np.sum(px[X<u]*(C0*(u-X[X<u])+e0*(k-u)-C0))
    # second: X>=u, Y=X+Z<=w, Z~Pois(w-u)
    Z=np.arange(max(0,w-u-20000),w-u+20000); pz=poisson.pmf(Z,w-u)
    cz=np.cumsum(pz)  # P(Z<=z)
    zsum=np.cumsum(pz*Z)
    sec=0.0
    for xi,pxi in zip(X[X>=u],px[X>=u]):
        lim=w-xi  # Z<=lim
        idx=np.searchsorted(Z,lim,side='right')-1
        if idx<0: continue
        P=cz[idx]; EZ=zsum[idx]
        sec+=pxi*((C0*(w-xi)+e0*(k-w)-C0)*P - C0*EZ)
    tot=first+sec
    print(k,'two-time reward',tot,' needed eps0*k-1 =',e0*k-1,' ok' if tot>e0*k-1 else ' FAIL', ' claimed bound .4612sqrt(k)-1.01=',.4612*np.sqrt(k)-1.01)
