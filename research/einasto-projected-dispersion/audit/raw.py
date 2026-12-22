# Raw definition check: m(r) by quadrature, p(r) by quadrature of rho*m/s^2, then line-of-sight averages; no use of the reduction.
import numpy as np
from scipy.integrate import quad


from numpy.polynomial.legendre import leggauss
xg,wg=leggauss(60)
def S_raw(n,R):
    rmax=60.0**n*1.0
    # log-spaced panels for r; build p by cumulative Gauss on panels
    m=lambda r: r**3*np.sum(wg/2*n*((1+xg)/2)**(3*n-1)*np.exp(-r**(1/n)*(1+xg)/2)) if n>=1/3 and r**(1/n)<1e-9 else quad(lambda s:s*s*np.exp(-s**(1/n)),0,r,epsabs=0,epsrel=1e-12,limit=300)[0]
    p=lambda r: quad(lambda v:np.exp(v)*np.exp(-np.exp(v/n))*m(np.exp(v))/np.exp(2*v),np.log(r),np.log(rmax),epsabs=0,epsrel=1e-10,limit=300)[0]
    zm=np.sqrt(max(rmax**2-R*R,0)); V=np.log(zm)
    A=quad(lambda v:np.exp(v)*p(np.sqrt(R*R+np.exp(2*v))),V-26,V-1e-12,epsabs=0,epsrel=1e-8,limit=100)[0]
    B=quad(lambda v:np.exp(v)*np.exp(-(R*R+np.exp(2*v))**(.5/n)),V-26,V,epsabs=0,epsrel=1e-10,limit=200)[0]
    return A/B
for n in ('0.4','0.6','0.65','1','2'):
    for R in (1e-2,0.3,1.0,2.0):
        a=S_raw(float(n),R); print(n,R,repr(float(a)),flush=True)
