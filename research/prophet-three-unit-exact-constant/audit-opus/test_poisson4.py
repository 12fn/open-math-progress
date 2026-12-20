# audit2: Poisson-limit 4-level vertex family with a NON-rare top block, via eq (5); maximize (P-c*V)/V.
import math, numpy as np, mpmath as mm
mm.mp.dps=50
from scipy.optimize import minimize
C=mm.mpf('1.459352565957641558619765228405508214689')
def poi(m): m=mm.mpf(m); return [mm.exp(-m)*m**k/mm.factorial(k) for k in range(4)]
def tails(m):
    m=mm.mpf(m); e=mm.exp(-m)
    # P(N>=k) via tail series to avoid cancellation
    return [1-e if m>0.1 else sum(e*m**j/mm.factorial(j) for j in range(k,k+60)) for k in (1,)] + [sum(e*m**j/mm.factorial(j) for j in range(k,k+80)) for k in (2,3)]
def dP(m): p=poi(m); return 3*p[0]+2*p[1]+p[2]
def f(th):
    lam,x,y=np.exp(np.clip(th,-30,6))
    T1,T2,T3=tails(lam); q=T1; u=T2/q; w=T3/q
    X=poi(x); r=mm.exp(-y)
    z=(1-u)*X[0]; t=r*((u-w)*X[0]+(1-u)*X[1])
    V=3-2*z-t; P=3+(1-q)*(1+u+w)-z*dP(lam+x)-t*dP(lam+x+y)
    return float(-(P-C*V)/V)
best=(9,None)
for lam0 in np.linspace(-12,2,8):
  for x0 in np.linspace(-1,1,4):
    for y0 in np.linspace(-1,1,4):
      res=minimize(f,[lam0,x0,y0],method='Nelder-Mead',options={'fatol':1e-15,'xatol':1e-12,'maxiter':4000})
      if res.fun<best[0]: best=(res.fun,np.exp(res.x))
print('sup (P-c*V)/V over Poisson 4-level =', -best[0], 'at (lam0,x,y)=',best[1])
