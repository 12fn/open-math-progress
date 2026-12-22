"""beta=1/2: re-derive B, the correction and the forced loss of section 12 by scipy quadrature in (t,u,r), and by simulation."""
import numpy as np
from scipy import integrate as I, special as sp
P=lambda z:np.exp(-np.pi*z*z/4)
T=lambda z:sp.erfc(np.sqrt(np.pi)*z/2)
l=lambda z:sp.hyperu(1,1,z)   # e^z E1(z)
# levy: sum of jumps of duration s is s^2 * L, density of Y/x with w=(1-t)u : w/(2 r^1.5) P(w/sqrt r)
fw=lambda r,w: w/(2*r**1.5)*P(w/np.sqrt(r))
B=sum(I.quad(lambda w:l(w)*T(w),a,b,epsabs=1e-13)[0] for a,b in ((0,.01),(.01,1),(1,5),(5,12)))
def q(r,w):  # chance that a later jump exceeds x, given Y=r x, 1<r<2: intensity of relative jumps v: (w/2)v^-1.5
    a=np.sqrt(r-1)
    # substitute r-v=y^2-type singularity is harmless (P kills it)
    # v=1+(r-1)(1-s); y=(r-1)s; the kernel is flat-zero at y=0; log grid in y
    f=lambda e:(lambda y:w/2*(r-y)**-1.5*fw(y,w)*y)(np.exp(e))
    hi=np.log(r-1); lo=min(np.log(np.pi*w*w/4/600),hi-40)
    pts=np.linspace(max(lo,hi-40),hi,2001)
    return I.simpson(f(pts),x=pts)/fw(r,w)
def qf(r,w):
    a=np.sqrt(r-1);z=w/np.sqrt(r);return z*a*P(z/a)+(1-np.pi*z*z/2)*T(z/a)
gx,gw=np.polynomial.legendre.leggauss(40)
cor=los=dq=0
for lo,hi in ((1,1.05),(1.05,1.3),(1.3,2)):
  for a,ga in zip(gx,gw):
    r=(hi-lo)/2*a+(hi+lo)/2
    for wl,wh in ((0,.3),(.3,1.5),(1.5,8)):
      for b,gb in zip(gx[::1],gw):
        w=(wh-wl)/2*b+(wh+wl)/2
        d=ga*gb*(hi-lo)/2*(wh-wl)/2*l(w)*fw(r,w); qq=q(r,w); dq=max(dq,abs(qq-qf(r,w)))
        cor+=d*max(0,1-2*qq); los+=d*min(qq,1-qq)
print("max |q quadrature - closed form|",dq)
print("B",B,"corr",cor,"loss",los,"lower",B+cor,"upper",1-los)
# simulation of the Poisson game: marks up to K; x=u^-2; tiny rest replaced by its mean
g=np.random.default_rng(3);K=400;R=200000;win=0;safe=0
for _ in range(R):
    n=g.poisson(K);u=np.sort(g.random(n)*K);t=g.random(n);x=u**-2.
    o=np.argsort(t);x=x[o];t=t[o];tail=(1/K)*(1-t)      # mean of sum over marks>K in remaining time: (1-t)*int_K u^-2 = (1-t)/K
    later=np.cumsum(x[::-1])[::-1]-x+tail
    rec=x>=np.maximum.accumulate(x)
    s=np.nonzero(rec&(later<x))[0]
    safe+=len(s)>0
    c=np.nonzero(rec&(later<2*x))[0]
    if len(c):
        i=c[0]
        if later[i]>=x[i]:
            r=later[i]/x[i]; w=(1-t[i])*x[i]**-.5; a=np.sqrt(r-1); z=w/np.sqrt(r)
            qq=z*a*P(z/a)+(1-np.pi*z*z/2)*T(z/a)
            if qq>=.5: i=c[1] if len(c)>1 else -1
        win+= i>=0 and x[i]==x.max()
print("MC B",safe/R,"MC lower policy",win/R,"+-",(.25/R)**.5)
