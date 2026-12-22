# Referee: numpy double code. Trapezoid rule in v (integrand analytic in a strip, so spectrally accurate).
import numpy as np
from scipy.optimize import brentq
from scipy.special import gamma
hs=0.1
class Lens:
    def __init__(s,n,k0):
        s.p=n-1.0; s.k0=k0; s.A=k0*gamma(s.p)/np.sqrt(np.pi)
    def grid(s,r):
        V=np.log(2/r) if r<1 else 1.0
        V=max(V,1)+42/min(s.p,20)+3
        v=np.arange(0,V+hs,hs); w=np.full(v.size,hs); w[0]/=2
        return v,w,r*np.cosh(v)
    def kK(s,r):
        p=s.p; v,w,u=s.grid(r)
        k=np.dot(w,np.exp(-p*np.log1p(u)))
        G=np.empty_like(u); m=u<0.05
        t=u[m]; ser=np.zeros_like(t); c=1.0; pw=np.ones_like(t)
        for j in range(16):
            ser+=c*pw*2/(j+2); c*=-(p+j)/(j+1); pw=pw*t
        G[m]=ser; t=u[~m]; l=np.log1p(t)
        a=l if abs(p-2)<1e-12 else np.expm1((2-p)*l)/(2-p)
        G[~m]=2/t**2*(a-np.expm1((1-p)*l)/(1-p))
        return s.A*k,s.A*np.dot(w,G)
    def D(s,r):
        v,w,u=s.grid(r); return s.A*s.p*np.dot(w,u*np.exp(-(s.p+1)*np.log1p(u)))
    def f(s,r): return r*(1-s.kK(r)[1])
    def g(s,r): k,K=s.kK(r); return 1+K-2*k
    def br(s,h,a,b): return np.exp(brentq(lambda t:h(np.exp(t)),np.log(a),np.log(b),xtol=1e-15,rtol=1e-15,maxiter=300))
    def setup(s):
        s.R=s.br(lambda r:s.kK(r)[1]-1,np.exp(-3/s.A-5),np.pi*s.A*1.01)
        s.c=s.br(s.g,s.R*np.exp(-3/s.A-8),s.R); s.Y=-s.f(s.c)
        s.G=2*(1-s.kK(s.R)[0]); s.V=4*(s.G-s.D(s.R))/s.G**3; return s
    def imgs(s,y):
        u=s.br(lambda r:s.f(r)-y,s.R,s.R+(y+np.pi*s.A)*2)
        v=s.br(lambda r:s.f(r)+y,s.c,s.R)
        lo=s.c
        while -s.f(lo)>y: lo/=10
        return u,v,s.br(lambda r:s.f(r)+y,lo,s.c)
    def I(s,y):
        u,v,w=s.imgs(y); return (u/s.g(u)-v/s.g(v)-w/s.g(w))/y
    def central(s,w): k,K=s.kK(w); return 1/((K-1)*(2*k-K-1)), w*(K-1)
    def spread(s,N=60):   # inf/sup over y/Y in (0,1), limits included
        from scipy.optimize import minimize_scalar
        fr=np.concatenate([10.0**np.linspace(-6,-1.5,14),np.linspace(0.05,.98,N),[.99,.999,.9999,.99999]])
        I=np.array([s.I(q*s.Y) if q>3e-5 else s.V+s.cen(q*s.Y) for q in fr])
        i=I.argmax(); M=I[i]; q=fr[i]
        if 0<i<len(fr)-1:
            o=minimize_scalar(lambda q:-s.I(q*s.Y),bounds=(fr[i-1],fr[i+1]),method='bounded',options=dict(xatol=1e-7)) if q>1e-4 else None
            if o is not None: M=-o.fun;q=o.x
        m=min(s.V,I.min()); return m,M,q,I.mean() if N==0 else np.trapezoid(I[14:],fr[14:])/(fr[-1]-fr[14]),I[-1]
    def cen(s,y):
        lo=s.c
        while -s.f(lo)>y: lo/=10
        return s.central(s.br(lambda r:s.f(r)+y,lo,s.c))[0]
