"""Theorem 5 at EVERY viable food level: float search (argument 'search'), then an interval proof for one example (mpmath.iv), then LP patterns with a finite age limit."""
import sys,os
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from iv_checks import iv,I,H,integ,lo,hi
def margin_float(k,phi,m,r,f):
    mu=m/f; am=-np.log(1-mu)/k; y=np.linspace(0,mu,4001); w=(1-y)**(1/k-1)/k; T=lambda g:np.trapezoid(g,y); B=1/(r*f**4)
    if r*f**4*np.exp(-am)>1+phi: return -9
    xx=(T(y**3*w)+B)/(T(y**2*w)+B)
    return T(np.clip(y-xx,0,None)*y*y*w)-xx*B*(1/mu-1) if xx<mu else -9
def rho(k,m,r,f):
    mu=m/f; y=1-(1-mu)*np.linspace(1,0,4001)**k; b=(1-y)**(1/k); return r*f**4*np.trapezoid(y**3,-b)
if len(sys.argv)>1:
    g=np.random.default_rng(1); hit=0
    for t in range(20000):
        k=np.exp(g.uniform(-1.6,1.2)); phi=np.exp(g.uniform(0,3)); h=np.exp(g.uniform(-5,0)); f1=1/(1+h); m=f1*g.uniform(.3,.9); R=np.exp(g.uniform(.1,3)); r=R/rho(k,m,1.,f1)
        fs=[f for f in np.linspace(m+1e-3,f1,40) if rho(k,m,r,f)>=1]
        if len(fs)>3 and min(margin_float(k,phi,m,r,f) for f in fs)>0: hit+=1; hit<8 and print("k=%.3f phi=%.2f m=%.3f r=%.4g h=%.3g R1=%.2f"%(k,phi,m,r,h,R),min(margin_float(k,phi,m,r,f) for f in fs))
    print("examples where Theorem 5 applies at every viable food level:",hit,"of 20000"); sys.exit()
# k=1/2 : e^{-a}da = 2(1-y)dy, all integrals are polynomials in y=x/f
phi,m,r,h=I(10),I('0.7'),I(150),I('0.05'); P=lambda n,a,b:2*((b**(n+1)-a**(n+1))/(n+1)-(b**(n+2)-a**(n+2))/(n+2))
f1=1/(1+h); ff=hi(f1); st=1e-3; n=0; least=9
assert hi(r*f1**4*(1-m/f1)**2)<=11                       # hypothesis r f^4 e^{-a_m}<=1+phi ; the left side increases with f
while True:
    fp=I(ff)
    if hi(r*fp**4*P(3,m/fp,I(1)))<1: break               # no viable stock here or below
    F=H(ff-st,ff); mu=m/F; B=1/(r*F**4); J=P(3,I(0),mu)+B; E=P(2,I(0),mu)+B; xx=J/E
    v=lo((P(3,xx,mu)-xx*P(2,xx,mu))-xx*B*(1/mu-1)); n+=1; assert n<200000
    if hi(xx)<lo(mu) and v>0: least=min(least,v); ff-=st; st=min(1e-3,st*1.5)
    else: st/=2; assert st>1e-9,(ff,v)
print("k=.5 phi=10 m=.7 r=150 h=.05: Theorem 5 holds for every f in [%.5f, f1]; cells %d; least margin %.3g"%(ff,n,least))
from check_lp import lp
best=(0,)
for A in(6.,9.):
    for f in np.linspace(ff+.002,lo(f1)-.002,14):
        try: q,p,sw=lp(.5,10.,.7,0.,150*f,f,A=A,n=1500)
        except AssertionError as e: print("no stock at f=%.4f A=%g"%(f,A)); continue
        if p!='0101':
            q0=q; q,p2,sw=lp(.5,10.,.7,0.,150*f,f,A=A,n=12000); print('A=%g f=%.4f: coarse grid says %s, 8x finer grid %s at sizes %s, yield per food %.6g -> %.6g'%(A,f,p,p2,np.round(sw,4),q0,q)); p=p2
        Y=q*(1-.05*f/(1-f))/f; best=max(best,(Y,f,A,p,tuple(np.round(sw,3)))); assert p in('0101',),(f,A,p,sw)
    print("A=%g: LP pattern 0101 at every food level tried (after refinement where printed); best so far"%A,best)
