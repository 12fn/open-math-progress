# Referee's own high-precision code: quadrature of the projection, no hypergeometrics.
import sys
from mpmath import *
mp.dps=30
class Lens:
    def __init__(s,n,k0):
        s.n=mpf(n); s.p=s.n-1; s.k0=mpf(k0); s.A=s.k0*gamma(s.p)/sqrt(pi)
    def F(s,r,q):               # int_0^inf (1+r cosh v)^-q dv
        L=asinh(1/r)
        return quad(lambda v:(1+r*cosh(v))**(-q),[0,L/2,L,L+2,L+5,L+12,L+30,L+60])
    def kap(s,r): return s.A*s.F(r,s.p)
    def kapp(s,r):              # r kappa'
        L=asinh(1/r)
        return -s.A*s.p*quad(lambda v:r*cosh(v)*(1+r*cosh(v))**(-s.p-1),[0,L/2,L,L+2,L+5,L+12,L+30,L+60])
    def K(s,r):                 # 2/r^2 int s kappa ds, inner s-integral done exactly
        # int_0^r s (1+s c)^-p ds
        p=s.p;L=asinh(1/r)
        def G(v):
            c=cosh(v);u=r*c
            if u<mpf('1e-8'):   # series: 2/r^2 int s(1-p s c)=1-2p u/3+...
                return 1-2*p*u/3+p*(p+1)*u*u/4
            if p==2: return 2/(u*u)*(log(1+u)-u/(1+u))
            return 2/(u*u)*(((1+u)**(2-p)-1)/(2-p)-((1+u)**(1-p)-1)/(1-p))
        return s.A*quad(G,[0,L/2,L,L+2,L+5,L+12,L+30,L+60])
    def KJ(s,r):
        k=s.kap(r);K=s.K(r);return k,K
    def f(s,r): return r*(1-s.K(r))
    def g(s,r): return 1+s.K(r)-2*s.kap(r)
    def bis(s,h,a,b):           # h(a)<0<h(b) or reverse, in log r
        a=log(mpf(a));b=log(mpf(b));return exp(findroot(lambda t:h(exp(t)),(a,b),solver='anderson',tol=1e-40,maxsteps=200,verify=False))
    def setup(s):
        s.R=s.bis(lambda r:s.K(r)-1,exp(-2/s.A-10),1000*(1+s.A)); s.c=s.bis(s.g,s.R*exp(-3/s.A-8),s.R)
        s.Y=-s.f(s.c)
        k=s.kap(s.R);G=2*(1-k);L1=s.kapp(s.R)
        s.V=4*(G+L1)/G**3        # my own derivation agrees, see notes
        return s
    def images(s,y):
        y=mpf(y)
        u=s.bis(lambda r:s.f(r)-y,s.R,s.R+10*(y+1)*(1+s.A)*3)
        v=s.bis(lambda r:s.f(r)+y,s.c,s.R)
        lo=s.c
        while -s.f(lo)>y: lo=lo/10 if y>1e-6 else lo**1.3 if lo<1e-2 else lo/10
        w=s.bis(lambda r:s.f(r)+y,lo,s.c)
        return u,v,w
    def mu(s,x):                # x signed; from determinant directly, not x/(y g)
        r=abs(x);K=s.K(r);return 1/((1-K)*(1+K-2*s.kap(r)))
    def I(s,y):
        u,v,w=s.images(y); m=[s.mu(u),s.mu(-v),s.mu(-w)]
        return sum(m),m,(u,v,w)
if __name__=="__main__":
    for nm,n,k0 in [('NFW',3,'5.9'),('sNFW','3.5','4.5'),('Hern',4,'3.1')]:
        L=Lens(n,k0).setup()
        # residual checks of the formulas by brute 2-d style quadrature
        r=mpf('0.37'); Kb=2/r**2*quad(lambda s:s*L.kap(s),[0,r/100,r/10,r])
        print(nm,'R',nstr(L.R,12),'c',nstr(L.c,12),'Y',nstr(L.Y,12),'V',nstr(L.V,14),'Kcheck',nstr(Kb-L.K(r),3))
        for y in ['1e-3','0.1']+[{'NFW':'0.54','sNFW':'0.42','Hern':'0.35'}[nm]]+[L.Y*mpf(1-10.0**-j) for j in (1,2,4,6)]:
            I,m,x=L.I(y); print('  y/Y',nstr(mpf(y)/L.Y,8),'I',nstr(I,14),'(I/V-1)%',nstr(100*(I/L.V-1),8),'signs',[int(sign(t)) for t in m]); sys.stdout.flush()
