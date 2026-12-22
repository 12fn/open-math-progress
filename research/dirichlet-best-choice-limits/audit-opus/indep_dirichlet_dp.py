"""Exact-model Bellman recursion for p(n,a): state = (m left, record/remaining sum), quadrature on a logit grid."""
import numpy as np
from scipy import special as sp
from scipy.interpolate import PchipInterpolator as PI
NG=1200
t=np.linspace(-12,34,NG); r=sp.expit(t); q=sp.expit(-t)          # r and 1-r
gx,gw=np.polynomial.legendre.leggauss(32)
def run(n,a,want):
    jx,jw=sp.roots_jacobi(16,0,a-1)      # weight (1+x)^(a-1) on (-1,1)
    A=np.zeros(NG); U=np.ones(NG); out={}
    ev=lambda P,tt: P(np.clip(tt,t[0],t[-1]))
    for m in range(2,n+1):
        b=(m-1)*a; lB=sp.betaln(a,b)
        PA=PI(t,A); PU=PI(t,U); PM=PI(t,np.maximum(A,U))
        Z=np.minimum(r,q); h=Z/2
        # (0,Z/2): Jacobi
        z=h[:,None]*(1+jx)/2
        W=(h[:,None]/2)**a*jw*np.exp((b-1)*np.log1p(-z)-lB)
        tt=np.log(r[:,None]/(q[:,None]-z))
        nA=(W*ev(PA,tt)).sum(1); nU=(W*ev(PU,tt)).sum(1)
        # (Z/2,Z): z=Z(1-e^-y/2), y in (0,40), two panels
        for lo,hi in ((0,2),(2,8),(8,30)):
            y=(hi-lo)/2*gx+(hi+lo)/2; w=gw*(hi-lo)/2
            d=Z[:,None]*np.exp(-y)/2; z=Z[:,None]-d
            W=w*d*np.exp((a-1)*np.log(z)+(b-1)*np.log1p(-z)-lB)
            tt=np.log(r[:,None])-np.log((q-Z)[:,None]+d)
            nA+=(W*ev(PA,tt)).sum(1); nU+=(W*ev(PU,tt)).sum(1)
        big=r>q
        nA[big]+=sp.betainc(b,a,r[big])-sp.betainc(b,a,q[big])   # P(1-r<z<r), via 1-z ~ Beta(b,a)
        # record part for U: z in (max(r,1/2),1) wins surely
        nU+=sp.betainc(b,a,np.minimum(q,.5))
        # z in (r,1/2), r<1/2: cumulative integral on t-grid of z, plus fine panels
        k=np.searchsorted(t,0.0)  # t[k]>=0
        ed=np.append(t[:k],0.0)
        g8x,g8w=np.polynomial.legendre.leggauss(6)
        T=(ed[1:]-ed[:-1])[:,None]/2*g8x+(ed[1:]+ed[:-1])[:,None]/2
        zz=sp.expit(T); dz=zz*sp.expit(-T)*(ed[1:]-ed[:-1])[:,None]/2*g8w
        val=dz*np.exp((a-1)*np.log(zz)+(b-1)*np.log1p(-zz)-lB)*ev(PM,np.log(zz/(1-2*zz)))
        cum=np.concatenate([np.cumsum(val.sum(1)[::-1])[::-1],[0]])
        nU[:k]+=cum[:k]
        A=np.clip(nA,0,1); U=np.clip(nU,0,1)
        if m in want: out[m]=U[0]
    return out
if __name__=="__main__":
    print("a=1 (p3=20/21=.952381):",run(200,1.0,(2,3,5,14,50,100,200)))
    for a in (.5,2,5): print("a",a,run(200,a,(2,10,50,100,200)))
    for th in (.25,.5,1,1.5,3,6,12):
        print("theta",th,{n:round(float(run(n,th/n,(n,))[n]),6) for n in (10,40,160)})
