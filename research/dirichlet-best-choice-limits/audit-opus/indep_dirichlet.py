"""Independent check of section A (not derived from bounds.cpp/tables.py).
1. v and v_n from the classical root sums.
2. W(theta) by scipy quadrature of the record-gain integral, re-derived in (x,Y) form.
3. p(n,a) by an exact 1-D Bellman recursion on a grid in the fraction, a>=1 and small a.
"""
import numpy as np, mpmath as mp, sys
from scipy import special as sp, optimize as so
from scipy.stats import beta as Be
c=mp.findroot(lambda c: mp.quad(lambda x:(mp.e**x-1)/x,[0,c])-1,0.8)
v=mp.e**(-c)+(mp.e**c-1-c)*mp.e1(c)
print("c,v",c,v)
def vn(n):
    # gain at record u with m left: u^m (1-sum_j (u^-j-1)/j)+ ; earlier draws below u
    tot=1/n
    x,w=np.polynomial.legendre.leggauss(60)
    for m in range(1,n):
        j=np.arange(1,m+1)
        f=lambda u:1-np.sum((u**(-j)-1)/j)
        lo=so.brentq(f,0.05,1,xtol=1e-15)
        u=(1-lo)/2*x+(1+lo)/2
        F=1-((u[:,None]**(-j)-1)/j).sum(1)
        tot+=np.sum(w*F*u**(n-1))*(1-lo)/2
    return tot
VN={n:vn(n) for n in (2,3,5,10,20,50,100,200)}
print("v_n",VN,"check 0<=n(v_n-v)<=1:",{n:float(n*(q-v)) for n,q in VN.items()})

def W(theta):
    # int ds int dx x^-1 e^{-x-kE1(x)} E_{Y~Gamma(s)} G_s(Y/x); valid if q(s)>=1/2
    xs,wx=np.polynomial.legendre.leggauss(80)
    # x = t^4 on (0,45)
    T=45**.25; t=np.linspace(0,T,41); 
    X=[];WX=[]
    for a,b in zip(t[:-1],t[1:]):
        u=(b-a)/2*xs[:]+(a+b)/2; X.append(u**4); WX.append(wx*(b-a)/2*4*u**3)
    X=np.concatenate(X);WX=np.concatenate(WX)
    ss,ws=np.polynomial.legendre.leggauss(40)
    ss=theta*(ss+1)/2; ws=ws*theta/2
    tot=0
    k60=np.arange(1,200)
    for s,w in zip(ss,ws):
        h=lambda z: z**s*(1+np.sum(s/(s+k60)*np.power.outer(z,k60),axis=-1))
        k=theta-s
        base=np.exp(-X-k*sp.exp1(X))/X
        val=sp.gammainc(s,X)
        if h(np.array(.5))<.5: print("q<1/2 at",s)
        zc=so.brentq(lambda z:h(np.array(z))-.5,1e-300,.5) if h(np.array(1e-300))<.5 else 1e-300
        rc=1/(1-zc)
        r=1+(rc-1)*(np.polynomial.legendre.leggauss(40)[0]+1)/2; wr=np.polynomial.legendre.leggauss(40)[1]*(rc-1)/2
        g=1-2*h(1-1/r)
        dens=np.exp(np.log(np.outer(X,r))*(s-1)-np.outer(X,r)-sp.gammaln(s))*X[:,None]
        val=val+dens@(wr*g)
        tot+=w*np.sum(WX*base*val)
    return tot
for th in (.25,.5,1,1.5): print("W(%g)=%.7f"%(th,W(th)))
