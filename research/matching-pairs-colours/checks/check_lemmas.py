"""Direct tests of the hand-derived steps used by the shoes certificate, and numerical evidence for item 1 of CONJECTURES.md (now Theorem 1 of shoes-every-n.md). usage: check_lemmas.py"""
import mpmath as mp, random, itertools, numpy as np
from scipy.optimize import minimize
from check_shoes_lib import altf
mp.mp.dps=40; r=random.Random(5); mn=mp.inf; mt=0
def parts(c,t,e,D0):
    e1=mp.exp(-c*t-t*t);e2=mp.exp(-2*c*t-t*t)
    E1=c*c*t/2-c+c*t*t-t**3/2-t/2;E2=c*c*t-c-(t+c)/2
    H1=c**3*t/3+c*c*t*t+t**4/(3*(1-D0))+t*t/4;H2=3*c*c/4+(t+c)**2/4;E0=mp.mpf('.01')
    g=2*c*(e1-e2);rr=2*c*(e1*E1-e2*E2)
    return g,rr,2*c*(e1*H1+e2*(H2+(abs(E2)+E0*H2)**2/2*mp.exp(E0*max(E2,0)+E0*E0*H2)))
for _ in range(20000):                              # Lemma S6 (termwise): y_k >= eps*(g+eps r-eps^2 h) at t=eps k
    c=mp.mpf(r.uniform(.49,4));e=mp.mpf(10)**(-r.uniform(2,5));t0=r.uniform(0,6) if r.random()<.8 else r.uniform(6,12)
    k=int(t0/e);t=e*k;s=c*e;x=s/(1+s);q=1-x;b=1-e*e
    u=q*b**k;a=x+u;y=x*q**k*((1+a)*a**k-(1+u)*u**k); g,R,h=parts(c,t,e,mp.mpf('.06') if t<=6 else mp.mpf('.5'))
    room=(y-e*(g+e*R-e*e*h))/(e**3*h); mn=min(mn,room)
print("termwise bound: min room/(eps^3 h) =",mp.nstr(mn,5),"(must be >=0)"); assert mn>=0
for c in (mp.mpf('.5'),mp.mpf('1.5'),mp.mpf(4)): print("int r at c=",c,mp.nstr(mp.quad(lambda t:parts(c,t,0,0)[1],[0,1,3,8]),6))
mx=0
for x in [.02,.05,.1,.2,.4,.7,.9]:                  # E[M M'] <= 4 mu^2
    q=1-x;mu=q/x;N=int(60/x);l=np.arange(N);P=np.outer(x*q**l,x*q**l);L=l[:,None];Q=l[None,:]
    v=np.where(L<=Q,Q*(L+q*(Q-L)),L*(Q+q*(L-1-Q)));mx=max(mx,(P*v).sum()/mu**2)
print("max E[MM']/mu^2",mx,"(claimed <=4)"); assert mx<=4
for n in (3,4,5):                                   # evidence: is the shoes maximiser on n colours again p(n-1,x)?
    f=lambda z:-altf(np.exp(z-z.max())/np.exp(z-z.max()).sum())
    fam=max(altf(np.array([a]+[(1-a)/(n-1)]*(n-1))) for a in np.arange(1/n,.95,.0005))
    rs=np.random.default_rng(1);best=(0,)
    for s in range(6):
        o=minimize(f,rs.normal(size=n)*rs.choice([.5,1,2]),method='Nelder-Mead',options=dict(maxfev=2500,xatol=1e-7,fatol=1e-12))
        if -o.fun>best[0]: best=(-o.fun,np.round(np.sort(np.exp(o.x)/np.exp(o.x).sum())[::-1],5))
    print("shoes",n,"colours: family",fam,"free",best); assert abs(best[0]-fam)<1e-6
# tail constant of Lemma S6: for t>=6, .49<=c<=4, eps<=.01: |r|+|g''|+|r'|+h <= 110 t^4 exp(-.94 t^2)
mx=0;E0=.01
for c in np.linspace(.49,4,60):
    t=np.linspace(6,24,4000);e1=np.exp(-c*t-.06*t*t);e2=np.exp(-2*c*t-.06*t*t);d1=c+2*t;d2=2*c+2*t   # common factor e^{-.94t^2} removed
    E1=c*c*t/2-c+c*t*t-t**3/2-t/2;dE1=c*c/2+2*c*t-1.5*t*t-.5;E2=c*c*t-c-(t+c)/2;dE2=c*c-.5
    H1=c**3*t/3+c*c*t*t+2*t**4/3+t*t/4;H2=.75*c*c+(t+c)**2/4
    s=2*c*(abs(e1*E1-e2*E2)+abs(e1*(d1**2-2)-e2*(d2**2-2))+abs(e1*(dE1-d1*E1)-e2*(dE2-d2*E2))+e1*H1+e2*(H2+(abs(E2)+E0*H2)**2/2*np.exp(E0*np.maximum(E2,0)+E0**2*H2)))
    mx=max(mx,(s/t**4).max())
print("tail coefficient",mx,"(claimed <=110)"); assert mx<=110
# fair-coin shoes: each draw is left or right with probability 1/2. D(p) <= D of the best p(n,x)
x,w=np.polynomial.legendre.leggauss(400)
def Drand(p):
    p=p[p>0];T=30/np.sqrt((p**2).sum())**1;T=min(T,60/p.max());t=(x+1)*T/2;W=w*T/2
    g=2*np.exp(-np.outer(p,t))-np.exp(-2*np.outer(p,t));d=2*p[:,None]*(np.exp(-np.outer(p,t))-np.exp(-2*np.outer(p,t)))
    y=((d/g)*g.prod(0)*W).sum(1);X=p**2/(p**2).sum();return abs(X-y).sum()/2,y.sum()
rs=np.random.default_rng(2)
for n in (2,3,5,8):
    fam=max(Drand(np.array([a]+[(1-a)/(n-1)]*(n-1)))[0] for a in np.linspace(1/n+.001,.97,800));b=0;m=0
    for _ in range(4000):
        p=rs.exponential(size=n)**rs.choice([.5,1,2,3]);v,yy=Drand(p/p.sum());b=max(b,v);m=max(m,abs(yy-1))
    print("fair-coin shoes",n,"colours: family",round(fam,8),"best of 4000 random",round(b,8),"mass error",m); assert b<fam+1e-6 and m<1e-9
