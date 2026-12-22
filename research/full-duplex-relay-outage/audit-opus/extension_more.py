"""Refined largest gaps, a larger certified low-outage witness, and a search with H>T.
A last part, an unchecked comparison with a finite-block model, was cut for publication."""
import numpy as np, mpmath as mp
from fractions import Fraction as Fr
from scipy.optimize import minimize_scalar
from extension_tests import F,gap,z_of
mp.mp.dps=50
u=np.concatenate([np.geomspace(1e-4,.5,30000),np.linspace(.5,.99999,20000)[1:]]);qq=(1-u)[::-1]
print('largest gap in the strong-first-hop limit with F(1)=p')
for p in (.001,.01,.05,.1,.2,.3,.5,.7,.8,.9,.95,.99):
    k=-np.log1p(-p)
    G=lambda la: -gap(np.append(F(qq/k,(1-np.exp(la))*(1-qq),1.),p))[0]
    g0=np.log(np.geomspace(1e-7,.999,200)); v=[G(x) for x in g0]; i=int(np.argmin(v))
    r=minimize_scalar(G,bounds=(g0[max(i-1,0)],g0[min(i+1,199)]),method='bounded',options=dict(xatol=1e-7))
    al=1-np.exp(r.x); f=np.append(F(qq/k,al*(1-qq),1.),p); j=gap(f)[1]
    print(p,'gap %.4e rel %.3e rel.success %.3e'%(-r.fun,-r.fun/p,-r.fun/(1-f[j])),'B/T %.6f qmid %.4f'%(al,qq[j]))
# exact rational enclosure of a bigger low-outage witness, a=b=1, unit noises/power
def enc(t,N=140):
    if t>120: return Fr(0),Fr(1,2**120)
    s=Fr(1);v=[]
    term=Fr(1)
    for n in range(1,N+1): term*=-t/n; s+=term; v.append(s)
    return min(v[-2:]),max(v[-2:])
def outage(C,D,B,T,q):
    q=Fr(q);w=1-q;s=Fr(C)*q/(1+w);m=D*q;z=Fr(B)*w*(s-T)/(1+s);assert z>0 and m!=z
    lo=hi=Fr(1)
    for c,t in ((-m/(m-z),T/m),(z/(m-z),T/z)):
        a,b=enc(Fr(t)); 
        if c<0:a,b=b,a
        lo+=c*a;hi+=c*b
    return lo,hi
for P,qs in [((10**4,100,Fr(9995,10000)*Fr(10**4+1,10**4-1),1),None),((10**6,100,Fr(9995,10000)*Fr(10**6+1,10**6-1),1),None),((10**6,10,Fr(992,1000)*Fr(10**6+1,10**6-1),1),None),((1000,100,Fr(100199,10**5),1),None)]:
    C,D,B,T=P;f=F(D*qq,z_of(qq,C,float(B),T,1,1),T);g,j,l=gap(f)
    iL=int(np.argmin(f[:j]));qs=[Fr(round(qq[iL],3)).limit_denominator(1000),Fr(round(qq[j],3)).limit_denominator(1000),Fr(99999,100000)]
    e=[outage(C,D,B,T,q) for q in qs]
    lower=e[1][0]-max(e[0][1],e[2][1])
    print('witness C',C,'D',D,'B',float(B),'q',qs,[mp.nstr(mp.mpf(x[0].numerator)/x[0].denominator,14) for x in e],'gap >=',float(lower),'widths',max(float(x[1]-x[0]) for x in e),'rel',float(lower/e[1][0])); assert lower>0
# H>T: can the violation persist when the relay path beats balance at q=1?
rng=np.random.default_rng(5);best=(0,);cnt=0;Q=qq[::25]
for _ in range(40000):
    C=10**rng.uniform(.01,8);T=1.;A=rng.choice([0,1,10**rng.uniform(-2,3)]);b=rng.choice([1.,rng.random()])
    H=1+10**rng.uniform(-5,2);Dd=10**rng.uniform(-2.,2);B=H*(1+C)/(C-1)
    f=np.append(F(Q*Dd,z_of(Q,C,B,T,A,b),T),-np.expm1(-1/Dd));g,j,l=gap(f)
    cnt+=g>1e-9
    if g>best[0]: best=(g,l,C,A,b,H,Dd,Q[min(j,len(Q)-1)])
print('H>T violations',cnt,'of 40000; best',best)
