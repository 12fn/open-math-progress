"""Tests for gap-bound.md: concavity of z, uniform gap bound, largest gap by outage level."""
import numpy as np, mpmath as mp
from scipy.optimize import brentq, minimize
rng=np.random.default_rng(3)
def z_of(q,C,B,T,A,b):
    u=1-q; s=C*q/(1+A*u**b); return B*u*(s-T)/(1+s)
def F(m,z,T):
    m=np.asarray(m,float); z=np.asarray(z,float); x=T/m; r=z/m; out=np.empty_like(m)
    n=z<=0; out[n]=(-np.expm1(-x[n])-r[n])/(1-r[n])
    p=~n; w=T/z[p]; xp=x[p]
    # S = exp(-x0)(1+x0*(1-exp(-d))/d), x0=min(T/m,T/z), d=|T/z-T/m| (stable near m=z)
    x0=np.minimum(w,xp); d=abs(w-xp); g=np.where(d<1e-6,1-d/2,-np.expm1(-d)/np.where(d==0,1,d))
    out[p]=-np.expm1(-x0)-np.exp(-x0)*x0*g
    return out
def gap(f):
    L=np.minimum.accumulate(f); R=np.minimum.accumulate(f[::-1])[::-1]
    e=f-np.maximum(L,R); i=int(np.argmax(e)); return e[i],i,max(L[i],R[i])
if __name__=='__main__':
    # 1. closed form sanity and concavity of z
    m=rng.uniform(.1,3,1000);z=rng.uniform(.1,3,1000);T=1.3
    ref=1-(m*np.exp(-T/m)-z*np.exp(-T/z))/(m-z); assert abs(F(m,z,T)-ref)[abs(m-z)>1e-2].max()<1e-12
    q=np.linspace(0,1,2002)[1:-1]; worst=0
    for _ in range(20000):
        C=10**rng.uniform(-2,5);T=10**rng.uniform(-3,3);A=10**rng.uniform(-3,4);b=rng.choice([0,1,rng.random()])
        z=z_of(q,C,1,T,A,b); sc=abs(z).max(); worst=max(worst,(z[2:]-2*z[1:-1]+z[:-2]).max()/sc)
    print('max second difference of z / scale (rounding level expected)',worst)
    # 2. bound gap <= half max outer E[a^2] <= (T/m)^2/2, and same with z
    viol=0;tight=0
    for _ in range(100000):
        T=1.;C=10**rng.uniform(.1,6);A=rng.choice([0,10**rng.uniform(-3,2)]);b=rng.choice([0,1,rng.random()])
        D=10**rng.uniform(-1,3);B=(1+C)/(C-1)*rng.choice([rng.uniform(.8,1.1),10**rng.uniform(-1,3)])
        t=np.sort(rng.uniform(0,1,3))
        if rng.random()<.7: t=1-10**(-3*np.sort(t))*.6
        if t[0]<=0 or t[2]>=1 or t[0]==t[1]: continue
        zz=z_of(t,C,B,T,A,b); f=F(D*t,zz,T); g=f[1]-max(f[0],f[2]); bd=(T/(D*t[0]))**2/2
        if g>1e-13:
            viol+=1; assert g<=bd; tight=max(tight,g/bd)
            if zz.min()>0: assert g<=(T/zz.min())**2/2+1e-13
    print('violating triples sampled',viol,'max gap/bound',tight)
    # 3. largest gap by outage level, C=infinity (z=B(1-q)); 2 parameters
    print('level p | best gap | gap/p | gap/p^2 | T/D, B/T, q_mid')
    u=np.concatenate([np.geomspace(1e-5,.5,60000),np.linspace(.5,.99999,20000)[1:]]);qq=(1-u)[::-1]
    from scipy.optimize import minimize_scalar
    for p in (.001,.01,.05,.1,.2,.3,.5,.7,.9,.99):
        k=-np.log1p(-p); best=(0,)
        # F(1)=1-exp(-k)=p is the binding outer level at optimum, tune B
        for al in 1-np.geomspace(1e-7,.6,400):
            f=np.append(F(qq/k,al*(1-qq),1.),p); g,i,l=gap(f)
            if g>best[0]: best=(g,al,qq[min(i,len(qq)-1)],l)
        g,al,qm,l=best; print(p,'%.3e %.3e %.3e'%(g,g/p,g/p**2),k,al,qm)
    # 4. finite C: random local search maximising gap at outage<=1%
    best=(0,)
    for p in (.01,.1):
        k=-np.log1p(-p);best=(0,)
        for _ in range(12000):
            C=10**rng.uniform(1,9);T=10**rng.uniform(-2,1.5);A=rng.choice([0,1,10**rng.uniform(-2,1)]);b=rng.choice([0.,1.,rng.random()])
            if C<=T: continue
            H=T*(1-10**rng.uniform(-6,-.5));B=H*(1+C)/(C-T);Q=qq[::40]
            f=np.append(F(Q*T/k,z_of(Q,C,B,T,A,b),T),p);g,i,l=gap(f)
            if g>best[0] and l<=p*1.0000001: best=(g,C,T,A,b,H/T,Q[min(i,len(Q)-1)])
        print('finite C search, level',p,best)
