import numpy as np, itertools, math, sys
from fractions import Fraction as F
from scipy.optimize import minimize
import mpmath as mp
# exact Y by signed inclusion over states of the other colours
def Yex(p):
    m=len(p); out=[]
    for i in range(m):
        o=[p[j] for j in range(m) if j!=i]; P=p[i]; s=0
        for st in itertools.product((0,1,2),repeat=m-1):
            a=sum((x for x,t in zip(o,st) if t==1),F(0)); b=sum((x for x,t in zip(o,st) if t==2),F(0))
            sg=(-1)**st.count(0)
            s+=sg*((a+P)/(1-(a+P)*b)-a/(1-a*b)+1/(1-a*(b+P))-1/(1-a*b))
        out.append(P*s)
    return out
# direct chain simulation in exact/dp for cross-check
def Ychain(p,T=400):
    m=len(p); st={(0,)*m:1.0}; Y=[0.0]*m
    for d in range(1,T+1):
        side=1 if d%2 else 2; ns={}
        for s,w in st.items():
            for i in range(m):
                if p[i]==0: continue
                if s[i]==3-side: Y[i]+=w*p[i]
                else:
                    t=s[:i]+(side,)+s[i+1:]; ns[t]=ns.get(t,0)+w*p[i]
        st=ns
    return Y
rng=np.random.default_rng(5)
import random; random.seed(3)
for _ in range(30):
    m=random.randint(2,5); w=[random.randint(1,30) for _ in range(m)]; p=[F(x,sum(w)) for x in w]
    a=Yex(p); assert sum(a)==1; b=Ychain([float(x) for x in p]); assert max(abs(float(x)-y) for x,y in zip(a,b))<1e-10,(p,a,b)
print("closed form = chain")
# vectorised
ST={}
def Yv(p):
    m=len(p)
    if m not in ST:
        s=np.array(list(itertools.product((0,1,2),repeat=m-1))); ST[m]=((s==1)*1.0,(s==2)*1.0,(-1.0)**(s==0).sum(1))
    A,B,sg=ST[m]; Y=np.empty(m)
    for i in range(m):
        o=np.delete(p,i); a=A@o; b=B@o; P=p[i]; e=1/(1-a*b)
        # differences in stable form
        Y[i]=P*np.sum(sg*((a+P)/(1-(a+P)*b)-a*e+1/(1-a*(b+P))-e))
    return Y
def D(p):
    X=p*p/np.sum(p*p); return np.maximum(X-Yv(p),0).sum()
def Df(z):
    w=np.exp(z-z.max()); return -D(w/w.sum())
# reduced: Yred(x,beta) and pair search
def Yred(x,be):
    q=1-x; K=int(60/max(x,1e-6))+5; k=np.arange(min(K,200000)); b=1-be
    bk=np.where(k==0,1.0,b**k) if b>0 else (k==0)*1.0
    u=q*bk; a=x+u; return x*np.sum(q**k*((1+a)*a**k-(1+u)*u**k))
mn=9;cnt=0
for _ in range(4000):
    m=rng.integers(2,8); w=np.exp(rng.normal(size=m)*rng.choice([.2,1,3])); 
    if rng.random()<.3: w[rng.integers(m)]=0
    if (w>0).sum()<2: continue
    p=w/w.sum(); Y=Yv(p); f=np.sum(p*p)
    for r in range(1,m):
        for S in itertools.combinations(range(m),r):
            S=list(S); A=np.sum(p[S]**2); B=f-A
            if A<1e-9 or B<1e-9: continue
            x=math.sqrt(A); be=min(1,B/(1-x)**2); d=Y[S].sum()-Yred(x,be); cnt+=1; mn=min(mn,d)
print("B1 pairs",cnt,"min slack",mn)
for m in range(3,9):
    res=[]
    one=lambda t:Df(np.array([t]+[0]*(m-1)))
    g=min((minimize(lambda t:one(t[0]),[t0],method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-16)) for t0 in (.5,1.,1.5,2)),key=lambda r:r.fun)
    for s in range(24 if m<8 else 10):
        z=rng.normal(size=m)*rng.choice([.3,1,2.5])
        if s%4==0: z[:2]+=2
        r=minimize(Df,z,method='BFGS',options=dict(gtol=1e-8)); r=minimize(Df,r.x,method='Nelder-Mead',options=dict(xatol=1e-8,fatol=1e-15,maxiter=5000))
        w=np.exp(r.x-r.x.max()); res.append((-r.fun,tuple(np.round(sorted(w/w.sum(),reverse=True),5).tolist())))
    res.sort(reverse=True); print(m,"best p(n,x)",-g.fun,"free best",res[0],"locals",sorted({round(b[0],7) for b in res},reverse=True)[:5],flush=True)
