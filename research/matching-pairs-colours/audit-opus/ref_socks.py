# referee: from paper formula (3), exact + optimisation
from fractions import Fraction as F
import random, itertools, math, numpy as np
from math import factorial
def Yex(p):
    out=[]
    for i in range(len(p)):
        e=[1]+[0]*(len(p)-1)
        for j,pj in enumerate(p):
            if j!=i:
                for k in range(len(p)-1,0,-1): e[k]+=pj*e[k-1]
        out.append(p[i]**2*sum(factorial(k+1)*e[k] for k in range(len(p))))
    return out
def D(p):
    f=sum(x*x for x in p); Y=Yex(p)
    return sum(max(x*x/f-y,0) for x,y in zip(p,Y))
assert Yex([F(3,4),F(1,4)])==[F(27,32),F(5,32)]
# exact violation hunt vs f_n (mp: compare D(p) with X0-Y0 of p(n,x) with c^2=A/B; x irrational so use high precision)
import mpmath as mp; mp.mp.dps=40
def fn(n,c2):
    c=mp.sqrt(c2); x=c/(c+mp.sqrt(n)); q=[x]+[(1-x)/n]*n
    return x*x/sum(t*t for t in q)-Yex(q)[0]
random.seed(7); cnt=0; mn=1
for tr in range(6000):
    m=random.randint(2,7); kind=random.random()
    w=[random.choice([0,1,1,2,3,5,8,13,40,100]) if kind<.5 else random.randint(1,1000) for _ in range(m)]
    if sum(1 for v in w if v)<2: continue
    p=[F(v,sum(w)) for v in w]; f=sum(x*x for x in p); Y=Yex(p); assert sum(Y)==1
    for r in range(1,m):
        for S in itertools.combinations(range(m),r):
            A=sum(p[i]**2 for i in S); B=f-A
            if A==0 or B==0: continue
            n=m-r
            d=A/f-sum(Y[i] for i in S); g=fn(n,mp.mpf((A/B).numerator)/(A/B).denominator)-mp.mpf(d.numerator)/d.denominator
            cnt+=1; mn=min(mn,g); assert g>-mp.mpf(10)**-30,(p,S,g)
            if S and tr<3000: pass
print("pairs",cnt,"min gap",mp.nstr(mn,5))
# optimisation
from scipy.optimize import minimize
def Df(z):
    w=np.exp(z-z.max()); return -float(D(list(w/w.sum())))
rng=np.random.default_rng(1)
for m in range(2,9):
    best=[]
    for s in range(25):
        z=rng.normal(size=m)*rng.choice([.3,1,2.5])
        r=minimize(Df,z,method='BFGS',options=dict(gtol=1e-9)); r=minimize(Df,r.x,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-15,maxiter=6000))
        w=np.exp(r.x-r.x.max()); best.append((-r.fun,tuple(np.round(sorted(w/w.sum(),reverse=True),5))))
    best.sort(reverse=True); print(m,best[0]); print('   other local values',sorted({round(b[0],7) for b in best},reverse=True)[:5])
