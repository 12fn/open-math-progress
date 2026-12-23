"""Referee's floating-point tests (not proofs). Own code; nothing imported from checks/."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="2"
import itertools,sys,numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 7)
def L(a,b,x): return a*x+b*x*x
ws=1/(1+np.exp(-np.linspace(-30,30,2401)))[:,None]
def defect(al,be,D,n=201):
    x=np.linspace(0,D,n)[1:-1][None]
    lp=lambda y:np.logaddexp(np.log(ws)-L(al[0],be[0],y),np.log1p(-ws)-L(al[1],be[1],y))
    return ((lp(x)-x/D*lp(D))/(x*(D-x)))
def onevar(al,be,D,n=201):
    """one-variable form: for theta in (0,1) the line through (e^-L_i(D), e^-L_i(theta D)), i=1,2, stays above t^theta"""
    th=np.linspace(0,1,n)[1:-1]; A=[np.exp(-L(al[i],be[i],D)) for i in (0,1)]; a=[np.exp(-L(al[i],be[i],th*D)) for i in (0,1)]
    if A[0]==A[1]: return True
    mu=(a[0]-a[1])/(A[0]-A[1]); lam=a[0]-mu*A[0]; ok=True
    for t,m,l in zip(th,mu,lam):
        if m<=0: continue
        t0=(t/m)**(1/(1-t))
        if min(A)<t0<max(A) and l+m*t0<t0**t*(1-1e-13): return False
    return True
# 1. closed form at equal beta, corollary 2, one-variable form
bad=[0]*4
for _ in range(1500):
    al=rng.uniform(0,4,2);D=rng.uniform(.2,4);b=rng.uniform(0,.8);d=abs(al[0]-al[1]);bs=4/D**2*np.log(np.cosh(d*D/4))
    m=defect(al,(b,b),D).min()
    bad[0]+=abs(m-(b-bs))>2e-4*(1+bs)
    be=rng.uniform(0,.6,2);la=np.sqrt(2)*np.sqrt(be).sum();m=defect(al,be,D).min()
    bad[1]+= max(abs(al[0]-al[1]),abs(al[0]-al[1]+2*(be[0]-be[1])*D))<=la and m<-1e-9
    if abs(al[0]-al[1])>1.03*la: bad[2]+= defect(al,be,3e-3).min()>1e-6
    if abs(m)>1e-4: bad[3]+= onevar(al,be,D)!=(m>0)
print('1. disagreements: equal beta, 2(a), 2(b), one-variable form',bad)
# 2. unequal beta: does failure always show at the midpoint?
cnt=0;tot=0;ex=None
for _ in range(4000):
    al=np.exp(rng.uniform(-6,1.5,2));be=np.exp(rng.uniform(-6,1,2));D=rng.uniform(.3,4);M=defect(al,be,D,81);m=M.min();mid=M[:,39].min()
    if m<-1e-3:
        tot+=1
        if mid>1e-3: cnt+=1; ex=ex or (al,be,D,m,mid)
print('2. (C) fails',tot,'of these holds at x=D/2 for all w:',cnt,ex)
# 3. theorem 1 with unequal gaps, extreme data and an optimiser over the feasible set
def e_short(D,al,be,Ms,n0,p):
    v=n0
    for d,M in zip(D,Ms): v=M@(v*np.exp(-L(al,be,d)))
    return p@v
def gap(g,t):
    s=g.sum();pi=np.array([g[1],g[0]])/s;E=np.exp(-s*t);return np.outer(pi,[1,1])*(1-E)+np.eye(2)*E
worst=1;c=0
while c<300:
    al=np.exp(rng.uniform(-5,1,2));be=np.exp(rng.uniform(-6,.5,2));D=rng.uniform(.3,4)
    m=defect(al,be,D,61).min()
    if not(0<m<.05): continue          # just above the threshold
    c+=1;N=int(rng.integers(2,6));mm=int(rng.integers(1,N));g=10**rng.uniform(-3,2,2);Ms=[gap(g,10**rng.uniform(-1.5,.5)) for _ in range(N)]
    n0=10**rng.uniform(-3,0,2);p=10**rng.uniform(-3,0,2)
    f=lambda x:np.log(e_short(x,al,be,Ms,n0,p))
    oo=min(f(D*np.isin(np.arange(N),k)) for k in itertools.combinations(range(N),mm))
    for _ in range(4):
        x0=rng.dirichlet(np.ones(N))*mm*D;x0=np.minimum(x0,D)
        s=minimize(f,x0,bounds=[(0,D)]*N,constraints=dict(type='ineq',fun=lambda x:mm*D-x.sum()),method='SLSQP',options=dict(ftol=1e-13))
        x=np.clip(s.x,0,D);x*=min(1,mm*D/max(x.sum(),1e-300));worst=min(worst,f(x)-oo)
print('3. cases',c,'smallest ln e - ln e(on/off) over the optimiser runs %.2e'%worst)
# 4. windows of positive length, r=0, N=2, m=1: search for on/off failing although (C) holds
def win(D,l,al,be,g,v,n=120):
    h=1/n;v=[np.broadcast_to(v[0],D.shape).copy(),np.broadcast_to(v[1],D.shape).copy()]
    def F(s,y): return [(-l*g[i]-al[i]*D-2*be[i]*D*D*s)*y[i]+l*g[1-i]*y[1-i] for i in (0,1)]
    for k in range(n):
        s=k*h;a=F(s,v);b=F(s+h/2,[v[i]+h/2*a[i] for i in (0,1)]);c=F(s+h/2,[v[i]+h/2*b[i] for i in (0,1)]);d=F(s+h,[v[i]+h*c[i] for i in (0,1)])
        v=[v[i]+h/6*(a[i]+2*b[i]+2*c[i]+d[i]) for i in (0,1)]
    return v
def rel(al,be,D,g,l,n0,p,n=120):
    x=np.linspace(0,D,33);v=win(x,l,al,be,g,n0,n);M=gap(np.array(g),1-l);v=[M[0,0]*v[0]+M[0,1]*v[1],M[1,0]*v[0]+M[1,1]*v[1]]
    v=win(D-x,l,al,be,g,v,n);e=np.log(p[0]*v[0]+p[1]*v[1]);return e.min()-min(e[0],e[-1]),x[e.argmin()]
for equal in (True,False):
    best=(1,)
    for _ in range(6000):
        al=np.exp(rng.uniform(-5,1,2));be=np.exp(rng.uniform(-5,1,2));D=rng.uniform(.3,3)
        if equal: be[1]=be[0]
        g=10**rng.uniform(-2,1.5,2);l=rng.uniform(.05,.98);n0=10**rng.uniform(-2,0,2);p=10**rng.uniform(-2,0,2)
        if L(al,be,D).max()>12: continue
        r,x=rel(al,be,D,g,l,n0,p,60)
        if r<best[0]-1e-7:
            m=defect(al,be,D,41).min()
            if m>1e-3: best=(r,x,al,be,D,g,l,n0,p,m)
    print('4. equal beta' if equal else '4. unequal beta','most negative ln e(split)-ln e(on/off) with (C) strict:',best)
