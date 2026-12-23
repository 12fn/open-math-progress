"""Floating-point sanity checks (not proofs) of the theorems in proof.md.
A: r=0 short-window model, sufficiency of condition (C) on random cases, plus the lemma steps.
B: necessity at equal beta: the half-half schedule beats every on/off schedule when (C) fails.
C: finite windows, equal beta, full ODE at r=0.
Usage: python checks/check_criterion.py [seed]"""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="1"
import sys, itertools, numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def e_short(D,al,be,Q,n0,p,gap,last):
    v=n0.copy()
    for h,d in enumerate(D):
        v=v*np.exp(-(al*d+be*d*d))
        v=(gap if h<len(D)-1 else last)@v
    return p@v
def defect(al,be,DM):
    """min over w,x of ln phi_w(x) - (x/DM) ln phi_w(DM), scaled by x(DM-x)"""
    x=np.linspace(0,DM,203)[1:-1][None,:]; w=np.concatenate([np.linspace(0,1,201),np.logspace(-9,-2.3,60),1-np.logspace(-9,-2.3,60)])[:,None]
    L=lambda i,y:al[i]*y+be[i]*y*y
    g=lambda y:np.log(w*np.exp(-L(0,y))+(1-w)*np.exp(-L(1,y)))
    return ((g(x)-x/DM*g(DM))/(x*(DM-x))).min()
def onoff(N,m,DM): 
    for c in itertools.combinations(range(N),m):
        D=np.zeros(N); D[list(c)]=DM; yield D
def rand_budget(N,m,DM):
    while True:
        D=rng.dirichlet(np.ones(N)*rng.choice([.3,1,5]))*m*DM
        if D.max()<=DM: return D
def Qmat(g): return np.array([[-g[0],g[1]],[g[0],-g[1]]])
viol=0;cases=0;worst=1e9; fails=0;fc=0
while cases<400:
    al=rng.uniform(0,2,2);be=rng.uniform(0,.6,2);DM=rng.uniform(.3,4)
    if defect(al,be,DM)<1e-4: continue
    N=int(rng.integers(2,6));m=int(rng.integers(1,N));g=10**rng.uniform(-2,1.5,2)
    Q=Qmat(g);gap=expm(Q);last=expm(Q*rng.uniform(0,3));n0=rng.uniform(0,1,2);p=rng.uniform(0,1,2)
    b=min(e_short(D,al,be,Q,n0,p,gap,last) for D in onoff(N,m,DM))
    for _ in range(40):
        r=e_short(rand_budget(N,m,DM),al,be,Q,n0,p,gap,last)/b-1; worst=min(worst,r)
        viol+= r<-1e-12
    cases+=1
print('A: cases',cases,'violations',viol,'smallest e/e_onoff-1',worst)
while fc<300:
    al=rng.uniform(0,4,2);b=rng.uniform(0,.3);DM=rng.uniform(.3,4)
    d=abs(al[0]-al[1])
    if np.log(np.cosh(d*DM/4))<=b*DM*DM/4*1.02+1e-6: continue
    # tilt so that the relevant weight is hit: start weights free of choice is replaced by w chosen from the theorem
    be=np.array([b,b]); s=np.exp(-(al*DM/2)); 
    w=s[1]/(s[0]+s[1])                     # makes the tilted weights equal at DM/2
    G=1e5; g=np.array([(1-w),w])*G; Q=Qmat(g); gap=np.outer([w,1-w],[1,1]); n0=np.array([w,1-w]); p=np.ones(2)
    N=int(rng.integers(2,6));m=int(rng.integers(1,N))
    bst=min(e_short(D,al,be,Q,n0,p,gap,gap) for D in onoff(N,m,DM))
    D=np.zeros(N);D[:m-1]=DM;D[m-1:m+1]=DM/2
    fails+= not e_short(D,al,be,Q,n0,p,gap,gap)<bst; fc+=1
print('B: cases',fc,'cases where half-half did not win',fails)
viol=0;cases=0;worst=1e9
while cases<200:
    al=rng.uniform(0,2,2);b=rng.uniform(0,.3);DM=rng.uniform(.3,4);d=abs(al[0]-al[1])
    if np.log(np.cosh(d*DM/4))>b*DM*DM/4: continue
    N=int(rng.integers(2,5));m=int(rng.integers(1,N));g=10**rng.uniform(-2,1.5,2);l=rng.uniform(.01,1)
    Q=Qmat(g);n0=rng.uniform(0,1,2);p=rng.uniform(0,1,2);S=40
    def e(D):
        v=n0
        for x in D:
            # a=x/l; rate alpha a+2 beta a^2 s; the beta part is the same scalar for both types
            v=expm(Q*l-np.diag(al*x))@v*np.exp(-b*x*x); v=expm(Q*(1-l))@v
        return p@v
    bst=min(e(D) for D in onoff(N,m,DM))
    for _ in range(20):
        r=e(rand_budget(N,m,DM))/bst-1;worst=min(worst,r);viol+=r<-1e-12
    cases+=1
print('C: cases',cases,'violations',viol,'smallest e/e_onoff-1',worst)
bad=0
for _ in range(400):                       # D: condition (C) against its closed form for equal beta, and the two simple bounds
    al=rng.uniform(0,4,2);b=rng.uniform(.001,.6);DM=rng.uniform(.3,4);d=abs(al[0]-al[1])
    margin=b*DM*DM/4-np.log(np.cosh(d*DM/4))
    if abs(margin)>1e-3: bad+= (defect(al,np.array([b,b]),DM)>0)!=(margin>0)
    be=rng.uniform(.001,.6,2); lim=np.sqrt(2)*(np.sqrt(be[0])+np.sqrt(be[1]))
    if max(abs(al[0]-al[1]),abs(al[0]-al[1]+2*(be[0]-be[1])*DM))<=lim: bad+= defect(al,be,DM)<-1e-9
    if abs(al[0]-al[1])>1.05*lim: bad+= defect(al,be,1e-2)>0
print('D: disagreements with the closed forms',bad)
