"""Floating-point sanity checks (not proofs) of Theorems 2 and 3.
Theorem 2: no on/off minimizer: ratio 3, weights (1,1), steady start, several (N,m).
Theorem 3: limit system for interior minimizers with equal ratios: convexity, interior minimum, N=1..4,
   and the full model with small alpha_2 and a rare type 1."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="1"
import itertools, numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
def ode_e(D,r,g,al,be,l,T,K,n0,p):
    y=np.log(np.array(n0,float)); N=len(D)
    def rhs(t,y,a,s0):
        n=np.exp(y); S=n.sum(); s=t-s0
        return [g[1]*n[1]/n[0]+r[0]*(1-S/K)-g[0]-al[0]*a-2*be[0]*a*a*s, g[0]*n[0]/n[1]+r[1]*(1-S/K)-g[1]-al[1]*a-2*be[1]*a*a*s]
    for h in range(N):
        for t0,t1,a in ((h,h+l,D[h]/l),(h+l,h+1 if h<N-1 else T,0.)):
            if t1>t0: y=solve_ivp(rhs,(t0,t1),y,method='LSODA',rtol=1e-10,atol=1e-11,args=(a,t0)).y[:,-1]
    return float(np.dot(p,np.exp(y)))
print('Theorem 2')
for N,m in ((2,1),(3,1),(3,2),(4,2),(5,1),(5,4),(6,3)):
    al=np.array([40.*N/m,1e-3]); a=dict(r=(.1,.1),g=(.2,.3),al=al,be=al/3,l=.1,T=N-1+.1,K=1,n0=(.6,.4),p=(1,1)); DM=3
    eq=ode_e([m*DM/N]*N,**a)
    oo=min(ode_e([DM*(i in c) for i in range(N)],**a) for c in itertools.combinations(range(N),m))
    print(N,m,'equal %.6f best on/off %.6f'%(eq,oo),eq<oo)
print('Theorem 3, limit system')
def lim(u,q,r2,g1,g,l,T,x0=1.):
    # x'=(q r2 w-g1)x+g-(u/l)x, w'=-r2 w+u/l ; quadrature-free ODE
    y=np.array([x0,0.]);N=len(u)
    for h in range(N):
        for t0,t1,a in ((h,h+l,u[h]/l),(h+l,h+1 if h<N-1 else T,0.)):
            if t1>t0: y=solve_ivp(lambda t,y:[(q*r2*y[1]-g1-a)*y[0]+g,-r2*y[1]+a],(t0,t1),y,method='LSODA',rtol=1e-10,atol=1e-13).y[:,-1]
    return y[0]
rng=np.random.default_rng(0)
for N in (1,2,3,4):
    q,r2,g1,g,l,T=.5,12.,.1,.1,.1,N-1+.1+1.
    f=lambda u:np.log(lim(u,q,r2,g1,g,l,T))
    best=None
    for _ in range(3):
        s=minimize(f,rng.uniform(.5,6,N),bounds=[(0,60)]*N,method='L-BFGS-B',options=dict(ftol=1e-13,gtol=1e-8))
        if best is None or s.fun<best.fun: best=s
    conv=min((lim(a,q,r2,g1,g,l,T)+lim(b,q,r2,g1,g,l,T)-2*lim((a+b)/2,q,r2,g1,g,l,T)) for a,b in (rng.uniform(0,6,(2,N)) for _ in range(40)))
    print(N,'min u',np.round(best.x,3),'x(T)',np.exp(best.fun),'zero dose',lim(np.zeros(N),q,r2,g1,g,l,T),'smallest midpoint defect',conv)
    # full model, ratio 3
    a2=1e-3;nu=1e-6;DM=3;A=max(20,4*best.x.sum())/DM*1.0
    al=np.array([A,A*a2]);full=dict(r=(q*r2/a2*1.0,r2),g=(g1,g*nu),al=al,be=al/3,l=l,T=T,K=1,n0=(g*nu/(g1+g*nu),g1/(g1+g*nu)),p=(1,0))
    if N<=2:
        F=lambda D:np.log(ode_e(D,**full)); s=minimize(F,best.x/A,bounds=[(0,DM)]*N,method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-10))
        print('   full model D*alpha1',s.x*A,'x(T)',np.exp(s.fun)/nu,'zero',np.exp(F(np.zeros(N)))/nu)
