"""Floating-point check (not a proof) of the limit problem in Theorem 3: x(T)=int dm(s) exp(l_s(u)), l_s affine in u.
Prints the minimizer u for several N, window lengths and r2, with u/(l*r2) (the proof shows <= 4 for large r2)."""
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="1"
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp
def problem(N,l,q,r2,g1,g,tail):
    T=N-1+l+tail; pts=[];wts=[]
    x,w=np.polynomial.legendre.leggauss(8)
    for h in range(N):                      # graded cells near window ends and starts
        for a,b in ((h,h+l),(h+l,h+1 if h<N-1 else T)):
            L=b-a; e=[0]+[L*2.**-k for k in range(14,1,-1)]; br=sorted(set(e+[L/2]+[L-t for t in e]))
            for s,t in zip([a+z for z in br][:-1],[a+z for z in br][1:]): pts.append((s+t)/2+(t-s)/2*x);wts.append((t-s)/2*w)
    s=np.concatenate(pts);wt=np.concatenate(wts)*g; s=np.append(0.,s);wt=np.append(g/g1,wt)
    C=np.empty((len(s),N))
    for h in range(N):
        E=h+l; lam=np.clip((E-s)/l,0,1); a=np.maximum(s,h)
        inwin=np.where(s<E,(q/l)*((E-a)-(np.exp(-r2*(a-h))-np.exp(-r2*l))/r2),0)
        kE=-np.expm1(-r2*l)/(l*r2); b=np.maximum(s,E); C[:,h]=inwin+q*kE*(np.exp(-r2*(b-E))-np.exp(-r2*(T-E)))-lam
    lw=np.log(wt)-g1*(T-s)
    def f(u):
        z=lw+C@u; F=logsumexp(z); p=np.exp(z-F); return F,p@C
    return f
if __name__=='__main__':
    for N,l,q,r2,tail in ((2,.1,.5,12,1),(3,.02,.9,30,1),(3,.5,.9,30,1),(3,.5,.9,100,.2),(4,.8,.97,60,.5),(30,.02,.9,12,1),(30,.02,.9,60,1),(30,.02,.9,300,1)):
        f=problem(N,l,q,r2,.1,.1,tail); u=np.ones(N)*l*r2
        for _ in range(3): s=minimize(f,u,jac=True,bounds=[(0,None)]*N,method='L-BFGS-B',options=dict(maxiter=3000,maxfun=4000,ftol=1e-15,gtol=1e-13)); u=s.x
        g0=[]                                # derivative at u_h=0 with the other amounts kept
        for h in range(N):
            v=u.copy();v[h]=0;g0.append(f(v)[1][h])
        print(f'N={N} l={l} q={q} r2={r2}: u/(l r2) in [{u.min()/l/r2:.3f},{u.max()/l/r2:.3f}], x(T)/x(0)={np.exp(s.fun):.4f}, largest d_h at u_h=0 {max(g0):.2e}',flush=True)
