"""Referee's floating-point tests (not proofs): (C) at the five examples, and the limit problem of Theorem 3."""
import numpy as np
from scipy.optimize import minimize
th=np.linspace(0,1,401)[1:-1];ws=1/(1+np.exp(-np.linspace(-40,40,4001)))[:,None]
for k,a in dict(E1=(3.9,.036),E2=(.27,.99),E3=(3.9,.066),R1=(.3,.99),R2=(4.5,.03)).items():
    L=[lambda x,c=c:c*x+c/3*x*x for c in a]
    f=lambda x:np.logaddexp(np.log(ws)-L[0](x),np.log1p(-ws)-L[1](x))
    d=f(3*th[None])-th*f(np.array([[3.]]));print(k,'min over w,x of ln phi - chord = %.4f'%d.min(),'(C) fails' if d.min()<0 else '(C) holds')
# x'=g+(q r2 w-g1-f)x, w'=-r2 w+f: exact w piecewise, x by exact integrating factor + Gauss quadrature
gx,gw=np.polynomial.legendre.leggauss(16)
def lnG(u,l,T,g,g1,r2,q,panels=60):
    N=len(u);ed=[];
    for h in range(N): ed+=[(h,h+l,u[h]/l),(h+l,h+1. if h<N-1 else T,0.)]
    # Phi(s)=int_0^s (kappa w-g1-f), kappa w = q(f-w') -> Phi = -(1-q)U - q w - g1 s
    S=[];W=[];P=[];U=0.;w=0.
    for a,b,f in ed:
        # grid refined at both ends on the scale 1/(r2+f)
        z=np.unique(np.r_[0,np.geomspace(1e-7,.5,panels//2),1-np.geomspace(1e-7,.5,panels//2),1]);t0=a+(b-a)*z[:-1];h=(b-a)*np.diff(z)
        s=(t0[:,None]+h[:,None]*(gx+1)/2).ravel();wt=(h[:,None]*gw/2).ravel()
        ww=w*np.exp(-r2*(s-a))+f/r2*(1-np.exp(-r2*(s-a)));S.append(s);W.append(wt);P.append(-(1-q)*(U+f*(s-a))-q*ww-g1*s)
        w=w*np.exp(-r2*(b-a))+f/r2*(1-np.exp(-r2*(b-a)));U+=f*(b-a)
    PT=-(1-q)*U-q*w-g1*T;P=np.concatenate(P);W=np.concatenate(W)
    from scipy.special import logsumexp
    return logsumexp(np.r_[np.log(g/g1)+PT,np.log(g*W)+PT-P])
def solve(N,l,T,r2,q):
    F=lambda z:lnG(np.exp(z),l,T,1.,1.,r2,q);best=None
    for s in (.3,.7,1.5):
        z=np.full(N,np.log(s*l*r2/q));old=np.inf
        for k in range(40):                 # restarted simplex until nothing moves
            r=minimize(F,z,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-14,maxiter=3000,maxfev=3000,initial_simplex=np.vstack([z,z+.1*np.eye(N)*(-1)**k])))
            z=r.x
            if old-r.fun<1e-13: break
            old=r.fun
        if best is None or r.fun<best.fun: best=r
    return best
for N,l,T in ((2,.02,2.),(3,.02,3.),(3,.3,2.6),(3,.8,3.)):
    q=max(.5,1-(1-l)/(8*l))
    for r2 in (50,200,800,3200,12800):
        b=solve(N,l,T,r2,q);u=np.exp(b.x);print('N',N,'l',l,'T',T,'q %.3f'%q,'r2',r2,'u/(4 l r2)',np.round(u/(4*l*r2),4),'u q/(l r2)',np.round(u*q/(l*r2),4),flush=True)
