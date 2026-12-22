"""Case II, n=2.  Decisions allowed only at multiples of dt; between them the chain runs exactly.
State (x, last seen state y of the other channel, k steps since).  No interpolation: beliefs sit on the
two exact orbits from 0 and 1.  Any switches (from good or bad, repeated at an instant) are allowed.
This restricts the policy class, so the value must be <= the formula and converge to it as dt->0."""
import numpy as np, math
from formulas_check import root,rho
def solve(a,c,dt,tol=1e-10):
    d=(1-a)/a; K=int(math.ceil(16*a/dt)); e=math.exp(-dt/a); k=np.arange(K+1)
    p=np.array([a-a*np.exp(-k*dt/a), a+(1-a)*np.exp(-k*dt/a)])   # p[y,k]
    p[:,K]=a
    up=a*(1-e); sg=a+(1-a)*e
    r0=a*dt-a*a*(1-e); r1=a*dt+(1-a)*a*(1-e)
    nx=np.minimum(k+1,K); v=np.zeros((2,2,K+1))   # v[x,y,k]
    for it in range(10**6):
        W=np.empty_like(v)
        W[0]=r0+(1-up)*v[0][:,nx]+up*v[1][:,nx]; W[1]=r1+(1-sg)*v[0][:,nx]+sg*v[1][:,nx]
        U=W
        for _ in range(4):
            Sw=np.stack([(1-p)*U[0,x,0]+p*U[1,x,0]-c for x in (0,1)]); U=np.maximum(W,Sw)
        df=U-v
        if df.max()-df.min()<tol*dt: break
        v=U-U[0,0,0]
    g=(df.max()+df.min())/2/dt
    adv=Sw-W
    return g,p,adv
def policy(p,adv,q):
    """smallest belief above which switching from bad is preferred, monotone?, any switch from good?"""
    P=np.concatenate([p[0],p[1]]);Ad=np.concatenate([adv[0,0],adv[0,1]]);o=np.argsort(P);P,Ad=P[o],Ad[o]
    on=Ad>1e-13; i=np.argmax(on) if on.any() else len(P)
    return (P[i] if i<len(P) else None),(on[i:].all()),bool((adv[1]>1e-13).any()),adv[1].max()
if __name__=="__main__":
    print("gamma  c/g^2     c        formula    dt-values (3)                      Richardson-err  thr(num) thr(formula) mono leaveGood maxAdvGood/c")
    for a in (.15,.4,.7,.92):
        for s in (0.,.02,.3,.7,.98,1.,1.02,1/a):
            c=s*a*a
            if 0<c<a*a*(1-1e-12): r=root(a,c); F=rho(a,r); q=a*(1-r)
            elif c==0: F=1-(1-a)**2; q=0.
            else: F=a; q=None
            G=[]
            tau=(-a*math.log(1-q/a)) if q else a
            base=min(a/25, tau/3 if q else 1)
            for m in (1,2,4):
                g,p,adv=solve(a,c,base/m); G.append(g)
            R=(8*G[2]-6*G[1]+G[0])/3
            th,mono,lg,ma=policy(p,adv,q)
            print(f"{a:.2f} {s:7.3f} {c:9.6f} {F:.8f}  "+" ".join(f"{x:.8f}" for x in G)+f"  {R-F:+.1e} {th if th is None else round(th,5)} {q if q is None else round(q,5)} {mono} {lg} {ma/c if c else ma:.4f}",
                  "" if max(G)<=F+1e-7 else "  <-- EXCEEDS")
