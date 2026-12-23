"""Floating-point check from the paper's definition (equation 7), written without the Dirichlet reduction.
Limits come from quantiles of T(2B-1) with T, B independent beta variables, T_U or T_L chosen by the sign-test p-value.
1. coverage error of the melded upper limit U and of the limit G that never switches (always T_U), at Delta just above each limit;
2. G <= U, equal when p_U > alpha;  3. mean width of the two-sided intervals.
usage: verify_definition.py n [n ...]"""
import sys, numpy as np
from scipy.special import betainc, betaln, gammaln
g,w=np.polynomial.legendre.leggauss(300)
def tail(D,x,m,n,a,b):
    """P(T(2B-1)>=D), T~Beta(a,b), B~Beta(x+1,m-x), vectors; integrates over T with t=lo+(1-lo)sin^2"""
    out=np.empty(len(x))
    for i in range(len(x)):
        d,X,M,A,Bb=D[i],x[i],m[i],a[i],b[i]
        sfB=(lambda c: (c<=1)*1.0) if X==M else (lambda c: 1-betainc(X+1,M-X,np.clip(c,0,1)))
        if Bb==0: out[i]=sfB(np.array((1+d)/2)); continue
        if A==0: out[i]=float(d<=0); continue
        if d==0: out[i]=sfB(np.array(.5)); continue
        s0=abs(d); base=betainc(A,Bb,s0) if d<0 else 0.0        # for d<0 and T<=|d| the event is certain
        s=np.sin((g+1)*np.pi/4)**2; js=np.sin((g+1)*np.pi/2)*np.pi/4*w
        t=s0+(1-s0)*s
        f=np.exp((A-1)*np.log(t)+(Bb-1)*np.log((1-s0)*(1-s))-betaln(A,Bb))*(1-s0)*js
        out[i]=base+np.sum(f*sfB((1+d/t)/2))
    return out
def limits(n,al,never):
    c=np.array([(x,m) for m in range(n+1) for x in range(m+1)]); x,m=c.T
    pU=np.array([1.0 if X==M else 1-betainc(X+1,M-X,.5) for X,M in c])
    lowT=(pU<=al)&(not never)
    a=np.where(lowT,m,m+1); b=np.where(lowT,n-m+1,n-m)
    lo=-np.ones(len(x)); hi=np.ones(len(x))
    for _ in range(44):
        mid=(lo+hi)/2; p=tail(mid,x,m,n,a,b); lo,hi=np.where(p>al,mid,lo),np.where(p>al,hi,mid)
    U=hi.copy(); U[(x==m)&(m==n)]=1; return x,m,pU,U
def worst(n,x,m,U):
    lc=gammaln(n+1)-gammaln(n-m+1)-gammaln(x+1)-gammaln(m-x+1); best=(-1,)
    for u in np.unique(np.round(U[U<1-1e-9],10)):
        D=u+1e-8; th=np.linspace(max(abs(D),1e-9),1,81)[:,None]; be=np.clip((1+D/th)/2,0,1); ok=U<D
        pr=np.exp(lc[ok])*th**m[ok]*(1-th)**(n-m[ok])*be**x[ok]*(1-be)**(m[ok]-x[ok]); e=pr.sum(1)
        if e.max()>best[0]: best=(e.max(),D,th[e.argmax(),0])
    return best
if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        for al in (.005,.025,.1,.3,.45,.5,.55,.7,.9,.99):
            x,m,pU,U=limits(n,al,False); _,_,_,G=limits(n,al,True)
            assert (G<=U+1e-9).all() and np.allclose(G[pU>al],U[pU>al],atol=1e-9)
            e,f=worst(n,x,m,U),worst(n,x,m,G)
            assert max(e[0],f[0])<=al+1e-9, 'error above the level'
            idx={(a,b):i for i,(a,b) in enumerate(zip(x,m))}; r=np.array([idx[b-a,b] for a,b in zip(x,m)])
            wU=(U+U[r]).mean(); wG=(G+G[r]).mean()       # lower limit is -U at (m-x,m)
            print(f"n {n} level {al}: melded worst error - level {e[0]-al:+.2e} (Delta {e[1]:.4f}, theta {e[2]:.3f}); "
                  f"no switch {f[0]-al:+.2e}; largest gain {(U-G).max():.4f}; two-sided mean width {wU:.4f} -> {wG:.4f}",flush=True)
