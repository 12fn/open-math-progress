"""Checks of the comparison theorems, from the definition of the delay equation (floating point, with error estimates).
Piecewise Chebyshev method of steps. The mesh is the same on every unit interval, contains 0 and frac(T) (T = zero of v,
where |v|^b loses smoothness) and is graded geometrically towards both, so every breakpoint T+k, k is a mesh point.
Every solution is computed at two resolutions and the difference is used as the error estimate."""
import sys
if sys.flags.optimize: sys.exit('refusing to run under -O')
import numpy as np
from numpy.polynomial import chebyshev as Ch
rng=np.random.default_rng(1)
def ops(m):
    x=-np.cos(np.pi*np.arange(m)/(m-1)); V=Ch.chebvander(x,m-1); Vi=np.linalg.inv(V)
    I=np.array([Ch.chebval(x,Ch.chebint(np.eye(m)[j],lbnd=-1)) for j in range(m)]).T
    return x,Vi,I@Vi
OP={m:ops(m) for m in (12,18)}
def mesh(brk,n):
    pts=set(np.linspace(0,1,n+1))
    for c in brk:
        pts.add(c)
        for k in range(1,34):
            for s in (-1,1):
                y=(c+s*0.5**k*0.5)
                if 0<y<1: pts.add(y)
    p=np.array(sorted(pts)); keep=np.concatenate([[True],np.diff(p)>1e-13]); p=p[keep]; p[-1]=1.0
    return p
def solve(b,w,Tm,m,n,brk=(0.0,1.0),cap=1e4):
    x,Vi,I=OP[m]; p=mesh(brk,n); h=np.diff(p)[:,None]
    X=p[:-1,None]+h*(x+1)/2; U=[1-w*X]
    for k in range(1,Tm):
        f=w*np.abs(U[-1])**b; inc=f@I.T*h/2; tot=np.concatenate([[0],np.cumsum(inc[:,-1])])
        U.append(U[-1][-1,-1]-tot[:-1,None]-inc)
        if U[-1][-1,-1]<-cap: break
    return dict(b=b,w=w,p=p,U=U,Vi=Vi,m=m)
def ev(S,t):
    """v(t), t array in [-1,len]"""
    t=np.asarray(t,float); out=np.ones_like(t); k=np.minimum(np.floor(t).astype(int),len(S['U'])-1)
    for kk in range(0,len(S['U'])):
        i=np.where((k==kk)&(t>0))[0]
        if len(i)==0: continue
        s=t[i]-kk; e=np.clip(np.searchsorted(S['p'],s,side='right')-1,0,len(S['p'])-2)
        c=S['U'][kk][e]@S['Vi'].T; y=2*(s-S['p'][e])/(S['p'][e+1]-S['p'][e])-1
        out[i]=np.sum(c*np.cos(np.arange(S['m'])*np.arccos(np.clip(y,-1,1))[:,None]),axis=1)
    return out
def zero(S):
    for k,U in enumerate(S['U']):
        if U[-1,-1]<=0:
            lo,hi=float(k),float(k+1)
            for _ in range(60):
                mid=(lo+hi)/2
                if ev(S,np.array([mid]))[0]>0: lo=mid
                else: hi=mid
            return hi
    return None
def full(b,w,Tm):
    S=solve(b,w,Tm,12,12); T=zero(S)
    if T is None or T<=1: 
        assert T is None
        return S,solve(b,w,Tm,18,17),None
    for _ in range(2):
        fr=T-np.floor(T); S=solve(b,w,Tm,12,12,(0.,1.,fr)); T=zero(S)
    return S,solve(b,w,Tm,18,17,(0.,1.,T-np.floor(T))),T
worst=0
# ---- Theorem 1: (3.7) for all t, also far past the overshoot; and strict order of T*, and v<0 for t>T*
G={1.0:np.exp(-1),1.2:0.5033025440638847,1.5:0.5843092624535816,2.0:0.6629241815475705,3.0:0.7497734566168014,6.0:0.8571428329381914,10.0:0.9090909090908804}
npairs=0; nover=0
for b,g in G.items():
    ws=np.sort(np.concatenate([rng.uniform(0.05,0.995,24),g*(1+np.array([-1e-2,-1e-4,1e-4,1e-2]) )])); ws=ws[ws<1]
    P=None
    for w in ws:
        S,R,T=full(b,w,12)
        L=min(len(S['U']),len(R['U'])); t=np.linspace(0,L,1500)[1:-1]
        a=ev(S,t); c=ev(R,t); err=np.abs(a-c)+1e-14*(1+np.abs(c)); worst=max(worst,(np.abs(a-c)/(1+np.abs(c))).max())
        assert (T is not None)==(w>g) or T is None and w<g*(1+2e-2), (b,w,T,g)     # crossing may come after t=12
        if w<g: assert T is None
        if T is not None:
            nover+=1; assert (c[t>T+1e-6]<0).all() and (c[t<T-1e-6]>0).all()
        assert (np.diff(c)<=err[1:]+err[:-1]).all()
        if P is not None:
            R0,L0,T0=P; LL=min(L,L0); t=np.linspace(0,LL,1800)[1:-1]
            d=ev(R0,t)-ev(R,t); tol=3e-12*(1+np.abs(ev(R,t)))
            assert (d>-tol).all(),(b,w,d.min()); assert (d[t<3]>0).all()
            if T0 is not None: assert T is not None and T<T0
            npairs+=1
        P=(R,L,T)
print('Theorem 1: %d ordered pairs, %d overshooting solutions, largest relative error estimate %.1e'%(npairs,nover,worst))
# ---- speeds at equal level: S1(x)<S2(x)
for b in (1.0,1.5,2.0,4.0):
    for _ in range(20):
        w1,w2=np.sort(rng.uniform(0.1,0.99,2))
        A=full(b,w1,10)[1]; B=full(b,w2,10)[1]; t=np.linspace(0,9.9,6000)
        a=ev(A,t); c=ev(B,t)
        def pos(a): 
            n=np.argmax(a<=0) if (a<=0).any() else len(a); return n
        i,j=pos(a),pos(c); lev=np.linspace(max(a[i-1],c[j-1]),1,400)[1:-1]
        ta=np.interp(-lev,-a[:i],t[:i]); tc=np.interp(-lev,-c[:j],t[:j])
        s1=w1*np.maximum(ev(A,ta-1),0)**b; s2=w2*np.maximum(ev(B,tc-1),0)**b
        assert (s2-s1>-1e-5).all() and (ta-tc>-1e-5).all()
print('speed order at equal level: passed')
# ---- Theorem 4: algebraic law below the threshold
for b in (1.5,2.0,3.0):
    for f in (0.5,0.8,0.95):
        w=f*G[b]; r=[]
        S=solve(b,w,3000,12,2)
        for k in (375,750,1500,2999): r.append(S['U'][k][-1,-1]*((b-1)*w*(k+1))**(1/(b-1)))
        e=[abs(x-1) for x in r]; assert e[0]>e[1]>e[2]>e[3] and e[3]<0.08,(b,f,r)
        print('  algebraic law beta=%g w=%.2f g: v(t)((b-1)wt)^(1/(b-1)) ='%(b,f),np.round(r,5))
# ---- Tang/linear: beta=1 threshold 1/e
assert full(1.0,0.45,12)[2] is not None and full(1.0,0.36,12)[2] is None
print('all assertions passed')
