# Independent check: E-value from the full GLS information matrix, all connected saturated designs.
import numpy as np, itertools, sys, time
rng=np.random.default_rng(20261222)
def toep(r): k=len(r); return np.array([[r[abs(i-j)] for j in range(k)] for i in range(k)])
def rho(k,mode):
    # 1-theta*g, g nondecreasing; theta random or at the PD / nonnegativity boundary
    m=mode%5
    if m==0: g=np.cumsum(rng.random(k-1))
    elif m==1: g=np.cumsum(rng.random(k-1)**12)+1e-3
    elif m==2: g=np.cumsum(rng.random(k-1)*(rng.random(k-1)<.35))+1e-3
    elif m==3: j=rng.integers(1,k); g=np.r_[np.full(j-1,rng.random()),np.ones(k-j)]+1e-3*np.arange(1,k)
    else: g=np.arange(1,k)**(rng.random()*2.2)*(1+.1*rng.random()); g=np.maximum.accumulate(g*(1+.1*rng.random(k-1)))
    g=g/g[-1]
    # shift all nonzero lags by the least amount making 1-theta*g PD for small theta (nugget), often tight
    P=np.eye(k)-1/k; G=toep(np.r_[0,g]); top=np.linalg.eigvalsh(P@G@P)
    # -G on the complement of 1 needs shift > largest eigenvalue there
    H=np.linalg.svd(np.ones((1,k)))[2][1:]; sh=max(0,np.linalg.eigvalsh(H@G@H.T)[-1])
    g=g+sh+10.**-rng.integers(1,5); g=g/g[-1]
    ok=lambda t: np.linalg.eigvalsh(toep(np.r_[1,1-t*g]))[0]>1e-7*t
    t=1.
    while not ok(t):
        t*=.9; assert t>1e-9
    if t<1:
        lo,hi=t,t/.9
        for _ in range(30):
            md=(lo+hi)/2
            if ok(md): lo=md
            else: hi=md
        t=lo
    if rng.random()<.4: t*=rng.random()*.98+.01
    return np.r_[1,1-t*g]
def designs(b,k):
    first=tuple(range(k))
    def rec(bl,n):
        if len(bl)==b: yield tuple(bl); return
        for t in range(n):
            for s in range(k):
                new=[None]*k; new[s]=t; q=n
                for i in range(k):
                    if i!=s: new[i]=q; q+=1
                yield from rec(bl+[tuple(new)],q)
    yield from rec([first],k)
def Evals(Ds,b,k,R):
    v=b*(k-1)+1; W=np.linalg.inv(R); o=np.ones(k)
    P=W-np.outer(W@o,W@o)/(o@W@o)
    C=np.zeros((len(Ds),v,v)); D=np.array(Ds)
    for p in range(b):
        for i in range(k):
            for j in range(k): np.add.at(C,(np.arange(len(Ds)),D[:,p,i],D[:,p,j]),P[i,j])
    e=np.linalg.eigvalsh(C); assert (abs(e[:,0])<1e-6*e[:,-1]).all() and (e[:,1]>1e-12).all()
    return 1/e[:,1]
if __name__=="__main__":
    for b,k,N in [(2,3,1500),(2,4,1500),(2,5,1500),(2,6,800),(2,7,800),(2,8,500),(2,9,300),(2,10,200),(3,2,50),(3,3,800),(3,4,600),(3,5,200),(3,6,80),(4,3,300),(4,4,8),(5,3,6)]:
        t=time.time(); Ds=list(designs(b,k)); mids={(k-1)//2,k//2}
        cen=[]
        for n,D in enumerate(Ds):
            c=set(D[0]).intersection(*D[1:]) if b>1 else set()
            cen.append(len(c)==1 and all(d.index(next(iter(c))) in mids for d in D))
        cen=np.array(cen); worst=9; spread=0; neg=0; ties=0
        for n in range(N):
            r=rho(k,n); e=Evals(Ds,b,k,toep(r)); m=e[cen].max(); spread=max(spread,np.ptp(e[cen])/m)
            d=1-r; neg+= any(d[a]+d[c]-d[a+c]<-1e-9 for a in range(1,k) for c in range(1,k-a))
            w=(e[~cen].min()-m)/m if (~cen).any() else 0
            worst=min(worst,w); strict=(np.diff(r)<-1e-7).all(); ties+= strict and w<1e-9
        print(f"b={b} k={k} designs={len(Ds)} central={cen.sum()} trials={N} nonsubadditive={neg} worst_rel_margin={worst:.3e} central_spread={spread:.1e} strict_rho_ties={ties} {time.time()-t:.0f}s",flush=True)
