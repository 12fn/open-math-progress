"""Independent solver. States = normalised offline cost vectors in online-relative page names.
usage: game.py NPAGES w [w ...]   (w rational). All integer arithmetic."""
import sys
from fractions import Fraction as F
from itertools import permutations
import numpy as np
INF=1<<40
def build(n,w,hits,maxs=3_000_000):
    c=[w.denominator,w.numerator]                 # scaled slot costs
    C=list(permutations(range(n),2)); ix={x:i for i,x in enumerate(C)}
    D=[[c[0]*(x[0]!=y[0])+c[1]*(x[1]!=y[1]) for y in C] for x in C]
    has=[[i for i,x in enumerate(C) if r in x] for r in range(n)]
    def offline(V,r):                              # full work function (paid moves allowed), so offsets stay <=1+w
        return [min(V[i]+D[i][j] for i in has[r]) for j in range(len(C))]
    def canon(U,perm):                             # perm: old name -> new name
        T=[INF]*len(C)
        for i,(x,y) in enumerate(C): T[ix[perm[x],perm[y]]]=U[i]
        return T
    def norm(T):
        # outside pages are interchangeable: minimise over their permutations
        best=None
        for s in permutations(range(2,n)):
            p=[0,1,*s]; Z=tuple(canon(T,p))
            if best is None or Z<best: best=Z
        return best
    start=[D[ix[0,1]][j] for j in range(len(C))]
    ids={norm(start):0}; L=[norm(start)]; E=[]     # (src,request,action,dst,online cost,opt increase)
    k=0
    while k<len(L):
        V=L[k]
        for r in range(0 if hits else 2,n):
            U=offline(V,r); m=min(U); U=[u-m if u<INF else INF for u in U]
            if r<2: opts=[(0,0,list(range(n)))]
            else:
                opts=[]
                for a in (0,1):
                    p=list(range(n)); p[r]=a; p[a]=r; opts.append((a,c[a],p))
            for a,cost,p in opts:
                T=norm(canon(U,p))
                if T not in ids:
                    ids[T]=len(L); L.append(T)
                    if len(L)>maxs: raise MemoryError
                E.append((k,r,a,ids[T],cost,m))
        k+=1
    return L,np.array(E,dtype=np.int64)
def admissible(L,E,n,w,R,limit=None):
    """least fixpoint of f(s)=max(0,max_r min_a cost-R*dopt+f(s')). finite => R admissible.
    f0 iterates are lower bounds of the best the adversary can force in t steps."""
    N=len(L); P,Q=R.numerator,R.denominator
    wt=Q*E[:,4]-P*E[:,5]; f=np.zeros(N,dtype=np.int64)
    key=E[:,0]*n+E[:,1]; dst=E[:,3]
    # a finite least fixpoint is at most (N * max drop)
    cap=limit or None
    it=0
    while True:
        g=np.full(N*n,1<<60,dtype=np.int64); np.minimum.at(g,key,wt+f[dst])
        g=g.reshape(N,n); g[g==1<<60]=-(1<<60); h=np.maximum(0,np.maximum(f,g.max(1)))
        it+=1
        if (h==f).all(): return True,it,F(int(f.max()),Q*w.denominator)
        f=h
        if cap and f[0]>cap*Q*w.denominator: return False,it,F(int(f[0]),Q*w.denominator)
def value(L,E,n,w,lo,hi,steps,cap):
    for _ in range(steps):
        R=(lo+hi)/2
        ok,_,_=admissible(L,E,n,w,R,cap)
        if ok: hi=R
        else: lo=R
    return lo,hi
if __name__=='__main__':
    n=int(sys.argv[1])
    for s in sys.argv[2:]:
        w=F(s)
        for hits in (False,True):
            L,E=build(n,w,hits)
            FI=max(F(2),3*(1+w)/4); G=1+2*w/3
            ok,it,pot=admissible(L,E,n,w,FI,2000)
            eps=F(1,200)
            no=admissible(L,E,n,w,FI-eps,400)
            lo,hi=value(L,E,n,w,F(1),FI,9,300)
            print(f"w={w} pages={n} hits={hits} states={len(L)} FIFO={float(FI):.4f} admissible={ok},pot={float(pot):.2f}; FIFO-1/200 admissible={no[0]}; game value in [{float(lo):.4f},{float(hi):.4f}] five-word={float(G):.4f}",flush=True)
