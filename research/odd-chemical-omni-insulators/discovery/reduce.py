from split import *
import numpy as np
from itertools import product
def moves(a,b):
    n=len(a)
    for i in range(n):
        idx=[j for j in range(n) if j!=i and not b[i,j]]
        for r in range(1,min(4,len(idx))+1):
            for c in combinations(idx,r):
                for Y in product([-1,1],repeat=r):
                    if 2*sum(y*a[i,x] for x,y in zip(c,Y))+sum(y*z*a[x,w] for x,y in zip(c,Y) for w,z in zip(c,Y)): continue
                    u=a[i]+sum(y*a[x] for x,y in zip(c,Y));u[i]=0
                    if np.max(abs(u))>1:continue
                    h=a.copy();h[i]=h[:,i]=u
                    w=b.copy()
                    for x,y in zip(c,Y):
                        w[x]-=y*w[i]
                        w[:,x]-=y*w[:,i]
                    yield h,w
def encode(a):
    return ''.join(str(int(v+1)) for v in a[np.tril_indices(len(a),-1)])
def ok(a,b):
    for i in range(len(a)):
        l=tuple(np.nonzero(a[i])[0])
        @lru_cache(None)
        def parts(L,k):
            if len(L)<=k:return True
            if k==1:return sum(a[i,x]*a[i,y]*b[x,y] for x,y in combinations(L,2))==0 and parts(L,2)
            return any(parts((L[0],)+S,1) and parts(tuple(x for x in L[1:] if x not in S),k-1) for r in range(len(L)-k+1) for S in combinations(L[1:],r))
        if not parts(l,3):return False
    return True
def search(n,word):
    a=np.zeros((n,n),dtype=int)
    a[np.tril_indices(n,-1)]=[int(x)-1 for x in word]
    a+=a.T
    b=np.rint(np.linalg.inv(a)*32).astype(int)
    from heapq import heappush,heappop
    q=[]; seen=set()
    def add(a,b):
        d=abs(a).sum(axis=1)
        m=n+2*np.maximum(d-3,0).sum()
        key=tuple(sorted(zip(d,abs(b).sum(axis=1),np.count_nonzero(b,axis=1))))
        if key in seen:return
        seen.add(key)
        if m<=57 and ok(a,b):
            print('possible',n,m,encode(a),flush=True)
            split(n,encode(a))
        heappush(q,(m,len(seen),a,b))
    add(a,b)
    for _ in range(100):
        if not q:break
        m,_,a,b=heappop(q)
        for h,w in moves(a,b):add(h,w)
    print('tried',len(seen),flush=True)
if __name__=='__main__':
    search(9,open(Path(__file__).with_name('s9')).read().split()[1])
    for line in open(Path(__file__).with_name('fig.out')):
        if line.startswith('ok'):search(11,line.split()[3])
