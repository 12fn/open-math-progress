from ast import literal_eval
# cruel-adversary game on a universe of L+1 pages (L=#slots). independent of author's code.
# finds max cycle mean of the online-controlled graph => best ratio forced by cruel adversary = 1/mean
import itertools,sys
import numpy as np
from fractions import Fraction
def build(n,ks,cs,cap=400000):
    m=len(ks);pages=[(i,x) for i in range(m) for x in range(cs[i])]
    L=n+sum(ks); assert len(pages)==L+1
    slots=[i for i in range(m) for _ in range(ks[i])]+[-1]*n
    # unordered placements: tuple(frozenset per class)
    conf=set()
    for hole in pages:
        P=[q for q in pages if q!=hole]
        for sh in itertools.combinations(P,n):
            rest=[q for q in P if q not in sh]
            if all(sum(q[0]==i for q in rest)==ks[i] for i in range(m)):
                conf.add((frozenset(sh),)+tuple(frozenset(q for q in rest if q[0]==i) for i in range(m)))
    conf=sorted(conf,key=str);ix={c:i for i,c in enumerate(conf)}
    N=len(conf)
    dist=np.array([[sum(len(b-a) for a,b in zip(c,d)) for d in conf] for c in conf],dtype=np.int16)
    has={p:np.array([any(p in s for s in c) for c in conf]) for p in pages}
    hole=[next(q for q in pages if not has[q][i]) for i in range(N)]
    # successor placements of online
    succ=[]
    for c,h in zip(conf,hole):
        o=[]
        for cl in (0,1+h[0]):
            for q in c[cl]:
                d=list(c);d[cl]=(c[cl]-{q})|{h};o.append(ix[tuple(d)])
        succ.append(o)
    upd={}
    st={};order=[];edges=[]
    def key(on,w): return (on,w.tobytes())
    for i in range(N):
        w=np.zeros(N,np.int16);k=key(i,w)
        st[k]=len(order);order.append((i,w))
    j=0
    while j<len(order):
        on,w=order[j]; p=hole[on]
        sv=np.nonzero(has[p])[0]
        nw=(w[sv][:,None]+dist[sv]).min(0);d=int(nw.min());nw=(nw-d).astype(np.int16)
        e=[]
        for s in succ[on]:
            k=key(s,nw)
            if k not in st:
                if len(order)>=cap: return None
                st[k]=len(order);order.append((s,nw))
            e.append(st[k])
        edges.append((d,e));j+=1
    return conf,order,edges,L
def feasible(edges,r,iters=4000):
    # potentials for r*d-1 : returns True if no positive cycle
    p,q=r.numerator,r.denominator
    src=[];dst=[];wt=[]
    for a,(d,e) in enumerate(edges):
        for b in e: src.append(a);dst.append(b);wt.append(p*d-q)
    src=np.array(src);dst=np.array(dst);wt=np.array(wt,np.int64)
    H=np.zeros(len(edges),np.int64)
    for t in range(iters):
        G=H.copy();np.maximum.at(G,src,wt+H[dst])
        if (G==H).all(): return True,H
        H=G
    return False,None
if __name__=="__main__":
    n=int(sys.argv[1]);ks=literal_eval(sys.argv[2]);cs=literal_eval(sys.argv[3])
    r=build(n,ks,cs)
    if r is None: print(n,ks,cs,"cap");sys.exit()
    conf,order,edges,L=r
    print("n",n,"ks",ks,"pages",cs,"L",L,"placements",len(conf),"states",len(order),end=" ")
    for x in [Fraction(L),Fraction(L)+Fraction(1,20)]+[Fraction(L)-Fraction(i,4) for i in range(1,8)]:
        ok,_=feasible(edges,x)
        print(f"{float(x)}:{'forced' if ok else 'no'}",end=" ")
    print()
