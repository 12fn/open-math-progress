"""Exact competitive ratio of 'cycle a word on misses' for any number of pages, own transition graph.
Labels of an offline slot: 0/1 = same page as online cheap/dear slot, 2 = other. Requests are concrete
pages out of 6 names, so a fresh page and pages outside both caches are all covered."""
import sys
from fractions import Fraction as F
from itertools import permutations, product
def arcs():
    T={}   # (label pair, online action or hit) -> set of (new label pair, offline (cheap,dear))
    for x,y in permutations(range(6),2):
        lab=lambda on,q:(tuple(on.index(z) if z in on else 2 for z in q))
        s=lab((0,1),(x,y))
        for r in range(6):
            offs=[((x,y),(0,0))] if r in (x,y) else [((r,y),(1,0)),((x,r),(0,1))]
            ons=[(None,(0,1))] if r<2 else [(0,(r,1)),(1,(0,r))]
            for a,on in ons:
                for q,b in offs: T.setdefault((s,a),set()).add((lab(on,q),b))
    return T
T=arcs(); S=sorted({s for s,_ in T}); I={s:i for i,s in enumerate(S)}
ARC={a:[(I[s],I[t],b) for (s,x),v in T.items() if x==a for t,b in v] for a in (None,0,1)}
def ratio(word,w,R=F(1)):
    n=len(word); K=len(S)
    q=w.denominator; p=w.numerator; c=(q,p)
    G=[]
    for i,a in enumerate(word):
        for s,t,b in ARC[a]: G.append((i*K+s,((i+1)%n)*K+t,c[a],b[0]*q+b[1]*p))
        for s,t,b in ARC[None]: G.append((i*K+s,i*K+t,0,b[0]*q+b[1]*p))
    while True:
        d=[0]*(n*K); pre=[None]*(n*K); P,Q=R.numerator,R.denominator
        E=[(u,v,Q*x-P*y,x,y) for u,v,x,y in G]; bad=None
        for it in range(n*K+1):
            ch=None
            for e in E:
                z=d[e[0]]+e[2]
                if z>d[e[1]]: d[e[1]]=z; pre[e[1]]=e; ch=e[1]
            if ch is None: return R
            if it%4==3 or it==n*K:       # look for a cycle in predecessor graph
                seen={}
                for s0 in range(n*K):
                    u=s0; 
                    while u is not None and u not in seen:
                        seen[u]=s0; u=pre[u][0] if pre[u] else None
                    if u is not None and seen[u]==s0:
                        X=Y=0; v=u
                        while True:
                            e=pre[v]; X+=e[3]; Y+=e[4]; v=e[0]
                            if v==u: break
                        if Y==0: return None
                        bad=F(X,Y); break
                if bad is not None: break
        assert bad>R; R=bad
if __name__=='__main__':
    if sys.argv[1]=='check':
        for w in map(F,'1 4/3 5/3 2 5/2 3 31/10 10/3 7/2 4 5 8 20 100'.split()):
            r=ratio((0,1),w); g=ratio((0,0,1,0,1),w); z=ratio((0,0,0,1,0,1,0,0),w)
            print(w,'FIFO',r,r==max(F(2),3*(1+w)/4),'five',g,g==1+2*w/3,'cccEcEcc',z,'(3+w)/2 =',(3+w)/2)
    else:
        w=F(sys.argv[1]); best=[]
        for n in range(1,int(sys.argv[2])+1):
            for u in product((0,1),repeat=n):
                if min(u[i:]+u[:i] for i in range(n))!=u: continue
                if any(n%d==0 and u==u[:d]*(n//d) for d in range(1,n)): continue
                if sum(u)==0 or sum(u)==n: continue
                r=ratio(u,w); 
                if r is not None: best.append((r,n,''.join('cE'[a] for a in u)))
        best.sort(); print('w',w,[(str(a),float(a),c) for a,b,c in best[:6]])
