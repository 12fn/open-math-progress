"""parameter.md A from scratch, all q residues (easy ones included). q=2 with the actual H;
q=3,4,5 with a reduced cap H' (must be >= the largest entry of a minimal noncanonical vector to work;
the partition test detects failure). Each inventory must be covered once, with the brute-force score."""
import itertools,sys
from math import factorial
sys.path.insert(0,'.')
from indep import scorer
sys.setrecursionlimit(10**6)
def vecs(q,s):
    if q==1: yield (s,); return
    for a in range(s+1):
        for r in vecs(q-1,s-a): yield (a,)+r
def run(q,H=None,test=None):
    good=[v for s in range(1,q+1) for v in vecs(q,s) if (sum(i*x for i,x in enumerate(v))-1)%q==0]
    mn=[v for v in good if not any(u!=v and all(a<=b for a,b in zip(u,v)) for u in good)]
    un=[tuple(int(i==j) for i in range(q)) for j in range(q)]
    V=mn+un; sc=[1]*len(mn)+[0]*q; t=len(V)
    real=2*t*factorial(q)*q**q; H=H or real
    B0=max(sum(H*sum(v) for v in V),0) if H==real else sum(H*sum(v) for v in V)
    lim=min(B0,test) if test else B0
    can={(0,)*q:(0,(0,)*t)}; size=0
    boxes=[((0,)*t)] if H>0 else []
    for s in range(1,lim+1):
        for b in vecs(q,s):
            best=None
            for j,v in enumerate(V):
                if all(x>=y for x,y in zip(b,v)):
                    p,a=can[tuple(x-y for x,y in zip(b,v))]
                    a=a[:j]+(a[j]+1,)+a[j+1:]; c=(p+sc[j],a)
                    if best is None or (-c[0],c[1])<(-best[0],best[1]): best=c
            can[b]=best
            if max(best[1])<=H: boxes.append(best[1])
    f=scorer(q); cov={}
    T=lim if lim<=60 else 60
    for a in boxes:
        fr=[j for j in range(t) if a[j]==H]
        st=[sum(a[j]*V[j][i] for j in range(t)) for i in range(q)]
        if sum(st)>T: continue
        def rec(k,b,s):
            if k==len(fr):
                assert b not in cov,('dup',b); cov[b]=s; return
            v=V[fr[k]]
            while sum(b)<=T:
                rec(k+1,b,s); b=tuple(x+y for x,y in zip(b,v)); s+=sc[fr[k]]
        rec(0,tuple(st),sum(x*y for x,y in zip(a,sc)))
    n=0
    for s in range(T+1):
        for b in vecs(q,s): n+=1; assert cov.get(b)==f(b),(b,cov.get(b),f(b))
    print('q',q,'t',t,'H used',H,'proved H',real,'boxes',len(boxes),'inventories covered once',n,'to size',T,flush=True)
run(2); run(3,3,30); run(4,4,28); run(5,5,18)
