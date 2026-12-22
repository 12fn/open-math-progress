"""Referee's rebuild of the example. Facets typed from deletion.md; nothing imported from the author.
Faces are frozensets. Collapses are found here by random search, not read from certificate.txt."""
import itertools as I, random
from collections import defaultdict
E=frozenset(); rnd=random.Random(7)
def sub(s): return (frozenset(c) for r in range(len(s)+1) for c in I.combinations(sorted(s),r))
def cx(F): return {t for f in F for t in sub(f)}
P=lambda s:[frozenset(map(int,w)) for w in s.split()]
def link(X,s): return {t-s for t in X if s<=t}
def facets(X): return {f for f in X if not any(f<g for g in X)}
def free(X):
    F=facets(X); return [f for f in X if f and f not in F and sum(f<g for g in F)==1]
def collapse(X,tries=200):
    """random elementary collapses (codim 1); returns True if a point is reached"""
    V=sorted(frozenset.union(*X)) if X else []
    for _ in range(tries):
        Y=set(X); prog=True
        while prog and len(Y)>2:
            prog=False; c=[f for f in Y if f]; rnd.shuffle(c)
            for f in c:
                if f in Y:
                    up=[f|{v} for v in V if v not in f and f|{v} in Y]
                    if len(up)==1: Y-={f,up[0]}; prog=True
        if len(Y)==2 and E in Y: return True
    return False
def all_trunks(C,n,nonempty):
    return {frozenset(c for c in C if s<=c) for s in sub(n) if s or not nonempty}|{E}
def morphism(C,D,f,nc,nd):
    ok={f(c) for c in C}<=set(D)
    T=all_trunks(C,nc,False); arx=all(frozenset(c for c in C if f(c) in t) in T for t in all_trunks(D,nd,False))
    full=frozenset(C); th=all(frozenset(c for c in C if f(c) in t) in T-{full} for t in all_trunks(D,nd,False)-{frozenset(D)})
    return ok and arx, ok and th
def reduced(C,n):
    tr=lambda s:frozenset(c for c in C if s<=c)
    return all(tr(frozenset([i])) and all(tr(frozenset([i]))!=tr(s) for s in sub(n-{i})) for i in n)
def report(name,C):
    X=cx(C); gaps=sorted(X-set(C),key=lambda s:(len(s),sorted(s))); bad=[]
    for g in gaps:
        L=link(X,g)
        if not collapse(L): bad.append((sorted(g),len(L),'free faces',len(free(L))))
    print(f"{name}: {len(C)} words, {len(X)} faces, {len(gaps)} gaps; not collapsed: {bad}")
    return X,gaps,bad
if __name__=="__main__":
    D=cx(P('135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238'))
    K=D|cx(P('1279 1289 1789')); v=frozenset({9}); m=frozenset({10})
    print('K-9==D',{f for f in K if 9 not in f}==D,'| lk 9 facets',sorted(map(sorted,facets(link(K,v)))))
    C=K-{E,v}; F=D-{E}; H={w|v if 1 in w else w for w in F}
    M=lambda A:{E}|{w|m for w in A}
    dele=lambda w:w-v
    for tag,A,B,G,ns in [('no empty word',C,F,H,range(1,9)),('with empty word',M(C),M(F),M(H),[*range(1,9),10])]:
        nt=frozenset(ns); nsrc=nt|v
        print('==',tag)
        _,g,b=report('source',A); assert not b
        _,g,b=report('target',B); assert len(b)==1
        _,g,b=report('twin  ',G); assert not b
        print(' image equal',{dele(w) for w in A}==B,'| morphism (2020 paper, dissertation)',morphism(A,B,dele,nsrc,nt),
              '| reduced',reduced(A,nsrc),reduced(B,nt))
        dup=lambda w:w|v if 1 in w else w
        print(' twin iso: maps',{dup(w) for w in B}==G,all(dele(dup(w))==w for w in B),morphism(B,G,dup,nt,nsrc),morphism(G,B,dele,nsrc,nt))
    # what is D? cut along the edges in three triangles
    T=[f for f in D if len(f)==3]; deg={e:[t for t in T if e<t] for e in D if len(e)==2}
    three=[e for e in deg if len(deg[e])==3]
    print('edge degrees',sorted(map(len,deg.values())),'chi',sum((-1)**(len(f)-1) for f in D if f),'deg-3 edges',sorted(map(sorted,three)))
    # orient singular circle, glue triangles across degree-2 edges, read the boundary
    cyc=[min(min(e) for e in three)]; pool=set(three)
    while pool:
        e=next(e for e in pool if cyc[-1] in e); pool.discard(e); cyc.append(next(iter(e-{cyc[-1]})))
    arrows={(cyc[i],cyc[i+1]) for i in range(len(cyc)-1)}
    par={}
    def find(a):
        while par.setdefault(a,a)!=a:a=par[a]
        return a
    for t in T:
        for x in t: find((t,x))
    comp={t:t for t in T}
    def fc(a):
        while comp[a]!=a:a=comp[a]
        return a
    for e,ts in deg.items():
        if len(ts)==2:
            comp[fc(ts[0])]=fc(ts[1])
            for x in e: par[find((ts[0],x))]=find((ts[1],x))
    nv=len({find((t,x)) for t in T for x in t}); ne=sum(1 if len(ts)==2 else 3 for ts in deg.values())
    bd=defaultdict(list)
    for e in three:
        a,b=e
        for t in deg[e]:
            p,q=find((t,a)),find((t,b)); s=1 if (a,b) in arrows else -1
            bd[p].append((q,s)); bd[q].append((p,-s))
    assert all(len(x)==2 for x in bd.values())
    st=next(iter(bd)); word=[]; prev=None; cur=st; used=set()
    for _ in range(len(three)*3):
        nx=next((q,s) for q,s in bd[cur] if (q!=prev or len(set(z for z,_ in bd[cur]))==1)); word.append(nx[1]); prev,cur=cur,nx[0]
    print('cut open: components',len({fc(t) for t in T}),'chi',nv-ne+len(T),'closed boundary',cur==st,'boundary word',''.join('+' if s>0 else '-' for s in word),'circle length',len(three))
