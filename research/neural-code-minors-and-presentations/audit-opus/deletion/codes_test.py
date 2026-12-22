"""(a) words needed on the same complexes; (b) random codes: invariance statements used in deletion.md."""
import random, itertools as I
from example import *
D=cx(P('135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238')); K=D|cx(P('1279 1289 1789')); v=frozenset({9}); m=frozenset({10})
bad=lambda X:{f for f in X if not collapse(link(X,f),60)}
C=bad(K); T={w-v for w in C}
print("K: faces with non-collapsible link",len(C),"| empty,9 among them:",E in C,v in C)
report("small source",C); report("small target",T)
name=lambda S:' '.join(sorted((''.join(map(str,sorted(w))) for w in S),key=lambda s:(len(s),s)))
print(" source:",name(C)); print(" target:",name(T)); print(" target facets are those of D:",cx(T)==D)
print(" morphism",morphism(C,T,lambda w:w-v,frozenset(range(1,10)),frozenset(range(1,9))),"reduced",reduced(C,frozenset(range(1,10))),reduced(T,frozenset(range(1,9))))
M=lambda A:{E}|{w|m for w in A}
report("small source with empty word",M(C)); report("small target with empty word",M(T))
print(" morphism",morphism(M(C),M(T),lambda w:w-v,frozenset(range(1,11)),frozenset([*range(1,9),10])),"reduced",reduced(M(C),frozenset(range(1,11))),reduced(M(T),frozenset([*range(1,9),10])))
# (b)
def acyclic(X):
    F=[f for f in X if f]
    if not F: return False
    by={}
    for f in F: by.setdefault(len(f),[]).append(f)
    rk={}
    for d in by:
        if d==1: rk[1]=1; continue
        ix={f:i for i,f in enumerate(by[d-1])}; piv={}; r=0
        for f in by[d]:
            row=0
            for x in f: row^=1<<ix[f-{x}]
            while row:
                h=row.bit_length()
                if h in piv: row^=piv[h]
                else: piv[h]=row; r+=1; break
        rk[d]=r
    return all(len(by[d])==rk[d]+rk.get(d+1,0) for d in by)
def good(C):
    X=cx(C); return all(acyclic(link(X,g)) for g in X-set(C))
def great(C):
    X=cx(C); return all(collapse(link(X,g)) for g in X-set(C))
rnd.seed(5); n=im=tr=0
while n<1500:
    k=rnd.randint(3,6); N=frozenset(range(1,k+1)); W=[s for s in sub(N)]
    Cc=set(rnd.sample(W,rnd.randint(2,min(len(W),14))))
    X=cx(Cc)
    if rnd.random()<.7: Cc|={f for f in X if not acyclic(link(X,f))}       # force good
    g=good(Cc); assert g==great(Cc); n+=1
    if not g: continue
    sig=[rnd.choice(W) for _ in range(rnd.randint(1,6))]                    # arbitrary morphism, always-on neurons allowed
    J={frozenset(j for j,s in enumerate(sig) if s<=c) for c in Cc}; assert great(J); im+=1
    t=rnd.choice(W); Tt={c for c in Cc if t<=c}
    if Tt: assert great(Tt); tr+=1
print("random codes",n,"| good = great on all; good preserved by",im,"images and",tr,"trunks")
