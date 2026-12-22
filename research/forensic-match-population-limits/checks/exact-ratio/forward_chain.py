"""Brute force forward in time. A whole population of D=2N gametes is followed
with its actual alleles (up to renaming). Every parental draw, bit and mutation
of every offspring gamete is enumerated. No ancestry or coalescence is used.
Stationary law of the chain, then two people = four gametes sampled without
replacement (or two gametes) are compared allele by allele. The result is
compared with the equations in charges.py. Needs numpy and python-flint.
The exact cases take about a minute. With the argument `long` the program
instead does N=2, L=3 in floating point, which takes some minutes more."""
import sys, numpy as np
from itertools import permutations, product
from functools import lru_cache
from collections import defaultdict
from fractions import Fraction as Fr
from charges import closure, solve
def rename(col):
    d={}; return tuple(d.setdefault(x,len(d)) for x in col)
@lru_cache(None)
def canon(pop):   # pop: tuple over gametes of tuples of alleles per locus; order of gametes irrelevant
    L=len(pop[0]); best=None
    for g in permutations(range(len(pop))):
        cols=sorted(rename([pop[i][l] for i in g]) for l in range(L)); t=tuple(cols)
        if best is None or t<best: best=t
    return tuple(zip(*best))
def pairings(xs):
    if not xs: yield (); return
    a=xs[0]
    for i in range(1,len(xs)):
        for r in pairings(xs[1:i]+xs[i+1:]): yield ((a,xs[i]),)+r
def trans(pop,q,scheme):
    D=len(pop); L=len(pop[0]); u=1-q; out=defaultdict(type(q))
    if scheme=='U': env=[[(i,j) for i in range(D) for j in range(D)]]
    else: env=list(pairings(tuple(range(D))))
    for e in env:
        one=defaultdict(type(q))               # law of one offspring gamete, None = new allele
        for (i,j) in e:
            for w in product((i,j),repeat=L):
                for mu in product((0,1),repeat=L):
                    pr=q**(L-sum(mu))*u**sum(mu)/(len(e)*2**L)
                    one[tuple(-1 if m else pop[x][l] for l,(x,m) in enumerate(zip(w,mu)))]+=pr
        cur={():type(q)(1)/len(env)}             # multiset of offspring gametes
        for _ in range(D):
            new=defaultdict(type(q))
            for st,wt in cur.items():
                for g,pr in one.items(): new[tuple(sorted(st+(g,)))]+=wt*pr
            cur=new
        for st,wt in cur.items():
            fresh=iter(range(100,1000))
            out[canon(tuple(tuple(next(fresh) if x==-1 else x for x in g) for g in st))]+=wt
    return out
def stat(D,L,q,scheme,exact):
    s0=canon(tuple((0,)*L for _ in range(D))); T={}; todo=[s0]
    while todo:
        s=todo.pop()
        if s in T: continue
        T[s]=trans(s,q,scheme); todo+=[t for t in T[s] if t not in T]
    S=list(T); ix={s:i for i,s in enumerate(S)}; n=len(S)
    if exact:
        import flint
        A=flint.fmpq_mat(n,n); b=flint.fmpq_mat(n,1)
        for s in S:
            for t,w in T[s].items(): A[ix[t],ix[s]]+=flint.fmpq(w.numerator,w.denominator)
        for i in range(n): A[i,i]-=1
        for i in range(n): A[0,i]=1
        b[0,0]=1; x=A.solve(b); return {s:Fr(int(x[ix[s],0].p),int(x[ix[s],0].q)) for s in S}
    v=np.zeros((n,n))
    for s in S:
        for t,w in T[s].items(): v[ix[t],ix[s]]+=w
    A=v-np.eye(n); A[0,:]=1; b=np.zeros(n); b[0]=1
    x=np.linalg.solve(A,b); return {s:x[ix[s]] for s in S}
def match(pi,D,L,p):
    tot=0; k=0; acc=0
    for g in permutations(range(D),2*p):
        k+=1
        for s,w in pi.items():
            if all(sorted(s[i][l] for i in g[:p])==sorted(s[i][l] for i in g[p:]) for l in range(L)): acc+=w
    return acc/k
if __name__=='__main__':
    cases=[(2,3,1,1),(2,4,1,1),(4,2,2,1),(4,2,1,1)]
    if sys.argv[1:]==['long']: cases=[(4,3,1,0)]
    for D,L,p,exact in cases:
        for q in (Fr(1,2),Fr(1,50),Fr(19,20)):
            if not exact: q=float(q)
            for sch in 'MU':
                pi=stat(D,L,q,sch,exact); f=match(pi,D,L,p)
                b=solve(closure(L,p,sch),L,p,sch,D//2,q if exact else Fr(q).limit_denominator(1000))
                ok=(f==b) if exact else abs(f/float(b)-1)<1e-8
                print('N',D//2,'L',L,'geno' if p==2 else 'hap',sch,'q',q,'chain states',len(pi),'P',float(f),'EXACT EQUAL' if exact and ok else ok,flush=True)
                assert ok
