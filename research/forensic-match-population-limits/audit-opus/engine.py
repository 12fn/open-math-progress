"""Independent engine for the Song-Slatkin match graphs (written for the audit; imports nothing from the author folder).
State: per locus, disjoint blocks (size>=2) of gametes required to carry equal alleles.
x_S = q^{e(S)} * sum_{one generation back} T(S->S') x_{S'},  x_empty = 1,  e(S)=number of involved (gamete,locus) copies.
Mating is applied gamete by gamete from the verbal model of section 2.1, not from the paper's formula (3)."""
from fractions import Fraction as Fr
from itertools import product, combinations
from collections import defaultdict
import numpy as np

def canon(blocks_by_locus):
    """relabel gametes; drops blocks of size<2. Heuristic canonical form (always a legal relabelling)."""
    bl=[]
    for l in blocks_by_locus:      # transitive closure: two blocks sharing a parent copy become one
        cl=[]
        for b in l:
            b=set(b); keep=[]
            for c in cl:
                if c&b: b|=c
                else: keep.append(c)
            cl=keep+[b]
        bl.append([frozenset(b) for b in cl if len(b)>=2])
    bl.sort(key=lambda l:(len(l),sorted(len(b) for b in l)))
    V=sorted(set().union(*[b for l in bl for b in l])) if any(bl) else []
    col={v:0 for v in V}
    for _ in range(4):
        sig={v:(col[v],tuple(tuple(sorted(col[w] for w in b)) if v in b else () for l in bl for b in [next((b for b in l if v in b),())])) for v in V}
        ranks={s:i for i,s in enumerate(sorted(set(sig.values())))}
        col={v:ranks[sig[v]] for v in V}
    # individualise by walking
    order=[]; left=set(V)
    while left:
        def key(v):
            return (tuple(tuple(sorted(order.index(w) for w in b if w in order)) if v in b else (99,) for l in bl for b in [next((b for b in l if v in b),())]),col[v])
        v=min(left,key=lambda v:([tuple(-1 if not t else t[0] for t in key(v)[0])==() ,key(v)]))
        order.append(v); left.remove(v)
    ix={v:i for i,v in enumerate(order)}
    return tuple(sorted(tuple(sorted(tuple(sorted(ix[v] for v in b)) for b in l)) for l in bl))

def ecount(S): return sum(len(b) for l in S for b in l)

def trans(S,mode,D,one=Fr(1)):
    """distribution of the previous-generation state"""
    loci=defaultdict(list)
    for j,l in enumerate(S):
        for b in l:
            for v in b: loci[v].append(j)
    V=sorted(loci)
    # partial: tuple of parents (frozenset of (v,j)); in M parents 2i,2i+1 are a couple
    cur={():one}
    N=D//2 if isinstance(D,int) else D/2
    for v in V:
        nxt=defaultdict(lambda:0*one)
        J=loci[v]
        for bits in product((0,1),repeat=len(J)-1):
            A=frozenset((v,j) for j,b in zip(J,(0,)+bits) if b==0); B=frozenset((v,j) for j,b in zip(J,(0,)+bits) if b==1)
            w0=one/2**(len(J)-1)
            for par,w in cur.items():
                w=w*w0
                if mode=='U':
                    opts=[(par,w)]
                    for X in (A,B):
                        if not X: continue
                        o2=[]
                        for p,ww in opts:
                            for i in range(len(p)): o2.append((p[:i]+(p[i]|X,)+p[i+1:],ww/D))
                            if D-len(p)!=0: o2.append((p+(X,),ww*(D-len(p))/D))
                        opts=o2
                    for p,ww in opts: nxt[tuple(sorted(p,key=sorted))]+=ww
                else:
                    k=len(par)
                    for i in range(k):
                        c=par[i]
                        for (X,Y) in ((A,B),(B,A)):
                            nxt[par[:i]+((c[0]|X,c[1]|Y),)+par[i+1:]]+=w/N/2
                    if N-k!=0: nxt[par+((A,B),)]+=w*(N-k)/N
        cur=nxt
    out=defaultdict(lambda:0*one)
    for par,w in cur.items():
        P=[x for c in par for x in c] if mode=='M' else par
        where={}
        for i,s in enumerate(P):
            for vj in s: where[vj]=i
        nb=[]
        for j,l in enumerate(S):
            nb.append([{where[(v,j)] for v in b} for b in l])
        out[canon(nb)]+=w
    return dict(out)

def system(starts,mode,D,one=Fr(1)):
    T={}; todo=list(starts)
    while todo:
        S=todo.pop()
        if S in T or not any(S): continue
        T[S]=trans(S,mode,D,one)
        todo+= [s for s in T[S] if any(s) and s not in T]
    return T

def solve(T,q):
    ks=list(T); ix={k:i for i,k in enumerate(ks)}
    A=np.eye(len(ks)); b=np.zeros(len(ks))
    for k in ks:
        f=q**ecount(k)
        for s,w in T[k].items():
            if any(s): A[ix[k],ix[s]]-=f*float(w)
            else: b[ix[k]]+=f*float(w)
    x=np.linalg.solve(A,b)
    return {k:x[ix[k]] for k in ks}

def hap(L): return {canon([[(0,1)]]*L):1}
def geno(L):
    """inclusion-exclusion over the 2^L pairings, transitive closure per locus"""
    out=defaultdict(int); G=list(product((0,1),repeat=L))
    for r in range(1,len(G)+1):
        for X in combinations(G,r):
            bl=[]
            for j in range(L):
                s={g[j] for g in X}
                bl.append([(0,1,2,3)] if len(s)==2 else ([(0,2),(1,3)] if s=={0} else [(0,3),(1,2)]))
            out[canon(bl)]+=(-1)**(r+1)
    return {k:v for k,v in out.items() if v}
