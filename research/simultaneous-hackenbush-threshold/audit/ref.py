"""Referee's code, written before opening the author's scripts.
Tree = canonical nested tuple: sorted tuple of (colour, subtree); colour +1 blue, -1 red.
Matrix games: exact rational simplex, each answer certified by primal+dual vectors."""
from fractions import Fraction as Q
from functools import lru_cache
import sys, math
sys.setrecursionlimit(100000)

def solve(A):
    """value of A (row maximises); exact simplex w/ Bland on shifted positive matrix"""
    m,n=len(A),len(A[0])
    sh=1-min(min(r) for r in A)
    # max sum y, By<=1,y>=0  (B>0) ; value(B)=1/sum
    T=[[A[i][j]+sh for j in range(n)]+[Q(int(i==k)) for k in range(m)]+[Q(1)] for i in range(m)]
    z=[Q(-1)]*n+[Q(0)]*(m+1); bas=list(range(n,n+m))
    while True:
        e=next((j for j in range(n+m) if z[j]<0),None)
        if e is None: break
        _,_,l=min((T[i][-1]/T[i][e],bas[i],i) for i in range(m) if T[i][e]>0)
        p=T[l][e]; T[l]=[a/p for a in T[l]]
        for i in range(m):
            if i!=l and T[i][e]: 
                f=T[i][e]; T[i]=[a-f*b for a,b in zip(T[i],T[l])]
        f=z[e]; z=[a-f*b for a,b in zip(z,T[l])]; bas[l]=e
    s=z[-1]; v=1/s-sh
    y=[Q(0)]*n
    for i,b in enumerate(bas):
        if b<n: y[b]=T[i][-1]/s
    x=[z[n+i]/s for i in range(m)]
    assert sum(x)==1==sum(y) and min(x)>=0 and min(y)>=0
    assert all(sum(x[i]*A[i][j] for i in range(m))>=v for j in range(n))
    assert all(sum(A[i][j]*y[j] for j in range(n))<=v for i in range(m))
    return v

# ---- labelled representation for cuts: list of (parent_edge_index|-1, colour)
@lru_cache(None)
def flat(t):
    out=[]
    def go(t,p):
        for c,s in t:
            out.append((p,c)); go(s,len(out)-1)
    go(t,-1); return tuple(out)
def build(E,dead):
    ch={}
    for i,(p,c) in enumerate(E):
        if i not in dead: ch.setdefault(p,[]).append(i)
    def go(p): return tuple(sorted((E[i][1],go(i)) for i in ch.get(p,())))
    return go(-1)     # traversal from ground drops disconnected parts

def simplest(l,r):
    if l is None and r is None: return Q(0)
    if l is None: return Q(min(0,math.ceil(r)-1))
    if r is None: return Q(max(0,math.floor(l)+1))
    assert l<r
    if l<0<r: return Q(0)
    if r<=0: return -simplest(-r,-l)
    d=1
    while True:
        k=math.floor(l*d)+1
        if Q(k,d)<r: return Q(k,d)
        d*=2
@lru_cache(None)
def val(t):
    E=flat(t)
    L=[val(build(E,{i})) for i,e in enumerate(E) if e[1]>0]
    R=[val(build(E,{i})) for i,e in enumerate(E) if e[1]<0]
    return simplest(max(L,default=None),min(R,default=None))
@lru_cache(None)
def game(t):
    """(N,S,W,LW,RD): ext-normal value, score value, value of P(Left wins), forced win, Right forces nonloss"""
    E=flat(t); L=[i for i,e in enumerate(E) if e[1]>0]; R=[i for i,e in enumerate(E) if e[1]<0]
    if not L or not R:
        s=len(L)-len(R); sg=(s>0)-(s<0)
        return Q(sg),Q(s),Q(int(s>0)),s>0,s<=0
    M=[[game(build(E,{a,b})) for b in R] for a in L]
    N,S,W=(solve([[g[k] for g in r] for r in M]) for k in range(3))
    return N,S,W,any(all(g[3] for g in r) for r in M),any(all(M[i][j][4] for i in range(len(L))) for j in range(len(R)))
def trees(n):
    lev=[{()}]
    for _ in range(n):
        new=set()
        for t in lev[-1]:
            E=list(flat(t))
            for p in range(-1,len(E)):
                for c in (1,-1): new.add(build(E+[(p,c)],()))
        lev.append(new)
    return lev
B=lambda *x:(1,tuple(sorted(x)))
Rr=(-1,())
TW=B(Rr)
def T(*x): return tuple(sorted(x))
