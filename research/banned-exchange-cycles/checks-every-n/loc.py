# local SV solver on a digraph: legal family on the cycles of G; CEGAR over two-core profiles
import itertools,random,sys,time
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from pysat.solvers import Minisat22
def norm(c): k=c.index(min(c)); return tuple(c[k:]+c[:k])
def cycles(adj,n):
    out=[]
    def go(s,p,seen):
        for b in adj[p[-1]]:
            if b==s and len(p)>1: out.append(tuple(p))
            elif b>s and b not in seen: go(s,p+[b],seen|{b})
    for s in range(n): go(s,[s],{s})
    return out
class Loc:
    def __init__(s,n,arcs,single=True):
        s.n=n; adj=[[] for _ in range(n)]
        for a,b in set(arcs): adj[a].append(b)
        s.cy=cycles(adj,n); s.ix={c:k+1 for k,c in enumerate(s.cy)}; s.nx=[{c[k-1]:c[k] for k in range(len(c))} for c in s.cy]
        s.arcs=[frozenset(x.items()) for x in s.nx]
        s.S=Minisat22(); s.S.add_clause([-(len(s.cy)+0)] if 0 else [len(s.cy),-len(s.cy)]); s.top=len(s.cy); s.single=single; s.nadd=0; s.done=set()
    def L(s,*c): return s.ix[norm(tuple(c))]
    def var(s): s.top+=1; return s.top
    def some(s,pred):
        t=s.var(); s.S.add_clause([-t]+[k+1 for k,c in enumerate(s.cy) if pred(c,s.nx[k])]); return t
    def none(s,pred): return [-(k+1) for k,c in enumerate(s.cy) if pred(c,s.nx[k])]
    def viol(s,F):
        """find x,y,P violating SV in family F (indices); add clause; return number added"""
        F=list(F); allocs=[(k,) for k in F]
        if not s.single:
            for a,b in itertools.combinations(F,2):
                if not set(s.cy[a])&set(s.cy[b]): allocs.append((a,b))
        add=0
        for x,y in itertools.combinations(allocs,2):
            if len(x)==1 and len(y)==1 and not set(s.cy[x[0]])&set(s.cy[y[0]]): continue
            X={};Y={}
            for k in x: X.update(s.nx[k])
            for k in y: Y.update(s.nx[k])
            U=set(X.items())|set(Y.items())
            dv=[a for a in set(X)|set(Y) if X.get(a)!=Y.get(a)]
            sub=[k for k in range(len(s.cy)) if s.arcs[k]<=U]
            inf={k:([a for a in s.cy[k] if X.get(a)==s.nx[k][a]!=Y.get(a)],[a for a in s.cy[k] if Y.get(a)==s.nx[k][a]!=X.get(a)]) for k in sub}
            fs=set(F); T=Minisat22(); v={a:i+1 for i,a in enumerate(dv)}
            for a in dv:
                if a not in X: T.add_clause([v[a]])
                if a not in Y: T.add_clause([-v[a]])
            for k in sub:
                if k in fs:
                    ux,uy=inf[k]
                    if uy: T.add_clause([-v[a] for a in uy])
                    if ux: T.add_clause([v[a] for a in ux])
            if T.solve():
                m=T.get_model(); P={a for a in dv if m[v[a]-1]>0}
                pos=[k+1 for k in sub if (inf[k][1] and set(inf[k][1])<=P) or (inf[k][0] and not set(inf[k][0])&P)]
                cl=tuple(sorted(set([-(k+1) for k in x+y]+pos)))
                assert cl not in s.done; s.done.add(cl); s.S.add_clause(cl); add+=1
            T.delete()
        return add
    def ok(s,a):
        while True:
            if not s.S.solve(assumptions=a): return None
            m=s.S.get_model(); F=[k for k in range(len(s.cy)) if k<len(m) and m[k]>0]
            if not s.viol(F): return [s.cy[k] for k in F]
def st(F): return ' '.join(''.join(map(str,c)) for c in F)

    
def _del(self):
    try: self.S.delete()
    except Exception: pass
Loc.__del__=_del
