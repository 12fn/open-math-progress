# Core tools: vertices are heap indices in the infinite binary tree (root 1, children 2v, 2v+1).
import sys
from ortools.sat.python import cp_model
def depth(v): return v.bit_length()-1
def dist(a,b):
    d=0
    while a!=b:
        if a>b: a>>=1
        else: b>>=1
        d+=1
    return d
def subtree(root,k):
    out=[];lev=[root]
    for _ in range(k+1):
        out+=lev; lev=[c for v in lev for c in (2*v,2*v+1)]
    return out
def solve(verts, targets, need, tl=60, workers=8, extra=None):
    """verts: movable vertex set (each has one cup). targets: dict t->required final total at t
    (t may be in verts (counts itself) or outside (external sink, starts 'nonempty', never moves)).
    Finds parent map: every non-target vertex u gets parent p(u) in verts∪targets with dist = size(u).
    need[t] = exact number of cups (from verts) finally at t; None = free. Returns moves list or None/'UNK'."""
    V=list(verts); T=list(targets); m=cp_model.CpModel(); x={}
    allv=V+[t for t in T if t not in verts]
    Vs=set(V)
    maxd={}
    for u in V:
        if u in targets: continue
        for v in allv:
            if v!=u: x[u,v]=m.NewBoolVar('')
        m.AddExactlyOne(x[u,v] for v in allv if v!=u)
    for v in allv:
        inc=sum(dist(u,v)*x[u,v] for u in V if u!=v and u not in targets)
        own=1 if v in Vs else 0
        if v in targets:
            if targets[v] is not None: m.Add(inc+own==targets[v])
        else:
            m.Add(sum(dist(v,w)*x[v,w] for w in allv if w!=v)==own+inc)
    if extra: extra(m,x)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        par={u:v for (u,v),var in x.items() if s.Value(var)}
        return order_moves(par)
    if st==cp_model.INFEASIBLE: return None
    return 'UNK'
def order_moves(par):
    ch={}
    for u,v in par.items(): ch.setdefault(v,[]).append(u)
    roots=[v for v in ch if v not in par]
    mv=[]
    def post(u):
        st=[(u,0)]
        while st:
            a,i=st.pop()
            c=ch.get(a,[])
            if i<len(c):
                st.append((a,i+1)); st.append((c[i],0))
            elif a in par: mv.append((a,par[a]))
    for r in roots: post(r)
    return mv
def replay(verts, moves, extern=()):
    """Simulate. verts: set with one cup each. extern: vertices treated as non-empty sinks (count 0 of ours but legal landing).
    Returns final dict of counts. Raises on illegal move."""
    C={v:1 for v in verts}; E={t:0 for t in extern if t not in C}
    for u,v in moves:
        k=C.get(u,0)
        assert k>0, f"empty source {u}"
        assert dist(u,v)==k, f"bad distance {u}->{v} size {k} dist {dist(u,v)}"
        if v in E: E[v]+=k
        else:
            assert C.get(v,0)>0, f"empty landing {v}"
            C[v]+=k
        C[u]=0
    C={v:c for v,c in C.items() if c}; C.update({v:c for v,c in E.items()})
    return C
