# SEARCH CODE (untrusted): direct CP-SAT search for export certificates X(m,c).
# Host: infinite heap. sink = vertex 1, p = 2^(c-1), g = 2^c, D(g) = descendants of g down to height 0 (m+1 layers).
# X(m,c): all cups of {p} u D(g) can be brought to the sink 1 using only those vertices.
import sys, json, os, time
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
def solve_sink(V, sink, tl=60, workers=int(os.environ.get("XW","6")), maxsize=None):
    """every u in V gets a parent in V u {sink}; dist(u,parent) = size of u's merge-subtree."""
    V=list(V); allv=V+[sink]; m=cp_model.CpModel(); x={}
    Vs=set(V); n=len(V)
    for u in V:
        for v in allv:
            if v!=u:
                d=dist(u,v)
                if d<=n and (maxsize is None or v==sink or d<=maxsize): x[u,v]=m.NewBoolVar('')
        m.AddExactlyOne(x[u,v] for v in allv if (u,v) in x)
    for v in V:
        inc=sum(dist(u,v)*x[u,v] for u in V if (u,v) in x)
        m.Add(sum(dist(v,w)*x[v,w] for w in allv if (v,w) in x)==1+inc)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(m)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        par={u:v for (u,v),var in x.items() if s.Value(var)}
        return order_moves(par)
    if st==cp_model.INFEASIBLE: return None
    return 'UNK'
def xverts(m,c):
    return [2**(c-1)]+subtree(2**c,m)
def attempt(m,c,tl):
    fn=f"xc/x_m{m}_c{c}.json"
    if os.path.exists(fn): return 'cached'
    if os.path.exists(fn+'.inf'): return 'INF(cached)'
    V=xverts(m,c)
    mv=solve_sink(V,1,tl=tl)
    if mv is None:
        open(fn+'.inf','w').write('infeasible per CP-SAT (not a certificate)\n'); return 'INF'
    if mv=='UNK': return 'UNK'
    json.dump({'m':m,'c':c,'moves':[list(a) for a in mv]},open(fn,'w'))
    return 'OK'
if __name__=="__main__":
    tl=float(sys.argv[1]); m0,m1,c0,c1=map(int,sys.argv[2:6])
    for m in range(m0,m1+1):
        for c in range(c0,c1+1):
            t0=time.time(); print(m,c,attempt(m,c,tl),f"{time.time()-t0:.0f}s",flush=True)
