"""Exact model of uniform HHTs whose first occupied symbol level is s and whose last is <= s+3.
x[l][v]: symbol at node v of level l in {s,s+1,s+2}; f[p]: symbol at level s+3 under node p of level s+2.
Per p at most one (siblings conflict); choosing total parity even makes all of them pairwise compatible, so f is exact.
Conflict D(x,y)<=1 <=> some edge {p,p'} of Q_{s+2} has both words among ancestors-or-self of p,p'; one clique per edge.
usage: ilp.py N s maxcost seconds workers [amin amax]"""
import sys,time
from ortools.sat.python import cp_model
def D(x,y): return sum(a!=b for a,b in zip(x,y))
def valid(ws): return all(D(x,y)>=2 for i,x in enumerate(ws) for y in ws[:i])
def solve(N,s,maxcost,secs,workers,amin=1,amax=None,objective=False,log=False):
    m=cp_model.CpModel(); L=s+2
    x={(l,v):m.NewBoolVar('') for l in (s,s+1,s+2) for v in range(2**l)}
    f=[m.NewBoolVar('') for _ in range(2**L)]
    anc=lambda p:[(l,p>>(L-l)) for l in (s,s+1,s+2)]
    for p in range(2**L):
        for i in range(L):
            q=p^(1<<i)
            if q<p: continue
            S=[x[k] for k in sorted(set(anc(p)+anc(q)))]
            m.AddAtMostOne(S+[f[p]]); m.AddAtMostOne(S+[f[q]])
    m.Add(sum(x.values())+sum(f)==N)
    A=sum(x[s,v] for v in range(2**s)); m.Add(A>=amin)
    if amax is not None: m.Add(A<=amax)
    if amin>=1: m.Add(x[s,0]==1)          # translation symmetry
    cost=sum(l*b for (l,v),b in x.items())+(s+3)*sum(f)
    if maxcost is not None: m.Add(cost<=maxcost)
    if objective: m.Minimize(cost)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=secs; S.parameters.num_workers=workers
    S.parameters.log_search_progress=log; S.parameters.symmetry_level=3
    r=S.Solve(m); st=S.StatusName(r); ws=None
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        ws=[format(v,f'0{l}b') for (l,v),b in x.items() if S.Value(b)]
        ws+=[format(2*p+bin(p).count('1')%2,f'0{L+1}b') for p in range(2**L) if S.Value(f[p])]
        assert len(ws)==N and valid(ws)
    return st,ws,S
if __name__=='__main__':
    a=list(map(int,sys.argv[1:])); t=time.time()
    st,ws,S=solve(a[0],a[1],a[2],a[3],a[4],*(a[5:7]))
    print(a,st,round(time.time()-t,1),flush=True)
    if ws:
        from collections import Counter
        print(sum(map(len,ws)),sorted(Counter(map(len,ws)).items()),' '.join(sorted(ws,key=lambda w:(len(w),w))),flush=True)
