#!/usr/bin/env python3
"""Structured search for a labelling of P_n with k labels (default k = LB(n), the second-moment bound).
g=n-k labels cover two vertices each (pairwise disjoint targets), the other q=2k-n labels cover one leftover vertex
each.  If a labelling with k labels exists, one of this shape exists up to dropping redundant coverage, except that
labels covering two vertices may be counted as covering one; windows W on centre and label only restrict the
search, so a FAILURE IS NOT A PROOF.  Each success is re-verified against Definition 1.1.
usage: pairs.py n k(0=LB) W zero(0/1) timelimit workers"""
import sys,time
from ortools.sat.python import cp_model
def LB(n):
    g=0
    while (g+1)**2+6*(n+1)*(g+1)+2<=3*n*n: g+=1
    return n-g
n,k,W,zero,tl,wk=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6])
k=k or LB(n); g=n-k; q=2*k-n; m=cp_model.CpModel(); C=n-1
pair={};single={}
for v in range(n):
    for l in range(1,min(g+W,(n-1)//2)+1):
        if v-l>=0 and v+l<n and abs(2*v-C)<=g+2*W: pair[v,l]=m.NewBoolVar('')
for w in range(n):
    if abs(2*w-C)>q+4*W: continue
    single[w,0,w]=m.NewBoolVar('')
    for l in range(1,n):
        for v in (w-l,w+l):
            if 0<=v<n: single[v,l,w]=m.NewBoolVar('')
pos=[[] for _ in range(n)];lab=[[] for _ in range(n)];cov=[[] for _ in range(n)]
for (v,l),b in pair.items(): pos[v].append(b);lab[l].append(b);cov[v-l].append(b);cov[v+l].append(b)
for (v,l,w),b in single.items(): pos[v].append(b);lab[l].append(b);cov[w].append(b)
for i in range(n): m.AddAtMostOne(pos[i]);m.AddAtMostOne(lab[i]);m.AddExactlyOne(cov[i])
m.Add(sum(pair.values())==g);m.Add(sum(single.values())==q)
if zero: m.AddExactlyOne(b for (v,l,w),b in single.items() if l==0)
s=cp_model.CpSolver();s.parameters.num_workers=wk;s.parameters.max_time_in_seconds=tl
t=time.time();r=s.Solve(m)
if r in(cp_model.OPTIMAL,cp_model.FEASIBLE):
    L={v:l for (v,l),b in pair.items() if s.Value(b)};L.update({v:l for (v,l,w),b in single.items() if s.Value(b)})
    assert len(L)==k==len(set(L.values())) and all(any(abs(v-w)==l for v,l in L.items()) for w in range(n))
    print(f"n={n} k={k} LB={LB(n)} zero={int(0 in L.values())} FOUND {time.time()-t:.1f}s",[L.get(v,'_') for v in range(n)],flush=True)
else: print(f"n={n} k={k} LB={LB(n)} W={W} zero_required={zero} {s.StatusName(r)} {time.time()-t:.1f}s",flush=True)
