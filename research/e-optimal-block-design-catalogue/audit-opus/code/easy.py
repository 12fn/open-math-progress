# How hard are these for an off-the-shelf solver? Plain model: one 0/1 variable per k-subset, one equation per pair.
import json,time,sys
from itertools import combinations
from ortools.sat.python import cp_model as cp
G=json.load(open('graphs.json'))
def check(st,s,x,S,P,D,lam,b,r,v):
    if st not in (cp.OPTIMAL,cp.FEASIBLE): return '-'
    B=[t for y,t in zip(x,S) if s.value(y)]
    ok=len(B)==len(set(B))==b and all(sum(i in t for t in B)==r for i in range(v)) and all(sum(i in t and j in t for t in B)==lam+D[i][j] for i,j in P)
    return 'recount ok' if ok else 'BAD'
def go(v,q,k,b,g,T):
    D=G[f'{v},{q},{g}']; r=b*k//v; lam=r*(k-1)//(v-1); m=cp.CpModel(); S=list(combinations(range(v),k)); x=[m.new_bool_var('') for _ in S]
    P={p:[] for p in combinations(range(v),2)}; 
    for y,s in zip(x,S):
        for p in combinations(s,2): P[p].append(y)
    for (i,j),l in P.items(): m.add(sum(l)==lam+D[i][j])
    for i in range(v): m.add(sum(y for y,s in zip(x,S) if i in s)==r)
    s=cp.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=T; t=time.time(); st=s.solve(m)
    print((v,q,k,b),'G%d'%g,s.status_name(st),'%.3fs'%(time.time()-t),check(st,s,x,S,P,D,lam,b,r,v),flush=True)
for g in [19,22,23,25,26,36,57,62,68,77,79,82,87]: go(10,6,5,30,g,60)
for a in [(12,2,5,120,1),(12,2,5,120,2),(13,4,5,65,1),(14,3,5,84,1),(14,3,6,56,1),(14,3,7,40,1),(14,5,6,63,1),(14,5,7,58,1)]: go(*a,45)
