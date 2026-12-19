#!/usr/bin/env python3
"""Third check, straight from the graph definition of P(6t,t): CP-SAT minimum singleton rainbow k-dominating function.
Usage: cpsat_check.py K t1 t2 [timelimit]"""
import sys
from ortools.sat.python import cp_model
K=int(sys.argv[1]); t1=int(sys.argv[2]); t2=int(sys.argv[3]); TL=float(sys.argv[4]) if len(sys.argv)>4 else 600
for t in range(t1,t2+1):
    n=6*t; adj={}
    def add(a,b): adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    for i in range(n):
        add(('u',i),('u',(i+1)%n)); add(('u',i),('v',i)); add(('v',i),('v',(i+t)%n))
    assert all(len(x)==3 for x in adj.values())
    m=cp_model.CpModel(); x={(v,c):m.NewBoolVar('') for v in adj for c in range(K)}
    for v in adj:
        m.Add(sum(x[v,c] for c in range(K))<=1)
        for c in range(K):
            # if v uncoloured then some neighbour has colour c
            m.AddBoolOr([x[w,c] for w in adj[v]]+[x[v,d] for d in range(K)])
    m.Minimize(sum(x.values()))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=TL; s.parameters.num_workers=int(sys.argv[5]) if len(sys.argv)>5 else 1
    st=s.Solve(m)
    print(f"K={K} t={t} status={s.StatusName(st)} obj={int(s.ObjectiveValue())} bound={s.BestObjectiveBound():.1f} time={s.WallTime():.1f}",flush=True)
