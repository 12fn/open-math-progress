#!/usr/bin/env python3
"""LP relaxation: max total weight of (centre c, label l) pairs with centre, label and vertex loads <= 1.
Its value bounds g = n-k from above.  Compare with the second-moment value (2*sqrt(3)-3) n."""
import sys,time
from ortools.linear_solver import pywraplp
for n in map(int,sys.argv[1:]):
    s=pywraplp.Solver.CreateSolver('PDLP' if n>160 else 'GLOP'); t=time.time()
    P=[[] for _ in range(n)];L=[[] for _ in range(n)];V=[[] for _ in range(n)];A=[]
    for c in range(n):
        for l in range(1,min(c,n-1-c)+1):
            x=s.NumVar(0,1,'');A.append(x);P[c].append(x);L[l].append(x);V[c-l].append(x);V[c+l].append(x)
    for R in P+L+V:
        if R: s.Add(s.Sum(R)<=1)
    s.Maximize(s.Sum(A));st=s.Solve();v=s.Objective().Value();g=0
    while (g+1)**2+6*(n+1)*(g+1)+2<=3*n*n: g+=1
    print(f"n={n} status={st} LP={v:.4f} LP/n={v/n:.5f} moment g={g} (2sqrt3-3)n={0.46410161*n:.3f} {time.time()-t:.0f}s",flush=True)
