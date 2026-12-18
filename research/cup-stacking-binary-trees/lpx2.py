import itertools, numpy as np
from lpx import edges, solve
p=[0.25]*4
CASES={0:(1,2,5),1:(0,1,4),2:(0,2,4),3:(0,3,5)}   # h mod 4 -> (par, d, m)
import sys
den=int(sys.argv[1]) if len(sys.argv)>1 else 8
for r,(par,d,m) in CASES.items():
    best=None
    for t in itertools.product(range(0,den+1),repeat=m):
        if sum(t)!=den: continue
        th=[x/den for x in t]
        F=[p]*m
        res=solve(par,d,m,F,target=p,tau_fixed=th,maximize_slack=True)
        if res is None: continue
        # slack over edges incident to classes with theta>0 only matters; recompute min positive requirement
        if best is None or res[3]>best[0]: best=(res[3],t,res)
    print('h mod 4 =',r,'case',(par,d,m),'best theta',best[1] if best else None,'/',den,'min edge slack',round(best[0],5) if best else None)
    # second: allow zero edges: maximize min over a chosen support? report number of edges
