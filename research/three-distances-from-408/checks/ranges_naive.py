#!/usr/bin/env python3
"""Second computation of proof.md, Section 5.2, up to 24,000: plain arrays and one shift per order. Needs numpy."""
import glob,os,sys
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); at=lambda *p: os.path.join(HERE,*p)
N=24000; K=np.zeros(N+1,bool)
for n in [*range(17,40),41,43,243]: K[n]=True
for f in glob.glob(at("logs","*.txt")):
    for l in open(f): K[int(l.split()[0])]=True
designs=[(243,243,99),(361,19,20),(391,23,18),(437,23,20),(475,25,20),(529,23,24),(625,25,26),(729,27,28),(961,31,32),(1369,37,38)]   # t, f, most groups
for t,f,cap in designs:
    if not K[t]: sys.exit("no circle of order %d"%t)
    r=[n for n in range(17,t+1) if K[n]]; cur=np.zeros(N+1,bool); cur[0]=True; sums=[cur]
    P=[tuple(map(int,os.path.basename(p).split('.')[1:3])) for p in glob.glob(at("plans","%d.*.txt"%f))]
    P=[(a,e) for a,e in P if a+e<=cap and a*t<=N]
    for _ in range(max(e for a,e in P)):
        new=np.zeros(N+1,bool)
        for x in r: new[x:]|=sums[-1][:N+1-x]
        sums.append(new)
    for a,e in P: K[a*t:]|=sums[e][:N+1-a*t]
missing=[n for n in range(17,N+1) if not K[n]]
listed=[n for x in open(at("open-orders.txt")).read().split() for n in range(int(x.split('-')[0]),int(x.split('-')[-1])+1)]
if missing!=listed: sys.exit("FAILED: this differs from open-orders.txt")
print("second computation: the same %d orders are missing from 17 to %d"%(len(missing),N))
