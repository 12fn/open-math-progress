#!/usr/bin/env python3
"""Second check of proof.md, Section 5.3. Lists the intervals [17t+424, c't] themselves for t = 37*D*37^j, up to 10^15, and looks for a hole from 23,697 on."""
import os,sys
HERE=os.path.dirname(os.path.abspath(__file__))
Q=[int(l.split()[0])**int(l.split()[1]) for l in open(os.path.join(HERE,"joins.txt"))]
D=[(q,36) for q in Q if q>=37]+[(25**2,26),(27**2,28),(31**2,32),(37**2,36)]
I=sorted((17*37*d*37**j+424,c*37*d*37**j) for d,c in D for j in range(9)); end=23696; holes=[]
for lo,hi in I:
    if lo>10**15: break
    if lo>end+1: holes.append((end+1,lo-1))
    end=max(end,hi)
if holes or end<10**15: sys.exit("HOLES: %s"%holes)
print("the intervals cover every order from 23697 to 10^15")
