"""Turn msolve's output for gb_degree.py 4 3 one 1073741827 1 into fiber_certificate.json.
usage: make_fiber_certificate.py msolve_output outfile n1 n2 p seed"""
import sys, json, random
from itertools import combinations
from math import prod
src,dst=sys.argv[1:3]; n1,n2,p,seed=map(int,sys.argv[3:])
d=eval(open(src).read().strip().rstrip(':'))[1]
assert d[0]==p and d[5][1][1]==[0,[1]]
w=d[5][1][0][1]; xs=[[(-c)%p for c in v[0][1]] for v in d[5][1][2]]
if len(xs)==n1*n2-1: xs.append([0,1])   # msolve added no auxiliary variable: last unknown is t
assert len(xs)==n1*n2
by=dict(zip(d[3],xs)); xs=[by[f'w{i}{j}'] for i in range(n1) for j in range(n2)]   # msolve may permute variables
# replay the random choices of gb_degree.py so that data are recorded explicitly
random.seed(seed); rnd=lambda: random.randrange(2,p)
g=random.sample(range(2,p),n1); h=random.sample(range(2,p),n2)
W=[[rnd() for _ in range(n2)] for _ in range(n1)]
y=[[rnd() for b in range(1,n2)] for a in range(1,n1)]
json.dump(dict(p=p,g=g,h=h,r=[prod(r)%p for r in W],c=[prod(c)%p for c in zip(*W)],y=y,w=w,x=xs),
          open(dst,"w"),separators=(",",":"))
