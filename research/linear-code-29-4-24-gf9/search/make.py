"""Emit one incidence instance per root, with row packing chosen for pruning."""
from roots import *
import subprocess
import sys

def make(h):
    P=sorted(set(pts).difference(*(line[v] for v in h)))
    pencils=[]
    for a,b in combinations(h,2):
        u=cross(a,b)
        groups=sorted([sorted(line[v].intersection(P)) for v in line[u] if v not in h],key=lambda g:(len(g),g))
        pencils.append(groups)
    groups=min(pencils,key=lambda g:(len(g),[len(row) for row in g]))
    def mask(S):return sum(1<<P.index(p) for p in S)
    data=[len(P),len(groups),*(mask(r) for r in groups)]
    for p in P:
        data.extend(mask(line[v].intersection(P)) for v in line[p])
    s=' '.join(map(str,data))
    proof=subprocess.check_output([sys.argv[1]],input=s,text=True)
    print(' '.join(''.join(map(str,x)) for x in h))
    print(' '.join(','.join(''.join(map(str,x)) for x in r) for r in groups))
    print(proof,flush=True)
for h in roots():make(h)
