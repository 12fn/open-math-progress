"""Standalone Python 3 verifier. Files are point-by-column matrices of row numbers."""
from itertools import combinations
from collections import Counter
import sys
from pathlib import Path

def require(condition, why):
    if not condition:
        raise ValueError(why)

def verify(kind,q,words):
    mixed = kind == "P"
    require(kind in ("P","D","C") and q >= 5,"parameters")
    v,n,l = (2*q+1,2*q-3,1) if mixed else (5*q,5*q-1,4)
    require(len(words)==v and all(len(w)==n for w in words),"dimensions")
    for w in words:
        require(all(type(x)==int and 0<=x<q for x in w),"alphabet")
        require(all(w.count(i) in (n//q,(n+q-1)//q) for i in range(q)),"row counts")
    blocks=set()
    pairs=Counter()
    for col in zip(*words):
        cells=[[] for _ in range(q)]
        for point,row in enumerate(col):
            cells[row].append(point)
        require(sorted(map(len,cells))==([2]*(q-1)+[3] if mixed else [5]*q),"column sizes")
        for cell in cells:
            blocks.add(tuple(cell))
            pairs.update(combinations(cell,2))
    if kind!="C":
        require(len(blocks)==q*n,"repeated block")
    dist=Counter()
    for i,j in combinations(range(v),2):
        a=pairs[i,j]
        require(0<=a<=l and (mixed or a==4),"pair counts")
        require(a==sum(x==y for x,y in zip(words[i],words[j])),"agreement")
        dist[n-a]+=1
    require(min(dist)==n-l,"minimum distance")
    M=v+1
    excess=n*sum(((M+i)//q)*((M+i)//q-1)//2 for i in range(q))-l*M*(M-1)//2
    require(excess>0 and excess==(2*q-13 if mixed else 5*(q-1)),"upper bound")
    return len(blocks),dict(sorted(dist.items()))

def read(path):
    return [list(map(int,line.split())) for line in Path(path).read_text().splitlines()]

if __name__=="__main__":
    paths=sys.argv[1:] or sorted(Path("cert").glob("*.txt"))
    require(bool(paths),"no certificates")
    for p in paths:
        s=Path(p).stem
        print(s,*verify(s[0],int(s[1:]),read(p)))
