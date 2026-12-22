"""Construct rational supersolutions on intervals 1/D."""
from graphs import allgraphs, row, solve
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
import argparse
from math import comb,ceil
import json
from pathlib import Path

targets={'0101':F(3,4),'0102':3,'0123':3,'010102':F(1,2),'010123':F(1,2),'01010202':1,'01012323':1}
def alpha(g):
    return 0 if not g else 1 if len(set(g))==2 else 2

@lru_cache(None)
def scaled(g):
    a=alpha(g)+(1 if len(set(g))==len(g) else 0)
    out={}
    for h,p in row(g).items():
        if h=='01':continue
        q=Counter(p)
        if h==g:q[0]-=1
        q={i+alpha(h)-a:v for i,v in q.items() if v}
        assert min(q)>=0
        out[h]=q
    return out

@lru_cache(None)
def bern(a,b,k,i):
    # Bernstein coefficient k in degree 8 of ((1-t)a+tb)^i.
    return sum(comb(i,j)*comb(8-i,k-j)*a**(i-j)*b**j for j in range(i+1) if 0<=k-j<=8-i)/comb(8,k)

def construct(a,b,maxv,depth=0):
    gs=[g for j in range(2,5) for g in allgraphs(j) if len(set(g))<=maxv]
    R={}
    for g in gs:
        for h,p in scaled(g).items():
            w=[sum(v*bern(a,b,k,i) for i,v in p.items()) for k in range(9)]
            if not any(w):continue
            assert h in gs or h==''
            if h==g:
                assert max(w)<0
            R[g,h]=w if h==g else [abs(v) for v in w]
    # solve for all rows, updating active Bernstein coefficient until simultaneous
    W={'':F(1)}
    ok=True
    for k in range(2,5):
        keys=[g for g in gs if len(g)==2*k]
        for g in keys:W[g]=F(0)
        opt={}
        for _ in range(12):
            mat=[]
            opt2={}
            for g in keys:
                i=opt2[g]=max(range(9),key=lambda i:sum(R[g,h][i]*w for h,w in W.items() if (g,h) in R))
                mat.append([(-R[g,h][i] if (g,h) in R else F(0)) for h in keys]+[F(1,10000)+sum(R[g,h][i]*w for h,w in W.items() if (g,h) in R and h not in keys)])
            if opt2==opt:break
            opt=opt2
            for g,w in zip(keys,solve(mat)):
                W[g]=F(ceil(w*1000000),1000000)
        if any(W[g]<=0 or W[g]>targets.get(g,10) for g in keys):
            ok=False
            break
    if ok:
        for (g,h) in R:
            if h!=g:continue
            if max(sum(R[g,s][i]*w for s,w in W.items() if (g,s) in R) for i in range(9))>=0:ok=False
    if ok:
        print(a,b,len(gs),*(float(W.get(g,0)) for g in targets))
        return [[str(a),str(b),{g:int(W[g]*1000000) for g in gs}]]
    assert depth<12 and a<b
    mid=(a+b)/2
    return construct(a,mid,maxv,depth+1)+construct(mid,b,maxv,depth+1)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='replace weights.json with the reconstructed weights')
    args=parser.parse_args()
    cert=construct(F(0),F(1,8),8)
    for d in [6,4]:cert+=construct(F(1,d),F(1,d),d)
    if args.write:
        with open(Path(__file__).with_name('weights.json'),'w') as f:
            json.dump(cert,f,indent=1)
    else:
        with open(Path(__file__).with_name('weights.json')) as f:
            if json.load(f)!=cert:
                raise ValueError("Different weights")
        print("Reconstructed the supplied weights exactly.")

