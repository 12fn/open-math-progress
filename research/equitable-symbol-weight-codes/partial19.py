"""Exact check of the simple resolution at 19 and its frequency defect."""
from collections import Counter
from itertools import combinations
from pathlib import Path

def verify(W):
    if len(W)!=95 or any(len(v)!=94 or min(v)<0 or max(v)>18 for v in W):
        raise ValueError("shape")
    blocks=set()
    for c in zip(*W):
        for i in range(19):
            block=tuple(j for j in range(95) if c[j]==i)
            if len(block)!=5: raise ValueError("partition")
            blocks.add(block)
    if len(blocks)!=1786: raise ValueError("simplicity")
    agreements=Counter(sum(a==b for a,b in zip(u,v)) for u,v in combinations(W,2))
    if agreements!={4:4465}: raise ValueError("pair counts")
    hist=Counter()
    for j,w in enumerate(W):
        f=sorted(w.count(y) for y in range(19))
        expected=[4]*3+[5]*14+[6]*2 if 19<=j<76 else [4]+[5]*18
        if f!=expected: raise ValueError("profile")
        hist.update(f)
    if hist!={4:209,5:1482,6:114}:raise ValueError("histogram")
    print('19',len(blocks),agreements,hist)

w=[list(map(int,line.split())) for line in Path("near19.txt").read_text().splitlines()]
verify(w)
w[0][0]=(w[0][0]+1)%19
try: verify(w)
except ValueError as e:
    if str(e)!="partition":raise
    print("19 rejected corrupted partition")
else: raise RuntimeError("accepted mutation")
