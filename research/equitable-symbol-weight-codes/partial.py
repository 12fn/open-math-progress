"""Standalone check of the near miss at m=53. Also run the negative tests."""
from pathlib import Path
from collections import Counter
from itertools import combinations

def inspect(w):
    if len(w)!=265 or any(len(v)!=264 or not set(v)<=set(range(53)) for v in w):
        raise ValueError('format')
    seen=set()
    pairs=Counter()
    for c in zip(*w):
        for i in range(53):
            cell=tuple(x for x,a in enumerate(c) if a==i)
            if len(cell)!=5 or cell in seen:raise ValueError('cells')
            seen.add(cell)
            pairs.update(combinations(cell,2))
    if len(pairs)!=34980 or set(pairs.values())!={4}:raise ValueError('pairs')
    for x,v in enumerate(w):
        expected=[4,4]+[5]*50+[6] if x<240 else [4]+[5]*52
        if sorted(v.count(i) for i in range(53))!=expected:raise ValueError("frequency profile")
    return Counter(v.count(j) for v in w for j in range(53))

W=[list(map(int,r.split())) for r in Path('near53.txt').read_text().splitlines()]
counts=inspect(W)
print(counts)
W[0][1]=(W[0][1]+1)%53
try:inspect(W)
except ValueError as e:
    if str(e)!='cells':raise
    print('rejected corrupted partition')
else: raise RuntimeError('accepted mutation')
if counts!=Counter({5:13300,4:505,6:240}):
    raise RuntimeError("unexpected histogram")
