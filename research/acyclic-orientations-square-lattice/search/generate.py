#!/usr/bin/env python3
"""Find a positive comparison vector. Sweep one vertex at a time."""
from functools import cache
from collections import defaultdict
import sys

W, K = map(int, sys.argv[1:])
assert 2 <= W <= 20
def canon(p):
    seen = {}
    return tuple(seen.setdefault(i,len(seen)) for i in p)

@cache
def choices(p,i):
    # Forget old i after processing its rightward bond and its forward bond.
    # On entry, the vertices to the left of i are in the new row.
    right = [p]
    if i+1 < W:
        a, b = p[i:i+2]
        assert a != b
        q = tuple(a if x == b else x for x in p)
        # Look for loops in either of the two pending chains.
        if (not any(q[j]==q[j+1] for j in range(i+1,W-1))
                and not any(q[j]==q[j+1] for j in range(i-1))):
            right.append(q)
    out = []
    for q in right:
        if i == 0 or q[i-1] != q[i]:
            out.append(canon(q))      # contract forward
        if q.count(q[i]) > 1:
            out.append(canon(q[:i] + (-1,) + q[i+1:]))  # delete forward
    return out

def advance(d):
    for i in range(W):
        e = defaultdict(int)
        for p,f in d.items():
            for q in choices(p,i):
                e[q] += f
        d = e
    return d

d = {tuple(range(W)): 1}
for k in range(K+1):
    e = advance(d)
    if e.keys() <= d.keys():
        lo = min(e[p]//d[p] for p in e)
        hi = max(e[p]//d[p]+1 for p in e)
        print('power', k, len(d), lo, hi, 'diagnostic', hi**(1/(W-1)), file=sys.stderr)
    if k == K:
        # Reduce the size of the witness. Only the inequalities matter.
        scale = max(1,max(d.values())//10**24)
        v = {p:(a+scale-1)//scale for p,a in d.items()}
        f = advance(v)
        assert set(f) == set(v)
        print('rounded max +1',max(f[p]//v[p]+1 for p in v),
              'min entry',min(v.values()),file=sys.stderr)
        for p in sorted(v):
            print(''.join('abcdefghijklmnopqrst'[i] for i in p),v[p])
    d = e
