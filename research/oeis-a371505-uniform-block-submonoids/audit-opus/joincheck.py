#!/usr/bin/env python3
"""Compare orbit product sets from real diagram multiplication (diagrams.py
output) with the join formula type(P v Q), P of type b, Q of type c."""
import json, sys
from diagrams import set_partitions
d = json.load(open(sys.argv[1]))
for k, r in sorted(d.items(), key=lambda x: int(x[0])):
    k = int(k); typ = [tuple(t) for t in r["types"]]
    parts = list(set_partitions(list(range(k))))
    bad = 0
    for a, ta in enumerate(typ):
        P = []; pos = 0
        for s in ta: P.append(list(range(pos, pos + s))); pos += s
        for b, tb in enumerate(typ):
            got = set()
            for Q in parts:
                if tuple(sorted(map(len, Q), reverse=True)) != tb: continue
                par = list(range(k))
                def f(x):
                    while par[x] != x: x = par[x]
                    return x
                for blk in P + Q:
                    for v in blk[1:]: par[f(v)] = f(blk[0])
                cnt = {}
                for v in range(k): cnt[f(v)] = cnt.get(f(v), 0) + 1
                got.add(tuple(sorted(cnt.values(), reverse=True)))
            if got != set(tuple(x) for x in r["prod"][a][b]): bad += 1
    print(f"k={k} orbit types distinct={len(set(typ))==len(typ)} orbits={len(typ)} product-set mismatches vs join formula={bad}")
