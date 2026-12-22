#!/usr/bin/env python3
"""For extensions.md: all codes with at most 5 words (any rank); test every interval."""
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import small_ranks as S
W = int(sys.argv[1]) if len(sys.argv) > 1 else 5
lev = [S.Table() for _ in range(2 ** (W - 1))]
lev[0].add(0, [])
for n in range(1, W):
    allt = range(1, 1 << n)
    for pick in range(1, 1 << len(allt)):
        F = [t for i, t in enumerate(allt) if pick >> i & 1]
        s = set(F)
        R = S.rows_of(n, F)
        if 0 in R or len(set(R)) < n or any(a & b and a & b not in s for a in F for b in F):
            continue
        lev[len(F)].add(n, F)
print("codes by rank", [len(T.items) for T in lev])
down = {}
bad = tot = 0
for r, T in enumerate(lev):
    for i, (n, F, _) in enumerate(T.items):
        d = {(r, i)}
        if r:
            for m, H in S.covers(n, F):
                d |= down[r - 1, lev[r - 1].add(m, H, new=False)]
        down[r, i] = d
        for q in d:
            c = Counter(a for a, b in d if q in down[a, b])
            tot += 1
            bad += not S.unimodal([c[k] for k in range(q[0], r + 1)])
print("intervals", tot, "non-unimodal", bad)
