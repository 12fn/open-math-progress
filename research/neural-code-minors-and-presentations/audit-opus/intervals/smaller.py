#!/usr/bin/env python3
"""For extensions.md: literal recheck, with the definitional routines of recount.py, of the
rank-8 non-unimodal intervals with a 7-word top that small_ranks.py finds."""
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import small_ranks as S, recount as R

def literal(n, F):
    return frozenset([frozenset(j for j, t in enumerate(F) if t >> x & 1) for x in range(n)] + [frozenset()])

def reduced(C):
    keep, ch = sorted(frozenset().union(*C)), True
    while ch:
        ch = False
        for i in keep:
            t = {c for c in C if i in c}
            up = [u for j in keep if j != i for u in [{c for c in C if j in c}] if u >= t]
            if up and set.intersection(*up) == t:
                keep.remove(i); ch = True; break
    m = {j: k + 1 for k, j in enumerate(keep)}
    return frozenset(frozenset(m[j] for j in c if j in m) for c in C)

lev = S.codes(8)
def layers(i):
    out = [{i}]
    for r in range(8, 0, -1):
        out.append({lev[r-1].add(m, H, new=False) for j in out[-1] for m, H in S.covers(*lev[r].items[j][:2])})
    return out[::-1]

down = [[None] * len(T.items) for T in lev]
for r, T in enumerate(lev):                      # downsets as sets of (rank, index)
    for i, (n, F, _) in enumerate(T.items):
        d = {(r, i)}
        if r:
            for m, H in S.covers(n, F):
                d |= down[r-1][lev[r-1].add(m, H, new=False)]
        down[r][i] = d
for i, (n, F, _) in enumerate(lev[8].items):
    d = down[8][i]
    for (r, j) in sorted(d):
        c = Counter(a for a, b in d if (r, j) in down[a][b])
        c = [c[k] for k in range(r, 9)]
        if S.unimodal(c): continue
        C = reduced(literal(n, F)); L = reduced(literal(*lev[r].items[j][:2])) if r else frozenset([frozenset()])
        print(f"{R.show(L)} (rank {r}, {len(L)} words) <= {R.show(C)} ({len(C)} words): {c}", flush=True)
        if len(C) <= 7 and r in (0, 4):
            assert R.rank(C) == 8 and R.rank(L) == r
            p = Counter(R.rank(D) for D in R.all_minors(C) if r == 0 or R.surjective_morphism(D, L))
            print("    literal recount:", [p[k] for k in range(r, 9)], flush=True)
            assert [p[k] for k in range(r, 9)] == c
