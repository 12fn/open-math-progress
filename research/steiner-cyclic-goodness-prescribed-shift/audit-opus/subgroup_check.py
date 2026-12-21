"""Corollary check: in residues 9,15 with 3 !| s, the generated system's full translation group is exactly <s>."""
import sys, os
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); sys.path.insert(0, '.')
import design
bad = []; n = 0
for v in range(37, 400):
    if v % 18 not in (9, 15): continue
    for s in range(1, v+1):
        if v % s or s % 3 == 0: continue
        bl = set(tuple(sorted(T)) for T in design.blocks(v, s))
        inv = [d for d in range(1, v+1) if v % d == 0 and all(tuple(sorted((x+d) % v for x in B)) in bl for B in bl)]
        n += 1
        if min(inv) != s: bad.append((v, s, inv))
print(n, 'pairs; mismatches:', bad)
