#!/usr/bin/env python3
"""Exact check, standard library only: subsets of the regular dodecahedron.
Coordinates lie in Z[phi], phi^2 = phi + 1, stored as pairs (a, b) = a + b*phi.
Vertices (norm^2 = 3): (+-1,+-1,+-1), and cyclic shifts of (0, +-1/phi, +-phi).
For j = 0..4 deleted vertices it lists every subset and prints the best E and its
multiplicities, and compares with E(icosahedron) by integer arithmetic."""
from itertools import combinations, product
from collections import Counter
from math import log2
add = lambda x, y: (x[0]+y[0], x[1]+y[1])
mul = lambda x, y: (x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
V = [((a, 0), (b, 0), (c, 0)) for a, b, c in product((1, -1), repeat=3)]
for s, t in product((1, -1), repeat=2):
    p = [(0, 0), (-s, s), (0, t)]                 # 1/phi = phi - 1
    V += [tuple(p[(i+r) % 3] for i in range(3)) for r in range(3)]
dot = lambda u, v: add(add(mul(u[0], v[0]), mul(u[1], v[1])), mul(u[2], v[2]))
assert len(set(V)) == 20 and all(dot(v, v) == (3, 0) for v in V)
f = lambda n: n*log2(n)
for j in range(5):
    best = {}
    for D in combinations(range(20), j):
        W = [v for i, v in enumerate(V) if i not in D]
        m = tuple(sorted(Counter(dot(a, b) for a, b in combinations(W, 2)).values(), reverse=True))
        best[m] = best.get(m, 0) + 1
    k = 20-j; nu = k*(k-1)//2
    m = max(best, key=lambda m: sum(map(f, m)))
    # E > E_ico  <=>  (prod n^n)^66 > (30^60 * 6^6)^nu
    P = 1
    for n in m: P *= n**n
    assert sum(m) == nu and P**66 > (30**60*6**6)**nu
    print(f"k={k}: best subset {m}  E={sum(map(f, m))/nu:.4f}  ({best[m]} subsets)  E > E_ico exactly")
print("DODECAHEDRON CHECK PASSED")
