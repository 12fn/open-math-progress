#!/usr/bin/env python3
"""Supports CONJECTURES.md, item 1: the block inequality Phi >= 30 - 6E fails for some sets of six
vertices with E = 1, 2, 3, 4 edges in the 137-pentagon graph.  Also tests both sum rules on the explicit design."""
import json, os
from itertools import combinations
from check import here, nbrs, far, fval, pentagons
C = json.load(open(os.path.join(here, "certificate.json")))
def measure(N, B):
    E = sum(y in N[x] for x, y in combinations(B, 2))
    return E, sum(len(N[z] & far(N, x)) for x in B for z in B if z in far(N, x))
def refutes(N, E, B):
    e, phi = measure(N, B); return len(set(B)) == 6 and e == E and phi < 30 - 6 * E
low = nbrs(C["low_pentagon_graph"])
sets = {1: [0, 4, 5, 7, 8, 9], 2: [0, 2, 4, 5, 6, 8], 3: [0, 2, 4, 5, 6, 7], 4: [0, 4, 5, 6, 7, 9]}
for E, B in sets.items():
    assert refutes(low, E, B); print("E = %d: set %s has Phi = %d < %d" % (E, B, measure(low, B)[1], 30 - 6 * E))
assert not refutes(low, 2, sets[1]) and not refutes(low, 1, [0, 0, 4, 5, 7, 8])
print("altered sets refused")
blocks = [B for R in C["design"] for B in R]; K = {}
for B in blocks:
    for p in combinations(sorted(B), 2): K[p] = K.get(p, 0) + 1
N = nbrs([p for p in K if K[p] == 2]); m = [measure(N, B) for B in blocks]
assert sum(e for e, _ in m) == 180 and sum(f for _, f in m) == 10 * (pentagons(N) - 108) == 2 * sum(fval(N, x) for x in range(36))
assert all(f >= 30 - 6 * e for e, f in m)
print("sum rules hold for the explicit Sylvester design")
