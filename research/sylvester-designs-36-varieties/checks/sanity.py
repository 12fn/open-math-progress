#!/usr/bin/env python3
"""Falsification tests of the lemmas in proof.md on real objects (evidence that the lemmas are stated
correctly; not part of the proof).  Exact arithmetic, standard library only."""
import json, os, random
from itertools import combinations
import check
from check import *
C = json.load(open(os.path.join(check.here, "certificate.json"))); random.seed(5)
TS = SYL.at(Q(41))
# 1. one-square graphs: Lemma 3, by switching edges in two girth-5 graphs
K = {}
for R in C["design"]:
    for B in R:
        for x, y in combinations(sorted(B), 2): K[x, y] = K.get((x, y), 0) + 1
graphs = [[list(e) for e in K if K[e] == 2], C["low_pentagon_graph"]]
done = 0; minp = 999; seen = {}
for G in graphs:
    for i, j in combinations(range(90), 2):
        for flip in (0, 1):
            (a, b), (x, y) = G[i], G[j]
            if flip: x, y = y, x
            if len({a, b, x, y}) < 4: continue
            H = [e for k, e in enumerate(G) if k not in (i, j)] + [[a, x], [b, y]]
            N = [set() for _ in range(36)]
            for u, v in H: N[u].add(v); N[v].add(u)
            if any(len(s) != 5 for s in N) or not triangle_free(N): continue
            q = squares(N); seen[q] = seen.get(q, 0) + 1
            p = None
            if q == 1:
                p = pentagons(N)
                sq = next(set((u, v)) | (N[u] & N[v]) for u, v in combinations(range(36), 2) if len(N[u] & N[v]) == 2)
                f = [fval(N, z) for z in range(36)]
                need(all(sum(f[u] for u in N[z]) >= 13 - 7 * f[z] for z in range(36) if z not in sq), "Lemma 3")
                need(5 * p >= 520 + sum(f) and p >= 111, "q=1 pentagon count"); done += 1; minp = min(minp, p)
            elif q >= 2 and seen[q] <= 3: need(pentagons(N) >= 108 - 4 * q, "p >= 108-4q")
print("squares seen: %s; one-square graphs tested: %d, fewest pentagons %d (bound 111)" % (seen, done, minp))
# 2. random and near-Sylvester binary equireplicate designs
def stats(blocks):
    X = [[-1] * 36 for _ in range(36)]
    for B in blocks:
        for x in B:
            for y in B: X[x][y] += 1
    for x in range(36): X[x][x] = 0
    e = sum(v * v for r in X for v in r) - 180
    X2 = matmul(X, X); m3 = sum(X2[i][j] * X[i][j] for i in range(36) for j in range(36))
    T = trace_inverse([[(41 if i == j else 0) - X[i][j] for j in range(36)] for i in range(36)])
    return e, m3, T
S = [list(B) for R in C["design"] for B in R]; es = {}
for trial in range(60):
    B = [list(b) for b in S]
    for _ in range(random.choice([1, 1, 1, 2, 2, 3, 200])):
        while True:
            i, j = random.sample(range(48), 2); u, v = random.randrange(6), random.randrange(6)
            if B[i][u] not in B[j] and B[j][v] not in B[i]: B[i][u], B[j][v] = B[j][v], B[i][u]; break
    e, m3, T = stats(B); es[min(e, 32)] = es.get(min(e, 32), 0) + 1
    need(e % 4 == 0 and e >= 0, "e is a nonnegative multiple of 4")
    need(m3 >= -6 * Q(e, 4) * (5 + Q(e, 2)), "third moment bound"); need(T >= TS, "a better design!")
print("60 perturbed designs: none beats Sylvester; e-histogram (32 = 32 or more):", dict(sorted(es.items())))
