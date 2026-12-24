"""The construction for p=5: 720 leaves, 61949040 triplets, all 945 refinements. A is an actual tree; the refinements B_M enter through J and M, by label classes. Needs numpy."""
import random
from itertools import combinations, permutations
from math import comb
import numpy as np
from trees import *
random.seed(6)

p, q, L = 5, 6, 120
J = random_tree(range(L))
constant = ((L**3 - L) * (q**3 - q) + L * L) // 9
order = [1000 * i + x for x in range(q) for i in range(L)]
Ms = [lca_depths(M, range(q)) for M in binary_trees(range(q))]
labels = list(combinations(range(q), 3))
verts, everything = range(1, q), list(permutations(range(1, q), 2))
depth_J = np.array(lca_depths(J, range(L)))

def together(a, b, c):
    """How often the first, second, third pair is together, for arrays of ancestor depths."""
    n = [int(((a > b) & (a > c)).sum()), int(((b > a) & (b > c)).sum()), int(((c > a) & (c > b)).sum())]
    return n

for m in (0, 5, 8, 12, 16, 20):
    arcs = random.sample(everything, m)
    A, B, _ = grouped(profile_of(p, set(arcs), 0), J, range(q))
    H = np.array(lca_depths(A, order))
    block = lambda x, y: H[x * L:x * L + L, y * L:y * L + L]
    fixed = triples = 0                                  # triplets with a repeated label: the same in all refinements
    upper = np.triu(np.ones((L, L), bool), 1)
    for x in range(q):
        S = block(x, x)
        a, b, c = S[:, :, None], S[:, None, :], S[None, :, :]
        u, v, w = depth_J[:, :, None], depth_J[:, None, :], depth_J[None, :, :]
        code = lambda a, b, c: np.where((a > b) & (a > c), 0, np.where((b > a) & (b > c), 1, 2))
        ordered = upper[:, :, None] & upper[None, :, :]
        fixed += int(((code(a, b, c) != code(u, v, w)) & ordered).sum())
        triples += int(ordered.sum())
        for y in range(q):
            if y != x:                                   # two leaves with label x, one with label y: B pairs the x-leaves
                a, b, c = S[:, :, None], block(x, y)[:, None, :], block(x, y)[None, :, :]
                fixed += int((~((a > b) & (a > c)) & upper[:, :, None]).sum())
                triples += comb(L, 2) * L
    count = {}
    for x, y, w in labels:
        count[x, y, w] = together(block(x, y)[:, :, None], block(x, w)[:, None, :], block(y, w)[None, :, :])
        assert sum(count[x, y, w]) == L**3
        triples += L**3
    assert triples == comb(q * L, 3)
    d = [fixed + sum(L**3 - count[t][pair(M, *t)] for t in labels) for M in Ms]
    b = min(sum(w.index(u) > w.index(v) for u, v in arcs) for w in permutations(verts))
    assert len(d) == 945 and max(d) == constant + m - 2 * b and min(d) == constant - m + 2 * b
    print(f'{m} arcs, feedback number {b}: nearest {min(d)}, farthest {max(d)}, constant {constant}')
