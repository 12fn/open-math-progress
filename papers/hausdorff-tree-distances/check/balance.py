"""The balancing group, the ordering scores, and the step from nearest to farthest, on the level of labels."""
import random
from itertools import permutations
from math import comb
from trees import *
random.seed(3)

for p in (3, 5, 7, 11):
    G, q = moebius(p), p + 1
    assert len(G) == q * p * (p - 1) == len({g[:3] for g in G})
    if p < 11:
        for t in permutations(range(q), 3):
            assert len({tuple(g[x] for x in t) for g in G}) == len(G)
    print(f'p={p}: {len(G)} maps, sharply transitive on ordered triples')

def total(profile_codes, M):
    return sum(differ(r, M) for r in profile_codes)

def fas(arcs, verts):
    return min(sum(w.index(u) > w.index(v) for u, v in arcs) for w in permutations(verts))

for p in (3, 5):
    G, q = moebius(p), p + 1
    order, L = range(q), len(G)
    trees = list(binary_trees(order))
    code = [triplets(M, order) for M in trees]
    for R in [caterpillar(order), random_tree(order), random_tree(order)]:                          # the balance lemma
        orbit = [triplets(substitute(R, lambda x: g[x]), order) for g in G]
        assert {total(orbit, M) for M in code} == {2 * L * comb(q, 3) // 3}
    print(f'p={p}: sum over the group is {2 * L * comb(q, 3) // 3} for all {len(trees)} trees M')
    if p == 5:
        assert len({total(orbit[:7], M) for M in code}) > 1                         # control: seven maps do not balance
    verts = range(1, q)                                                             # z = 0
    everything = list(permutations(verts, 2))
    tests = [random.sample(everything, m) for m in ((1, 2, 3, 4, 5, 6) if p == 3 else (2, 5, 8, 10, 13, 16, 20))]
    for arcs in tests:                                                              # the list for a digraph
        prof = profile_of(p, set(arcs), 0)
        codes, m, b = [triplets(R, order) for R in prof], len(arcs), fas(arcs, verts)
        if p == 5:
            assert len(set(codes)) == L                                             # the trees are all different
        s = [total(codes, c) - L * L // 9 for c in code]
        assert s == [score(M, arcs, 0, order) for M in trees]
        assert (max(s), min(s)) == (m - 2 * b, 2 * b - m)
    print(f'p={p}: {len(tests)} digraphs with up to {len(everything)} arcs, largest and smallest score are m-2b and 2b-m')

G, order = moebius(5), range(6)                                                     # nearest into farthest, with padding
for n, k in [(4, 1), (4, 3), (5, 2), (6, 3)]:
    profile = [random_tree(range(n)) for _ in range(k)]
    padded = [caterpillar([R] + list(range(n, 6))) for R in profile]
    codes = [triplets(substitute(R, lambda x: g[x]), order) for R in padded for g in G if g != tuple(order)]
    assert len(codes) == 119 * k
    largest = max(total(codes, M) for M in code)
    assert largest == k * 1600 - min(sum(distance(R, M) for R in profile) for M in binary_trees(range(n)))
print('nearest into farthest: 4 random profiles on 4 to 6 labels, largest total = constant - smallest total')
