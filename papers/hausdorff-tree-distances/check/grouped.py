"""The lemma on grouped trees: d(A,B_M) = (k^3-k)(n^3-n)/9 + sum of d(R_i,M), for every full refinement of B, on actual trees."""
import random
from trees import *
random.seed(2)

for n, k in [(3, 1), (3, 2), (3, 3), (3, 6), (4, 2), (4, 3), (4, 5), (5, 2), (5, 3), (5, 4), (6, 2)]:
    X, runs = range(n), 3
    for _ in range(runs):
        profile, J = [random_tree(X) for _ in range(k)], random_tree(range(k))
        A, B, expand = grouped(profile, J, X)
        order = sorted(leaves(A))
        a, trees = triplets(A, order), list(binary_trees(X))
        # the refinements of B found node by node are the trees B_M
        fine = {triplets(t, order) for t in full_refinements(B)}
        assert fine == {triplets(expand(M), order) for M in trees} and len(fine) == len(trees)
        for M in trees:
            constant = (k**3 - k) * (n**3 - n) // 9
            assert differ(a, triplets(expand(M), order)) == constant + sum(distance(R, M) for R in profile)
    print(f'n={n} labels, k={k} copies: {runs} random profiles, {len(trees)} refinements each, constant {constant}: ok')
