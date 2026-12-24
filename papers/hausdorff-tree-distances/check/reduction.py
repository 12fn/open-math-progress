"""The whole construction for p=3: 96 leaves, 142880 triplets, 15 refinements, all 64 digraphs on three vertices."""
from itertools import permutations
from trees import *

p, q, L = 3, 4, 24
J = caterpillar(range(L))
constant = ((L**3 - L) * (q**3 - q) + L * L) // 9
everything, seen = list(permutations((1, 2, 3), 2)), {}
refined = None
for mask in range(64):
    arcs = [a for i, a in enumerate(everything) if mask >> i & 1]
    m, b = len(arcs), min(sum(w.index(u) > w.index(v) for u, v in arcs) for w in permutations((1, 2, 3)))
    A, B, expand = grouped(profile_of(p, set(arcs), 0), J, range(q))
    order = sorted(leaves(A))
    if refined is None:
        refined = [triplets(t, order) for t in full_refinements(B)]
        assert len(order) == 96 and len(refined) == 15 and len(refined[0]) == 142880
    a = triplets(A, order)
    d = [differ(a, r) for r in refined]
    assert max(d) == constant + m - 2 * b and min(d) == constant - m + 2 * b
    seen[max(d) - constant] = seen.get(max(d) - constant, 0) + 1
    if mask in (0, 63) or arcs == [(1, 2), (2, 3), (3, 1)]:
        print(f'arcs {arcs}: feedback number {b}, nearest {min(d)}, farthest = Hausdorff distance {max(d)}')
print(f'constant {constant}; all 64 digraphs: farthest = constant + m - 2b, nearest = constant - m + 2b')
print('values of m - 2b and how often:', sorted(seen.items()))
