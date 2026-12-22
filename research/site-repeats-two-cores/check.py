"""Brute force from the definition against the reductions of PROOF.md."""
from itertools import combinations, permutations
from random import Random
from sites import (Tree, bisection_width, cut, from_bisection, from_three_partition,
                   load, optimum)

rng = Random(20261222)


def all_graphs(n):
    """One graph from every isomorphism class."""
    pairs = list(combinations(range(n), 2))
    place = {e: i for i, e in enumerate(pairs)}
    moves = [[place[tuple(sorted((p[u], p[v])))] for u, v in pairs]
             for p in permutations(range(n))]
    seen = bytearray(1 << len(pairs))
    for mask in range(1 << len(pairs)):
        if not seen[mask]:
            bits = [i for i in range(len(pairs)) if mask >> i & 1]
            for m in moves:
                seen[sum(1 << m[i] for i in bits)] = 1
            yield [pairs[i] for i in bits]


def random_graph(n):
    pairs = list(combinations(range(n), 2))
    return sorted(rng.sample(pairs, rng.randrange(len(pairs) + 1)))


# 1. Load formula and Theorem 1.
def two_cores(n, graphs):
    count = thresholds = 0
    for edges in graphs:
        width, h = bisection_width(n, edges), n // 2
        t, _, (N, weights, D, R) = from_bisection(n, edges, 0, 2)
        assert N == D == n
        p, bare = t.patterns(), t.patterns(skip_root=True)
        for s in range(3, n + 1):
            for B in combinations(range(n), s):
                code = load(p, B) - R * (N * D * (s + 1) + D * s + cut(weights, B))
                assert 0 <= code <= R - 1
        best, best_bare = optimum(p, n, 2), optimum(bare, n, 2)
        for k in range(n * n // 4 + 1):
            T = from_threshold(n, k, R)
            assert (best <= T) == (width <= k)
            assert (best_bare <= T - h) == (width <= k)      # root not counted
            thresholds += 1
        count += 1
    print(f'two cores, {n} sites, {len(t.rows)} rows: {count} graphs, '
          f'{thresholds} thresholds agree')


def from_threshold(n, k, R):
    h = n // 2
    return R * (n * n * (h + 1) + n * h + k + 1) - 1


t, T, (_, _, _, R) = from_bisection(6, [(0, 1)], 3, 2)
assert T == from_threshold(6, 3, R)
two_cores(6, all_graphs(6))
two_cores(8, [random_graph(8) for _ in range(20)])
two_cores(10, [random_graph(10) for _ in range(4)])

# 2. Theorem 2. The instance depends on k, so k is taken around the true width.
for c, tries in ((3, 25), (4, 4)):
    yes = no = 0
    for _ in range(tries):
        edges = random_graph(6)
        width = bisection_width(6, edges)
        for k in (width - 1, width, width + 1):
            if 0 <= k <= 9:
                t, T, (N, weights, D, R) = from_bisection(6, edges, k, c)
                p = t.patterns()
                for s in range(3, N + 1):
                    for B in combinations(range(N), s):
                        code = load(p, B) - R * (N * D * (s + 1) + D * s + cut(weights, B))
                        assert 0 <= code <= R - 1
                answer = optimum(p, N, c) <= T
                assert answer == (width <= k)
                yes, no = yes + answer, no + (not answer)
    print(f'{c} cores, {N} sites: {yes} yes and {no} no instances agree')


# 3. Theorem 3, the number of cores in the input.
def triples(numbers, B):
    if not numbers:
        return True
    rest = numbers[1:]
    return any(numbers[0] + rest[i] + rest[j] == B and
               triples([x for q, x in enumerate(rest) if q not in (i, j)], B)
               for i, j in combinations(range(len(rest)), 2))


for m in (2, 3):
    left = {True: 12, False: 12}
    while any(left.values()):
        B = rng.randrange(14, 24)
        numbers = [rng.randrange(B // 4 + 1, (B + 1) // 2) for _ in range(3 * m)]
        if sum(numbers) != m * B or not left[triples(numbers, B)]:
            continue
        t, T = from_three_partition(numbers, B)
        answer = optimum(t.patterns(), 3 * m, m) <= T
        assert answer == triples(numbers, B)
        left[answer] -= 1
    print(f'3-Partition with {3 * m} numbers, {m} cores: 12 yes and 12 no instances agree')

# 4. Few rows: equal columns may stay together.
for _ in range(300):
    n, r, c = rng.randrange(2, 9), rng.randrange(2, 5), rng.randrange(2, 4)
    kinds = [''.join(rng.choice('ACGT') for _ in range(r)) for _ in range(rng.randrange(1, 5))]
    cols = [rng.choice(kinds) for _ in range(n)]

    def random_tree(columns, shape):
        t = Tree()

        def grow(i, j):
            if j - i == 1:
                return t.leaf(''.join(x[i] for x in columns))
            m = shape[i, j]
            left = grow(i, m)
            return t.join(left, grow(m, j))
        grow(0, r)
        return t.patterns()
    shape = {(i, j): rng.randrange(i + 1, j) for i in range(r) for j in range(i + 2, r + 1)}
    different = sorted(set(cols))
    assert optimum(random_tree(cols, shape), n, c) == \
        optimum(random_tree(different, shape), len(different), c)
print('equal columns together: 300 random alignments and trees agree')


# 5. Minimum Bisection without distinguished vertices, from Simple Max Cut.
def max_cut(n, edges):
    w = dict.fromkeys(edges, 1)
    return max(cut(w, S) for s in range(n + 1) for S in combinations(range(n), s))


count = 0
for n in (3, 4, 5):
    for edges in all_graphs(n):
        other = [e for e in combinations(range(2 * n), 2) if e not in edges]
        assert bisection_width(2 * n, other) == n * n - max_cut(n, edges)
        count += 1
print(f'Max Cut to Minimum Bisection: all {count} graphs with 3, 4 or 5 vertices agree')
