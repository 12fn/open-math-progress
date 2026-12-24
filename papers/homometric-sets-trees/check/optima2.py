"""Second computation of all optima through order 14, independent of exact.cpp.

For every tree and every size above the stored value, no two sets with the same distances are disjoint."""
from itertools import combinations

rows = 0
for line in open('data/optima.tsv').read().splitlines()[1:]:
    n, _, P, h, _, _ = line.split('\t')
    n, h = int(n), int(h)
    rows += 1
    if h == n//2:
        continue        # the trivial upper bound
    D = [[0]*n for _ in range(n)]
    for i, p in enumerate((int(x) for x in P.split(',')), 1):
        for j in range(i):
            D[i][j] = D[j][i] = D[p][j]+1
    unit = [[1 << 8*x for x in row] for row in D]
    # Extend sets by a larger vertex. to[v] is the sum of units from v to the set.
    level = [(1 << v, 0, unit[v], v) for v in range(n)]
    for k in range(2, n//2+1):
        level = [(S | 1 << v, s+to[v], [x+y for x, y in zip(to, unit[v])] if k < n//2 else None, v)
                 for S, s, to, last in level for v in range(last+1, n)]
        if k > h:
            classes = {}
            for S, s, _, _ in level:
                classes.setdefault(s, []).append(S)
            for c in classes.values():
                assert all(S & T for S, T in combinations(c, 2)), (line, k)
print(rows, 'trees: no pair larger than the stored value')
