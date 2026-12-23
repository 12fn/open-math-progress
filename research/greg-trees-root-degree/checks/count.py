"""Counts rooted Greg trees straight from the definition, m <= 4 named vertices.

A tree on N = m + n vertices, n of them nameless, is given by a Pruefer sequence and a root.
A vertex that occurs c times in the sequence has c + 1 neighbours.  No symmetry of a rooted Greg
tree moves a nameless vertex and fixes all names, so each tree is counted n! times when the
nameless vertices get numbers.  Standard library only."""
from collections import Counter
from itertools import product
from math import factorial

TABLE = {1: {0: 1}, 2: {1: 2, 2: 1}, 3: {1: 9, 2: 12, 3: 1}, 4: {1: 88, 2: 151, 3: 22, 4: 1}}

for m in range(1, 5):
    found = Counter()
    for n in range(m):                      # at most m - 1 nameless vertices
        N, raw = m + n, Counter()
        for code in (product(range(N), repeat=N - 2) if N > 1 else [None]):
            for root in range(N):
                deg = [code.count(v) + 1 for v in range(N)] if N > 1 else [0]
                children = [deg[v] - (v != root) for v in range(N)]
                if all(children[v] >= 2 for v in range(m, N)):
                    raw[children[root]] += 1
        for k, value in raw.items():
            assert value % factorial(n) == 0
            found[k] += value // factorial(n)
    assert dict(found) == TABLE[m], (m, found)
    print(f"{m} manuscripts: {sum(found.values())} trees; by number of branches at the root {dict(sorted(found.items()))}")
