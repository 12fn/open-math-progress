"""Build the *search* input via nonincreasing partitions and pair sums."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
import sys


def instance(n):
    def values(total, cap, denominator):
        if not total:
            yield factorial(n) // denominator
        for p in range(1, min(total, cap) + 1):
            yield from values(total-p, p, denominator * factorial(p))

    v = sorted(set(values(n, n, 1)))
    sums = defaultdict(list)
    edges = set()
    for i, j in combinations_with_replacement(range(len(v)), 2):
        group = sums[v[i]+v[j]]
        for a, b in group:
            edges.add(frozenset((i,j,a,b)))
        group.append((i,j))
    return v, sorted(sorted(e) for e in edges if not any(e-{x} in edges for x in e))


if __name__ == '__main__':
    Path("work").mkdir(exist_ok=True)
    for n in map(int, sys.argv[1:]):
        v, edges = instance(n)
        with open(f'work/{n}.in', 'w') as out:
            print(len(v), len(edges), file=out)
            print(*v, file=out)
            for e in edges:
                print(len(e), *e, file=out)
