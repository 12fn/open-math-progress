"""Generate bounded-chamber witnesses using only exact integer arithmetic.

Usage: python3 generate.py DIR      writes both witness files into the folder DIR
The output is reproducible. The program verify.py does not import this module.
"""
from itertools import combinations
from math import gcd
from pathlib import Path
import sys


def determinant(rows):
    """Fraction-free elimination."""
    a = [list(row) for row in rows]
    d = len(rows)
    sign, previous = 1, 1
    for j in range(d - 1):
        if not a[j][j]:
            pivot = next((i for i in range(j + 1, d) if a[i][j]), None)
            if pivot is None:
                return 0
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j + 1, d):
            for k in range(j + 1, d):
                a[i][k] = (a[i][k]*a[j][j] - a[i][j]*a[j][k]) // previous
        previous = a[j][j]
    return sign * a[-1][-1]


def primitive(vector):
    scale = gcd(*vector)
    return tuple(x // scale for x in vector)


def strict_vectors(rows):
    """Return a vector in im(rows) for each strict sign pattern with first sign +."""
    n, d = len(rows), len(rows[0])
    minors = {I: determinant([rows[i] for i in I])
              for I in combinations(range(n), d)}
    rays = set()
    for I in combinations(range(n), d - 1):
        # Components are determinants with final row i, in the image by expansion.
        v = [0] * n
        for i in range(n):
            if i not in I:
                sign = (-1) ** sum(j > i for j in I)
                v[i] = sign * minors[tuple(sorted((*I, i)))]
        if any(v):
            rays.add(primitive(v))
            rays.add(primitive([-x for x in v]))
    sums = {}
    for v in rays:
        if v[0] < 0:
            continue
        positive = sum(1 << i for i, x in enumerate(v) if x > 0) | 1
        flexible = sum(1 << i for i, x in enumerate(v) if i and not x)
        sub = flexible
        while True:
            mask = positive | sub
            total = sums.setdefault(mask, [0] * n)
            for i in range(n):
                total[i] += v[i]
            if not sub:
                break
            sub = (sub - 1) & flexible
    return {mask: primitive(v) for mask, v in sums.items() if all(v)}


def identity(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def witnesses(n, r):
    # h is the first oscillator. Work in the order S then T.
    for subset in range(1, (1 << n) - 1, 2):
        S = [i+1 for i in range(n) if subset >> i & 1]
        T = [j+1 for j in range(n) if not subset >> j & 1]
        A = [[sum((i*j)**k for k in range(r)) for j in T] for i in S]
        p, q = len(S), len(T)
        primal = strict_vectors(identity(p) + list(zip(*A)))
        # Reverse the first sign of the orthogonal complement.
        dual = strict_vectors([A[0]] + [[-x for x in row] for row in A[1:]]
                              + identity(q))
        for mask in sorted(primal.keys() & dual.keys()):
            yield (subset, *primitive(primal[mask][:p]), *primitive(dual[mask][p:]))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 generate.py DIR")
    for n, r in ((8, 2), (9, 3)):
        with open(Path(sys.argv[1]) / f"witnesses-{n}-{r}.txt", "w", encoding="ascii") as out:
            for entry in witnesses(n, r):
                print(*entry, file=out)
