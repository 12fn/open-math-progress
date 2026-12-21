"""List every vertex of the equal-supply dual face for q=2,...,13.

All arithmetic is exact. Output rows give prices y_2,...,y_{q-1}.
Run under Python 3 with -B. See certificates/README.md.
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations, product
from math import gcd
import os
import sys


def constraints(q):
    # Use x_i = 2*y_i - 1 for one member i of each distinct pair.
    reps = [i for i in range(2, q) if i < (1-i) % q]
    d = len(reps)
    # Affine rows for 2*y_j. Constant comes first.
    price = [(int(j != 0) + int(j == 1),
              *(int(i == j)-int(i == (1-j) % q) for i in reps))
             for j in range(q)]
    rows = {(1, *(s*int(i == j) for i in reps))
            for j in reps for s in (-1, 1)}
    for i, j in product(range(q), repeat=2):
        row = tuple(a+b-c for a, b, c in
                    zip(price[i], price[j], price[(i+j) % q]))
        if sum(map(abs, row[1:])) > row[0]:
            rows.add(row)
    return d, price, sorted(rows)


def normalize(row):
    m = gcd(*row)
    return tuple(x // m for x in row) if m else row


def intersection(active):
    # Eliminate d columns on d rows. At full rank, solve backwards
    # with one common positive denominator (coordinate 0).
    n = len(active)
    a = list(active)
    for i in range(n):
        j = next((j for j in range(i, n) if a[j][i+1]), None)
        if j is None:
            return None
        a[i], a[j] = a[j], a[i]
        p = a[i][i+1]
        for k in range(i+1, n):
            x = a[k][i+1]
            if x:
                a[k] = normalize(tuple(p*b-x*c for b, c in zip(a[k], a[i])))
    v = [1] + [0]*n
    for i in range(n-1, -1, -1):
        p = a[i][i+1]
        x = -dot(a[i], v)
        v = [p*t for t in v]
        v[i+1] = x
    if v[0] < 0:
        v = [-t for t in v]
    return normalize(v)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def solve(q):
    d, price, rows = constraints(q)
    vertices = set()
    for active in combinations(rows, d):
        v = intersection(active)
        if v and all(dot(row, v) >= 0 for row in rows):
            vertices.add(tuple(Fraction(dot(row, v), 2*v[0])
                               for row in price[2:]))
    if not vertices:
        raise ValueError(q)
    return q, sorted(vertices)


def bucket(core):
    os.sched_setaffinity(0, {core})
    return [solve(q) for q in range(2, 14) if q % 4 == core]


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=4) as pool:
        results = sorted(t for batch in pool.map(bucket, range(4)) for t in batch)
    for q, vertices in results:
        print(q, len(vertices), file=sys.stderr)
        for y in vertices:
            print(q, *y, sep="\t")
