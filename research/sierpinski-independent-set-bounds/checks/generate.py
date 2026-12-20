#!/usr/bin/env python3
"""Build the example certificate by an edge-mask sum on a complete graph."""
import itertools
import json
from decimal import Decimal, getcontext

PLACES = 24
getcontext().prec = 110


def first(n):
    numbers = [1, 1]
    for k in range(2, n + 1):
        numbers.append(numbers[-1] + (k - 1) * numbers[-2])
    return numbers[::-1]


def advance(v):
    n = len(v) - 1
    edges = list(itertools.combinations(range(n), 2))
    out = [0] * (n + 1)
    for mask in range(1 << len(edges)):
        degree = [0] * n
        for b, (a, c) in enumerate(edges):
            if (mask >> b) & 1:
                degree[a] += 1
                degree[c] += 1
        # Turn on exterior corners in label order.
        weight = 1
        for j in degree:
            weight *= v[j]
        out[0] += weight
        for k, j in enumerate(degree):
            weight = weight // v[j] * v[j + 1]
            out[k + 1] += weight
    return out


def scaled(v, stage, a, b):
    n = len(v) - 1
    r = Decimal(a) / b
    z = (2 * Decimal(v[0]).ln() + n * (1 + r*r).ln()) / n**(stage + 1)
    return int(z * 10**PLACES)


def run():
    rows = []
    for d in range(1, 6):
        v = first(d + 1)
        for m in range(1, 5):
            if m > 1:
                v = advance(v)
            rows.append(dict(d=d, m=m, v=v, lower=scaled(v, m, v[1], v[0]),
                             upper=1 + scaled(v, m, v[-1], v[-2])))
    print(json.dumps(dict(places=PLACES, rows=rows), indent=2))


if __name__ == "__main__":
    run()
