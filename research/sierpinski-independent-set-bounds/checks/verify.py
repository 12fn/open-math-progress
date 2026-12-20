#!/usr/bin/env python3
"""Standalone. Use barycentric cells, sparse elimination and integer log intervals."""
from collections import defaultdict
from itertools import product
import json
import sys


def require(test, reason):
    if not test:
        raise ValueError(reason)


def combine(left, right):
    """Multiply two factors and sum over their common variables."""
    a, f = left
    b, g = right
    shared = a & b
    partners = defaultdict(list)
    for y, multiplicity in g.items():
        partners[y & shared].append((y - shared, multiplicity))
    h = defaultdict(int)
    for x, first in f.items():
        keep = x - shared
        for rest, second in partners[x & shared]:
            h[keep | rest] += first * second
    return a ^ b, h


def graph_counts(d, m):
    n = d + 1
    cells = {}
    owners = defaultdict(set)
    # A cell has a translation with one set bit per binary place across coordinates.
    for label in product(range(n), repeat=m):
        offset = [0] * n
        for k, i in enumerate(label):
            offset[i] += 1 << k
        vertices = set()
        for i in range(n):
            offset[i] += 1
            x = tuple(offset)
            vertices.add(x)
            owners[x].add(label)
            offset[i] -= 1
        # Occupy either no vertex or one vertex in each unit clique.
        table = {frozenset([x]): 1 for x in vertices}
        table[frozenset()] = 1
        cells[label] = vertices, table
    boundary = {x for x in owners if max(x) == 2**m}
    require(len(owners) * 2 == n * (n**m + 1), "incorrect graph order")
    require(len(boundary) == n, "wrong boundary")
    require(all(len(os) == (1 if x in boundary else 2) for x, os in owners.items()),
            "unexpected cell intersections")
    # The order only affects cost. Every interior vertex belongs to just two cliques.
    def priority(x):
        return min(a & -a for a in x if a), x
    for x in sorted(owners.keys() - boundary, key=priority):
        if x not in owners:
            continue
        a, b = sorted(owners[x])
        l, r = cells.pop(a), cells.pop(b)
        scope, table = combine(l, r)
        for v in l[0] & r[0]:
            require(owners.pop(v) == {a, b}, "lost factor")
        for v in r[0] - l[0]:
            owners[v].remove(b)
            owners[v].add(a)
        cells[a] = scope, table
    require(len(cells) == 1 and owners.keys() == boundary, "incomplete elimination")
    scope, table = next(iter(cells.values()))
    require(scope == boundary and len(table) == 2**n, "incomplete boundary table")
    require(all(x <= boundary and y > 0 for x, y in table.items()), "invalid pattern")
    return table


UNIT = 10**48
TERMS = 54


def ceiling(a, b):
    return -((-a) // b)


def short_log(a, b):
    """Enclose UNIT * log(a/b) for 1 <= a/b <= 2."""
    require(b > 0 and b <= a <= 2*b, "bad log argument")
    p, q = a - b, a + b
    low = high = 0
    l = h = UNIT
    for k in range(1, 2 * TERMS + 1):
        l = l*p // q
        h = ceiling(h*p, q)
        if k % 2:
            low += (2*l) // k
            high += ceiling(2*h, k)
    require(3 * UNIT < 3**(2*TERMS+1), "tail bound")
    return low, high + 1


def logarithm(a, b):
    require(a >= b > 0, "bad ratio")
    k = a.bit_length() - b.bit_length()
    if a < (b << k):
        k -= 1
    l, h = short_log(a, b << k)
    u, v = short_log(2, 1)
    return l + k*u, h + k*v


def verify_row(row, d, m, scale):
    require(type(row) is dict and row.keys() == {"d", "m", "v", "lower", "upper"}, "keys")
    require(all(type(row[k]) is int for k in ("d", "m", "lower", "upper")), "integer fields")
    require(row["d"] == d and row["m"] == m, "wrong index")
    v = row["v"]
    n = d + 1
    require(type(v) is list and len(v) == n + 1 and all(type(x) is int and x > 0 for x in v),
            "bad vector")
    table = graph_counts(d, m)
    require(all(v[len(s)] == count for s, count in table.items()), f"pattern mismatch {d=} {m=}")
    require(all(x*z >= y*y for x, y, z in zip(v, v[1:], v[2:])), "log convexity")
    f_lo, f_hi = logarithm(v[0], 1)
    for num, den, floor in [(v[1], v[0], row["lower"]), (v[-1], v[-2], row["upper"] - 1)]:
        lo, hi = logarithm(num*num + den*den, den*den)
        divisor = UNIT * n**(m+1)
        require(floor * divisor < scale * (2*f_lo + n*lo) and
                scale * (2*f_hi + n*hi) < (floor+1) * divisor,
                f"endpoint rounding {d=} {m=}")
    require(row["lower"] < row["upper"], "interval")
    return len(table)


def distinct_keys(items):
    require(len(dict(items)) == len(items), "duplicate JSON key")
    return dict(items)


def verify(stream):
    cert = json.load(stream, object_pairs_hook=distinct_keys)
    require(type(cert) is dict and cert.keys() == {"places", "rows"}, "format")
    require(type(cert["places"]) is int and cert["places"] == 24, "precision")
    rows = cert["rows"]
    require(type(rows) is list and len(rows) == 20, "coverage")
    patterns = 0
    for k, row in enumerate(rows):
        d, m = 1 + k // 4, 1 + k % 4
        patterns += verify_row(row, d, m, 10**24)
    print(f"OK: {len(rows)} graphs, {patterns} pinned counts, 40 rational endpoint bins")
    print("d=5 m=4:", rows[-1]["lower"], "< 10^24 z < ", rows[-1]["upper"])


if __name__ == "__main__":
    try:
        with open(sys.argv[1], encoding="utf-8") as source:
            verify(source)
    except ValueError as error:
        sys.exit("REJECT: " + str(error))
