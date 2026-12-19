#!/usr/bin/env python3
"""Standalone verifier for the 4-by-4 box certificate. Standard library only."""
from itertools import product, permutations, combinations
import json
from pathlib import Path
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def latin(grid, shape):
    require(type(grid) is list and len(grid) == len(shape), "wrong row count")
    for row, n in zip(grid, shape):
        require(type(row) is list and all(type(a) is int for a in row)
                and sorted(row) == list(range(1, n+1)), "bad row permutation")
    for c in range(max(shape)):
        col = [row[c] for row in grid if c < len(row)]
        require(len(set(col)) == len(col), "column conflict")
    return tuple(map(tuple, grid))


def domain(shape):
    """Full Cartesian product of row permutations, filtered by pairwise tests."""
    choices = [list(permutations(range(1, d+1))) for d in shape]
    return {t for t in product(*choices)
            if all(a != b for u, v in combinations(t, 2) for a, b in zip(u, v))}


def component(rows, j, start):
    """Undirected two-colour components, ignoring column zero."""
    edges = []
    for c in range(1, max(map(len, rows))):
        users = {i for i, u in enumerate(rows) if len(u) > c and u[c] in (1, j)}
        if len(users) == 2:
            edges.append(users)
    seen = {start}
    while True:
        prev = len(seen)
        for e in edges:
            if e & seen:
                seen.update(e)
        if len(seen) == prev:
            return seen


def decode(image):
    """Read a certificate backwards, also checking the topmost tie rule."""
    rows = [[v-1 for v in row] for row in image]
    h = len(rows)
    require(sorted(row[0] for row in rows) == list(range(1, h+1)), "wrong new column")
    for j in range(2, h+1):
        roots = [i for i in range(h) if rows[i][0] == j]
        require(len(roots) == 1, "no unique reverse root")
        root = roots[0]
        comp = component(rows, j, root)
        require(all(len(rows[i]) > j for i in comp), "short switched row")
        require(all(i == root or rows[i][0] > j for i in comp), "wrong stored symbol")
        for i in comp:
            rows[i] = [{1: j, j: 1}.get(v, v) for v in rows[i]]
        for earlier in range(root):
            if rows[earlier][0] == 1:
                require(any(len(rows[i]) <= j for i in component(rows, j, earlier)),
                        "skipped eligible root")
    require(all(row[0] == 1 for row in rows), "wrong initial column")
    return tuple(tuple(v or 1 for v in row[1:]) for row in rows)


def check(records):
    expected = {mu for h in range(1, 5) for mu in product(range(1, 5), repeat=h)
                if all(a >= b for a, b in zip(mu, mu[1:]))}
    total = 0
    nshapes = len(expected)
    require(type(records) is list, "bad certificate format")
    for shape, pairs in records:
        require(type(shape) is list and all(type(n) is int for n in shape)
                and tuple(shape) in expected, "unexpected or duplicate partition")
        mu = tuple(shape)
        expected.remove(mu)
        wide = tuple(n+1 for n in mu)
        src, dst, cut = set(), set(), set()
        require(type(pairs) is list, "bad pair list")
        for old, new in pairs:
            t = latin(old, mu)
            u = latin(new, wide + (1,))
            v = latin(new[:-1], wide)
            require(t not in src, "repeated source")
            require(u not in dst and v not in cut, "repeated image")
            require(decode(v) == t, "incorrect inverse")
            src.add(t)
            dst.add(u)
            cut.add(v)
        require(src == domain(mu), f"incomplete domain for {mu}")
        total += len(src)
    require(not expected, "missing partition")
    print(f"PASS: {nshapes} partitions, {total} inputs, both target heights, inverse checked")


if __name__ == "__main__":
    try:
        arg = sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent / "certificates/box4.json"
        check(json.load(sys.stdin) if arg == "-" else json.loads(Path(arg).read_text()))
    except (ValueError, TypeError, IndexError, OSError) as ex:
        sys.exit("REJECT: " + str(ex))
