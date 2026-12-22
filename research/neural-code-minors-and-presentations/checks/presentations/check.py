"""Standalone verifier for the nested-pair experiment. Standard library only."""
import json
import sys
from itertools import combinations
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def subsets(s):
    for k in range(len(s) + 1):
        for t in combinations(s, k):
            yield frozenset(t)


def number(s):
    return sum(2**i for i in s)


def trunks(code, ground):
    return {frozenset()} | {frozenset(x for x in code if s <= x)
                            for s in subsets(ground)}


def verify_map(table, source, target, name):
    for t in target:
        preimage = frozenset(x for x in table if table[x] in t)
        require(preimage in source, f"{name} trunk")
    for x in table:
        for y in table:
            require(table[x & y] == table[x] & table[y], f"{name} meet")


def check(data):
    require(type(data) is list, "expected list")
    output = {number(s): s for s in subsets({0, 1}) if 1 not in s or 0 in s}
    code = set(output.values())
    require(set(output) == {0, 1, 3}, "chain words")
    require(all((x & y) in code and (x <= y or y <= x)
                for x in code for y in code), "chain closure and order")
    target = trunks(code, {0, 1})
    domains, expected = {}, set()
    for n in range(2, 6):
        ground = set(range(n))
        faces = {number(x): x for x in subsets(ground)}
        domains[n] = faces, trunks(faces.values(), ground)
        for a in faces.values():
            for b in faces.values():
                if a and a < b:
                    expected.add((n, number(a), number(b)))
    counts = dict.fromkeys(domains, 0)
    for row in data:
        require(type(row) is list and len(row) == 5, "bad row")
        n, i, j, ft, ht = row
        require(all(type(x) is int for x in (n, i, j)), "bad label")
        key = (n, i, j)
        require(key in expected, "duplicate or unexpected pair")
        expected.remove(key)
        counts[n] += 1
        faces, source = domains[n]
        for table, space in [(ft, output), (ht, faces)]:
            require(type(table) is list and len(table) == len(faces) and
                    all(type(y) is int and y in space for y in table), "bad table")
        f = {x: output[ft[k]] for k, x in faces.items()}
        h = {x: faces[ht[k]] for k, x in faces.items()}
        for x in f:
            require((0 in f[x]) == (faces[i] <= x) and
                    (1 in f[x]) == (faces[j] <= x), "wrong coordinate tests")
        require(set(f.values()) == code, "surjectivity")
        verify_map(f, source, target, "f")
        verify_map(h, source, source, "h")
        require(any(x != h[x] for x in h), "identity")
        require(all(f[h[x]] == f[x] for x in h), "factorization")
    require(not expected, "missing pair")
    require(list(counts.values()) == [2, 12, 50, 180], "counts")
    return counts


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("lifts.json")
    print("Verified cases by simplex size", check(json.loads(path.read_text())))
