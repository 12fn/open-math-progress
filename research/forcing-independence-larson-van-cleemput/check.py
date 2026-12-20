"""Exhaustive verifier for the two graph certificates. Python 3.10+, standard library.
Usage: python3 check.py certificates/path.json
No knowledge of the six parts or of the list of permitted patterns is needed.
"""
import json
from itertools import combinations, chain
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def object_from_pairs(items):
    result = dict(items)
    require(len(result) == len(items), "duplicate JSON key")
    return result


def powerset(vertices):
    return chain.from_iterable(combinations(vertices, k) for k in range(len(vertices) + 1))


def verify(path):
    obj = json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=object_from_pairs)
    require(type(obj) is dict and set(obj) == {"n", "edges", "connected", "maximum_degree", "alpha", "f",
                                               "anti_core", "maximum", "maximal_smaller"},
            "wrong fields")
    require(type(obj["n"]) is int and obj["n"] in (10, 12), "wrong order")
    vertices = tuple(range(obj["n"]))

    def read_family(key, size=None):
        data = obj[key]
        require(type(data) is list, f"{key} must be a list")
        for row in data:
            require(type(row) is list and all(type(i) is int and i in vertices for i in row)
                    and row == sorted(set(row)), f"bad vertex list in {key}")
            require(size is None or len(row) == size, f"wrong size in {key}")
        require(data == sorted(data) and len({tuple(t) for t in data}) == len(data),
                f"noncanonical {key}")
        return {frozenset(row) for row in data}

    edges = read_family("edges", 2)
    claimed_max = read_family("maximum")
    claimed_small = read_family("maximal_smaller")
    reached = {0}
    for _ in vertices:
        for e in edges:
            if reached & e:
                reached.update(e)
    require(obj["connected"] is True and reached == set(vertices), "connectivity failed")

    # Check the definition against every subset, including the empty one.
    independent = [frozenset(s) for s in powerset(vertices)
                   if not any(e.issubset(s) for e in edges)]
    alpha = max(map(len, independent))
    maximum = {s for s in independent if len(s) == alpha}
    maximal = {s for s in independent if not any(s < t for t in independent)}
    require(type(obj["alpha"]) is int and obj["alpha"] == alpha == 3, "wrong alpha")
    require(claimed_max == maximum, "wrong family of maximum sets")
    require(claimed_small == maximal - maximum and claimed_small, "wrong smaller maximal sets")
    anti_core = set(vertices).difference(*maximum)
    require(obj["anti_core"] == sorted(anti_core) == [], "anti-core test failed")

    degree = max(sum(x in e for e in edges) for x in vertices)
    require(type(obj["maximum_degree"]) is int and obj["maximum_degree"] == degree,
            "maximum degree failed")
    # Minimize over all subsets of V with exactly one maximum superset.
    forcing = [s for s in powerset(vertices) if sum(m.issuperset(s) for m in maximum) == 1]
    f = min(map(len, forcing))
    require(type(obj["f"]) is int and obj["f"] == f == alpha, "forcing test failed")
    if len(vertices) == 12:
        require(all(sum(v in m for m in maximum) == 4 for v in vertices),
                "scout vertex counts failed")
        require(all(sum(m.issuperset(p) for m in maximum) in (0, 2)
                    for p in combinations(vertices, 2)), "scout pair counts failed")
    # The reported summaries are also checked independently of the generators.
    if len(vertices) == 10:
        require(len(edges) == 16 and len(maximum) == 24 and obj["maximal_smaller"] == [[2, 7]],
                "path counts failed")
        require([sum(x in e for e in edges) for x in vertices] == [2, 2, 4, 4, 4, 4, 4, 4, 2, 2],
                "path degree sequence failed")
    else:
        require(len(edges) == 41 and len(maximum) == 16 and degree == 7
                and obj["maximal_smaller"] == [[0, 6]], "scout counts failed")
    print(f"PASS n={len(vertices)} edges={len(edges)} max_degree={degree} connected=yes subsets={2**len(vertices)} "
          f"alpha={alpha} f={f} anti_core=[] maximum={len(maximum)} "
          f"maximal_smaller={obj['maximal_smaller']}")


if __name__ == "__main__":
    try:
        verify(sys.argv[1])
    except (ValueError, OSError, IndexError) as exc:
        sys.exit(f"REJECT {exc}")
