"""Independent verification of the finite certificate in q4.json.

Usage: python3 check.py [certificate.json]     (use - for stdin)
No solver, network, local modules, or Python assertions required.
"""
import itertools
import json
import sys
from pathlib import Path


def require(test, reason):
    if not test:
        raise ValueError(reason)


def array(values, n):
    require(type(values) is list and len(values) == n, f"expected {n} entries")
    require(all(type(x) is int for x in values), "noninteger entry")
    return values


def unique_dict(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate key")
    return result


def cube():
    # Form G square K2 by taking two copies and adding a perfect matching.
    n, edges = 1, []
    for _ in range(4):
        edges += [(u + n, v + n) for u, v in edges] + [(i, i + n) for i in range(n)]
        n *= 2
    require((n, len(edges), len(set(edges))) == (16, 32, 32), "wrong cube size")
    require(all(0 <= u < v < n for u, v in edges), "invalid edge")
    return n, edges


def neighbors(edges, u):
    return {v for a, b in edges for x, v in ((a, b), (b, a)) if x == u}


def admissible(edges):
    # Necessary even after deleting any subset of the edges and relabeling.
    adj = {v: neighbors(edges, v) for e in edges for v in e}
    return all(len(ns) <= 4 for ns in adj.values()) and all(
        adj[a].isdisjoint(adj[b]) for a, b in edges
    )


def upper(c, n, edges):
    f = array(c["vertices"], n)
    isolated = array(c["isolates"], 3)
    p = n + len(isolated)
    require(sorted(f + isolated) == list(range(1, p + 1)), "vertex permutation")
    rows = c["edges_by_step"]
    require(type(rows) is list and len(rows) == 4, "edge rows")
    labels = [x for row in rows for x in array(row, 8)]
    require(sorted(labels) == list(range(p + 1, p + 1 + len(edges))), "edge permutation")
    k = c["valence"]
    require(type(k) is int and k == 55, "valence")
    sums = []
    for (u, v), label in zip(sorted(edges, key=lambda e: (e[1]-e[0], e[0])),
                             labels, strict=True):
        sums.append(f[u] + f[v])
        require(sums[-1] + label == k, f"magic equation at ({u},{v})")
    require(sorted(sums) == list(range(4, 36)), "endpoint sums")


def lower(rows, n, edges):
    require(admissible(edges), "cube fails structural test")
    q = len(edges)
    # The largest and smallest edge labels force the two extreme sums.
    # Every pair below is unordered and has distinct labels.
    pairs = {p: list(itertools.combinations(range(1, p+1), 2)) for p in range(n, n+3)}
    cases = set()
    for p, possible in pairs.items():
        sums = {a + b for a, b in possible}
        for s in sums:
            if set(range(s, s+q)) <= sums:
                cases.add((p, s))
    require(type(rows) is list, "excluded cases")
    for row in rows:
        p, s, lo, hi = array(row, 4)
        require((p, s) in cases, "spurious or repeated case")
        cases.remove((p, s))
        require(s <= lo <= hi < s+q and hi-lo == 4, "invalid window")
        choices = [[e for e in pairs[p] if sum(e) == t] for t in range(lo, hi+1)]
        for selection in itertools.product(*choices):
            require(not admissible(selection), "window has a feasible subgraph")
    require(not cases, "missing exclusion")


def verify(raw):
    c = json.loads(raw, object_pairs_hook=unique_dict)
    require(type(c) is dict and set(c) == {
        "vertices", "isolates", "edges_by_step", "valence", "excluded"
    }, "keys")
    n, edges = cube()
    upper(c, n, edges)
    lower(c["excluded"], n, edges)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit(__doc__)
    path = sys.argv[1] if len(sys.argv) == 2 else "q4.json"
    try:
        verify(sys.stdin.read() if path == "-" else Path(path).read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        sys.exit(f"REJECT: {exc}")
    print("PASS: valence 55 with 3 isolates, all cases with 0, 1 or 2 excluded")
