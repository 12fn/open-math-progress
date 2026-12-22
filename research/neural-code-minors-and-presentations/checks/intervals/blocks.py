"""Independent small-instance tests of the paper's many-peak construction."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def require(test, reason):
    if not test:
        raise ValueError(reason)


def profile(k):
    # P has a least element at 0, then pairs 1,2 and 4,5 etc.
    # For x equal to the second member of a pair, omit its mate.
    n = 3*k
    tag = n
    core = frozenset(range(n+1, n+4))
    numbered = range(n+4)
    ideal = [frozenset(y for y in range(x+1) if x%3 != 2 or y != x-1)
             for x in range(n)]
    leaf = len(numbered)
    edges = set()
    for i in numbered:
        for _ in range(i+2):
            edges.add(frozenset((i, leaf)))
            leaf += 1
    singles = {frozenset([i]) for i in range(leaf)}
    base = singles | edges | {core, core | ideal[0]}
    base.update(core | {tag} | d for d in ideal)
    optional = [core | d for d in ideal[1:]]
    top = base.union(optional)
    require(len(top) == len(base)+n-1, "trunk collision")
    # The pair graph is identical in both endpoints. Its degree classes
    # distinguish every point used by any enlarged set.
    pairs = {s for s in top if len(s) == 2}
    require(pairs <= base and singles <= base, "missing fixed supports")
    deg = Counter(x for s in pairs for x in s)
    mult = Counter(deg[i] for i in range(leaf))
    require(all(mult[deg[i]] == 1 for s in top if len(s) >= 3 for i in s),
            "unfixed row")
    # Test closure of each possible intermediate, including the two endpoints.
    counts = []
    for size in range(n):
        count = 0
        for selected in combinations(optional, size):
            T = base.union(selected)
            closed = all((a & b) in T or a.isdisjoint(b) for a, b in combinations(T, 2))
            count += int(closed)
        counts.append(count)
    require(counts[0] == counts[-1] == 1, "endpoint closure")
    return counts


def check(data):
    require(len(data) == 3, "missing test case")
    for k, claim in enumerate(data, start=1):
        require(profile(k) == claim == [1, 2, 1]*k, f"incorrect profile for {k} blocks")


if __name__ == "__main__":
    claims = json.loads(Path(__file__).with_name("blocks.json").read_text())
    check(claims)
    print("Verified block examples for k = 1, 2, 3")
    claims[1][2] += 1
    try:
        check(claims)
    except ValueError as error:
        print("Rejected mutation:", error)
    else:
        raise SystemExit("accepted a damaged example")
