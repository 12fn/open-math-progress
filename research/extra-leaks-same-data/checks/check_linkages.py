"""Lemma 3 of proof.md, tested without the theorems.

Condition (H) is computed from its definition, over all sets X. It is compared
with the existence of |T| directed paths from T into L that share no vertex,
found by augmenting paths. Exact, no floating point.

Default: all digraphs with up to 3 vertices, two-way trees with up to 7
(|L| = |T|), and random digraphs with 5 and 6 vertices.
With --altered the "+1" in (H) is dropped. The two conditions must then differ.
"""
import itertools
import random
import sys


def condition_h(n, out, T, L, extra=1):
    free = [v for v in range(n) if v not in L]
    for k in range(1, len(free) + 1):
        for X in itertools.combinations(free, k):
            reach = set(X)
            for v in X:
                reach |= out[v]
            size = len(reach - T) + (1 if reach & T else 0)
            if size < k + extra:
                return False
    return True


def linked(n, out, T, L):
    """Vertex-disjoint paths: node (v,0) -> (v,1) has capacity one."""
    flow = {}
    arcs = {}

    def arc(a, b):
        arcs.setdefault(a, set()).add(b)
        arcs.setdefault(b, set()).add(a)
        flow[a, b] = 1
        flow.setdefault((b, a), 0)

    for v in range(n):
        arc((v, 0), (v, 1))
        for w in out[v]:
            arc((v, 1), (w, 0))
    for t in T:
        arc("s", (t, 0))
    for v in L:
        arc((v, 1), "e")
    count = 0
    while True:
        prev = {"s": None}
        todo = ["s"]
        while todo and "e" not in prev:
            a = todo.pop()
            for b in arcs.get(a, ()):
                if b not in prev and flow[a, b]:
                    prev[b] = a
                    todo.append(b)
        if "e" not in prev:
            return count == len(T)
        b = "e"
        while prev[b] is not None:
            a = prev[b]
            flow[a, b] -= 1
            flow[b, a] += 1
            b = a
        count += 1


def reaches(n, out, T):
    good = set(T)
    while True:
        new = {v for v in range(n) if v not in good and out[v] & good}
        if not new:
            return len(good) == n
        good |= new


def subsets(n, least):
    for k in range(least, n + 1):
        for s in itertools.combinations(range(n), k):
            yield set(s)


def code(adj, v, parent):
    return "(" + "".join(sorted(code(adj, w, v) for w in adj[v] if w != parent)) + ")"


def trees(n):
    """All trees with n vertices, one from each class, by adding leaves."""
    found = {"()": [set()]}
    for m in range(1, n):
        bigger = {}
        for adj in found.values():
            for v in range(m):
                new = [set(a) for a in adj] + [{v}]
                new[v].add(m)
                key = min(code(new, r, None) for r in range(m + 1))
                bigger.setdefault(key, new)
        found = bigger
    return list(found.values())


def main():
    extra = 0 if "--altered" in sys.argv else 1
    bad = 0

    def compare(n, out, T, L):
        nonlocal bad
        if condition_h(n, out, T, L, extra) != linked(n, out, T, L):
            bad += 1

    count = 0
    for n in (1, 2, 3):
        pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
        for bits in range(1 << len(pairs)):
            out = [set() for _ in range(n)]
            for k, (a, b) in enumerate(pairs):
                if bits >> k & 1:
                    out[a].add(b)
            for T in subsets(n, 1):
                if reaches(n, out, T):
                    for L in subsets(n, 0):
                        count += 1
                        compare(n, out, T, L)
    print("all digraphs with up to 3 vertices:", count, "cases")

    count = number = 0
    for n in range(1, 8):
        for adj in trees(n):
            number += 1
            for T in subsets(n, 1):
                for L in itertools.combinations(range(n), len(T)):
                    count += 1
                    compare(n, adj, T, set(L))
    print("two-way trees with up to 7 vertices:", number, "trees,", count, "cases")

    rng = random.Random(1)
    count = 0
    while count < 20000:
        n = rng.choice((5, 6))
        p = rng.uniform(0.15, 0.5)
        out = [{w for w in range(n) if w != v and rng.random() < p} for v in range(n)]
        T = {v for v in range(n) if rng.random() < 0.4} or {0}
        L = {v for v in range(n) if rng.random() < 0.5}
        if reaches(n, out, T):
            count += 1
            compare(n, out, T, L)
    print("random digraphs with 5 and 6 vertices:", count, "cases")

    if bad:
        print("FAIL: the two conditions differ in", bad, "cases")
        return 1
    print("PASS: (H) agrees with vertex-disjoint paths in every case")
    return 0


if __name__ == "__main__":
    sys.exit(main())
