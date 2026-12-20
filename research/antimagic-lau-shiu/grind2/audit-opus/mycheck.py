"""Audit checker (independent of grind2/check.py).

Reads JSON records [a,b,m,rows] (one per line) on stdin, builds the graph
a(bP_2 v O_m) as an explicit edge list, and verifies
  * the labelling is a bijection E -> {1..|E|},
  * every edge has endpoints with distinct vertex sums,
  * reports the number of distinct vertex sums.
Row format (as documented in RESULT.md): per matching edge, in copy order,
[label(u v), label(u x_0), label(v x_0), label(u x_1), label(v x_1), ...].
Usage: python3 mycheck.py K   (K = expected number of colours, or 0 to just print)
"""
import sys, json
from collections import defaultdict


def build(a, b, m, rows):
    assert len(rows) == a * b, "row count"
    edges = []  # (vertex, vertex, label)
    for idx, r in enumerate(rows):
        c, i = divmod(idx, b)
        assert len(r) == 2 * m + 1, "row width"
        u = ("u", c, i)
        v = ("v", c, i)
        edges.append((u, v, r[0]))
        for j in range(m):
            x = ("x", c, j)
            edges.append((u, x, r[1 + 2 * j]))
            edges.append((v, x, r[2 + 2 * j]))
    return edges


def verify(a, b, m, rows):
    edges = build(a, b, m, rows)
    q = a * b * (2 * m + 1)
    assert len(edges) == q
    labels = [e[2] for e in edges]
    assert all(isinstance(l, int) for l in labels), "non-int"
    assert sorted(labels) == list(range(1, q + 1)), "not a bijection onto 1..q"
    w = defaultdict(int)
    deg = defaultdict(int)
    for x, y, l in edges:
        w[x] += l
        w[y] += l
        deg[x] += 1
        deg[y] += 1
    # sanity on degrees (graph structure)
    for vtx, d in deg.items():
        exp = 2 * b if vtx[0] == "x" else m + 1
        assert d == exp, ("degree", vtx, d)
    assert len(deg) == a * (2 * b + m)
    for x, y, _ in edges:
        assert w[x] != w[y], ("improper", x, y, w[x])
    return sorted(set(w.values()))


if __name__ == "__main__":
    K = int(sys.argv[1])
    n = 0
    bad = 0
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        a, b, m, rows = json.loads(line)
        try:
            cols = verify(a, b, m, rows)
            ok = (K == 0 or len(cols) == K)
            print(a, b, m, "colours", len(cols), "OK" if ok else "WRONG-COUNT", cols if len(cols) <= 6 else "")
            bad += not ok
        except AssertionError as e:
            print(a, b, m, "FAIL", e)
            bad += 1
        n += 1
    print("records", n, "bad", bad)
    sys.exit(1 if bad or not n else 0)
