#!/usr/bin/env python3
"""Standalone verifier in the coordinates of arXiv:2612.25442v1, section 3."""
from itertools import combinations, product
from collections import deque
from pathlib import Path
import sys

def require(condition, reason):
    if not condition:
        raise ValueError(reason)

def adjacent(u, v):
    # Predicate on an unordered pair. Put the point first in mixed pairs.
    (p, a, b), (q, c, d) = sorted([u, v])
    if p != q:
        return (c*a + d) % 5 == b
    steps = {1, 4} if p == 0 else {2, 3}
    return a == c and (b - d) % 5 in steps

def distances(graph, source):
    d = {source: 0}
    todo = deque([source])
    while todo:
        x = todo.popleft()
        for y in graph[x]:
            if y not in d:
                d[y] = d[x] + 1
                todo.append(y)
    require(d.keys() == graph.keys(), "disconnected graph")
    return d

def verify(data, verbose=False):
    rows = data.split()
    require(len(rows) == 10 and all(len(r) == 5 for r in rows), "shape")
    require(set(''.join(rows)) == set("0123456"), "palette")
    vertices = list(product(range(2), range(5), range(5)))
    f = {(t,a,b): int(rows[t*5+a][b]) for t,a,b in vertices}
    graph = {v: {u for u in vertices if adjacent(v,u)} for v in vertices}
    require(len(vertices) == 50 and all(len(n) == 7 for n in graph.values()), "order/degree")
    require(sum(map(len,graph.values())) // 2 == 175, "size")
    for v, n in graph.items():
        require(v not in n and all(v in graph[u] for u in n), "not simple undirected")
    dist = {v: distances(graph,v) for v in vertices}
    require(max(max(d.values()) for d in dist.values()) == 2, "diameter")
    for u,v in combinations(vertices, 2):
        if v not in graph[u]:
            require(graph[u] & graph[v], "missing common neighbour")
        else:
            require(f[u] != f[v], f"monochromatic edge {u} {v}")

    # Check the finite counts in the lower bound, padding to five colours.
    masks = set(product([0,1],repeat=4))
    pairs = {frozenset([m, tuple(1-b for b in m)]) for m in masks}
    require(len(pairs)==8 and all(len(p)==2 for p in pairs)
            and set.union(*(set(p) for p in pairs))==masks, "complement pairs")
    require(all(not any(a and b for a,b in zip(x,y)) for x,y in pairs), "intersection")
    require(5*len(pairs) < len(vertices), "lower bound")

    classes = [{v for v in vertices if f[v]==i} for i in range(7)]
    seen = {v: {f[u] for u in graph[v]} for v in vertices}
    codes = {v: tuple(min(dist[v][w] for w in group) for group in classes)
             for v in vertices}
    for v in vertices:
        require(codes[v] == tuple(0 if i==f[v] else 1 if i in seen[v] else 2
                                  for i in range(7)), "code mismatch")
    for u,v in combinations(vertices,2):
        if f[u] == f[v]:
            require(seen[u] != seen[v], f"signature collision {u} {v}")
        require(codes[u] != codes[v], f"distance collision {u} {v}")
    if verbose:
        for i,group in enumerate(classes):
            print(i, ' '.join(''.join(map(str,sorted(seen[v]))) for v in sorted(group)))
    print("PASS  50 vertices, 175 edges, diameter 2, 5 x 8 < 50")
    print("PASS  proper 7-colouring, 50 distinct signatures and 50 distinct distance codes")

if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("seven.txt")
    try:
        verify(path.read_text(encoding="ascii"), True)
    except (ValueError, OSError) as err:
        sys.exit(f"REJECT  {err}")
