"""Raw colour partitions, no structural tests or use of the tree algorithm."""
from itertools import product


def orientations(edges):
    yield from product(*[(e, e[::-1]) for e in edges])


def valid(n, arcs, colours):
    out = [set() for _ in range(n)]
    blocks = {}
    for v, c in enumerate(colours):
        blocks.setdefault(c, set()).add(v)
    for u, v in arcs:
        if colours[u] == colours[v]:
            return False
        out[u].add(v)
    return all(not row or any(C <= row for C in blocks.values()) for row in out)


def raw(n, arcs):
    out, adj = [0]*n, [0]*n
    for u, v in arcs:
        out[u] |= 1 << v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    rows = [row for row in out if row]
    best = n + 1
    blocks = []

    def visit(v):
        nonlocal best
        if len(blocks) >= best:
            return
        if v == n:
            for row in rows:
                for block in blocks:
                    if row & block == block:
                        break
                else:
                    return
            best = len(blocks)
            return
        bit = 1 << v
        for i, block in enumerate(blocks):
            if not adj[v] & block:
                blocks[i] += bit
                visit(v+1)
                blocks[i] -= bit
        blocks.append(bit)
        visit(v+1)
        blocks.pop()

    visit(0)
    assert best <= n
    return best
