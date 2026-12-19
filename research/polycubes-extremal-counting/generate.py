#!/usr/bin/env python3
"""Constructive count. Expand vertices to paths in all orders. Standard library only."""
import json
from functools import lru_cache
from itertools import groupby, permutations, product
from pathlib import Path


def colour_maps(profile):
    # Singleton blocks need no names. Apart from them permute only equal sizes.
    groups = [tuple(indices) for k, indices in groupby(range(len(profile)), profile.__getitem__) if k > 1]
    for p in product(*(permutations(g) for g in groups)):
        rename = [0] * len(profile)
        for group, perm in zip(groups, p):
            for i, j in zip(group, perm):
                rename[i] = j + 1
        yield rename


def code(tree, maps):
    """Centred bracket word of a tree of triples (end, end, colour)."""
    n = len(tree) + 1
    graph = [[] for _ in range(n)]
    for a, b, c in tree:
        graph[a].append((b, c))
        graph[b].append((a, c))
    deg = list(map(len, graph))
    leaves = [u for u in range(n) if deg[u] <= 1]
    while n > 2:
        n -= len(leaves)
        nxt = []
        for v in leaves:
            for u, _ in graph[v]:
                deg[u] -= 1
                if deg[u] == 1:
                    nxt.append(u)
        leaves = nxt

    def word(v, parent, p):
        return ''.join(sorted(chr(65 + p[c]) + word(u, v, p) for u, c in graph[v] if u != parent)) + '.'

    return min(word(v, -1, p) for v in leaves for p in maps)


def split(tree, vertex, steps, assignments, colour):
    end = len(tree) + 1
    line = (vertex, *range(end, end + steps))
    slots = iter(assignments)
    edges = tuple((line[next(slots)] if a == vertex else a,
                   line[next(slots)] if b == vertex else b, c) for a, b, c in tree)
    return edges + tuple((a, b, colour) for a, b in zip(line, line[1:]))


@lru_cache(None)
def grow(profile):
    if not profile:
        return ((),)
    reps = {}
    maps = list(colour_maps(profile))
    for i, width in enumerate(profile):
        if i and width == profile[i - 1]:
            continue
        for t in grow(profile[:i] + profile[i+1:]):
            tree = tuple((u, v, c + (c >= i)) for u, v, c in t)
            for v in range(len(t) + 1):
                deg = sum(v in (a, b) for a, b, c in tree)
                for attach in product(range(width + 1), repeat=deg):
                    if attach > tuple(width - a for a in attach):
                        continue  # reversal
                    candidate = split(tree, v, width, attach, i)
                    reps[code(candidate, maps)] = candidate
    return tuple(reps.values())


def coordinates(tree,d):
    # For each colour delete its edges. The components in the quotient
    # form a path. Give them successive integer levels.
    columns = []
    for i in range(d):
        comp = list(range(len(tree)+1))
        for u,v,c in tree:
            if i != c:
                comp = [comp[u] if w==comp[v] else w for w in comp]
        graph = {j:[] for j in comp}
        for u,v,c in tree:
            if c == i:
                graph[comp[u]].append(comp[v])
                graph[comp[v]].append(comp[u])
        j = next(u for u in graph if len(graph[u]) == 1)
        order = {}
        while j is not None:
            order[j] = len(order)
            j = next((v for v in graph[j] if v not in order),None)
        columns.append([order[v] for v in comp])
    return list(zip(*columns))


def handedness(tree,d):
    """How many orbits under proper motions in this free orbit?"""
    vertices = set(coordinates(tree,d))
    widths = tuple(map(max,zip(*vertices)))
    for p in permutations(range(d)):
        if tuple(widths[j] for j in p) != widths:
            continue
        inv = sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        for flip in product(range(2),repeat=d):
            if (inv+sum(flip))%2 and all(
                    tuple(widths[j]-v[j] if flip[j] else v[j] for j in p) in vertices
                    for v in vertices):
                return 1
    return 2


def trees(d, n):
    q, r = divmod(n - 1, d)
    assert q > 0
    return grow((q,) * (d-r) + (q+1,) * r)


def count(d,n):
    return len(trees(d,n))


if __name__ == '__main__':
    results = []
    for d, limit in enumerate([12, 8, 8, 8, 9, 10], start=3):
        for n in range(d+2, limit+1):
            row = [d, n, count(d, n)]
            if d <= 4:
                row.append(sum(handedness(t,d) for t in trees(d,n)))
            print(*row, flush=True)
            results.append(row)
    Path('certificates/counts.json').write_text(json.dumps(results, indent=1) + '\n')
