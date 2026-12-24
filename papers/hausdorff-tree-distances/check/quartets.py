"""The lemma on new leaves: the quartet distance after attaching s new leaves is s*d + e with 0 <= e <= C(N,4), counted quartet by quartet."""
import random
from itertools import combinations
from math import comb
from trees import *
random.seed(4)

def graph(edges):
    adj = {}
    for x, y in edges:
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
    return adj

def attach(T, W):
    """The unrooted tree: T and W with an edge between the roots. Leaves are ints, inner vertices are strings."""
    edges = []
    def walk(t):
        if type(t) is not tuple:
            return t
        v = f'v{len(edges)}'
        edges.append(None)
        kids = [walk(c) for c in t]
        edges.extend((v, c) for c in kids)
        return v
    top = walk(T)
    edges.append((top, walk(W)))
    return graph([e for e in edges if e]), top

def quartets(adj, order):
    """Topology of every quartet, from path lengths."""
    D = []
    for x in order:
        dist, todo = {x: 0}, [x]
        for v in todo:
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    todo.append(w)
        D.append([dist[y] for y in order])
    out = bytearray()
    for a, b, c, d in combinations(range(len(order)), 4):
        x, y, z = D[a][b] + D[c][d], D[a][c] + D[b][d], D[a][d] + D[b][c]
        assert min(x, y, z) < sorted((x, y, z))[1]
        out.append(0 if x < min(y, z) else 1 if y < z else 2)
    return bytes(out)

def refine(adj, top):
    """All full refinements of the unrooted tree at its only unresolved vertex, by inserting the branches one by one."""
    ends = adj[top]
    trees = [[('u0', e) for e in ends[:3]]]
    for i, e in enumerate(ends[3:], 1):
        trees = [E[:j] + E[j + 1:] + [(x, f'u{i}'), (f'u{i}', y), (f'u{i}', e)] for E in trees for j, (x, y) in enumerate(E)]
    rest = {(x, y) for x in adj for y in adj[x] if top not in (x, y) and str(x) < str(y)}
    for E in trees:
        yield graph(E + list(rest))

def test(A, B, s):
    old = sorted(leaves(A))
    N, new = len(old), [10**6 + i for i in range(s)]
    W, order = random_tree(new), old + new
    a, _ = attach(A, W)
    qa, d = quartets(a, order), [distance(A, R) for R in full_refinements(B)]
    b, top = attach(B, W)
    assert len(b[top]) == len(B) + 1 and max(len(v) for x, v in b.items() if x != top) == 3
    dq = [differ(qa, quartets(g, order)) for g in refine(b, top)]
    direct = [differ(qa, quartets(attach(R, W)[0], order)) for R in full_refinements(B)]
    assert sorted(dq) == sorted(direct)                                  # the same refinements, rooted and unrooted
    e = [x - s * y for x, y in zip(direct, d)]
    assert all(0 <= x <= comb(N, 4) for x in e)
    if s > comb(N, 4):
        for t in range(comb(N, 3) + 2):
            assert (max(dq) >= s * t) == (max(d) >= t) and (min(dq) <= s * t + s - 1) == (min(d) <= t)
    return N, len(B), s, d, dq

fig = ({'a': 0, 'b': 1, 'c': 2, 'd': 3}).get
N, k, s, d, dq = test(substitute(((('a', 'b'), 'c'), 'd'), fig), substitute((('a', 'c'), 'b', 'd'), fig), 2)
print(f'Figure 1 with s={s} new leaves: triplet distances {d}, quartet distances {dq}')
for N, k in [(4, 3), (4, 4), (5, 3), (5, 4), (5, 5), (6, 3), (6, 4)]:
    for _ in range(3):
        cut = sorted(random.sample(range(1, N), k - 1))
        xs = random.sample(range(N), N)
        B = tuple(random_tree(xs[i:j]) for i, j in zip([0] + cut, cut + [N]))
        test(random_tree(range(N)), B, comb(N, 4) + 1)
    print(f'N={N} leaves, root with {k} children, s={comb(N, 4) + 1}: 3 random pairs, all thresholds ok')
A, B, _ = grouped([((0, 1), 2), ((0, 2), 1)], (0, 1), range(3))
N, k, s, d, dq = test(A, B, comb(6, 4) + 1)
print(f'grouped trees, 3 labels, 2 copies, s={s}: triplet distances {d}, quartet distances {dq}')
