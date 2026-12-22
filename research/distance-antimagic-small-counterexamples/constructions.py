"""Small cases of the constructions in PROOF.md, Sections 3, 5 and 7. Standard library only."""
import random
from itertools import combinations
from example import graph, connected

def full(N): return set(range(N))
def complement(adj): return [full(len(adj)) - a - {v} for v, a in enumerate(adj)]
def open_ok(adj): return len({frozenset(a) for a in adj}) == len(adj)
def closed_ok(adj): return len({frozenset(a | {v}) for v, a in enumerate(adj)}) == len(adj)
def at_distance_2(adj): return [set().union(*(adj[u] for u in a)) - a - {v} for v, a in enumerate(adj)]
def diameter_2(adj): return all(len(a) + len(b) + 1 == len(adj) for a, b in zip(adj, at_distance_2(adj))) and any(at_distance_2(adj))
def with_path(n, t):
    adj = graph(n, False); last = 0
    for _ in range(t): adj[last].add(len(adj)); adj.append({last}); last = len(adj) - 1
    return adj
def split(adj, n):
    """Join all vertices that are not hubs."""
    rest = set(range(n, len(adj)))
    return [set(a) if v < n else a | (rest - {v}) for v, a in enumerate(adj)]

for n in range(3, 11):
    for G in [graph(n, False), graph(n, True)] + ([with_path(n, t) for t in range(1, n + 1)] if n < 8 else []):
        H = complement(G)
        assert connected(G) and open_ok(G) and closed_ok(H) and diameter_2(H) and at_distance_2(H) == G
    for G in (graph(n, False), graph(n, True)):
        P = split(G, n); assert closed_ok(P) and connected(P)
        Q = complement(P)
        if n >= 5: assert diameter_2(Q) and all(a | {v} == b | {v} for v, (a, b) in enumerate(zip(at_distance_2(Q), P)))
print("complements, split graphs and paths: all statements on neighbourhoods hold for n = 3..10")
P = split(graph(13, True), 13)
assert closed_ok(P) and connected(P)
print("closed version of L_13: order", len(P), "edges", sum(map(len, P)) // 2)

random.seed(1)
def regular(k, m):
    """Section 7 for a random family of m four-sets on k hubs. Order of vertices: Y, X, W."""
    F = random.sample(list(combinations(range(k), 4)), m)
    D = [sum(x in s for s in F) for x in range(k)]
    if min(D) == 0: return None
    d, q = m + 3, k * (m + 3)
    adj = [set() for _ in range(m + k + 2 * q)]
    def join(a, b): adj[a].add(b); adj[b].add(a)
    for a, b in combinations(range(m), 2): join(a, b)
    for y, s in enumerate(F):
        for x in s: join(y, m + x)
    w = lambda i, side: m + k + i % q + side * q
    T = sum(d - a for a in D); assert T == k * d - 4 * m and T % 2 == 0 and T // 2 <= q
    for i in range(q):
        for j in range(d):
            if j or i >= T // 2: join(w(i, 0), w(i + j, 1))
    ends = [w(i, side) for i in range(T // 2) for side in (0, 1)]
    for x in range(k):
        for _ in range(d - D[x]): join(m + x, ends.pop())
    assert not ends
    return adj, d
for k, m in ((8, 20), (8, 40), (10, 40)):
    got = None
    while got is None: got = regular(k, m)
    G, d = got; H = complement(G)
    assert {len(a) for a in G} == {d} and connected(G) and closed_ok(G)
    assert {len(a) for a in H} == {len(G) - 1 - d} and connected(H) and open_ok(H)
    print("regular construction, k =", k, "m =", m, ": order", len(G), "degree", d, "connected, closed neighbourhoods different; complement too")
