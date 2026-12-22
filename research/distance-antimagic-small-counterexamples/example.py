"""The example with 10 vertices from the README, the edge list of the graph with 104 vertices, and labelings of the small members.

S_n: the complete graph K_n with every edge subdivided once.  L_n: S_n with one leaf at each original vertex ("hub").
Needs only the standard library."""
import random
from itertools import combinations

def graph(n, leaves):
    """Neighbour sets. Hubs are 0..n-1, then one vertex for each pair, then the leaves."""
    adj = [set() for _ in range(n)]
    def new(*hubs):
        for h in hubs: adj[h].add(len(adj))
        adj.append(set(hubs))
    for i, j in combinations(range(n), 2): new(i, j)
    if leaves:
        for i in range(n): new(i)
    return adj

def weights(adj, lab): return [sum(lab[u] for u in a) for a in adj]

def connected(adj):
    seen, todo = {0}, [0]
    while todo:
        for u in adj[todo.pop()]:
            if u not in seen: seen.add(u); todo.append(u)
    return len(seen) == len(adj)

def main():
    # 1. The hand example
    adj = graph(4, False)
    lab = [1, 2, 3, 5, 4, 6, 7, 8, 9, 10]
    w = weights(adj, lab)
    assert sorted(lab) == list(range(1, 11)) and len(set(w)) == 10
    print("S_4: weights of the hubs", w[:4], "and of the pair vertices", w[4:], "- all different")

    # 2. The file graph104.txt
    edges = [tuple(map(int, line.split())) for line in open("graph104.txt")]
    N = max(max(e) for e in edges)
    nb = {v: set() for v in range(1, N + 1)}
    for a, b in edges: nb[a].add(b); nb[b].add(a)
    assert len(edges) == len({frozenset(e) for e in edges}) == 169 and N == 104 and all(a != b for a, b in edges)
    hubs = [v for v in nb if len(nb[v]) == 13]
    rest = [frozenset(nb[v]) for v in nb if v not in hubs]
    wanted = {frozenset(c) for r in (1, 2) for c in combinations(hubs, r)}
    assert len(hubs) == 13 and len(rest) == len(set(rest)) == 91 and set(rest) == wanted
    assert len({frozenset(a) for a in nb.values()}) == 104 and connected([{u - 1 for u in nb[v]} for v in range(1, 105)])
    print("graph104.txt: 104 vertices, 169 edges, equal to L_13, connected, all neighbourhoods different")

    # 3. The members before the threshold do have labelings
    SETS = {2: [0, 1], 3: [0, 1, 2], 4: [0, 1, 2, 4], 5: [0, 1, 2, 4, 7], 6: [0, 1, 2, 4, 7, 12], 7: [0, 1, 2, 4, 8, 13, 18],
            8: [0, 1, 2, 4, 8, 14, 19, 24], 9: [0, 1, 2, 4, 8, 15, 24, 29, 34], 10: [0, 1, 7, 10, 13, 21, 26, 41, 43, 45],
            11: [0, 1, 5, 9, 17, 31, 33, 44, 51, 54, 57], 12: [0, 1, 2, 7, 12, 22, 37, 40, 54, 63, 67, 71],
            13: [0, 1, 11, 17, 21, 34, 42, 57, 60, 72, 79, 84, 86]}
    random.seed(1)
    def find(n, leaves):
        adj = graph(n, leaves); N = len(adj)
        hub = SETS[n + 1][1:] if leaves else [a + 1 for a in SETS[n]]
        others = [a for a in range(1, N + 1) if a not in hub]
        for _ in range(200000):
            random.shuffle(hub); random.shuffle(others)
            lab = hub + others
            if len(set(weights(adj, lab))) == N:
                assert sorted(lab) == list(range(1, N + 1))
                return N
        raise SystemExit("no labeling found")
    print("S_n has a labeling, n = 3..13, orders", [find(n, False) for n in range(3, 14)])
    print("L_n has a labeling, n = 1..12, orders", [find(n, True) for n in range(1, 13)])

if __name__ == "__main__": main()
