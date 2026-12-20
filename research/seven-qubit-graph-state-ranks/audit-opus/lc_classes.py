"""Check the six 7-vertex inputs are connected and pairwise inequivalent under LC + relabelling."""
from itertools import permutations
from indep_check import load_graphs
G = load_graphs()
def lc(E, v, n):
    N = [u for u in range(n) if tuple(sorted((u, v))) in E]
    E = set(E)
    for i in range(len(N)):
        for j in range(i + 1, len(N)):
            e = tuple(sorted((N[i], N[j])))
            E ^= {e}
    return frozenset(E)
def orbit(E, n):
    start = frozenset(tuple(sorted(e)) for e in E); seen = {start}; todo = [start]
    while todo:
        g = todo.pop()
        for v in range(n):
            h = lc(g, v, n)
            if h not in seen: seen.add(h); todo.append(h)
    return seen
def canon(E, n):
    return min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in permutations(range(n)))
names = ['39', '40', '41', '42', '44', '45']
inv = {}
for k in names:
    n, E = G[k]
    seen = {0}
    for _ in range(n):
        for a, b in E:
            if a in seen or b in seen: seen |= {a, b}
    O = orbit(E, n)
    inv[k] = min(canon(g, n) for g in O if len(g) == min(len(h) for h in O))
    print(k, 'connected', len(seen) == n, 'labelled LC orbit size', len(O), 'min edges in orbit', min(len(h) for h in O), 'edges given', len(E))
print('pairwise distinct LC classes:', len(set(inv.values())) == len(names))
