"""Brute-force pinned independent-set counts on actual SG_d(n) graphs built geometrically,
compared with the recursion in gasket_rec.py (exact integers)."""
import itertools, sys
from functools import lru_cache
from gasket_rec import exact_stages

def build(d, n):
    N = d + 1
    side = 2 ** n
    corners = [tuple(side if j == i else 0 for j in range(N)) for i in range(N)]
    edges = set()
    def rec(cs, lev):
        if lev == 0:
            for a, b in itertools.combinations(cs, 2):
                edges.add(frozenset((a, b)))
            return
        for i in range(N):
            sub = [tuple((cs[i][t] + cs[j][t]) // 2 for t in range(N)) for j in range(N)]
            rec(sub, lev - 1)
    rec(corners, n)
    verts = sorted({v for e in edges for v in e}) if edges else corners
    return corners, verts, edges

def count_indep(verts, adj, forced_in, forced_out):
    # remove forced-in vertices and their neighbours, forced-out vertices; count indep sets of rest
    alive = set(verts) - set(forced_out)
    for v in forced_in:
        if v not in alive: return 0
        if any(u in forced_in for u in adj[v]): return 0
    for v in forced_in:
        alive.discard(v)
        alive -= adj[v]
    @lru_cache(maxsize=None)
    def C(S):
        if not S: return 1
        # split into components
        S = set(S)
        start = next(iter(S)); comp = {start}; stack = [start]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y in S and y not in comp: comp.add(y); stack.append(y)
        if len(comp) < len(S):
            return C(frozenset(comp)) * C(frozenset(S - comp))
        v = max(S, key=lambda x: len(adj[x] & S))
        return C(frozenset(S - {v})) + C(frozenset(S - {v} - adj[v]))
    return C(frozenset(alive))

def main():
    cases = [(1, n) for n in range(1, 6)] + [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (6, 1), (7, 1)]
    allok = True
    for d, n in cases:
        N = d + 1
        corners, verts, edges = build(d, n)
        V = len(verts)
        assert V == N * (N ** n + 1) // 2, (d, n, V)
        adj = {v: set() for v in verts}
        for e in edges:
            a, b = tuple(e); adj[a].add(b); adj[b].add(a)
        rec = exact_stages(d, n)[n]
        sym_ok = True; byk = {}
        for S in itertools.product([0, 1], repeat=N):
            fin = [corners[i] for i in range(N) if S[i]]
            fout = [corners[i] for i in range(N) if not S[i]]
            c = count_indep(verts, adj, fin, fout)
            k = sum(S)
            byk.setdefault(k, set()).add(c)
        brute = [byk[k].pop() if len(byk[k]) == 1 else None for k in range(N + 1)]
        ok = brute == rec
        allok &= ok
        print(f"d={d} n={n} V={V} brute={brute} rec={rec} match={ok}")
    print("ALL MATCH" if allok else "MISMATCH")
main()
