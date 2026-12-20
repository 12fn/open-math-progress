"""Graph-level exact count of matchings of SG_d(1) by number of covered outer corners,
via memoized vertex-elimination on the explicit graph (no use of the gluing formula).
Compares with certificate.json and with recur.step."""
import json, sys
from functools import lru_cache
from math import comb
from brute import build
from recur import step, clique_row

def corner_poly(d, n):
    nv, edges, corners = build(d, n)
    adj = [set() for _ in range(nv)]
    for e in edges:
        a, b = tuple(e); adj[a].add(b); adj[b].add(a)
    # order: BFS-ish by copy structure is already given by construction ids; use as is
    order = list(range(nv))
    cset = set(corners)
    later = [sum(1 << w for w in adj[u] if w > u) for u in range(nv)]
    sys.setrecursionlimit(10000)
    @lru_cache(maxsize=None)
    def f(u, mask):
        # mask: set of vertices > = u already matched (bits)
        if u == nv:
            return (1,)
        if mask >> u & 1:
            return f(u + 1, mask & ~(1 << u))  # covered earlier (counted at partner time)
        res = {}
        # unmatched
        for k, c in enumerate(f(u + 1, mask)):
            res[k] = res.get(k, 0) + c
        avail = later[u] & ~mask
        w = avail
        while w:
            b = w & -w; w ^= b
            x = b.bit_length() - 1
            add = (u in cset) + (x in cset)
            for k, c in enumerate(f(u + 1, mask | b)):
                res[k + add] = res.get(k + add, 0) + c
        m = max(res) if res else 0
        return tuple(res.get(k, 0) for k in range(m + 1))
    P = list(f(0, 0)); P += [0] * (d + 2 - len(P))
    f.cache_clear()
    return P

cert = json.load(open("../certificate.json"))
dims = [int(a) for a in sys.argv[1:]] or [2, 3, 4, 5, 6]
for d in dims:
    N = d + 1
    P = corner_poly(d, 1)
    row = [P[k] // comb(N, k) for k in range(N + 1)]
    assert all(P[k] == row[k] * comb(N, k) for k in range(N + 1))
    v, _ = step(clique_row(N), N)
    print(f"d={d}: graph={row == v} cert={row == cert[str(d)]}", flush=True)
    assert row == v == cert[str(d)]
