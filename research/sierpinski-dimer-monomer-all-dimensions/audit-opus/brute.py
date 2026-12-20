"""Brute-force v_1(k) from the explicit stage-one graph of the d-dim gasket.
Vertices: outer corners o_i and junctions J_{ij}; clique i = {o_i} u {J_ij : j != i}.
v_1(k): matchings with corners 0..k-1 covered and corners k..N-1 uncovered."""
import sys, json
from functools import lru_cache
from itertools import combinations
def rows(N):
    # vertex ids
    corner = {i: i for i in range(N)}
    junc = {}
    nid = N
    for i, j in combinations(range(N), 2):
        junc[(i, j)] = junc[(j, i)] = nid; nid += 1
    V = nid
    assert V == N * (N + 1) // 2  # V_1 = N(N+1)/2
    adj = [0] * V
    nedges = 0
    for i in range(N):
        cl = [corner[i]] + [junc[(i, j)] for j in range(N) if j != i]
        for x, y in combinations(cl, 2):
            adj[x] |= 1 << y; adj[y] |= 1 << x; nedges += 1
    assert nedges == N * N * (N - 1) // 2
    out = []
    for k in range(N + 1):
        req = sum(1 << i for i in range(k))
        alive0 = ((1 << V) - 1) & ~sum(1 << i for i in range(k, N))  # uncovered corners removed
        @lru_cache(maxsize=None)
        def cnt(alive):
            if alive == 0:
                return 1
            v = (alive & -alive).bit_length() - 1
            rest = alive & ~(1 << v)
            tot = 0 if (req >> v) & 1 else cnt(rest)
            nb = adj[v] & rest
            while nb:
                w = (nb & -nb).bit_length() - 1
                nb &= nb - 1
                tot += cnt(rest & ~(1 << w))
            return tot
        out.append(cnt(alive0))
        cnt.cache_clear()
    return out
cert = json.load(open("../certificate.json"))
for N in range(3, int(sys.argv[1]) + 1):
    r = rows(N)
    print(N, r, "MATCH" if cert[str(N - 1)] == r else "MISMATCH", flush=True)
