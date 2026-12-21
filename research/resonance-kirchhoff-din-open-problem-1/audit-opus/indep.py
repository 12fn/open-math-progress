"""Independent referee computation (audit-opus). Imports nothing from the sweep.
Benzenoids are built on the hexagonal lattice from hexagon centres (axial coords).
Integer coordinates: centre (q,r) -> (2q+r, 3r); corners at the six offsets below.
Perfect-matching counts: Kasteleyn |det| of the all-plus biadjacency matrix
(cross-checked against brute-force enumeration on small graphs).
Kirchhoff index: exact rationals via grounded inverse of the integer Laplacian.
"""
import flint
from fractions import Fraction as Fr
from functools import lru_cache

CORN = [(1, 1), (0, 2), (-1, 1), (-1, -1), (0, -2), (1, -1)]
DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]  # 0,60,...,300 deg


def graph_from_hexes(hexes):
    verts, edges = {}, set()
    for (q, r) in hexes:
        X, Y = 2 * q + r, 3 * r
        pts = [(X + dx, Y + dy) for dx, dy in CORN]
        for p in pts:
            verts.setdefault(p, len(verts))
        for k in range(6):
            a, b = verts[pts[k]], verts[pts[(k + 1) % 6]]
            edges.add((min(a, b), max(a, b)))
    color = {i: p[1] % 3 for p, i in verts.items()}
    return len(verts), sorted(edges), color, verts


def brute_count(n, edges, removed=frozenset()):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b); adj[b].append(a)

    @lru_cache(None)
    def cnt(mask):
        if mask == 0:
            return 1
        v = (mask & -mask).bit_length() - 1
        s = 0
        for w in adj[v]:
            if mask >> w & 1:
                s += cnt(mask & ~(1 << v) & ~(1 << w))
        return s
    full = (1 << n) - 1
    for x in removed:
        full &= ~(1 << x)
    return cnt(full)


def pauling(n, edges, color):
    """Return M and dict edge -> number of perfect matchings containing it."""
    blacks = [i for i in range(n) if color[i] == 1]
    whites = [i for i in range(n) if color[i] == 2]
    assert len(blacks) == len(whites) == n // 2
    bi = {v: k for k, v in enumerate(blacks)}
    wi = {v: k for k, v in enumerate(whites)}
    B = flint.fmpz_mat(n // 2, n // 2)
    for a, b in edges:
        if color[a] == 1:
            B[bi[a], wi[b]] = 1
        else:
            B[bi[b], wi[a]] = 1
    det = B.det()
    M = abs(int(det))
    Bq = flint.fmpq_mat(B)
    Binv = Bq.inv()
    me = {}
    for a, b in edges:
        x, y = (a, b) if color[a] == 1 else (b, a)
        pr = Binv[wi[y], bi[x]]  # K_xy * Kinv_yx, K_xy = 1
        val = Fr(int(pr.p), int(pr.q)) * M
        if val < 0:
            val = -val
        assert val.denominator == 1
        me[(a, b)] = int(val)
    # sanity: each vertex covered once
    cov = [0] * n
    for (a, b), v in me.items():
        cov[a] += v; cov[b] += v
    assert all(c == M for c in cov), "Pauling sums fail"
    return M, me


def grounded_inverse(n, me):
    L = flint.fmpz_mat(n - 1, n - 1)
    for (a, b), w in me.items():
        for x in (a, b):
            if x < n - 1:
                L[x, x] += w
        if a < n - 1 and b < n - 1:
            L[a, b] -= w; L[b, a] -= w
    return flint.fmpq_mat(L).inv()


def kirchhoff(n, edges, color):
    M, me = pauling(n, edges, color)
    G = grounded_inverse(n, me)
    tr = sum((G[i, i] for i in range(n - 1)), flint.fmpq(0))
    tot = flint.fmpq(0)
    for i in range(n - 1):
        for j in range(n - 1):
            tot += G[i, j]
    K = (n * tr - tot) * M   # resistances w.r.t. p_e = m_e / M
    return M, Fr(int(K.p), int(K.q)), me, G


def starphene_hexes(a, b, c):
    hexes = [(0, 0)]
    for L, d in zip((a, b, c), (0, 2, 4)):
        dq, dr = DIRS[d]
        hexes += [(k * dq, k * dr) for k in range(1, L + 1)]
    return hexes
