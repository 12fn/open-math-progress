"""Independent Goldberg-Coxeter construction of icosahedral fullerenes G_{i,j}.

Method (independent of the sweep's code): place the triangular lattice on each face
of a flat 3D icosahedron, merge coincident points by 3D position, connect two lattice
points iff their *surface* distance (same face: Euclidean; adjacent faces: distance after
unfolding the second face about the shared edge) equals the lattice unit. Fullerene =
dual (triangles of that geodesic triangulation). Then: checks, automorphisms (pynauty),
planarity (networkx), diameter by all-sources BFS.
"""
import itertools, math, sys
from collections import deque
import numpy as np
import networkx as nx
import pynauty

phi = (1 + 5 ** 0.5) / 2
ICO = []
for a in (-1, 1):
    for b in (-phi, phi):
        ICO += [(0, a, b), (a, b, 0), (b, 0, a)]
ICO = np.array(ICO, float)
L = 2.0
FACES = []
for t in itertools.combinations(range(12), 3):
    if all(abs(np.linalg.norm(ICO[x] - ICO[y]) - L) < 1e-9 for x, y in itertools.combinations(t, 2)):
        a, b, c = t
        n = np.cross(ICO[b] - ICO[a], ICO[c] - ICO[a])
        if n @ (ICO[a] + ICO[b] + ICO[c]) < 0:
            b, c = c, b
        FACES.append((a, b, c))
assert len(FACES) == 20


def build(i, j):
    N = i * i + i * j + j * j
    unit = L / math.sqrt(N)
    # lattice basis e1=(1,0), e2=(1/2, sqrt3/2) in plane; p=(i,j), q=rot60(p)=(-j,i+j)
    p = np.array([i, j]); q = np.array([-j, i + j])
    M = np.array([[p[0], q[0]], [p[1], q[1]]], float)  # (x,y) = s p + t q
    Minv = np.linalg.inv(M)
    pts = []  # 3D points
    face_pts = []  # per face list of (global id)
    key = {}
    def gid(X):
        k = tuple(np.round(X * 1e7).astype(np.int64))
        if k not in key:
            key[k] = len(pts); pts.append(X)
        return key[k]
    xs = range(min(0, p[0], q[0]), max(0, p[0], q[0]) + 1)
    ys = range(min(0, p[1], q[1]), max(0, p[1], q[1]) + 1)
    for (A, B, C) in FACES:
        ids = []
        for x in xs:
            for y in ys:
                s, t = Minv @ np.array([x, y], float)
                if s >= -1e-12 and t >= -1e-12 and s + t <= 1 + 1e-12:
                    X = ICO[A] + s * (ICO[B] - ICO[A]) + t * (ICO[C] - ICO[A])
                    ids.append(gid(X))
        face_pts.append(ids)
    P = np.array(pts)
    V = len(P)
    adj = [set() for _ in range(V)]
    def add(u, v):
        if u != v:
            adj[u].add(v); adj[v].add(u)
    # same face
    for ids in face_pts:
        arr = P[ids]
        D = np.linalg.norm(arr[:, None] - arr[None], axis=2)
        for a, b in zip(*np.nonzero(np.abs(D - unit) < 1e-6)):
            add(ids[a], ids[b])
    # adjacent faces: unfold face2 into plane of face1 across shared edge
    for f1, f2 in itertools.permutations(range(20), 2):
        sh = set(FACES[f1]) & set(FACES[f2])
        if len(sh) != 2:
            continue
        Bv, Cv = sorted(sh); Av = (set(FACES[f1]) - sh).pop()
        B, C, A = ICO[Bv], ICO[Cv], ICO[Av]
        e = (C - B) / L
        a = (A - B) - ((A - B) @ e) * e; a /= np.linalg.norm(a)
        Q = P[face_pts[f2]] - B
        along = Q @ e
        h = np.linalg.norm(Q - along[:, None] * e, axis=1)
        Qp = B + along[:, None] * e - h[:, None] * a
        arr = P[face_pts[f1]]
        D = np.linalg.norm(arr[:, None] - Qp[None], axis=2)
        for x, y in zip(*np.nonzero(np.abs(D - unit) < 1e-6)):
            add(face_pts[f1][x], face_pts[f2][y])
    return N, P, adj


def fullerene(i, j):
    N, P, adj = build(i, j)
    V = len(P)
    deg = [len(s) for s in adj]
    E = sum(deg) // 2
    corners = set()
    for c in ICO:
        corners.add(int(np.argmin(np.linalg.norm(P - c, axis=1))))
    assert V == 10 * N + 2, (V, N)
    assert E == 30 * N, (E, N)
    assert sorted(v for v in range(V) if deg[v] == 5) == sorted(corners)
    assert all(deg[v] == 6 for v in range(V) if v not in corners)
    tris = set()
    for u in range(V):
        for v in adj[u]:
            for w in adj[u] & adj[v]:
                tris.add(tuple(sorted((u, v, w))))
    assert len(tris) == 20 * N, (len(tris), 20 * N)  # no separating triangles
    tris = sorted(tris); tid = {t: k for k, t in enumerate(tris)}
    edge2tri = {}
    for t in tris:
        for e in itertools.combinations(t, 2):
            edge2tri.setdefault(e, []).append(tid[t])
    G = nx.Graph(); G.add_nodes_from(range(len(tris)))
    for e, ts in edge2tri.items():
        assert len(ts) == 2
        G.add_edge(*ts)
    # faces of fullerene = stars of triangulation vertices; pentagons = stars of corners
    nfaces = {5: 0, 6: 0}
    for v in range(V):
        nfaces[deg[v]] += 1
    return N, G, nfaces


def diam(G):
    n = G.number_of_nodes(); nbr = [list(G[v]) for v in range(n)]
    best = 0
    for s in range(n):
        d = [-1] * n; d[s] = 0; dq = deque([s])
        while dq:
            x = dq.popleft()
            for y in nbr[x]:
                if d[y] < 0:
                    d[y] = d[x] + 1; dq.append(y)
        assert min(d) >= 0
        best = max(best, max(d))
    return best


def aut_order(G):
    n = G.number_of_nodes()
    g = pynauty.Graph(n, adjacency_dict={v: list(G[v]) for v in G})
    gens, grpsize1, grpsize2, orbits, numorb = pynauty.autgrp(g)
    return round(grpsize1 * 10 ** grpsize2)


if __name__ == "__main__":
    pairs = [tuple(map(int, a.split(","))) for a in sys.argv[1:]]
    for (i, j) in pairs:
        N, G, nf = fullerene(i, j)
        n = G.number_of_nodes()
        cubic = all(d == 3 for _, d in G.degree())
        planar, _ = nx.check_planarity(G)
        conn = nx.node_connectivity(G) if n <= 600 else "skip"
        print(f"G_{i},{j}: n={n} (20N={20*N}) cubic={cubic} planar={planar} "
              f"kappa={conn} pentagons={nf[5]} hexagons={nf[6]} |Aut|={aut_order(G)} diam={diam(G)}",
              flush=True)
