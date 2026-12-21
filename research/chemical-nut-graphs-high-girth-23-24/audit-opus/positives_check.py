import sys, networkx as nx, sympy as sp
from pynauty import Graph, certificate
from census import girth
claimed = {"../nuts23.g6": (23, 59, 13), "../nuts24.g6": (24, 4, 2)}
pos = {}
for line in open("../positives.txt"):
    f = line.split(); pos[f[0]] = f
for fn, (n, tot, n9) in claimed.items():
    certs = set(); g9 = 0; gs = []
    lines = [l.strip() for l in open(fn) if l.strip()]
    assert len(lines) == tot, (fn, len(lines))
    for s in lines:
        G = nx.from_graph6_bytes(s.encode())
        assert G.number_of_nodes() == n and nx.is_connected(G)
        assert max(d for _, d in G.degree()) <= 3 and min(d for _, d in G.degree()) >= 2
        g = girth(G); assert g == nx.girth(G); gs.append(g)
        A = sp.Matrix(nx.to_numpy_array(G, nodelist=range(n), dtype=int).tolist())
        ns = A.nullspace()
        assert len(ns) == 1, (s, len(ns))
        v = ns[0]; assert all(x != 0 for x in v), s
        assert A*v == sp.zeros(n, 1)
        # compare with supplied record's vector up to scale and its girth field
        rec = pos[s]; assert int(rec[1]) == g
        w = sp.Matrix([int(x) for x in rec[-n:]]); assert A*w == sp.zeros(n,1)
        assert w.rank() == 1 and sp.Matrix.hstack(v, w).rank() == 1
        c = certificate(Graph(n, adjacency_dict={u: list(G[u]) for u in G}))
        assert c not in certs; certs.add(c)
        g9 += g >= 9
    print(fn, "graphs", len(lines), "girth>=9", g9, "girth set", sorted(set(gs)), "all pairwise non-iso, nullity 1, full support: OK")
    assert g9 == n9
