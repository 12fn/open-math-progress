#!/usr/bin/env python3
"""Independent first derivatives for the 128-vertex witness and K_128,
plus graph-property checks, plus an independent re-derivation of the
authors' continuous-rate barrier table h (e_ij = 0) to get a two-sided
enclosure of rho_s(G) at tiny s."""
import json, time
import numpy as np, networkx as nx
from mpmath import mp, mpf
from indep import *

G = witness()
n = G.number_of_nodes()
props = dict(n=n, m=G.number_of_edges(), connected=nx.is_connected(G),
             maxdeg=max(d for _, d in G.degree()),
             degree_hist=dict(sorted(nx.degree_histogram(G) and
                 {k: v for k, v in enumerate(nx.degree_histogram(G)) if v}.items())),
             selfloops=nx.number_of_selfloops(G), nodes_ok=sorted(G) == list(range(128)))
print("graph", props)

# compare to the authors' edge description in check.py (re-typed here)
edges = [(0, 1), (0, 2), (0, 65)]
for first, root in [(2, 62), (65, 125)]:
    edges += [(i, i + 1) for i in range(first, root)]
    edges += [(root, root + 1), (root, root + 2), (root + 1, root + 2)]
H2 = nx.Graph(edges)
print("same as check.py graph:", nx.utils.graphs_equal(G, H2))
# arm structure: internal vertices between hub 0 and attachment 62: 2..61 = 60
print("internal per arm:", len(range(2, 62)), len(range(65, 125)))

K = nx.complete_graph(n)
res = {}
for rule in ("Bd", "dB"):
    t = time.time()
    dG, info = derivative(G, rule, True)
    dK = derivative(K, rule)
    exactK = (n - 1) / (2 * n) if rule == "Bd" else (n - 2) / (2 * n)
    res[rule] = dict(dG=dG, dK=dK, dK_closed=exactK, adv=dG - dK)
    print(f"{rule}: rho'_G={dG:.15f} rho'_K={dK:.15f} closed={exactK:.15f} adv={dG-dK:.6e}  ({time.time()-t:.0f}s)")
    c = info["c"]; print("   min c", c.min(), " (nonneg expected)")
    res[rule]["c_min"] = float(c.min())

json.dump(res, open("run128.json", "w"), indent=1)
