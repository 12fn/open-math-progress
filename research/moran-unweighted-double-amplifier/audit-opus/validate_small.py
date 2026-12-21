#!/usr/bin/env python3
"""Validate the pair-recursion derivative against exact 2^n brute force."""
import numpy as np, networkx as nx, random
from indep import *

random.seed(1)
tests = []
tests.append(("K5", nx.complete_graph(5)))
tests.append(("star6", nx.star_graph(5)))
tests.append(("path7", nx.path_graph(7)))
tests.append(("cycle7", nx.cycle_graph(7)))
tests.append(("lollipop", nx.lollipop_graph(4, 3)))
# mini version of the witness: hub+leaf, two arms of l internal vertices to triangles
def mini(l):
    G = nx.Graph(); G.add_edge(0, 1); nxt = 2
    for _ in range(2):
        prev = 0
        for _ in range(l + 1):
            G.add_edge(prev, nxt); prev = nxt; nxt += 1
        G.add_edges_from([(prev, nxt), (prev, nxt + 1), (nxt, nxt + 1)]); nxt += 2
    return G
tests.append(("mini_l1", mini(1)))   # n=10
for k in range(4):
    while True:
        G = nx.gnp_random_graph(8, 0.4, seed=random.randrange(10**6))
        if nx.is_connected(G): break
    tests.append((f"rand8_{k}", G))

worst = 0
for name, G in tests:
    n = G.number_of_nodes()
    for rule in ("Bd", "dB"):
        d, info = derivative(G, rule, True)
        # check a_ij against complex-step derivative of one-step drift
        adj, deg, pi, a = info["adj"], info["deg"], info["pi"], info["a"]
        for _ in range(20):
            x = [random.randint(0, 1) for _ in range(n)]
            gq = sum(val * x[i] * (1 - x[j]) for (i, j), val in a.items())
            gn = g_numeric(adj, deg, n, rule, pi, x)
            assert abs(gq - gn) < 1e-12, (name, rule, gq, gn)
        hs = 1e-3
        fp = brute(G, rule, hs)[0]; fm = brute(G, rule, -hs)[0]
        fp2 = brute(G, rule, 2 * hs)[0]; fm2 = brute(G, rule, -2 * hs)[0]
        fd = (8 * (fp - fm) - (fp2 - fm2)) / (12 * hs)   # 4th-order
        f0 = brute(G, rule, 0.0)[0]
        err = abs(fd - d)
        worst = max(worst, err)
        print(f"{name:9s} n={n:2d} {rule}  pair={d:.12f}  brute_fd={fd:.12f}  err={err:.1e}  rho(1)={f0:.6f}")
print("worst abs err", worst)
