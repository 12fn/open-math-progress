#!/usr/bin/env python3
"""Are there SMALL connected graphs whose weak-selection derivative beats K_n
under both Bd and dB?  (Novelty / difficulty probe.)  Uses dense pair solve."""
import sys, random
import numpy as np, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from indep import derivative

hits = []; tot = 0
best = None
for G in graph_atlas_g()[1:]:
    n = G.number_of_nodes()
    if n < 3 or not nx.is_connected(G): continue
    tot += 1
    dB = derivative(G, "Bd") - (n - 1) / (2 * n)
    dD = derivative(G, "dB") - (n - 2) / (2 * n)
    mn = min(dB, dD)
    if best is None or mn > best[0]: best = (mn, n, dB, dD, sorted(G.edges()))
    if dB > 1e-12 and dD > 1e-12: hits.append((n, dB, dD, sorted(G.edges())))
print("connected graphs n=3..7 checked:", tot, " simultaneous weak-selection amplifiers:", len(hits))
for h in hits[:20]: print(h)
print("best min(advBd, advdB):", best)

# random sparse graphs n = 8..16, plus random trees / unicyclic
random.seed(3); hits2 = 0; best2 = None; cnt = 0
for n in range(8, 17):
    for _ in range(150):
        k = random.choice(["tree", "uni", "gnp"])
        if k == "tree": G = nx.random_labeled_tree(n, seed=random.randrange(10**9))
        elif k == "uni":
            G = nx.random_labeled_tree(n, seed=random.randrange(10**9))
            u, v = random.sample(range(n), 2); G.add_edge(u, v)
        else:
            G = nx.gnp_random_graph(n, 2.5 / n, seed=random.randrange(10**9))
            if not nx.is_connected(G): continue
        cnt += 1
        a = derivative(G, "Bd") - (n - 1) / (2 * n); b = derivative(G, "dB") - (n - 2) / (2 * n)
        if best2 is None or min(a, b) > best2[0]: best2 = (min(a, b), n, a, b)
        if a > 1e-12 and b > 1e-12: hits2 += 1
print("random sparse n=8..16:", cnt, "hits:", hits2, "best:", best2)
