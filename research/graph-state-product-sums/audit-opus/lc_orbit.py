"""Class corroboration without network: enumerate the LC orbit (up to isomorphism) of each representative
and report orbit size, minimum edge count, and whether the representative is LC-equivalent to anything else
quoted. Danielsen's tables' second column is (we believe) the number of non-isomorphic graphs in the LC orbit;
quoted rows: 19 -> 2, 586 -> 567, 3718 -> 6; (edges, chromatic index, .) = (9,3,1), (15,4,2), (21,5,1)."""
import networkx as nx, sys
from audit_c import GRAPHS, edges_of

def lc(G, v):
    H = G.copy(); nb = list(G.neighbors(v))
    for i in range(len(nb)):
        for j in range(i+1, len(nb)):
            a, b = nb[i], nb[j]
            if H.has_edge(a, b): H.remove_edge(a, b)
            else: H.add_edge(a, b)
    return H

def orbit(G):
    buckets = {}; reps = []; frontier = [G]
    def add(H):
        h = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
        for K in buckets.get(h, []):
            if nx.is_isomorphic(H, K): return False
        buckets.setdefault(h, []).append(H); reps.append(H); return True
    add(G)
    while frontier:
        nxt = []
        for H in frontier:
            for v in H.nodes:
                K = lc(H, v)
                if add(K): nxt.append(K)
        frontier = nxt
    return reps

for k, (n, es) in GRAPHS.items():
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(edges_of(es))
    reps = orbit(G)
    me = min(H.number_of_edges() for H in reps)
    nmin = sum(1 for H in reps if H.number_of_edges() == me)
    print(f"class {k}: n={n}, connected={nx.is_connected(G)}, |E|={G.number_of_edges()}, max degree={max(d for _, d in G.degree())}, "
          f"LC orbit size (non-iso)={len(reps)}, min edges in orbit={me} (attained by {nmin}), "
          f"chromatic index of rep (greedy upper)={max(nx.coloring.greedy_color(nx.line_graph(G), strategy='largest_first').values())+1}")
    sys.stdout.flush()
