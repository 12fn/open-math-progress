import sys, networkx as nx
from pynauty import Graph, certificate
def c(s):
    G = nx.from_graph6_bytes(s.encode()); n = G.number_of_nodes()
    return certificate(Graph(n, adjacency_dict={u: list(G[u]) for u in G}))
mine = {c(l.split()[0]) for l in open(sys.argv[1]) if l.strip()}
theirs = {c(l.strip()) for l in open(sys.argv[2]) if l.strip()}
print(sys.argv[1], len(mine), len(theirs), "IDENTICAL CLASS SETS" if mine == theirs else "DIFFER")
