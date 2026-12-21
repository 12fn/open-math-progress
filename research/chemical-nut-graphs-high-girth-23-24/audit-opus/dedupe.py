import sys, networkx as nx
from pynauty import Graph, certificate
seen=set(); k=0
for fn in sys.argv[1:]:
    for l in open(fn):
        G=nx.from_graph6_bytes(l.strip().encode()); n=G.number_of_nodes()
        c=certificate(Graph(n, adjacency_dict={u:list(G[u]) for u in G})); assert c not in seen; seen.add(c); k+=1
print("distinct across shards:", k)
