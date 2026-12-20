import sys; sys.path.insert(0,'.')
from hexref import *
K = [(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,0)]
G = graph_of(K)
print("K: |V|,|E|", G.number_of_nodes(), G.number_of_edges(), "cata tree:", is_cata(K))
print("cell adjacency:", cell_adj(K))
print("2-connected:", nx.is_biconnected(G))
deg = [G.degree(v) for v in G]; print("deg counts", {d:deg.count(d) for d in set(deg)})
# internal vertices: a vertex in 3 cells
from collections import Counter
cnt = Counter()
for c in K:
    for v in graph_of([c]).nodes(): cnt[v]+=1
print("max cells per vertex:", max(cnt.values()))
# planar & outer face contains all? cata <=> no vertex in 3 cells, and dual tree
g, Dg = solve(G, False); i, Di = solve(G, True)
print("MILP gamma, i:", g, i)
print("bitmask gamma:", exact_bits(G, False), "bitmask i:", exact_bits(G, True))
# check the folder's sets via its corner list
import json
E8 = json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','')+'eight.json'))
corners = [tuple(c) for c in E8['corners']]
# their corners: are they same as my vertices up to translation?
print("corner sets equal:", set(corners) == set(G.nodes()))
Dset = [corners[k] for k in E8['gamma'][1]]; Iset = [corners[k] for k in E8['i'][1]]
print("D dom:", is_dom(G,Dset), len(Dset), " I dom+ind:", is_dom(G,Iset), is_ind(G,Iset), len(Iset))
# forbidden graphs
H1 = [(0,0),(1,0),(2,-1),(3,-1),(4,-1),(5,-1),(6,-2),(7,-2)]
H2 = [(0,0),(1,0),(2,-1),(3,-1),(4,-1),(5,-1),(5,0),(6,0)]
B8 = [(0,0),(1,0),(2,0),(3,0),(-1,1),(0,-1),(3,1),(4,-1)]
for name,F in [("H1",H1),("H2",H2),("B8",B8)]:
    GF = graph_of(F)
    gF,_ = solve(GF,False); iF,_ = solve(GF,True)
    GM = isomorphism.GraphMatcher(G, GF)   # node-induced subgraph test
    print(name, "cata:", is_cata(F), "|V|", GF.number_of_nodes(), "gamma,i:", gF, iF,
          "induced in K:", GM.subgraph_is_isomorphic(), "iso:", nx.is_isomorphic(G,GF))
