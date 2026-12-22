"""Untrusted embeddings or subdivisions on the simple graph only."""
import networkx as nx
import json,sys
from filter import parse
r={}
for name in sys.argv[1:]:
 for l in open(name):
    v=int(name[1:]); key=str(v)+'-'+l.split()[2]
    if key not in r:
        E=parse(v,l)[2]
        planar,p=nx.check_planarity(nx.Graph(list(E)),counterexample=True)
        r[key]=[list(p.neighbors_cw_order(i)) for i in range(v)] if planar else dict(edges=list(p.edges()))
json.dump(r,open('planes.json','w'))
print(len(r),sum(type(x)==dict for x in r.values()))
