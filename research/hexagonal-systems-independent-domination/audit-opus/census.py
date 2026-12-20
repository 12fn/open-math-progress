import sys; sys.path.insert(0,'.')
from hexref import *
exec(open('runK.py').read().split('# forbidden graphs')[1].split('for name')[0])
K = [(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,0)]
Fg = {n: graph_of(c) for n,c in [("H1",H1),("H2",H2),("B8",B8),("K",K)]}
L = enumerate_cata(int(sys.argv[1]))
for n in sorted(L):
    gaps = []
    for shape in L[n]:
        G = graph_of(list(shape)); assert G.number_of_nodes() == 4*n+2
        g,_ = solve(G,False); i,_ = solve(G,True)
        assert i >= g
        if i > g:
            names = [k for k,H in Fg.items() if nx.is_isomorphic(G,H)]
            free = all(not isomorphism.GraphMatcher(G, Fg[k]).subgraph_is_isomorphic() for k in ("H1","H2","B8"))
            gaps.append((g,i,names,"F-free" if free else "contains F"))
    print(n, "classes", len(L[n]), "gap classes", len(gaps), gaps, flush=True)
