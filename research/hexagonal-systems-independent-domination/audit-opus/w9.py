import sys,json; sys.path.insert(0,'.')
from hexref import *
exec(open('runK.py').read().split('# forbidden graphs')[1].split('for name')[0])
w=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','')+'witness.json'))
C=[tuple(c) for c in w['centres']]; G=graph_of(C)
T=nx.Graph(cell_adj(C)); print("cata",is_cata(C),"chain(max dual deg)",max(d for _,d in T.degree()))
print("gamma,i",solve(G,False)[0],solve(G,True)[0])
print("F-free",[not isomorphism.GraphMatcher(G,graph_of(F)).subgraph_is_isomorphic() for F in (H1,H2,B8)])
