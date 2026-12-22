"""Sanity of Theorem 2: labelled/unlabelled p_m(t) minima from brute-force shapes, sign and trend; joining bound check."""
import networkx as nx, math, random
from b2_brute4 import aut
def f(i,j): return math.sqrt((i+j-2)/(i*j))-math.sqrt((i+j-2)/(i+j)) if i+j>2 else 0.
def th(T):
    d=dict(T.degree()); return math.fsum(f(d[u],d[v]) for u,v in T.edges())
sh={}
for m in range(2,17):
    sh[m]=[(th(T),1/aut(T)) for T in nx.nonisomorphic_trees(m)]
    for lab in (0,1):
        p=lambda t:math.log(math.fsum((h if lab else 1)*math.exp(t*s) for s,h in sh[m]))/m
        ts=[k*.25 for k in range(0,200)]; t=min(ts,key=p)
        print(m,'L' if lab else 'U','p(0)=%.4f min %.4f at t=%.2f'%(p(0),p(t),t))
# joins: change <=5 per join
random.seed(1);w=0
for _ in range(3000):
    parts=[nx.random_labeled_tree(random.randint(2,9),seed=random.randrange(10**9)) for _ in range(random.randint(2,6))]
    G=nx.Graph();ends=[]
    for q,T in enumerate(parts):
        L=[v for v in T if T.degree(v)==1]; x,y=random.sample(L,2)
        G.add_edges_from(((q,u),(q,v)) for u,v in T.edges()); ends.append(((q,x),(q,y)))
    for q in range(len(parts)-1): G.add_edge(ends[q][1],ends[q+1][0])
    w=max(w,abs(th(G)-sum(map(th,parts)))/(len(parts)-1))
print('max observed |change|/join',w)
