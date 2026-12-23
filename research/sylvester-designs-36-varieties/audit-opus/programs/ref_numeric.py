"""Numerical falsification of Lemma 1, Lemma 2, section 5 and Theorem C."""
import re,networkx as nx,numpy as np,random,itertools as it
F=lambda w,t:(1/(t-w)).sum()
SY=np.array([5]+[2]*16+[-1]*10+[-3]*9,float)
Gs=[]
for L in open('girth5_graphs.txt'):
    n=[int(x) for x in re.findall(r'\d+',L)]
    if len(n)>=36:
        n=n[-36:]; G=nx.Graph([(i,j) for i in range(36) for j in range(i) if n[i]>>j&1]); Gs.append(G)
def fv(G,v):
    d=nx.single_source_shortest_path_length(G,v,cutoff=2); return G.subgraph(set(G)-set(d)).number_of_edges()
ps=[]
for G in Gs:
    assert {d for _,d in G.degree}=={5} and nx.girth(G)>=5
    A=nx.to_numpy_array(G); p=round(np.trace(np.linalg.matrix_power(A,5))/10); f={v:fv(G,v) for v in G}
    assert 5*p==540+sum(f.values()) and all(sum(f[u] for u in G[v])>=15-7*f[v] for v in G)
    w=np.linalg.eigvalsh(A); ps.append((p,F(w,41)-F(SY,41)))
    if p>=144: assert all(F(w,t)>=F(SY,t)-1e-12 for t in (41,50,100))
print(len(Gs),"graphs; (p, F-F_S):",sorted(ps)[:3],sorted(ps)[-2:], "beat Sylvester:",sum(x<0 for _,x in ps))
random.seed(1)
def cyc(G,L): return sum(1 for c in nx.simple_cycles(G,length_bound=L) if len(c)==L)
for name,G0,d in [("Petersen",nx.petersen_graph(),2),("K33",nx.complete_bipartite_graph(3,3),2),("Paley13",nx.Graph([(i,(i+q)%13) for i in range(13) for q in (1,3,4)]),2),("rook3",nx.line_graph(nx.complete_bipartite_graph(3,3)),2),("Heawood",nx.heawood_graph(),3),("Shrik/rook4",nx.line_graph(nx.complete_bipartite_graph(4,4)),2)]:
    G0=nx.convert_node_labels_to_integers(G0); n=len(G0);k=G0.degree(0);w0=np.linalg.eigvalsh(nx.to_numpy_array(G0))
    assert len(set(np.round(w0,6)))==d+1 and nx.girth(G0)>=2*d-1
    c0=cyc(G0,2*d-1);tested=viol=0
    for _ in range(300):
        G=nx.random_regular_graph(k,n,seed=random.randrange(10**9))
        if nx.girth(G)<2*d-1 or cyc(G,2*d-1)<c0: continue
        w=np.linalg.eigvalsh(nx.to_numpy_array(G));tested+=1
        viol+=any(F(w,t)<F(w0,t)-1e-10 for t in (k+.01,k+1,3*k))
    print("Theorem C",name,"comparable graphs",tested,"violations",viol)
