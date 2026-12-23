"""Independent checks of the explicit objects."""
import json,itertools as it,sympy as sp,numpy as np,re
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ,QQ
import networkx as nx
C=json.load(open('../../checks/certificate.json')); x=sp.symbols('x')
def char(M): 
    c=DomainMatrix([[ZZ(int(v)) for v in r] for r in M],(36,36),ZZ).charpoly()
    return sp.Poly([int(v) for v in c],x)
def Aval(X):
    P=char(X); F=sp.Rational(P.diff(x).eval(41),P.eval(41)); return sp.Rational(35,48)/(F-sp.Rational(1,36)),P
def cycles(G,k):   # direct DFS count
    n=0
    for s in G:
        st=[(s,(s,))]
        while st:
            v,pa=st.pop()
            for w in G[v]:
                if len(pa)==k:
                    if w==s:n+=1
                elif w>s and w not in pa: st.append((w,pa+(w,)))
    return n//2
def fv(G,v):
    d=nx.single_source_shortest_path_length(G,v,cutoff=2); return G.subgraph(set(G)-set(d)).number_of_edges()
def design(reps,name):
    K=np.zeros((36,36),int)
    for R in reps:
        assert sorted(sum(R,[]))==list(range(36)) and all(len(b)==6 for b in R)
        for b in R:
            for i in b:
                for j in b:K[i,j]+=1
    X=K-7*np.eye(36,dtype=int)-1
    G=nx.from_numpy_array((X==1).astype(int)); a,P=Aval(X)
    cl=[[all(K[i,j]==1 for i,j in it.combinations(b,2)) for b in R] for R in reps]
    print(name,"A",a,"charpoly",sp.factor(P.as_expr()),"cycles345",[cycles(G,k) for k in (3,4,5)],
      "clean blocks/rep",[sum(c) for c in cl],"points covered by clean",len({i for R,c in zip(reps,cl) for b,z in zip(R,c) if z for i in b}))
    return G
D=design(C['design'],"certificate")
print("DRG",nx.intersection_array(D), "f",{fv(D,v) for v in D})
# figure 4 and 5 of the source (columns are blocks)
T=open(__import__('sys').argv[1])  # pdftotext -layout of arXiv 1912.08087v1
T=T.read()
def fig(tail,nm):
    seg=T[:T.index(tail)]; rows=[]
    for L in seg.split('\n'):
        n=[int(v) for v in re.findall(r'\d+',L)]
        if len(n)==24 and 'eplicate' not in L: rows.append(n)
    rows=rows[-12:]
    reps=[[[rows[6*h+r][6*k+c]-1 for r in range(6)] for c in range(6)] for h in range(2) for k in range(4)]
    return design(reps,nm)
t8=fig('Figure 4: The','Theta8'); d8=fig('Figure 5: The','Delta8')
print("isomorphic excess graphs",nx.is_isomorphic(D,t8),nx.is_isomorphic(D,d8))
G=nx.Graph(); G.add_nodes_from(range(36)); G.add_edges_from(map(tuple,C['low_pentagon_graph']))
M=nx.to_numpy_array(G,nodelist=range(36)).astype(int); a,P=Aval(M)
print("low graph deg",set(dict(G.degree).values()),"edges",G.number_of_edges(),"cycles",[cycles(G,k) for k in (3,4,5)],"girth",nx.girth(G),"A",sp.N(a,14),a>sp.Rational(7007,8196),
 "lam2",np.linalg.eigvalsh(M)[-2],"sum f",sum(fv(G,v) for v in G))
for line in [0]:
    print("D-crit sum log(41-l): low",np.log(41-np.linalg.eigvalsh(M)[:-1]).sum(),"syl",16*np.log(39)+10*np.log(42)+9*np.log(44))
