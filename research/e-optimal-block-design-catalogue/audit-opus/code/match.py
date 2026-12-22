import numpy as np, networkx as nx, sympy as sp
from networkx.algorithms.isomorphism import GraphMatcher, numerical_edge_match
from verify import G
def gr(A):
    H=nx.Graph(); n=len(A); H.add_nodes_from(range(n))
    for i in range(n):
        for j in range(i): H.add_edge(i,j,w=int(A[i][j]))
    return H
def inv(A): # sorted-profile invariant
    A3=A@A@A; return tuple(sorted((tuple(sorted(r)),int(A3[i,i]),int((A3@A)[i,i])) for i,r in enumerate(A)))
x=sp.symbols('x')
for (v,q),g in G.items():
    E=[]
    for l in open(f'enum-{v}-{q}.out'):
        if l[0]=='M':
            A=np.zeros((v,v),int); A[np.triu_indices(v,1)]=list(map(int,l[1:].split())); E.append(A+A.T)
    cat={k:A for k,(A,b,_) in g.items() if b}
    used=set()
    for A in E:
        m=[k for k,C in cat.items() if inv(A)==inv(C) and GraphMatcher(gr(A),gr(C),edge_match=numerical_edge_match('w',0)).is_isomorphic()]
        assert len(m)==1 and m[0] not in used; used.add(m[0])
    assert used==set(cat)
    # exact top contrast eigenvalue
    tset=set()
    for k,A in cat.items():
        p=sp.Poly(sp.Matrix(A.tolist()).charpoly(x).as_expr(),x)
        p=sp.div(p,sp.Poly(x-q,x)); assert p[1].is_zero; p=p[0]
        f=x-1 if v!=12 else x**2-3
        qn,r=sp.div(p,sp.Poly(f,x)); assert r.is_zero
        lead=sp.Poly(p,x)
        # number of real roots strictly above threshold
        T=sp.Rational(1) if v!=12 else sp.Rational(17320508076,10**10) # slightly above sqrt3
        n_above=sum(mm*sp.Poly(ff,x).count_roots(T,None) for ff,mm in sp.factor_list(p)[1])
        n_at=0 if v==12 else sum(mm for ff,mm in sp.factor_list(p)[1] if ff.eval(1)==0)
        assert n_above-n_at==0; tset.add(n_at)
    print(v,q,'enumerated',len(E),'= catalogue IDs',len(used),'exact threshold ok; mult of 1:',sorted(tset))
