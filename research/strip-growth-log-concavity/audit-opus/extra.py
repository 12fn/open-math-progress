"""Referee check 5: products with non-path H at q>1, tree formula, unrooted forest/loop identity, (2,0) endpoint."""
import random, itertools
from fractions import Fraction as Q
from math import prod
import networkx as nx, sympy as sp
from grids import table
def poly_eval(G,x,y):
    # frontier partition transfer over edges, exact
    V=list(G.nodes()); order={v:i for i,v in enumerate(V)}
    E=sorted((tuple(sorted((order[a],order[b]))) for a,b in G.edges()),key=lambda e:(max(e),min(e)))
    last={}
    for i,(a,b) in enumerate(E): last[a]=i;last[b]=i
    st={():Q(1)}; act=[]   # state = tuple of labels aligned with act; sum (x-1)^(k-1)(y-1)^null
    for i,(a,b) in enumerate(E):
        for v in (a,b):
            if v not in act:
                act.append(v); st={s+(max(s,default=-1)+1,):c for s,c in st.items()}
        ia,ib=act.index(a),act.index(b); n={}
        def add(s,c):
            d={}; s=tuple(d.setdefault(t,len(d)) for t in s); n[s]=n.get(s,0)+c
        for s,c in st.items():
            if s[ia]==s[ib]: add(s,c*y)
            else: add(s,c); add(tuple(s[ia] if t==s[ib] else t for t in s),c)
        st=n
        for v in (a,b):
            if last[v]==i and v in act and len(act)>1:
                j=act.index(v); n={}
                for s,c in st.items(): add(s[:j]+s[j+1:],c*(1 if s.count(s[j])>1 else x-1))
                act.remove(v); st=n
    return sum(st.values())
def brute(G,x,y):
    E=list(G.edges());t=Q(0)
    for k in range(1<<len(E)):
        F=nx.Graph();F.add_nodes_from(G);F.add_edges_from(e for i,e in enumerate(E) if k>>i&1)
        c=nx.number_connected_components(F);t+=(x-1)**(c-1)*(y-1)**(F.number_of_edges()-len(G)+c)
    return t
for G in(nx.complete_graph(4),nx.cycle_graph(5),nx.grid_2d_graph(3,3),nx.star_graph(4)):
    for x,y in((1,0),(2,0),(3,2),(1,1)): assert poly_eval(G,Q(x),Q(y))==brute(G,Q(x),Q(y))
Hs={'K2':nx.path_graph(2),'star3':nx.star_graph(3),'K4':nx.complete_graph(4),'C4':nx.cycle_graph(4),'C5':nx.cycle_graph(5),'K23':nx.complete_bipartite_graph(2,3),'P4':nx.path_graph(4)}
n=0; worst=None
for name,H in Hs.items():
    D=max(d for _,d in H.degree()); m=H.number_of_edges()
    for x,y in((3,2),(2,3),(Q(3,2),5),(5,Q(3,2)),(Q(11,10),20),(20,Q(11,10)),(4,4)):
        x,y=Q(x),Q(y); q=(x-1)*(y-1); z=y-1; assert q>1
        eps=min(z/(q+z),1/(1+z))
        B={w:poly_eval(nx.cartesian_product(nx.path_graph(w),H),x,y) for w in range(1,5)}
        for w in(2,3):
            r=B[w+1]*B[w-1]/B[w]**2
            bd=(1+z*z*(q-1)/((1+z)**2*q*q)*eps**(2*(w+1)*(D+2)))**m
            assert r>=bd>1,(name,x,y,w); n+=1
    # trees
    mu=[sp.nsimplify(0)]
    L=sp.Matrix(nx.laplacian_matrix(H).toarray()); t=sp.symbols('t'); cp=L.charpoly(t)
    h=len(H); f=sp.Poly(sp.cancel(cp.as_expr()/t),t)
    p=[sp.Integer(0),sp.Integer(1)]
    for _ in range(4): p.append(sp.expand((2+t)*p[-1]-p[-2]))
    T={}
    for w in range(1,5):
        T[w]=int(poly_eval(nx.cartesian_product(nx.path_graph(w),H),Q(1),Q(1)))
        # tau(H)*prod over nonzero mu of p_w(2+mu) = tau(H)*Res(f,p_w)
        assert T[w]==T[1]*abs(int(sp.resultant(f.as_expr(),p[w],t) if w>1 else 1))
    assert all(T[w]**2>T[w-1]*T[w+1] for w in(2,3))
print('products at q>1:',n,'inequalities with the stated bound; tree formula and strictness, 7 graphs H, widths 1..4: ok')
# unrooted identity: sum_F (-1)^{components} = sum over disjoint cycles (-2)^#cycles prod_{unused}(d-1)
random.seed(5);cnt=0
for _ in range(150):
    G=nx.gnp_random_graph(random.randint(2,6),random.uniform(.3,.9),seed=random.randrange(10**9))
    E=list(G.edges()); 
    if len(E)>11: continue
    lhs=0;rhs=0
    for k in range(1<<len(E)):
        S=[e for i,e in enumerate(E) if k>>i&1]
        F=nx.Graph();F.add_nodes_from(G);F.add_edges_from(S);c=nx.number_connected_components(F)
        if len(S)==len(G)-c: lhs+=(-1)**c
        d=dict(F.degree())
        if all(v in(0,2) for v in d.values()):
            cyc=sum(1 for C in nx.connected_components(F) if len(C)>1)
            rhs+=(-2)**cyc*prod(G.degree(v)-1 for v in G if d[v]==0)
    assert lhs==rhs;cnt+=1
print('unrooted forest/loop identity (Bondesan-Caracciolo-Sportiello (16)-(19), t=-1,w=1):',cnt,'random graphs ok')
a=table(7,8,Q(2),Q(0));b=table(8,8,Q(2),Q(0))
assert a[7]==b[6]
R=Q(3493927960851,10**12); val=R*R*b[6]**2/(a[6]*b[7])
assert val<Q(3493927960,10**9); print('(2,0), n=7 improved bound <',float(val),'< 3.493927960')
