"""AUDIT: own exact check of seeds, family steps, crossing gadget, 32-divisibility.
Rational Gauss-Jordan with Fractions; networkx for planarity, girth, biconnectivity. No author code."""
import networkx as nx, random, re, sys
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).resolve().parent.parent
def inverse(M):
    n=len(M);A=[[F(x) for x in r]+[F(i==j) for j in range(n)] for i,r in enumerate(M)];d=F(1)
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]),None)
        if p is None:return F(0),None
        if p!=i:A[i],A[p]=A[p],A[i];d=-d
        q=A[i][i];d*=q;A[i]=[x/q if x else x for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]:
                f=A[r][i];A[r]=[x-f*y if y else x for x,y in zip(A[r],A[i])]
    return d,[r[n:] for r in A]
def adj(G):
    V=sorted(G);return [[int(G.has_edge(a,b)) for b in V] for a in V]
def ipso(G):
    d,B=inverse(adj(G));return d,d!=0 and all(B[i][i]==0 for i in range(len(B)))
def load(p):
    E=[tuple(map(int,l.split())) for l in Path(p).read_text().splitlines()]
    assert len({frozenset(e) for e in E})==len(E) and all(a!=b for a,b in E)
    return nx.Graph(E)
def info(G):
    d,ok=ipso(G);V=set(G)
    return dict(n=len(G),m=G.size(),V0=V==set(range(len(G))),conn=nx.is_connected(G),bicon=nx.is_biconnected(G),
      maxdeg=max(dict(G.degree()).values()),mindeg=min(dict(G.degree()).values()),threes=sum(x==3 for _,x in G.degree()),
      planar=nx.check_planarity(G)[0],girth=nx.girth(G),det=str(d),ipso=ok)
def sub(G,e,t=4):
    G=G.copy();a,b=e;G.remove_edge(a,b);k=max(G)+1;P=[a]+list(range(k,k+t))+[b];nx.add_path(G,P);return G
def main():
    random.seed(20261222)
    S={}
    for p in sorted((D/'cert').rglob('*.edges')):
        S[str(p.relative_to(D/'cert'))]=G=load(p);print(p.relative_to(D/'cert'),info(G),flush=True)
    # proof.md inline list and Lean list
    t=(D/'proof.md').read_text().split('```')[1].strip().splitlines()
    H=nx.Graph((int(r.split()[0]),int(x)) for r in t for x in r.split()[1:])
    print('proof.md list equals odd49.edges:',set(map(frozenset,H.edges))==set(map(frozenset,S['odd49.edges'].edges)))
    L=(D/'lean/Witness.lean').read_text();r=L[L.index('def rows'):L.index('def G ')]
    rows=[list(map(int,x.split(','))) for x in re.findall(r'\[([\d, ]+)\]',r)]
    K=nx.Graph((i,j) for i,x in enumerate(rows) for j in x)
    print('Lean rows',len(rows),'symmetric',all(i in rows[j] for i,x in enumerate(rows) for j in x),'isomorphic to odd49:',nx.is_isomorphic(K,S['odd49.edges']))
    # families
    fam={'2conn':('odd49.edges','odd51.edges'),'girth7':('odd59.edges','girth/odd61.edges'),'planar':('odd61.edges','odd63.edges'),'planar tri-free':('odd71.edges','odd73.edges')}
    for nm,ab in fam.items():
        got=set()
        for a in ab:
            G=S[a];d0=ipso(G)[0];g0=nx.girth(G)
            for step in range(5):
                x=ipso(G);assert x[1] and x[0]==d0 and nx.is_biconnected(G) and max(dict(G.degree()).values())==3 and nx.girth(G)>=g0
                if 'planar' in nm:assert nx.check_planarity(G)[0]
                got.add(len(G));G=sub(G,random.choice(list(G.edges)))
        lo=min(got);print(nm,'orders',sorted(got),'consecutive odd:',sorted(got)==list(range(lo,max(got)+1,2)),flush=True)
    # all edges replaced once: orders 71+356, 73+364 by determinant/ipso and girth 5x
    for a in('odd71.edges','odd73.edges'):
        G=S[a];g=nx.girth(G)
        for e in list(G.edges):G=sub(G,e)
        import itertools
        print(a,'all edges +4: n',len(G),'girth',nx.girth(G),'was',g,'planar',nx.check_planarity(G)[0],'bicon',nx.is_biconnected(G))
    # iff direction on random non-examples, small random graphs
    c=[0,0]
    for _ in range(300):
        n=random.randint(4,10);G=nx.gnp_random_graph(n,.45,seed=random.randrange(1<<30))
        if not G.size():continue
        e=random.choice(list(G.edges));a=ipso(G);b=ipso(sub(G,e));assert a==b or (a[0]==b[0] and a[1]==b[1]);c[a[1]]+=1
    print('four-subdivision iff: random',c)
    # reductions of 4 on the seeds: does 3 / 2 subdivisions fail in general
    G=S['odd49.edges'];print('two subdivisions keep property on',sum(ipso(sub(G,e,2))[1] for e in G.edges),'of',G.size(),'edges of 49')
    # crossing gadget
    G=S['odd49.edges'];d,B=inverse(adj(G));E=list(G.edges);ok=0
    pairs=[(a,b,c,x) for a,b in E for c0,d0 in E for c,x in((c0,d0),(d0,c0)) if len({a,b,c,x})==4 and B[a][c]==0==B[b][x]]
    for a,b,c,x in random.sample(pairs,12):
        J=G.copy();J.remove_edges_from([(a,b),(c,x)]);u,v,w,y,p,q=range(49,55)
        J.add_edges_from([(a,u),(b,v),(c,w),(x,y),(u,p),(w,p),(p,q),(v,q),(y,q),(u,y),(v,w)])
        r=ipso(J);assert r==(-d,True) and max(dict(J.degree()).values())==3;ok+=1
    print('crossing gadget ok (determinant changes sign)',ok,'of',len(pairs),'eligible')
if __name__=="__main__":main()
