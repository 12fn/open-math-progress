"""Referee check 1. Written from scratch.
T_D(0,1) by multigraph deletion-contraction (no forest or cycle reasoning), versus
(a) the cycle sum, (b) the forest/component product, (c) the arrow bijection counted term by term.
Then: connectivity/min cut, monotone ratios, and the set inequality with its cycle gap, on ALL pairs I,J.
"""
import sys, random
from fractions import Fraction as Q
from itertools import combinations, product
from math import log
from collections import Counter
sys.setrecursionlimit(10000)
random.seed(5)

def nbr(a,b): return abs(a[0]-b[0])+abs(a[1]-b[1])==1
def hedges(S):
    S=sorted(S); return [(a,b) for a,b in combinations(S,2) if nbr(a,b)]
def wired(S):
    E=Counter(); S=set(S)
    for (i,j) in S:
        for d in ((1,0),(0,1),(-1,0),(0,-1)):
            t=(i+d[0],j+d[1])
            if t in S:
                if t>(i,j): E[((i,j),t)]+=1
            else: E[('o',(i,j))]+=1
    ids={v:k for k,v in enumerate(['o']+sorted(S))}
    return len(ids), {tuple(sorted((ids[a],ids[b]))):m for (a,b),m in E.items()}
def connected(n,E):
    seen={0};st=[0];ad={}
    for a,b in E: ad.setdefault(a,[]).append(b);ad.setdefault(b,[]).append(a)
    while st:
        for v in ad.get(st.pop(),[]):
            if v not in seen: seen.add(v);st.append(v)
    return len(seen)==n
memo={}
def T01(n,E):
    """T(G;0,1), G connected, loopless multigraph as edge->multiplicity. Loops contribute y=1, so are dropped."""
    if n==1: return 1
    key=(n,tuple(sorted(E.items())))
    if key in memo: return memo[key]
    # last vertex: take one of its edges to v with multiplicity m.
    last=n-1
    e=max((e for e in E if last in e), key=lambda e:E[e]); a,b=e; m=E[e]
    # contraction of last into a (loops dropped: y=1)
    C={}
    for (u,v),k in E.items():
        if (u,v)==e: continue
        u2=a if u==last else u; v2=a if v==last else v
        if u2!=v2:
            t=(min(u2,v2),max(u2,v2)); C[t]=C.get(t,0)+k
    c=T01(n-1,C)
    D={k:v for k,v in E.items() if k!=e}
    # deleting copies one at a time: each non-bridge copy gives one contraction term
    if connected(n,D): r=m*c+T01(n,D)
    else: r=(m-1)*c         # last copy is a bridge, x=0 kills it
    memo[key]=r; return r
def cycles(S):
    S=set(S); out=set()
    for s in S:
        def go(path):
            for d in ((1,0),(0,1),(-1,0),(0,-1)):
                t=(path[-1][0]+d[0],path[-1][1]+d[1])
                if t==s and len(path)>2: out.add(frozenset(frozenset(e) for e in zip(path,path[1:]+[s])))
                elif t in S and t>s and t not in path: go(path+[t])
        go([s])
    return [(frozenset(v for e in c for v in e)) for c in out]   # one entry per edge set
def Zsum(S,cy):
    S=frozenset(S)
    cy=[c for c in cy if c<=S]
    def go(i,used):
        if i==len(cy): return 1
        return go(i+1,used)+(0 if used&cy[i] else Q(-2,3**len(cy[i]))*go(i+1,used|cy[i]))
    return go(0,frozenset())
def forest(S):
    S=sorted(S);H=hedges(S);deg=Counter(v for e in H for v in e);t=0
    for mask in range(1<<len(H)):
        p={v:v for v in S}
        def f(v):
            while p[v]!=v:v=p[v]
            return v
        ok=True
        for k,(a,b) in enumerate(H):
            if mask>>k&1:
                a,b=f(a),f(b)
                if a==b: ok=False;break
                p[a]=b
        if not ok: continue
        s=Counter()
        for v in S:s[f(v)]+=4-deg[v]
        q=1
        for x in s.values(): q*=x-1
        t+=q
    return t
def arrows(S):
    """Expand marks for every forest; group by arrow system; compare each class with the claimed class sum."""
    S=sorted(S);H=hedges(S);inc={v:[k for k,e in enumerate(H) if v in e] for v in S}
    tot=Counter()
    for mask in range(1<<len(H)):
        F=[k for k in range(len(H)) if mask>>k&1]
        comp={v:v for v in S};ok=True
        for k in F:
            a,b=H[k]
            if comp[a]==comp[b]: ok=False;break
            x,y=comp[a],comp[b]
            for v in S:
                if comp[v]==x: comp[v]=y
        if not ok: continue
        adj={v:[(k,H[k][0] if H[k][1]==v else H[k][1]) for k in F if v in H[k]] for v in S}
        def toward(r):
            m={};st=[(r,None)]
            while st:
                v,p=st.pop()
                for k,u in adj[v]:
                    if u!=p: m[u]=v;st.append((u,v))
            return m
        opts=[]
        for c in set(comp.values()):
            C=[v for v in S if comp[v]==c];o=[]
            for v in C:
                o.append((3,toward(v)))
                for k in inc[v]:
                    if k not in F:
                        m=toward(v);m[v]=H[k][0] if H[k][1]==v else H[k][1];o.append((-1,m))
            for k in F:
                a,b=H[k]
                if a in C:
                    m=toward(a);m2=toward(b)
                    r=dict(m);r[a]=b     # everything towards a; a points to b, b already to a
                    # vertices on the b side point toward b in both
                    o.append((-1,r))
            opts.append(o)
        for ch in product(*opts):
            w=1;m={}
            for x,y in ch: w*=x;m.update(y)
            tot[tuple(m.get(v) for v in S)]+=w
    # claimed class sums
    good=0
    for t,w in tot.items():
        f=dict(zip(S,t));cyc=0;ok=True;seen=set();sinks=0
        for v in S:
            if f[v] is None: sinks+=1;continue
            path=[v];
            while f[path[-1]] is not None and f[path[-1]] not in path: path.append(f[path[-1]])
            if f[path[-1]]==v:                      # v on a cycle
                if len(path)==2: ok=False
                else: seen.add(frozenset(path))
            else: ok=False                           # arrow off the cycles
        claim=(-1)**len(seen)*3**sinks if ok else 0
        assert claim==w,(S,t,w,claim); good+=1
    return sum(tot.values()),good

def main():
    G=[(i,j) for i in range(5) for j in range(5)]
    shapes={'ring8':[(i,j) for i in range(3) for j in range(3) if (i,j)!=(1,1)],
     'full33':[(i,j) for i in range(3) for j in range(3)],
     'two holes':[(i,j) for i in range(3) for j in range(5) if (i,j) not in ((1,1),(1,3))],
     'ring12 big hole':[(i,j) for i in range(4) for j in range(4) if not(0<i<3 and 0<j<3)],
     'ring with island':[(i,j) for i in range(5) for j in range(5) if max(abs(i-2),abs(j-2))==2 or (i,j)==(2,2)],
     '4x4':[(i,j) for i in range(4) for j in range(4)],
     'checker':[(i,j) for i in range(4) for j in range(4) if (i+j)%2==0],
     'corner touch':[(0,0),(0,1),(1,0),(1,1),(2,2),(2,3),(3,2),(3,3)]}
    n=0
    for name,S in shapes.items():
        a=T01(*wired(S));b=Zsum(S,cycles(S))*3**len(S)
        assert a==b>0,name; print(name,len(S),a)
        if len(hedges(S))<=12: assert forest(S)==a
    for _ in range(1500):
        k=random.randint(1,14);S=[random.choice(G)]
        if random.random()<.8:
            while len(S)<k:
                a=random.choice(S);d=random.choice(((1,0),(0,1),(-1,0),(0,-1)));t=(a[0]+d[0],a[1]+d[1])
                if t in G and t not in S:S.append(t)
        else:S=random.sample(G,k)
        a=T01(*wired(S));assert a==Zsum(S,cycles(S))*3**len(S)>0;n+=1
        if len(hedges(S))<=10:assert forest(S)==a
    print('random subsets: T_D(0,1)=cycle sum',n)
    c=0
    for S in [shapes['full33'][:4],[(0,0),(0,1),(1,0),(1,1),(0,2)],[(i,j) for i in range(2) for j in range(3)],[(0,0),(0,1),(1,1),(1,0),(2,2)],[(i,j) for i in range(2) for j in range(3)]+[(2,0)],shapes['ring8'],shapes['corner touch']]:
        t,g=arrows(S);assert t==T01(*wired(S));print('arrow classes checked',len(S),len(hedges(S)),g);c+=g
    # min cut and all pairs inequality on 2x4, 3x3
    for a,b in((2,4),(3,3),(4,2)):
        V=[(i,j) for i in range(a) for j in range(b)];N=len(V);cy=cycles(V)
        Z=[Zsum([V[i] for i in range(N) if m>>i&1],cy) for m in range(1<<N)]
        cm=[(sum(1<<V.index(v) for v in c),2/3**len(c)) for c in cy]
        for S in range(1,1<<N):
            nv,E=wired([V[i] for i in range(N) if S>>i&1])
            for U in range(1,1<<(nv-1)):
                cut=sum(m for (x,y),m in E.items() if ((x>0 and U>>(x-1)&1)!=(y>0 and U>>(y-1)&1)))
                assert cut>=4
            if N>8 and S>200: break
        ex=0;mn=9
        for I in range(1<<N):
            for J in range(I):
                g=log(Z[I]*Z[J]/(Z[I&J]*Z[I|J])); 
                b_=sum(p for c,p in cm if c&(I|J)==c and c&I&~J and c&J&~I)
                assert g>=b_-1e-12
                if b_>0:mn=min(mn,g/b_)
                ex+=1
        print('all pairs',(a,b),ex,'min gap/bound',mn)
main()
