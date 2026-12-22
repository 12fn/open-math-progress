from itertools import combinations
import sympy as s, networkx as nx,sys
from functools import lru_cache
from pathlib import Path

def split(n,word):
    A=s.zeros(n)
    for (i,j),c in zip(((i,j) for i in range(n) for j in range(i)),word):
        A[i,j]=A[j,i]=int(c)-1
    B=A.inv()
    assert all(x==0 for x in B.diagonal())
    G=nx.from_numpy_array(__import__('numpy').array(A,dtype=int))
    if not nx.is_connected(G):return
    opts={}
    for v in G:
        @lru_cache(None)
        def plans(T,k):
            if k==1:
                if len(T)==1:return [(frozenset(),T[0])]
                if sum(A[v,i]*A[v,j]*B[i,j] for i,j in combinations(T,2)):return []
                return [(frozenset(T)-a,t) for a,t in plans(T,2)]
            out=[]
            for r in range(len(T)-k+1):
                for b in combinations(T[1:],r):
                    S=(T[0],)+b
                    for a,t in plans(S,1):
                        for c,u in plans(tuple(i for i in T if i not in S),k-1):
                            out.append((a|c,(t,u) if k==2 else (t,*u)))
            return out
        opts[v]={}
        for a,t in plans(tuple(G[v]),min(3,G.degree(v))):
            opts[v][a]=opts[v][frozenset(G[v])-a]=t
        if not opts[v]:return
    def solve(p,m):
        if len(p)==n:return p
        def cost(v,t):return sum(((u in t)^(v in p[u]))!=(A[u,v]<0) for u in G[v] if u in p)
        v=min((v for v in G if v not in p),key=lambda v:(len(opts[v])/(4**len(set(G[v])&p.keys()))))
        for a in opts[v]:
            if not p and min(G[v]) in a:continue
            w=cost(v,a)
            if w<=m:
                y=solve({**p,v:a},m-w)
                if y:return y
    for m in range(9):
        p=solve({},m)
        if p:break
    if not p:return
    H=nx.empty_graph(n);port={}
    def walk(root,t):
        if isinstance(t,int):port[v,t]=root
        else:
            a=len(H);nx.add_path(H,[root,a,a+1])
            for i in t:walk(a+1,i)
    for v in G:
        for t in opts[v][p[v]]:walk(v,t)
    for u,v in G.edges:
        if ((u in p[v])^(v in p[u]))!=(A[u,v]<0):
            nx.add_path(H,[port[u,v],len(H),len(H)+1,port[v,u]])
        else:H.add_edge(port[u,v],port[v,u])
    save(H,word)
def save(H,word):
    print(len(H),word,flush=True)
