"""Raw BFS from the definition. Vertices 0..2n-1; gene i = {2i,2i+1} (matching I);
reference B joins 2i+1 to 2i+2 mod 2n. Move: remove r<=k adjacency edges, rematch their 2r ends.
Prints H_k^h(n,d). No formula used."""
import sys
from itertools import combinations
def matchings(v):
    if not v: yield (); return
    a=v[0]
    for i in range(1,len(v)):
        for r in matchings(v[1:i]+v[i+1:]): yield ((a,v[i]),)+r
def table(n,k):
    B=[0]*(2*n)
    for i in range(n):
        a,b=2*i+1,(2*i+2)%(2*n); B[a]=b;B[b]=a
    B=tuple(B); dist={B:0}; cur=[B]; d=0
    r=min(k,n)
    tmpl=list(matchings(tuple(range(2*r))))
    while cur:
        nx=[]; d+=1
        for g in cur:
            E=[(i,g[i]) for i in range(2*n) if i<g[i]]
            for S in combinations(E,r):         # rematching exactly r edges, allowed to restore some, = at most k
                v=[x for e in S for x in e]
                for t in tmpl:
                    h=list(g)
                    for a,b in t: h[v[a]]=v[b];h[v[b]]=v[a]
                    h=tuple(h)
                    if h not in dist: dist[h]=d; nx.append(h)
        cur=nx
    H=[[0]*n for _ in range(n+1)]
    for g,dd in dist.items():
        seen=[0]*(2*n);c=0
        for s in range(2*n):
            if not seen[s]:
                c+=1;x=s
                while not seen[x]: seen[x]=1;y=x^1;seen[y]=1;x=g[y]
        H[c][dd]+=1
    return H
if __name__=="__main__":
    N=int(sys.argv[1])
    for n in range(1,N+1):
        for k in range(2,n+3):
            if n>=6 and k>3 and k<n: continue
            for h,row in enumerate(table(n,k)):
                if h: print(n,k,h,*row,flush=True)
