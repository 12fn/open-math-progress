# Opus audit: enumerate all chemical trees (max deg 4) up to N by leaf-adding + canonical forms; own code.
import sys, collections, pickle
N=int(sys.argv[1])
def canon(adj):
    n=len(adj)
    # find centers
    deg=[len(a) for a in adj]; leaves=[i for i in range(n) if deg[i]<=1]; rem=n; removed=[False]*n
    while rem>2:
        new=[]
        for l in leaves:
            removed[l]=True; rem-=1
            for x in adj[l]:
                if not removed[x]:
                    deg[x]-=1
                    if deg[x]==1: new.append(x)
        leaves=new
    centers=[i for i in range(n) if not removed[i]]
    def enc(v,par):
        return '('+''.join(sorted(enc(c,v) for c in adj[v] if c!=par))+')'
    if len(centers)==1: return enc(centers[0],-1)
    a,b=centers; ea=enc(a,b); eb=enc(b,a); return 'E'+min(ea+eb,eb+ea)
trees={2:{canon([[1],[0]]):[(0,1)]}}
for n in range(3,N+1):
    cur={}
    for edges in trees[n-1].values():
        adj=[[] for _ in range(n-1)]
        for x,y in edges: adj[x].append(y); adj[y].append(x)
        for v in range(n-1):
            if len(adj[v])<4:
                e2=edges+[(v,n-1)]
                a2=[list(a) for a in adj]+[[v]]; a2[v].append(n-1)
                c=canon(a2)
                if c not in cur: cur[c]=e2
    trees[n]=cur
    print(n,len(cur),flush=True)
# store edge-type profiles per n
prof={}
for n in range(10,N+1):
    P=collections.Counter()
    for edges in trees[n].values():
        d=collections.Counter()
        for x,y in edges: d[x]+=1; d[y]+=1
        if max(d.values())<=2: continue  # path
        P[tuple(sorted(collections.Counter(d[x]*d[y] for x,y in edges).items()))]+=1
    prof[n]=P
pickle.dump(prof,open('profiles.pkl','wb'))
