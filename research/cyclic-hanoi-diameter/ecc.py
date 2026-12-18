# For every target t: in-eccentricity, and which perfect sources attain it. Uses reverse BFS.
import sys, collections
import numpy as np
p=4; n=int(sys.argv[1]); N=p**n
def moves(x):
    ds=[(x//p**i)%p for i in range(n)]
    top=[n]*p
    for i,c in enumerate(ds):
        if top[c]==n: top[c]=i
    out=[]
    for c in range(p):
        i=top[c]
        if i==n: continue
        j=(c+1)%p
        if top[j]<i: continue
        out.append(x+(j-c)*p**i)
    return out
succ=[moves(x) for x in range(N)]
pred=[[] for _ in range(N)]
for x in range(N):
    for y in succ[x]: pred[y].append(x)
def bfs(src,adj):
    d=[-1]*N; d[src]=0; q=collections.deque([src])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if d[y]<0: d[y]=d[x]+1; q.append(y)
    return d
def w(x): return ''.join(str((x//p**i)%p) for i in range(n-1,-1,-1))
perf=[sum(c*p**i for i in range(n)) for c in range(p)]
bad=0; stats=collections.Counter()
for t in range(N//p):   # largest disk of t on peg 0
    d=bfs(t,pred)       # d[s] = dist s->t
    e=max(d); pe=[d[x] for x in perf]
    which=tuple(c for c in range(p) if pe[c]==e)
    stats[which]+=1
    if not which:
        bad+=1
        if bad<=20: print("BAD t=",w(t),"ecc",e,"perfect dists",pe,"argmax e.g.",[w(s) for s in range(N) if d[s]==e][:5])
print("n",n,"targets with largest on 0:",N//p,"bad:",bad,"argmax-perfect pattern counts:",dict(stats))
