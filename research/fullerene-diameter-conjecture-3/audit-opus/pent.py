import itertools, numpy as np
from collections import deque
import indep
for (i,j) in [(1,2),(2,4),(3,6),(2,6)]:
    N,P,adj = indep.build(i,j)
    corners={int(np.argmin(np.linalg.norm(P-c,axis=1))) for c in indep.ICO}
    tris=sorted({tuple(sorted((u,v,w))) for u in range(len(P)) for v in adj[u] for w in adj[u]&adj[v]})
    e2t={}
    for k,t in enumerate(tris):
        for e in itertools.combinations(t,2): e2t.setdefault(e,[]).append(k)
    nb=[[] for _ in tris]
    for a,b in e2t.values(): nb[a].append(b); nb[b].append(a)
    pen=[k for k,t in enumerate(tris) if corners & set(t)]
    def bfs(s):
        d=[-1]*len(tris); d[s]=0; q=deque([s])
        while q:
            x=q.popleft()
            for y in nb[x]:
                if d[y]<0: d[y]=d[x]+1; q.append(y)
        return d
    E=max(max(bfs(s)) for s in pen); Pp=max(max(bfs(s)[t] for t in pen) for s in pen)
    D=max(max(bfs(s)) for s in range(len(tris)))
    print((i,j),"P",Pp,"E",E,"D",D, "formula", max(6*i+4*j,2*i+6*j)-1+(j==2*i))
