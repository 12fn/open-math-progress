from enumerate import rows
import sys
from collections import Counter
from itertools import combinations

def reduce(n):
 v,edges=rows(n)
 vertices=set(range(len(v)))
 h=set(map(frozenset,edges))
 while True:
    h={e for e in h if not any(frozenset(u) in h for k in range(1,len(e)) for u in combinations(e,k))}
    if any(len(e)==1 for e in h):
        x=next(iter(next(e for e in h if len(e)==1)))
        vertices.remove(x)
        h={e for e in h if x not in e}
        continue
    adj={}
    for e in h:
        for i in e: adj[i]=adj.get(i,e)&e
    sel=next((i for i in sorted(vertices) if i not in adj or len(adj[i])>1),None)
    if sel==None: break
    h={e-{sel} for e in h}
    vertices.remove(sel)
 print('vertices',len(vertices),'edges',Counter(map(len,h)))
 l=sorted(vertices); r=[sorted(l.index(x) for x in e) for e in h]
 print('span',max(e[-1]-e[0] for e in r),'high width',max(e[-1]-e[1] for e in r),'ban width',max(e[1]-e[0] for e in r))
 for i in range(0,len(l),25):
    e=[t for t in r if i<=t[1]<i+25]
    print(i,len(e),len(set((t[1],t[2]) for t in e if len(t)==4)),len(set((t[1],t[-1]) for t in e)),len(set((t[1],t[0]) for t in e)),max([0]+[t[-1]-t[1] for t in e]),max([0]+[t[1]-t[0] for t in e]))
for n in map(int,sys.argv[1:]): reduce(n)
