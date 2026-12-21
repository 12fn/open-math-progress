import itertools,sys
sys.path.insert(0,'.')
from cover_sat import residual, check_graph, solve
L=[list(map(int,l.split())) for l in open('../base/cert/34.txt')]
n=L[0][0]; E=L[1:1+3*n//2]; B=L[1+3*n//2:]
adj=[[] for _ in range(n)]
for a,b in E: adj[a].append(b); adj[b].append(a)
check_graph(adj)
# girth exactly
import collections
def girth(adj):
    best=99
    for s in range(len(adj)):
        dist={s:0};par={s:-1};q=collections.deque([s])
        while q:
            u=q.popleft()
            for w in adj[u]:
                if w not in dist: dist[w]=dist[u]+1;par[w]=u;q.append(w)
                elif par[u]!=w: best=min(best,dist[u]+dist[w]+1)
    return best
print('n',n,'edges',len(E),'blocks',len(B),'girth',girth(adj))
H=residual(adj)
cov=collections.Counter()
for bl in B:
    assert len(set(bl))==4
    for a,b in itertools.combinations(bl,2):
        assert b in H[a], (bl,a,b)
        cov[frozenset((a,b))]+=1
need={frozenset((a,b)) for a in range(n) for b in H[a]}
assert set(cov)==need and all(v==1 for v in cov.values())
# full design check: closed nbhds + blocks form 2-(n,4,1)
allb=[tuple(sorted([v]+adj[v])) for v in range(n)]+[tuple(sorted(b)) for b in B]
c2=collections.Counter(p for b in allb for p in itertools.combinations(b,2))
assert len(c2)==n*(n-1)//2, len(c2)
print('pair multiplicities',collections.Counter(c2.values()))
print('34 certificate OK')
import sys as _s
if len(_s.argv)>1:
  sat,nb,dt,info=solve(adj)
  print('own SAT on 34 graph: sat',sat,'k4s',nb,'sec',round(dt,2))
