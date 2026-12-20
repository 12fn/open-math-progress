"""Brute-force test of proof.md eqs (1), (2), (3) on random trees, by literal
L(L(T)) + BFS in pure Python (no shared code with the sweep)."""
import random, itertools
from math import comb
from collections import deque
def W(adj):
    n=len(adj); tot=0
    for s in range(n):
        d=[-1]*n; d[s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for v in adj[u]:
                if d[v]<0: d[v]=d[u]+1; q.append(v)
        assert min(d)>=0; tot+=sum(d)
    return tot//2
def line(adj):
    E=[(u,v) for u in range(len(adj)) for v in adj[u] if u<v]; idx={e:i for i,e in enumerate(E)}
    L=[[] for _ in E]
    for u in range(len(adj)):
        inc=[idx[(min(u,v),max(u,v))] for v in adj[u]]
        for a,b in itertools.combinations(inc,2): L[a].append(b); L[b].append(a)
    return L
def dist_all(adj):
    n=len(adj); D=[]
    for s in range(n):
        d=[-1]*n; d[s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for v in adj[u]:
                if d[v]<0: d[v]=d[u]+1; q.append(v)
        D.append(d)
    return D
def F1(adj):
    n=len(adj); D=dist_all(adj); deg=[len(a) for a in adj]
    r=[comb(d-1,2) for d in deg]; R=sum(r)
    tau=[sum(row) for row in D]
    B=sum(r[u]*r[v]*D[u][v] for u in range(n) for v in range(n))
    assert B%2==0
    return sum(r[v]*tau[v] for v in range(n)) + B//2 + R*(R-1) - (n-1)**2
def eq2(adj):
    n=len(adj); D=dist_all(adj); deg=[len(a) for a in adj]
    q=[comb(d,2) for d in deg]; r=[comb(d-1,2) for d in deg]
    Q=sum(q); R=sum(r)
    B=sum(q[u]*q[v]*D[u][v] for u in range(n) for v in range(n))
    return (B+2*R*Q)  # should equal 2 W(L2)
random.seed(12345)
bad=0; cnt=0
for trial in range(400):
    n=random.randint(3,16)
    # random tree: prufer-ish / random attach, sometimes high degree
    adj=[[] for _ in range(n)]
    for v in range(1,n):
        u=random.randrange(v) if random.random()<0.6 else random.randrange(min(v,2))
        adj[u].append(v); adj[v].append(u)
    L2=line(line(adj))
    w2=W(L2); w=W(adj)
    if 2*w2!=eq2(adj) or w2-w!=F1(adj): bad+=1; print("FAIL",adj)
    cnt+=1
print("eq(1),(2) random trees:",cnt,"tested,",bad,"failures")
# eq (3): random quipu-like trees with several cords per site
def F3check(trial):
    nsites=random.randint(2,6); a=nsites-1
    sites=[random.randint(0,nsites-1) for _ in range(random.randint(1,5))]
    Ls=[random.randint(1,4) for _ in sites]
    adj=[[] for _ in range(nsites)]
    def add(u,v): adj[u].append(v); adj[v].append(u)
    for i in range(nsites-1): add(i,i+1)
    for s,l in zip(sites,Ls):
        prev=s
        for _ in range(l):
            adj.append([]); add(prev,len(adj)-1); prev=len(adj)-1
    deg=[len(x) for x in adj]; r=[comb(d-1,2) for d in deg]; R=sum(r)
    tP=[sum(abs(u-v) for v in range(nsites)) for u in range(nsites)]
    c=sum(r[u]*tP[u] for u in range(nsites))+sum(r[u]*r[v]*(v-u) for u in range(nsites) for v in range(u+1,nsites))+R*(R-1)
    w=[sum(r[u]*abs(u-s) for u in range(nsites)) for s in sites]
    F=c+sum(wj*l+R*comb(l+1,2) for wj,l in zip(w,Ls))-(a+sum(Ls))**2
    return F==W(line(line(adj)))-W(adj)
ok=sum(F3check(i) for i in range(300))
print("eq(3) random path-base quipu-like trees: 300 tested,",300-ok,"failures")
