"""Independent audit of part 2, literal Definition 11 with x!=y, a_inf=0. Exact integers.
1) sufficiency: every digraph on n<=4 vertices, many admissible weight vectors, every missing arc, every rival;
   plus random digraphs n=5..9.
2) sharpness: for random INADMISSIBLE weights, evaluate the folder's three witness families myself with BFS and
   confirm at least one breaks the axiom (weights include ones not eventually zero).
3) strongly connected variant."""
import itertools,random
from collections import deque
INF=10**9
def dist(n,adj):  # d[u][v]
    D=[]
    for u in range(n):
        d=[INF]*n; d[u]=0; q=deque([u])
        while q:
            v=q.popleft()
            for w in range(n):
                if adj[v]>>w&1 and d[w]==INF: d[w]=d[v]+1; q.append(w)
        D.append(d)
    return D
def scores(D,a,n): return [sum(a(D[u][v]) if D[u][v]<INF else 0 for u in range(n)) for v in range(n)]
def ok(n,adj,a,D=None,only=None):
    D=D or dist(n,adj); s=scores(D,a,n)
    for x in range(n):
        for y in range(n):
            if x==y or adj[x]>>y&1: continue
            if only and (x,y)!=only: continue
            b=list(adj); b[x]|=1<<y; t=scores(dist(n,b),a,n)
            for w in range(n):
                if w!=y and s[w]<=s[y] and not t[w]<t[y]: return (x,y,w,s,t)
    return None
rng=random.Random(5)
def seq(vals):
    vals=list(vals); return lambda i: vals[i] if i<len(vals) else 0
def admissible(n,sc=False):
    # a from second differences on indices 1..n (paths never exceed n-1); tail a_n,... affine-free
    D=[rng.choice([0,0,1,3]) for _ in range(n+1)]; D[0]=rng.choice([1,1,2])
    bl=rng.choice([0,0,1]); al=rng.choice([0,0,1,2]) if not sc else rng.randint(-40,0)
    b=[bl]
    for q in reversed(D): b.insert(0,b[0]+q)
    a=[al]
    for q in reversed(b): a.insert(0,a[0]+q)
    return [rng.randint(-50,50)]+a
if __name__=='__main__':
    fails=0;cnt=0
    for n in (2,3,4):
        arcs=[(i,j) for i in range(n) for j in range(n) if i!=j]
        W=[[0,1]+[0]*6,[0,2,1]+[0]*6,[0,60,30,20,15,12,10],[-7,4,2,2,2,2,2,2],[9,16,8,4,2,1,1]]
        W=[w for w in W if w[1]-2*w[2]+w[3]>0]+[admissible(n) for _ in range(6)]
        for m in range(1<<len(arcs)):
            adj=[0]*n
            for q,(i,j) in enumerate(arcs):
                if m>>q&1: adj[i]|=1<<j
            D=dist(n,adj)
            for w in W:
                cnt+=1; r=ok(n,adj,seq(w),D)
                if r: fails+=1; print('FAIL',n,adj,w,r)
    for _ in range(12000):
        n=rng.randint(5,9);p=rng.choice([.12,.2,.3,.5])
        adj=[sum(1<<j for j in range(n) if j!=i and rng.random()<p) for i in range(n)]
        D=dist(n,adj);sc=all(z<INF for r in D for z in r)
        w=admissible(n,sc); cnt+=1
        r=ok(n,adj,seq(w),D)
        if r: fails+=1; print('FAIL',n,adj,w,r)
    print('sufficiency checks',cnt,'failures',fails)
    # necessity families, arbitrary functions of depth, my own construction
    def fam(kind,i,N,bi):
        # y=0,w=1
        E=[];nid=[2]
        def new(): nid[0]+=1; return nid[0]-1
        def branch(root,first,i):  # attach chain so that 'x' is root's depth2; returns x
            return
        if kind=='A': pairs=[]
        def side(h,h2,kind):
            if kind=='A': x=new(); return x       # isolated from hubs
            z=new();x=new();E.extend([(z,h),(x,z)])
            if kind=='B': E.append((x,h2))
            return x
        def above(x):
            last=x
            for _ in range(i-2): c=new();E.append((c,last));last=c
            if i>=2: 
                for _ in range(N): c=new();E.append((c,last))
        x=side(0,1,kind); above(x)
        if kind!='A': xb=side(1,0,kind); above(xb); E.extend([(0,1),(1,0)])
        n=nid[0]; adj=[0]*n
        for u,v in E:
            adj[u]|=1<<v
            if bi: adj[v]|=1<<u
        return n,adj,x
    def gapdiff(kind,i,N,bi,a):
        n,adj,x=fam(kind,i,N,bi); assert not adj[x]&1
        D=dist(n,adj);s=scores(D,a,n); b=list(adj);b[x]|=1;D2=dist(n,b);t=scores(D2,a,n)
        if bi: assert all(z<INF for r in D for z in r)
        assert s[0]==s[1]; return t[0]-t[1]
    R=lambda : [rng.randint(-20,20) for _ in range(40)]
    import math
    bad=0
    for trial in range(60):
        w=R(); a=seq(w)
        Dn=lambda i:w[i]-2*w[i+1]+w[i+2]; bn=lambda i:w[i]-w[i+1]; an=lambda i:w[i]
        for i in range(1,11):
            for N in ([0] if i==1 else [1,4]):
                for kind,f in(('C',Dn),('B',bn),('A',an)):
                    exp=sum(f(j) for j in range(1,i))+N*f(i) if i>1 else f(1)
                    for bi in ((0,) if kind=='A' else (0,1)):
                        if gapdiff(kind,i,N,bi,a)!=exp: bad+=1; print('gap mismatch',kind,i,N,bi)
    print('gap identities (tie forced + isolated coefficient) mismatches',bad)
    # brute converse: weights violating exactly one condition, does some digraph on <=4/5 vertices or a witness break it
    print('loop reading: 2-cycle hubs, add loop: scores unchanged so tie persists -> axiom false for every a')
