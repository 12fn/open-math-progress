"""(a) Literal-axiom brute force: for random weights on small digraphs, does 'violates (5)' match 'some witness breaks axiom'?
   Uses the full axiom test (every arc, every rival) from my_digraphs, on my witness graphs, for weights that break
   exactly ONE condition at one depth. (b) replay of the authors' notebook stopping rule on the quotient."""
import random,itertools
import my_digraphs as g
import numpy as np
rng=random.Random(9)
def witness(kind,i,N,bi):
    E=[];n=[2]
    def new(): n[0]+=1; return n[0]-1
    def up(x):
        last=x
        for _ in range(i-2): c=new();E.append((c,last));last=c
        if i>=2:
            for _ in range(N): E.append((new(),last))
    if kind=='A': x=new();up(x)
    else:
        xs=[]
        for h in(0,1):
            z=new();q=new();E.extend([(z,h),(q,z)]); xs.append(q)
            if kind=='B':E.append((q,1-h))
            up(q)
        x=xs[0];E.extend([(0,1),(1,0)])
    adj=[0]*n[0]
    for u,v in E:
        adj[u]|=1<<v
        if bi: adj[v]|=1<<u
    return n[0],adj,x
L=16
def from_D(D,bl,al):
    b=[bl]
    for q in reversed(D): b.insert(0,b[0]+q)
    a=[al]
    for q in reversed(b): a.insert(0,a[0]+q)
    return [0]+a
miss=0;tot=0;sc_ok=0
for trial in range(300):
    i=rng.randint(1,6); D=[rng.choice([0,1,2]) for _ in range(L)]; D[0]=max(1,D[0])
    mode=rng.choice(['D','b','a'])
    if mode=='D': D[i-1]=0 if i==1 else -1; w=from_D(D,rng.randint(0,2),rng.randint(0,3)); kind='C'; bi=rng.random()<.5
    if mode=='b': w=from_D([1]+[0]*(L-1),-1,30); kind='B'; bi=rng.random()<.5     # convex, but increasing from depth 2
    if mode=='a': w=from_D([1]+D[1:i],0,-1); kind='A'; bi=False                          # satisfies b,D conditions; tail -1 starts at depth <= i+2, inside the probed depths
    a=g.seq(w); tot+=1; found=False
    for ii in ([i] if mode=='D' else range(1,12)):
        for N in (0,3,40) if ii==1 or mode=='D' else (3,40,300):
            n,adj,x=witness(kind,ii,N,bi)
            if g.ok(n,adj,a,only=(x,0)): found=True;break
        if found: break
    if not found: miss+=1;print('no witness',mode,i,w)
print('one-condition violations',tot,'not broken by a witness (should be 0)',miss)
# in the same 'a' failure, SC graphs must be fine: random SC digraphs with negative tail
bad=0;c=0
while c<1500:
    n=rng.randint(3,7);p=rng.choice([.25,.4,.6])
    adj=[sum(1<<j for j in range(n) if j!=i and rng.random()<p) for i in range(n)]
    Dm=g.dist(n,adj)
    if any(z>=g.INF for r in Dm for z in r): continue
    c+=1; w=from_D([rng.choice([1,2])]+[rng.choice([0,0,1]) for _ in range(9)],0,-rng.randint(1,99))
    bad+=g.ok(n,adj,g.seq(w),Dm) is not None
print('strongly connected, negative weights: failures',bad,'of',c)
def B(k,s,post):
    M=np.zeros((7,7))
    for i,j,c in((0,3,1),(0,4,k),(3,0,1),(3,2,1),(2,3,1),(2,1,1),(2,6,k),(1,2,1),(1,5,s),(5,1,1),(4,0,1),(4,4,k-1),(6,2,1),(6,6,k-1)): M[i,j]=c
    if post: M[0,1]=M[1,0]=1
    return M
def nb(k,s,post,tol=1e-9):
    M=B(k,s,post)+np.eye(7);v=np.ones(7);it=0
    while True:
        o=v;v=M@o;v/=v.max();it+=1
        if np.abs(v-o).max()<tol: return v/v[0],it
for q in((31,786),(61,3241),(69,4184),(78,5391),(84,6282),(32,840)):
    v,it=nb(*q,0); e,_=nb(*q,0,1e-15)
    print(q,'notebook stop x1/x0=%.9f'%v[1],'iters',it,'| tighter tol %.9f'%e[1])
