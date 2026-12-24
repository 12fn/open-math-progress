# Referee's tests on 147 trees: all pairs are compared on the full distance matrix.
import heapq, random, math, sys, time
from tree import *
random.seed(7)
def path(n): return [0]+list(range(n-1))
def star(n): return [0]*n
def broom(n,k): return [0]+list(range(k-1))+[k-1]*(n-k)
def spider(L): 
    p=[0]
    for l in L:
        prev=0
        for _ in range(l): p.append(prev); prev=len(p)-1
    return p
def cbt(d): return [0]+[(i-1)//2 for i in range(1,2**d-1)]
def comb(teeth):
    m=len(teeth); p=[0]+list(range(m-1))
    for x,t in enumerate(teeth):
        prev=x
        for _ in range(t): p.append(prev); prev=len(p)-1
    return p
def rrt(n): return [0]+[random.randrange(i) for i in range(1,n)]
def deep(n,w): return [0]+[random.randrange(max(0,i-w),i) for i in range(1,n)]
def huge(n,k): return [0]*k+[random.randrange(1,i) for i in range(k,n)]
def prufer(n):   # uniform random labelled tree from a Pruefer word, renumbered from vertex 0
    if n==2: return [0,0]
    w=[random.randrange(n) for _ in range(n-2)]; deg=[1]*n; g=[[] for _ in range(n)]
    for x in w: deg[x]+=1
    q=[v for v in range(n) if deg[v]==1]; heapq.heapify(q)
    for x in w:
        v=heapq.heappop(q); g[v].append(x); g[x].append(v); deg[x]-=1
        if deg[x]==1: heapq.heappush(q,x)
    u,v=heapq.heappop(q),heapq.heappop(q); g[u].append(v); g[v].append(u)
    o=[0]; up={0:0}
    for x in o:
        for y in g[x]:
            if y not in up: up[y]=x; o.append(y)
    ix={v:i for i,v in enumerate(o)}
    return [ix[up[v]] for v in o]
def rec(depth,k):  # recursively nested combs of incomparable legs
    p=[0]
    def grow(at,d):
        if d==0: return
        prev=at
        for i in range(k[d-1]):
            p.append(prev); prev=len(p)-1; grow(prev,d-1)
    grow(0,depth); return p
T=[("path",path(3000)),("star",star(3000)),("broom",broom(3000,1500)),("spider distinct",spider(range(1,75))),("spider eq",spider([50]*60)),
("cbt",cbt(11)),("caterpillar",comb([1]*1500)),("cat random",comb([random.randint(0,3) for _ in range(1200)])),
("comb inc",comb(range(75))),("comb rand",comb([random.randint(0,90) for _ in range(70)])),("comb 2 one tail",comb([0]*10+[2500]+[1]*100)),
("strict comb 33x128",comb([128]*33)),("strict comb 34 distinct",comb([128+i for i in range(34)])),("strict comb 70x130+",comb([random.randint(128,200) for _ in range(66)])),
("sparse comb",comb([random.randint(256,300) if random.random()<.62 else 0 for _ in range(65)])),
("rrt",rrt(4000)),("deep5",deep(4000,5)),("deep50",deep(4000,50)),("huge",huge(4000,1500)),("prufer",prufer(4000)),("rec",rec(3,(12,14,15))),("rec2",rec(2,(60,60)))]
for _ in range(25): T+= [("rrt",rrt(random.randint(2,1500))),("deep",deep(random.randint(2,1500),random.choice([1,2,3,8,30]))),("prufer",prufer(random.randint(2,1500))),
 ("comb",comb([int(2**random.uniform(0,7.5)) for _ in range(random.randint(6,40))])),("comb legs",comb([random.randint(32,150) if random.random()<.8 else 0 for _ in range(random.randint(6,40))]))]
n4=0
for name,p in T:
    t0=time.time(); D=dmat(p); n=len(p); row=[]
    for strict in (True,False):
        R=Rooted(p,strict); A,B=R.witness(0)
        assert len(A)==R.b[0] and check(D,A,B,0),(name,strict)
        for v in (random.sample(range(n),min(n,15))):
            A,B=R.witness(v); assert len(A)==R.b[v] and check(D,A,B,v)
        X,Y=R.halves(); assert check(D,X,Y)
        st=lemma_checks(R); h=max(R.b[0],R.H[0]//2); row+=[h,R.opt[0] and R.opt[0][0]]; n4+=sum(1 for o in R.opt if o and o[0]==4)
        # force option 4 even if not the best: verify its own witness
        for L,(val,gr) in R.option4(0).items():
            sv=(R.b[0],R.opt[0]); R.b[0]=val; R.opt[0]=(4,(L,gr)); A,B=R.witness(0); assert len(A)==val and check(D,A,B,0); row.append((L,len(gr),val,R.maxpos)); R.b[0],R.opt[0]=sv
    if len(T)-T.index((name,p))>125: print(f"{name:26s} n={n:5d} h(strict),opt,[..],h(lenient),opt = {row} growth={st['growth']:.2f}",flush=True)
print("trees",len(T),"vertices where option 4 is chosen",n4)
