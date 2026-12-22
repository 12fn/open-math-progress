"""Own code: tick simulation of the physical line, brute force of (6), tie criterion."""
import random, itertools, sys
from fractions import Fraction as F
from bisect import bisect_left
random.seed(20261222)
def physical(word,M):
    """Unit clock; list of customers in line, position 1..M, work left. Between ticks relax all
    zero-time moves until nothing can move. Returns departure epochs."""
    n=len(word); pos={}; work={}; nxt=0; dep=[None]*n; t=0; occ={}
    while any(d is None for d in dep):
        moved=True
        while moved:
            moved=False
            for st in range(M,0,-1):
                if st in occ:
                    c=occ[st]
                    if work[c]==0 or word[c]!=st:
                        if st==M: del occ[st]; dep[c]=t; moved=True
                        elif st+1 not in occ: del occ[st]; occ[st+1]=c; moved=True
            if 1 not in occ and nxt<n:
                occ[1]=nxt; work[nxt]=1; nxt+=1; moved=True
        for st,c in occ.items():
            if word[c]==st and work[c]: work[c]=0
        t+=1
    return dep
def lis(keys):
    a=[];o=[]
    for x in keys:
        i=bisect_left(a,x)
        if i==len(a): a.append(x)
        else: a[i]=x
        o.append(len(a))
    return o
for _ in range(4000):
    M=random.randint(1,8); n=random.randint(1,40)
    w=[random.randint(1,M) for _ in range(n)]
    assert physical(w,M)==lis([i+1+s for i,s in enumerate(w)]),(M,w)
print("chain identity ok vs physical tick simulation: 4000 random words")
def d_rate(w):
    """exact time/period via greedy LIS tails relative state"""
    N=len(w); a=[]; base=0; seen={}; q=0; T=0
    while True:
        key=tuple(x-q*N for x in a if x>q*N+0)  # keys <= current index are inert
        if key in seen: q0,T0=seen[key]; return F(T-T0,q-q0)
        seen[key]=(q,T)
        for i,s in enumerate(w):
            x=q*N+i+1+s; j=bisect_left(a,x)
            if j==len(a): a.append(x);T+=1
            else: a[j]=x
        q+=1
        a=[x for x in a if x>q*N]
def C6(cnt):
    N=sum(cnt);M=len(cnt)
    return max(min(sum(cnt[a:b+1]),N-(b-a)) for a in range(M) for b in range(a,M))
def cyc(w):
    """max ell/k over closed walks with distinct phases, brute DFS with least gaps"""
    N=len(w);best=F(0);wit=set()
    def gap(i,j):
        g=(j-i)%N or N; need=1+max(0,w[i]-w[j])
        while g<need: g+=N
        return g
    G=[[gap(i,j) for j in range(N)] for i in range(N)]
    def go(st,u,vis,span,l):
        nonlocal best
        tot=span+G[u][st]; assert tot%N==0
        r=F(l+1,tot//N); wit.add((l+1,tot//N))
        if r>best: best=r
        for v in range(st+1,N):
            if not vis>>v&1: go(st,v,vis|1<<v,span+G[u][v],l+1)
    for s in range(N): go(s,s,1<<s,0,0)
    return best,wit
def multiperms(c):
    if sum(c)==0: yield (); return
    for j in range(len(c)):
        if c[j]:
            c[j]-=1
            for r in multiperms(c): yield (j+1,)+r
            c[j]+=1
nvec=nw=0
for M in range(1,7):
    for N in range(1,8):
        for cnt in itertools.product(range(N+1),repeat=M):
            if sum(cnt)!=N: continue
            if N==7 and M>4: continue
            nvec+=1; C=C6(cnt); srt=[j+1 for j in range(M) for _ in range(cnt[j])]
            assert d_rate(srt)==C
            it=list(multiperms(list(cnt)))
            if len(it)>400: it=random.sample(it,400)
            for w in it:
                nw+=1; assert d_rate(w)<=C,(cnt,w)
print("eq (6):",nvec,"count vectors incl zero counts,",nw,"words")
# larger random: hill climb trying to beat (6)
for _ in range(400):
    M=random.randint(1,12);cnt=[random.choice([0,0,1,1,2,3,6]) for _ in range(M)]
    if not sum(cnt): continue
    C=C6(cnt);w=[j+1 for j in range(M) for _ in range(cnt[j])]; assert d_rate(w)==C
    for r in range(2):
        random.shuffle(w);cur=d_rate(w)
        for k in range(60):
            v=w[:];i,j=random.randrange(len(w)),random.randrange(len(w));v[i],v[j]=v[j],v[i]
            x=d_rate(v);assert x<=C
            if x>=cur:cur,w=x,v
print("eq (6) hill climb ok")
eq=ne=0
for _ in range(3000):
    N=random.randint(1,8);M=random.randint(1,7);w=[random.randint(1,M) for _ in range(N)]
    if random.random()<.5: w.sort(); 
    for _ in range(random.randint(0,3)):
        i,j=random.randrange(N),random.randrange(N);w[i],w[j]=w[j],w[i]
    C=C6([w.count(j) for j in range(1,M+1)])
    b,wit=cyc(w);d=d_rate(w)
    assert b==d
    has=any(l==k*C for l,k in wit); assert has==(d==C); eq+=has;ne+=not has
print("tie criterion (and d = max cycle ratio) random words: ties",eq,"non ties",ne)
