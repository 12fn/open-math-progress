"""Works from the definition only (sets of items, calls of k people).
1. every greedy sequence (all ties, up to equal knowledge multiset) gives the closed form G(n,k,m);
2. on random call sequences: total = n + (k-1)*sum(A_t) - sum(overlap_t), and total = uncalled + sum f_s l_t over s->*t;
3. A_t <= 1+(k-1)*(number of ancestor calls)."""
import sys, random
from itertools import combinations
if not __debug__: sys.exit("refusing to run without assertions")
def G(n,k,m):
    q=k-1; g=-(-(n-1)//q); u=lambda t:1+t*q
    if m==0: return n
    if m<g or u(m)==n and m==g: return n-u(m)+q*sum(u(t) for t in range(1,m))+k*u(m)
    left=n-1-(m-g+1)*q; d=n-u(g-1); D=0
    while left>0:
        c=min(left,q); D+=c*d; left-=c; d+=q
    return n*n-D
def ties(n,k,M):
    """all greedy continuations; states merged only when equal up to renaming by a simple sound key"""
    level={tuple(1<<i for i in range(n))}
    for m in range(1,M+1):
        nxt={}
        for s in level:
            best=-1; cand=[]
            for c in combinations(range(n),k):
                u=0
                for i in c: u|=s[i]
                gain=k*bin(u).count("1")-sum(bin(s[i]).count("1") for i in c)
                if gain>best: best=gain; cand=[]
                if gain==best: cand.append((c,u))
            for c,u in cand:
                t=list(s)
                for i in c: t[i]=u
                # relabel people by (row size, column size, old order): a renaming, hence sound
                col=[sum(x>>i&1 for x in t) for i in range(n)]
                p=sorted(range(n),key=lambda i:(bin(t[i]).count("1"),col[i],sorted(col[j] for j in range(n) if t[i]>>j&1),i))
                pos={v:a for a,v in enumerate(p)}
                z=tuple(sum(1<<pos[j] for j in range(n) if t[v]>>j&1) for v in p)
                nxt[z]=1
        tot={sum(bin(x).count("1") for x in s) for s in nxt}
        assert tot=={G(n,k,m)},(n,k,m,tot,G(n,k,m))
        level=set(nxt)
        if len(level)>3000: level=set(random.sample(sorted(level),3000)); print("  sampled ties at",n,k,m)
def identities(rng):
    k=rng.randint(2,6); n=rng.randint(k,20); m=rng.randint(1,12)
    know=[{i} for i in range(n)]; last=[None]*n; first=[None]*n
    A=[];ov=0;anc=[]
    for t in range(m):
        c=rng.sample(range(n),k); un=set().union(*(know[i] for i in c))
        an={t}
        for i in c:
            if last[i] is not None: an|=anc[last[i]]
        anc.append(an); assert len(un)<=1+(k-1)*len(an)
        ov+=sum(len(know[i]) for i in c)-len(un); A.append(len(un))
        for i in c:
            know[i]=set(un); last[i]=t
            if first[i] is None: first[i]=t
    N=sum(map(len,know)); assert N==n+(k-1)*sum(A)-ov
    un=sum(x is None for x in first)
    assert N==un+sum(1 for i in range(n) for j in range(n) if first[j] is not None and last[i] is not None and first[j] in anc[last[i]])
random.seed(5)
for k,hi in ((2,6),(3,9),(4,9),(5,9)):
    for n in range(k,hi+1):
        ties(n,k,2*-(-(n-1)//(k-1))-1); print("greedy closed form ok n",n,"k",k,flush=True)
rng=random.Random(7)
for _ in range(20000): identities(rng)
print("identities ok on 20000 random schedules")
