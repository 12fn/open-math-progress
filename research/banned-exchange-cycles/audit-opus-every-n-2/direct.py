"""Direct test of Theorem 33: random families with every arc on a legal cycle of length <= 6, neither full nor hub.
exact.Fam.fail (SAT) finds a RI-worst failure; the profile pair found is then verified by a plain enumeration of the core.
usage: direct.py n COUNT SEED"""
import sys,random,itertools,collections,time
n,cnt,seed=map(int,sys.argv[1:4]); sys.argv=['x','none']
from exact import Fam,canon
random.seed(seed)
cyc=lambda m:[(c[0],)+p for c in itertools.combinations(range(n),m) for p in itertools.permutations(c[1:])]
ALL={m:cyc(m) for m in range(2,n+1)}; TOT=sum(map(len,ALL.values()))
def arcs(c): return {(c[k-1],c[k]) for k in range(len(c))}
def cover(F,pool):
    have=set().union(*(arcs(c) for c in F)) if F else set(); need=n*(n-1)
    while len(have)<need:
        c=random.choice(pool)
        if arcs(c)-have and (len(have)<need-6 or len(arcs(c)-have)): F.add(c); have|=arcs(c)
    return F
def prune(F):
    for c in random.sample(sorted(F),len(F)):
        G=F-{c}
        if len(set().union(*(arcs(d) for d in G)))==n*(n-1): F=G
    return F
def gen(kind):
    if kind=='minimal': return prune(cover(set(),[c for m in range(3,7) for c in random.sample(ALL[m],min(len(ALL[m]),40))]+[c for m in range(3,7) for c in ALL[m]]))
    if kind=='long': return prune(cover(set(),ALL[random.choice([5,6])]))
    if kind=='with swaps': return cover(set(random.sample(ALL[2],random.randint(1,n))),[c for m in range(2,5) for c in ALL[m]])
    if kind=='no swap, extra': return cover(set(random.sample(ALL[3],random.randint(1,8))),ALL[4]+ALL[3])
    hub={c for m in ALL for c in ALL[m] if 0 in c}
    if kind=='hub-1': return hub-{random.choice(sorted(hub))}
    if kind=='hub+1': return hub|{random.choice([c for m in ALL for c in ALL[m] if 0 not in c])}
    if kind=='short hub': return {c for c in hub if len(c)<=random.choice([3,3,4])}
    if kind=='full-1': return {c for m in ALL for c in ALL[m]}-{random.choice([c for m in ALL for c in ALL[m]])}
def usable(F):
    return len(set().union(*(arcs(c) for c in F if len(c)<=6)))==n*(n-1)
def rank(L,v,o): return L[v].index(o) if o in L[v] else (len(L[v]) if o==v else 999)
def core(L,F):
    A=[c for c in F if all(c[(k+1)%len(c)] in L[c[k]] for k in range(len(c)))]; out=[]
    def go(j,z):
        if j==len(A):
            for c in A:
                d=[rank(L,c[k],c[(k+1)%len(c)])-rank(L,c[k],z[c[k]]) for k in range(len(c))]
                if max(d)<=0 and min(d)<0: return
            out.append(tuple(z)); return
        go(j+1,z)
        if all(z[v]==v for v in A[j]):
            y=list(z)
            for k,v in enumerate(A[j]): y[v]=A[j][(k+1)%len(A[j])]
            go(j+1,y)
    go(0,list(range(n))); return out
def improvement(b,a,i):
    if b[i]!=a[i]: return False
    for v in range(n):
        if v==i: continue
        if [o for o in b[v] if o!=i]!=[o for o in a[v] if o!=i]: return False
        if i in b[v] and (i not in a[v] or not set(a[v][:a[v].index(i)])<=set(b[v][:b[v].index(i)])): return False
    return True
kinds=['minimal','long','with swaps','no swap, extra']+(['hub-1','hub+1','short hub','full-1'] if n<=6 else ['short hub'] if n==7 else [])
R=collections.Counter(); T=time.time()
for q in range(cnt):
    k=kinds[q%len(kinds)]; F=gen(k)
    if not usable(F): R[k,'not all usable']+=1; continue
    if len(F)==TOT or any(F=={c for m in ALL for c in ALL[m] if h in c} for h in range(n)): R[k,'exception']+=1; continue
    if q%8==0 and q: print(q,dict(R),round(time.time()-T),flush=True)
    f=Fam(n,sorted(F)); r=None
    for i in random.sample(range(n),n):
        r=f.fail(i)
        if r: break
    if not r: print('NO FAILURE',k,sorted(F),flush=True); R[k,'COUNTEREXAMPLE']+=1; continue
    b,a=r; cb,ca=core(b,F),core(a,F); w=lambda L,C:max(rank(L,i,z[i]) for z in C)
    assert improvement(b,a,i) and cb and ca and w(a,ca)>w(b,cb); R[k,'failure verified']+=1
print('n',n,dict(R),round(time.time()-T),'s')
