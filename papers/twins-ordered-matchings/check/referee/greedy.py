"""The 51 sets, common orders, and the whole procedure on words with n = 1000 and 8000.
In these words the block method of Lemma 3 removes almost every letter, so that they test only Lemma 3."""
import time, os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
rng=random.Random(5)
print("51-family: size",len(F51),"uniform",{len(set(s)) for s in F51},"distinct",len(set(map(frozenset,F51)))==51,"property",propB(F51,17))
print("3 of 5",len(F53),propB(F53,5)," 2 of 3",propB(F3,3))
# common orders: random and lexicographic examples
for h in (2,3,4,5,6):
    pts=list(itertools.product(range(h),repeat=3))
    key=[[sum((x if sg>0 else h-1-x)*h**(2-i) for i,(x,sg) in enumerate(zip(p,S))) for S in ((1,1,-1),(1,-1,1),(-1,1,1))] for p in pts]
    print("lex h",h,"longest",len(lemma2(key,F3)[0]),end="; ")
print()
for _ in range(300):
    s=rng.randrange(1,60); lemma2([list(c) for c in zip(*[rng.sample(range(s),s) for _ in range(3)])],F3)
# exhaustive: s<=5, first order identity
for s in range(1,6):
    ps=list(itertools.permutations(range(s))); mn=min(len(lemma2(list(zip(range(s),a,c)),F3)[0]) for a in ps for c in ps); print("s",s,"min pair LCS",mn)
def mk(n,r,kind):
    w=[e for e in range(n) for _ in range(r)]
    if kind=="random": rng.shuffle(w)
    elif kind=="layers":            # r permutations one after another
        w=[]
        for j in range(r): p=list(range(n)); rng.shuffle(p); w+=p
    elif kind=="lex":               # layers: lexicographic orders with mixed directions
        h=round(n**(1/3)); assert h**3==n; w=[]
        sg=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)][:r]
        for S in sg: w+=sorted(range(n),key=lambda e:[(1 if t>0 else -1)*x for x,t in zip((e//h//h,e//h%h,e%h),S)])
    elif kind=="nested":            # blocks of repeated letters with random nesting
        w=[]
        for c in range(0,n,50): q=[e for e in range(c,min(n,c+50)) for _ in range(r)]; rng.shuffle(q); w+=q
    elif kind=="allsame": pass
    elif kind=="alt":               # alternating direct/reversed local orders
        w=[]; 
        for j in range(r):
            p=list(range(n)); g=7+4*j; p=[x for c in range(0,n,g) for x in (p[c:c+g][::-1] if (c//g+j)%2 else p[c:c+g])]; w+=p
    P=[[] for _ in range(n)]
    for i,x in enumerate(w): P[x].append(i)
    return P
bad=0
for r in (3,4):
  for kind in ("random","layers","lex","nested","allsame","alt"):
    for n in (1000,8000):
        pos=mk(n,r,kind); w=word_of(pos)
        K=int((n/2)**(1/r)); gp,al,_=greedy(pos,blocks(r*n,K),-(-r*n//K))
        ok=is_twins(w,gp); assert ok and len(gp)*4*r*r>=K
        K2=max(6,int(n**(3/(3*r-1)))); out=[]
        for K3,Q in ((K2,max(r+1,K2//2)),(int(1.6*K2),max(r+2,K2//2)),(K2,min(K2,2*r))):
            if K3<Q: continue
            g,M,info=full_proof(pos,K3,Q,3,rng); assert is_twins(w,g) and is_twins(w,M); out.append((K3,Q,info))
        print(r,kind,n,"Lemma 3:",K,len(gp),out,flush=True)
print("all twin checks passed")
