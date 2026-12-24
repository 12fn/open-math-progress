"""Small cases, complete: the tree inequality (9), and Lemma 3 for every K, with a control for the twin checker."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *
# (a) tree inequality, exhaustive: every binary word up to length 14, m=3..5; and s copies alone to 3000 for m=17,33
def lv(w):
    out=[[w]]
    while any(len(x)>1 for x in out[-1]): out.append([y for x in out[-1] if len(x)>1 for y in (x[:(len(x)+1)//2],x[(len(x)+1)//2:])])
    return out
for L in range(1,15):
    for w in itertools.product((0,1),repeat=L):
        t=lv(w)
        for m in (3,4,5): assert sum(x.count(a)>=m for l in t for x in l for a in (0,1))>=L/(m-1)-len(set(w))-1e-9
        assert len(t)<=1+math.ceil(math.log2(L))
        for d,l in enumerate(t): assert all(len(x)<=-(-L//2**d) and L/2**d>.5 for x in l)
print("tree ok")
for m in (3,17,33):
    f=lambda s,c={}: c.setdefault(s,0 if s<2 else (s>=m)+f((s+1)//2)+f(s//2))
    assert all(f(s)>=s/(m-1)-1 for s in range(1,3000))
# (b) Lemma 3 on all r=3 n=4 words and random small words r=3,4 for every K, with full certificate check
def words(n,r):
    def go(w,fr,seen):
        if len(w)==n*r: yield tuple(w); return
        for a in range(min(seen+1,n)):
            if fr[a]<r: fr[a]+=1; w.append(a); yield from go(w,fr,seen+(a==seen)); w.pop(); fr[a]-=1
    yield from go([],[0]*n,0)
c=0
def posof(w,n):
    P=[[] for _ in range(n)]
    for i,x in enumerate(w): P[x].append(i)
    return P
for n,r in ((2,3),(3,3),(4,3),(2,4),(3,4)):
    for w in words(n,r):
        P=posof(w,n); c+=1
        for K in range(1,n+1):
            g,al,_=greedy(P,blocks(n*r,K),-(-n*r//K)); assert is_twins(w,g); assert len(g)*r*-(-n*r//K)>=n-len(al) and len(al)<=K**r
print("Lemma 3, every K, words:",c)
rng=random.Random(1)
for _ in range(3000):
    r=rng.choice((3,4,5)); n=rng.randrange(2,60); w=[e for e in range(n) for _ in range(r)]; rng.shuffle(w); P=posof(w,n)
    for K in range(1,n+1):
        g,al,_=greedy(P,blocks(n*r,K),-(-n*r//K)); assert is_twins(w,g) and len(g)*r*-(-n*r//K)>=n-len(al)
    K=int((n/2)**(1/r)+1e-9); g,al,_=greedy(P,blocks(n*r,K),-(-n*r//K)); assert len(g)>=K/(4*r*r)
print("random small words ok")
# negative control: checker must reject wrong pairings
P=posof([0,1,0,1,2,3,3,2],4); assert not is_twins([0,1,0,1,2,3,3,2],[(0,2),(1,3)]); print("control ok")
