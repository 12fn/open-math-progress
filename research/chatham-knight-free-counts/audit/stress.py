from random import Random
from structure import geometry
from review import even,formula,F
from collections import Counter
from math import comb
rng=Random(48329)

def sites(t,u,a,r,k):
    w='110'*t+'101'*(u-t)+'011'*(a-u)+'1'*r
    return {(i,2*k+i%2) for i,x in enumerate(w) if x=='1'}

def adjacent(t,u,a,r):
    for g in ([t] if t%2 or r==2 else [t-1,t,t+1]):
        for h in ([u] if not u%2 or r else [u-1,u,u+1]):
            if 0<=g<=h<=a:yield g,h

def test(a,r,b):
    t=a if r==2 else rng.randrange(a+1)
    u=a if r else rng.randrange(t,a+1)
    s=sites(t,u,a,r,0)
    g,h=sorted((rng.randrange(a+1),rng.randrange(a+1)))
    if r:h=a
    if r==2:g=a
    z=sites(g,h,a,r,1)
    assert (geometry(s|z)!=None)==((g,h) in adjacent(t,u,a,r))
    both=s.copy()
    free=geometry(s)
    for k in range(1,b):
        t,u=rng.choice(list(adjacent(t,u,a,r)))
        z=sites(t,u,a,r,k)
        both.update(z)
        free.update(geometry(z))
    assert geometry(both)==free
    sums=Counter(x+y for x,y in both)
    diffs=Counter(x-y for x,y in both)
    for x,y in free:
        if sums[x+y]==diffs[x-y]==1:
            if b>1:
                assert r==0 and (a==1 or b==2)
                assert x in (0,3*a-1) and y in (0,2*b-1)

def recurrence(a,b,r):
    # No closed sums, independent state update for pawn paths
    def weight(t,u):return (4 if t<u else 1) if not r else 3-r
    dp={(t,u):weight(t,u) for t in range(a+1) for u in range(t,a+1)
        if (not r or u==a) and (r!=2 or t==a)}
    for _ in range(b-1):
        new=Counter()
        for (t,u),w in dp.items():
            for g,h in adjacent(t,u,a,r):new[g,h]+=weight(g,h)*w
        dp=new
    assert sum(dp.values())==even(a,r,b)[0]

for r in range(3):
    for a,b in [(1,1000),(1000,1),(1000,2),(1000,3),(30,99)]+[
        (rng.randint(1,100),rng.randint(1,15)) for _ in range(100)]:
        test(a,r,b)
    for a,b in [(1,1000),(2,200),(65,6)]+[
        (rng.randint(1,20),rng.randint(1,40)) for _ in range(30)]:
        recurrence(a,b,r)

# Large examples of the three-column construction, including free sites.
for m in [4,5,6,7,8,999,1000,1001]+[rng.randrange(4,200) for _ in range(100)]:
    a,r=divmod(m,3)
    d=a+r-2
    D=set(range(3,3*d+1,3))
    Y={1,m}|{i+j for i in D for j in (-1,1)}
    n=rng.choice([3,5,7,13,35])
    s={(i,j) for i in range(1,m+1) for j in range(1,n+1) if (i not in D if j%2 else i in Y)}
    assert len(s)==formula(m,n)[0]
    free=geometry(s)
    assert len(free)==(n//2+1)*(4-2*r)
    assert all(j%2 for i,j in free)
    assert all(any((i+di,j+dj) in s for di in (-2,2) for dj in (-2,2)) for i,j in free)
print('random and extreme seams, diagonal checks, recurrences and odd constructions passed')
