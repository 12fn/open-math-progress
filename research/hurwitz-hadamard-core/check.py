"""Raw Leibniz minors, all binary TN multipliers, and a finite coefficient census."""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def terms(n):
    return [(p, (-1)**sum(i>j for i,j in combinations(p, 2)))
            for p in permutations(range(n))]

def det(a, rows, cols):
    result = 0
    for perm, sign in terms(len(rows)):
        for i,j in zip(rows, perm):
            sign *= a[i][cols[j]]
            if not sign:
                break
        result += sign
    return result

def all_indices(n):
    for k in range(1,n+1):
        for rows in combinations(range(n),k):
            for cols in combinations(range(n),k):
                yield rows,cols

indices = {n:list(all_indices(n)) for n in range(1,6)}
def tn(a, start=1):
    return all(det(a,r,c)>=0 for r,c in indices[len(a)] if len(r)>=start)

def mul(a,b):
    return tuple(tuple(x*y for x,y in zip(r,s)) for r,s in zip(a,b))

def hurwitz(coef):
    n = len(coef)-1
    return tuple(tuple(coef[2*j-i] if 0<=2*j-i<=n else 0
                       for j in range(1,n+1)) for i in range(1,n+1))

def leading(a):
    return [det(a,range(k),range(k)) for k in range(1,len(a)+1)]

def block(a,k):
    return tuple(r[:k] for r in a[:k])

def mask(*rows):
    return tuple(tuple(map(int,s)) for s in rows)

def binary(n):
    for a in product(product((0,1),repeat=n),repeat=n):
        if tn(a,2):
            yield a

def census():
    counts = Counter()
    sample = {}
    for a,b,c,d,e in product(range(1,9),repeat=5):
        h = hurwitz((1,a,b,c,d,e))
        stable = min(leading(h))>0
        left = (a*b-c)*(c*d-b*e)
        right = (a*d)**2
        assert stable == (a*b>c and c*d>b*e and left > (a*d-e)**2)
        if not stable:
            continue
        t = block(h,4)
        key = ('outside' if left<right else 'boundary' if left==right else 'inside',
               'fail3' if c*(a*b-c)<a*a*d else 'pass3')
        counts[key]+=1
        sample.setdefault(key,t)
        assert leading(mul(t,V5))[-1]==left-right
        assert leading(mul(t,V1))[2]==c*(a*b-c)-a*a*d
    print('stable in [1,8]^5',sum(counts.values()),dict(counts))
    return sample

V1 = mask('1100','1111','1111','1111')
V5 = mask('1100','1111','1111','0011')
h = hurwitz((1,1,5,4,5,2))
t = block(h,4)
assert tn(h) and leading(h)==[1,1,1,1,2]
assert tn(V1) and tn(V5)
print('witness',leading(h),'V1',leading(mul(t,V1)),'V5',leading(mul(t,V5)))
sample = census()
assert len(sample)==4
for n in (3,4):
    bs = list(binary(n))
    print(n,'binary TN',len(bs))
    cases = [((k[1]=='fail3' if n==3 else k[0]=='outside'),block(m,n))
             for k,m in sample.items()]
    cases.append((True,block(t,n)))
    for co in [(1,4,6,4,1),(1,1,5,4,3)]:
        a = hurwitz(co)
        assert min(leading(a))>0
        cases.append((False,block(a,n)))
    for fails,a in cases:
        count = sum(not tn(mul(a,b),3) for b in bs)  # TN2 follows from TN2 of both
        assert tn(a) and bool(count)==fails
        print(a, count)
