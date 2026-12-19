"""Standalone certificate verifier. Uses only the standard library.

Indexing and format are specified in README.md. There is no game search here.
Errors are explicit exceptions even under Python -O.
"""
import gzip
import itertools
from pathlib import Path


class Invalid(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Invalid(message)


def incidence(q):
    require(q in (2,3,4,5), 'unsupported field')
    def neg(x):
        return x if q==4 else -x % q
    def product(x,y):
        if q!=4:
            return x*y % q
        z = 0
        while y:
            if y%2:
                z ^= x
            y >>= 1
            x <<= 1
        return z ^ 7 if z>=4 else z

    def incident(p,l):
        a,b,c = (product(x,y) for x,y in zip(p,l))
        return (a^b^c)==0 if q==4 else (a+b+c)%q==0

    points = [(0,1,0)]
    lines = [(0,0,1)]
    for a in range(q):
        points.append((1,a,0))
        lines.append((1,0,neg(a)))
        for b in range(q):
            points.append((a,b,1))
            lines.append((a,neg(1),b))

    n = q*q+q+1
    require(len(points)==len(lines)==n, 'wrong order')
    edges = [set() for _ in range(2*n)]
    for i,p in enumerate(points):
        for j,l in enumerate(lines,n):
            if incident(p,l):
                edges[i].add(j)
                edges[j].add(i)
    require(all(len(d)==q+1 for d in edges), 'wrong degree')
    for part in (edges[:n], edges[n:]):
        for a,b in itertools.combinations(part,2):
            require(len(a & b)==1, 'unique join/meet failed')
    return [tuple(sorted(neighbors|{i})) for i,neighbors in enumerate(edges)]


def verify(q,lower,raw):
    adj = incidence(q)
    n = len(adj)//2
    require(not lower or q==2, 'unexpected lower file')
    records = {}
    for line in raw.splitlines():
        u,k,*answers = line.split()
        key = int(u,16),int(k)
        require(key not in records,'duplicate node')
        records[key] = tuple(map(int,answers))
    keep = [~sum(2**j for j in closed) for closed in adj]
    stack = [((1<<(2*n))-1, n if lower else n+int(q==2))]
    seen = set()
    while stack:
        u,k = stack.pop()
        if (u,k) in seen:
            continue
        if lower:
            require(u!=0, 'game finished within forbidden budget')
            if k==0:
                continue
        else:
            if u.bit_count()<=k:
                continue
            require(k>0, 'turn budget exhausted')
        seen.add((u,k))
        require((u,k) in records,'missing strategy node')
        a = records[u,k]
        if lower:
            indications = [i for i in range(2*n) if u & (1<<i)]
            require(len(a)==len(indications),'unanswered indication')
            for i,j in zip(indications,a):
                require(j in adj[i],'illegal reply')
            replies = a
        else:
            require(len(a)==1 and 0<=a[0]<2*n and u&(1<<a[0]), 'illegal indication')
            replies = adj[a[0]]
        stack.extend((u & keep[j],k-1) for j in replies)
    require(len(seen)==len(records),'unreachable nodes')
    return len(seen)


def files():
    for q in (2,3,4,5):
        for lower in ([False,True] if q==2 else [False]):
            name = f"q{q}-{'lower' if lower else 'upper'}.txt.gz"
            yield q,lower,name,gzip.decompress((Path(__file__).parent/'certificates'/name).read_bytes())


if __name__=='__main__':
    for q,lower,name,raw in files():
        checked = verify(q,lower,raw)
        print(f'{name} OK ({checked} decision nodes)',flush=True)
