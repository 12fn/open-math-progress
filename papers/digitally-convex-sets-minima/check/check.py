"""Raw subset tests from the definition. Run with python3 -I check.py, without -O."""
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions are required")


def build(g, old):
    """Attach one new vertex to the listed earlier vertices."""
    v = len(g)
    old = tuple(old)
    assert len(set(old)) == len(old) and all(0 <= i < v for i in old)
    return tuple(m | ((i in old) << v) for i,m in enumerate(g)) + (
        (1 << v) + sum(1 << i for i in old),)


def clique(n):
    return ((1 << n) - 1,) * n


def raw(g):
    """Histogram of digitally convex sets by size, directly from Carr p. 5."""
    hist = [0] * (len(g)+1)
    for s in range(1 << len(g)):
        covered = 0
        for i, hood in enumerate(g):
            if s & (1 << i):
                covered |= hood
        for i, hood in enumerate(g):
            if not s & (1 << i) and not hood & ~covered:
                break
        else:
            hist[s.bit_count()] += 1
    return hist


def number(g):
    return sum(raw(g))


def lower(k,n):
    ell,p = divmod(n,k+1)
    return ((k+1+p) << ell) - 2*k


def histories(g,k,n):
    if len(g) == n:
        yield g
        return
    for base in combinations(range(len(g)),k):
        if all(g[i] & (1<<j) for i,j in combinations(base,2)):
            yield from histories(build(g,base),k,n)


def arms(k,lengths):
    g = clique(k)
    for length in lengths:
        start = len(g)
        for i in range(length):
            g = build(g, list(range(k-i)) + list(range(start,len(g))))
    return g


def partitions(n,cap):
    if not n:
        yield ()
    for i in range(1,min(cap,n)+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest


def equality_test(g,k):
    q = k+1
    parts = [0]*q
    for i,m in enumerate(g):
        available = [c for c,p in enumerate(parts) if not m&p]
        assert i<q or len(available)==1
        parts[available[0]] |= 1<<i
    sizes = [p.bit_count() for p in parts]
    if max(sizes)-min(sizes)>1:
        return False
    for size in range(1,min(q,len(g))+1):
        for x in combinations(range(len(g)),size):
            covered = 0
            for i in x:
                covered |= g[i]
            common = 0
            for v,m in enumerate(g):
                if covered>>v&1 and m & ~covered:
                    common |= 1<<v
            if all(common&p for p in parts):
                return False
    return True


def test_k():
    for k in range(1,7):
        counts = []
        for n in range(k+1,8):
            results = Counter()
            for g in histories(clique(k+1),k,n):
                val = number(g)
                assert (val==lower(k,n)) == equality_test(g,k)
                results[val] += 1
            assert min(results) == lower(k,n)
            counts.append((n,sum(results.values()),min(results),results[min(results)]))
        print('k',k,'(order,histories,min,hitting min)',counts)
    count = 0
    for k in range(1,11):
        q = k+1
        for n in range(q,12):
            ell,p = divmod(n,q)
            for ls in partitions(n-k,q):
                a = [sum(l>=i for l in ls) for i in range(1,q+1)]
                actual = number(arms(k,ls))
                assert actual == (1<<a[0])+2*sum(1<<i for i in a[1:])-2*k
                best = [(q,)*(ell-1)+(p+1,)]
                if p:
                    best.append((q,)*(ell-1)+(p,1))
                assert (actual == lower(k,n)) == (ls in best)
                count += 1
    print('clique arm lists through order 11',count)
    sun = build(build(build(clique(3),(0,1)),(1,2)),(0,2))
    assert number(sun) == number(arms(2,(3,1))) == 8


def connected(n):
    if n == 1:
        yield clique(1), ((0,),)
    else:
        yield from grow(clique(1),(),n)


def grow(g,blocks,n):
    lo = len(g)
    if lo == n:
        yield g,blocks
    else:
        for v in range(lo):
            h = g
            for j in range(lo,n):
                h = build(h, (v,)+tuple(range(lo,j)))
                yield from grow(h,blocks+((v,)+tuple(range(lo,j+1)),),n)


def forests(n,cap):
    if n == 0:
        yield (),()
    for m in range(1,min(n,cap)+1):
        for g,B in connected(m):
            for h,C in forests(n-m,m):
                yield g+tuple(i<<m for i in h), B+tuple(tuple(v+m for v in b) for b in C)


def extremal(g,B):
    if len(B)<=2:
        return True
    for v in range(len(g)):
        around = [b for b in B if v in b]
        far = [b for b in B if v not in b]
        if len(around)-len(far) not in (0,1,2):
            continue
        # Each far clique must use its own bridge to v. No additional
        # intersections of far blocks are possible in a block forest.
        bridges = [b for b in around if len(b)==2 and
                   sum(bool(set(b)&set(c)) for c in far)==1]
        if len(bridges)==len(far) and all(sum(bool(set(b)&set(c)) for b in around)==1
                                          for c in far):
            return True
    return False


def test_blocks():
    minima = {}
    for n in range(9):
        tested = 0
        for g,B in forests(n,n):
            b = len(B)
            val = number(g)
            bound = lower(1,b+1)
            assert val >= bound and (val==bound) == extremal(g,B), (g,B,val)
            minima[b] = min(minima.get(b,val),val)
            tested += 1
        print('block forest order',n,'histories',tested)
    print('observed minima by block count through order 8 (eight blocks force eight isolates here)',sorted(minima.items()))


def kempe():
    count = 0
    for n in range(2,7):
        for q in range(2,n+1):
            for sizes in partitions(n,n):
                if len(sizes)!=q:
                    continue
                colors = [c for c,s in enumerate(sizes) for _ in range(s)]
                choices = []
                for c,d in combinations(range(q),2):
                    left,right = [[i for i in range(n) if colors[i]==r] for r in (c,d)]
                    edges = list(product(left,right))
                    good = []
                    for mask in range(1<<len(edges)):
                        e = [p for i,p in enumerate(edges) if mask>>i&1]
                        seen = {left[0]}
                        while True:
                            size = len(seen)
                            for i,j in e:
                                if i in seen or j in seen:
                                    seen.update((i,j))
                            if len(seen)==size:
                                break
                        if size == len(left)+len(right):
                            good.append(e)
                    choices.append(good)
                for pairs in product(*choices):
                    g = [1<<i for i in range(n)]
                    for e in pairs:
                        for i,j in e:
                            g[i] |= 1<<j
                            g[j] |= 1<<i
                    assert number(g) >= sum(1<<s for s in sizes)-2*(q-1)
                    count += 1
    print('Kempe colourings for fixed sorted classes through order 6',count)


def attach(g,i,j):
    assert i != j and g[i]>>j&1
    return build(g,(i,j))


def local():
    # Edge ij adds the next vertex on the existing edge i,j.
    book = '12 12'
    big = '12 12 12 25 24 23 28'
    data = [
        ('6','12 23 24',(1,2,3,0),10,20),
        ('7',book,(1,0,3,2),8,16),
        ('7p','12 12 24 23 02 27 01',(1,9,2,0),42,86),
        ('7pp','12 12 12 25 24',(1,0,3,2),22,46),
        ('8',book+' 12',(1,0,3,4),16,30),
        ('8-path','12 12 24 25 26',(1,0,3,2),28,58),
        ('8-fig',book,(1,0,2,3),16,24),
        ('8-fig-path',big,(1,0,3,2),66,134),
        ('8-text',big,(1,4,3,0),66,134)]
    for label,seq,(x,w,y,z),old,new in data:
        g = clique(3)
        for ij in seq.split():
            g = attach(g,*map(int,ij))
        assert len(g) >= (4 if label=='6' else 5)
        assert len({x,w,y,z}) == 4 and all(g[x]>>i&1 for i in (w,y,z))
        if label=='6':
            assert g[x].bit_count()==4 and not g[y]>>z&1
            t = attach(g,x,y)
            t = attach(t,len(g),y)
            t = attach(t,x,z)
        elif label.startswith('7'):
            assert g[w].bit_count()==3 and g[w]>>z&1
            t = attach(g,x,y)
            t = attach(t,len(g),y if label=='7' else x)
            t = attach(t,w,x if label=='7pp' else z)
        else:
            if label.endswith('path'):
                assert g[y]>>z&1 and g[z]>>w&1 and not g[y]>>w&1
            if label.startswith('8-fig') or label=='8-text':
                g = attach(g,x,y)
                t = attach(g,len(g)-1,y)
            else:
                t = attach(g,x,y)
            t = attach(attach(t,x,z),x,z if label=='8-text' else w)
        a,b = raw(g),raw(t)
        assert sum(a)==old and sum(b)==new and new < 2*old+4
        print(label,old,new,'histograms',a,b)
    count = 0
    for n in range(4,7):
        for g in histories(clique(3),2,n):
            old = number(g)
            for x in range(n):
                if g[x].bit_count() != 3:
                    continue
                u,v = [i for i in range(n) if i!=x and g[x]>>i&1]
                for y,z in [(u,v),(v,u)]:
                    t = attach(attach(attach(g,x,y),n,y),x,z)
                    assert number(t)>=2*old+4
                    count += 1
    print('3.12 degree two, base orders 4 to 6, ordered placements',count)


if __name__ == '__main__':
    local()
    test_k()
    kempe()
    test_blocks()
