"""Independent numerical diagnostics. The proof uses verify.py alone."""
from math import exp, log, lgamma, sqrt, fsum
from operator import mul
from random import Random
from verify import verify


def poisson(t):
    if not t:
        return 0, [1.]
    lo = max(0, int(t-10*sqrt(t)-25))
    hi = int(t+10*sqrt(t)+25)
    a = [exp(i*log(t)-t-lgamma(i+1)) for i in range(lo,hi+1)]
    z = fsum(a)
    assert abs(z-1) < 1e-8
    return lo, [x/z for x in a]


def deficit(k, t):
    lo, pm = poisson(t)
    return fsum((k-i)*x for i,x in enumerate(pm,lo) if i < k)


def direct_grid(k, C, step, h, end):
    # State index is the path count, increasing in time. Evaluate a
    # restricted policy by dot products, without packed multiplication.
    a, inc = poisson(step/h)
    nxt = {}
    for n in reversed(range(0,end+1,step)):
        t = n/h
        d = deficit(k,t)
        low = max(0,int(t-6*sqrt(k)-8))
        high = min(k-1,int(t+6*sqrt(k)+9))
        data = [nxt.get(z,0.) for z in range(low+a,high+a+len(inc))]
        nxt = {z:max(0., C*(k-1-z)-d,
                     sum(map(mul, inc, data[z-low:z-low+len(inc)])))
               for z in range(low, high)}
    return 1-k*(C-1)+nxt[0]


def scalar(k,e):
    C = 1+e
    w = {4:.217, 5:.192}.get(k,exp((k-1)*log(4)+2*lgamma(k+1)-lgamma(2*k+1)-log(k)))
    assert 2*w+w/e < 1+1e-9
    assert e >= 11*w/8-1e-10 or w/e+6*w/(1-2*w) <= 1+1e-9
    if k < 64:
        def F(t):
            j, pm = poisson(t)
            return sum(pm[:k-j])
        lo, hi = 0, 2*k
        for _ in range(50):
            t = (lo+hi)/2
            if F(t)+deficit(k,t) > C:
                lo = t
            else:
                hi = t
        assert F(hi) > 2*w
        s = hi if k >= 9 else hi-.65
        assert 2*w/F(s)+w/(C-F(s)) < 1
        if k < 9:
            assert deficit(k,s)-C+F(hi)*exp(s-hi) < e-w


def grids():
    rows = []
    verify(lambda *r: rows.append(r))
    next_k = 4
    smallest = 1
    for k, e, step, h, end, g, size in rows:
        assert k == next_k and size >= 1
        scalar(k, float(e))
        scalar(k+size-1, float(e))
        val = direct_grid(k, float(1+e), step,h,end)
        assert val >= float(g)-1e-6, (k, val, float(g))
        margin = val-float((size-1)*e)
        assert margin > 0, (k, size, margin)
        smallest = min(smallest, margin)
        next_k += size
    assert next_k >= 100000
    print('Independent direct summation passed on all', len(rows),
          'grids, minimum margin after extension', smallest)


def mixed_rows():
    # Compare the increment formula with explicit label histories at
    # rational probabilities, including labels at the floor and ties.
    from fractions import Fraction as Q
    from itertools import product
    rng = Random(1086)
    checked = 0
    for k in range(2,8):
        for _ in range(18):
            a = [Q(1)]+[Q(0)]*(k-1)
            rows = []
            for _ in range(4):
                q = sorted([Q(0),Q(1)]+[Q(rng.randrange(6),5) for _ in range(k-1)])
                rows.append([(x,q[i+1]-q[i]) for i,x in enumerate(a) if q[i]<q[i+1]])
                a = a[:1]+[x+q[i]*(a[i-1]-x) for i,x in enumerate(a) if i>0]
            rows += [[(a[-1],Q(1))]]*k
            d = Q(1)
            for hist in product(*rows):
                p = Q(1)
                for x,w in hist:
                    p *= w
                d += p*sum(sorted([x for x,w in hist],reverse=True)[:k])
            v = [Q(0)]+[Q(1)]*k
            inc = Q(1)
            past = []
            for row in rows:
                v = [Q(0)]+[sum(w*max(v[j],x+v[j-1]) for x,w in row)
                            for j in range(1,k+1)]
                levels = sorted({x for r in past+[row] for x,w in r} | {Q(0)})
                for l,b in zip(levels,levels[1:]):
                    def tail(r):
                        return sum(w for x,w in r if x >= b)
                    co = [Q(1)]+[Q(0)]*(k-1)
                    for r in past:
                        p = tail(r)
                        co = [(1-p)*x+p*y for x,y in zip(co,[Q(0)]+co)]
                    inc += (b-l)*tail(row)*sum(co)
                past.append(row)
            assert d == inc and sum(a) == v[k]
            checked += 1
    print(checked, 'rational rank and history comparisons passed')


if __name__ == '__main__':
    mixed_rows()
    grids()
