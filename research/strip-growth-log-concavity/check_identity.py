"""Small exact stress tests. No inference to untested sizes is made."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations


def subsets(seq):
    for k in range(len(seq) + 1):
        yield from combinations(seq, k)


def components(V, E):
    d = {i:i for i in V}
    for i, j in E:
        a,b = d[i],d[j]
        if a != b:
            d = {x:(a if c == b else c) for x,c in d.items()}
    return len(set(d.values()))


@lru_cache(maxsize=10000)
def rank_counts(V, E):
    # Tutte coefficients in the shifted variables, by direct enumeration.
    c = components(V, E)
    hist = Counter()
    for A in subsets(E):
        k = components(V, A)
        hist[k-c, len(A)-len(V)+k] += 1
    return hist


def tutte(V, E, X, Y):
    return sum(n*(X-1)**r*(Y-1)**s
               for (r,s),n in rank_counts(tuple(V), tuple(E)).items())


def test(V, E, d, x, y):
    # D has vertices V plus a root and d[i] is the total degree at i.
    x,y = Q(x), Q(y)
    v,q = x-1,(x-1)*(y-1)
    P = []
    for B in subsets(E):
        U = frozenset(i for edge in B for i in edge)
        k,l = len(U),len(B)
        if k == 0 or components(U, B) != 1:
            continue
        if l < k:
            w = (q-1)*v**(k-2)*y**(k-1)
        else:
            w = (q-1)*v**(l-k)*x**(k-1)*tutte(tuple(sorted(U)), B, v*y/x, 1+x)
        assert w*(q-1) >= 0
        P.append((U,w))
    b = [sum(x**r for r in range(k))+y-1 for k in d]
    values = {}
    for S in map(frozenset, subsets(V)):
        if not S:
            z = 1
        else:
            i = min(S)
            z = b[i]*values[S-{i}] + sum(w*values[S-U] for U,w in P if i in U and U <= S)
        values[S] = z
        K = tuple((i,j) for i,j in E if i in S and j in S)
        root = tuple((i,-1) for i in sorted(S)
                     for _ in range(d[i]-sum(i in e for e in K)))
        dual = tutte((-1,*sorted(S)), K+root, y, x)
        assert z == x**len(K)*dual
        if q < 1:
            assert dual > 0
    if q < 1:
        # check every mixed log coefficient on the vertex set by ratios
        for S in values:
            if len(S) <= 1:
                continue
            quotient = Q(1)
            for U in map(frozenset, subsets(tuple(S))):
                quotient *= Q(values[U])**((-1)**(len(S)-len(U)))
            assert quotient <= 1


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    tests = [
        ((0,1,2,3), ((0,1),(0,1),(0,2),(1,2),(2,3),(2,3)), (4,3,4,4)),
        (tuple(range(5)), tuple(combinations(range(5),2)), (5,4,4,4,5)),
        (tuple(range(6)), ((0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,3)), (4,3,2,3,3,2)),
    ]
    points = [(1,0),(2,0),(1,1),(1,2),(2,1),(2,2),(3,2),(Q(5,4),Q(1,2)),
              (Q(7,3),Q(3,2)),(Q(11,10),Q(6,5))]
    for V,E,d in tests:
        for x,y in points:
            test(V,E,d,x,y)
        print('identity checks', len(V), len(E), 'subsets x points', 2**len(V)*len(points))


if __name__ == '__main__':
    main()
