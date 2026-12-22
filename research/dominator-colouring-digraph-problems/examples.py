"""Small examples, including certificates for the isolation theorem's exceptions."""
from itertools import product
from raw import raw, valid, orientations
from check import dp, rows, hit

assert __debug__


def low_high(j,a,b):
    L = 4*j
    n = L+1+a+b
    leaves = [(0,i) for i in range(L+1,L+1+a)] + [(i,L) for i in range(L+1+a,n)]
    S = set(range(1,L,4)) | {L}
    near = {v for v in range(L+1) if v-1 in S or v+1 in S}
    low = [(i,i+1) if i+1 in S or (i not in S and i in near) else (i+1,i)
           for i in range(L)]+leaves
    high = [(i+1,i) for i in range(L)]+leaves
    colours = [i if i in S else -(i%2+1) for i in range(L+1)]+[-2]*(a+b)
    for A in (low,high):
        plus = max(v.bit_count() for v in rows(n,A))
        minus = max(v.bit_count() for v in rows(n,[(v,u) for u,v in A]))
        assert a <= plus <= b+1 and b <= minus <= b+1
    assert valid(n,low,colours)
    return n,low,high


def tree_test(n,A,B):
    vals = [raw(n,X) for X in orientations(A)]
    m, M = min(vals), max(vals)
    u,v = raw(n,A),raw(n,B)
    assert dp(n,A,True) == m and dp(n,A,False) == u and dp(n,B,False) == v
    print('  n, m, low, high, M:', n,m,u,v,M)
    return m,u,v,M


print('ratio: (j,a,b)')
for j,a,b in [(1,1,1),(1,1,2),(1,2,2),(1,2,3),(2,1,1)]:
    print(j,a,b)
    data = low_high(j,a,b)
    m,u,v,M = tree_test(*data)
    assert j+3 == m == u and 4*j+3 == v <= M <= 4*j+4

print('same maximum limit, different minimum')
for t in (1,2,3):
    n = 3*t+2
    leaves = [(1,i) for i in range(2*t+2,n)]
    mid = [(i,0) for i in range(2,t+2)]
    ends = [(i,i+t) for i in range(2,t+2)]
    A = leaves + mid + ends + [(1,0)]
    B = leaves + mid + [(v,u) for u,v in ends] + [(0,1)]
    m,u,v,M = tree_test(n,A,B)
    assert u <= 4 and t <= v <= M <= t+5

print('cyclic tripartite hosts')
for n in range(3,10):
    A = [(u,v) for u in range(n) for v in range(n) if (v-u)%3 == 1]
    P = [(i,i+1) for i in range(n-1)]
    assert set(P) <= set(A) and raw(n,P) == n and raw(n,A) == 3
    print(n,n-3)

print('triples: k, extra leaves, fixed and free subgraph costs, host cost')
for k,r in product(range(1,4),range(3)):
    n = 3*k+r
    core = [(i,i+1) for i in range(k-1)]
    E = core + [(i,k+i) for i in range(k)] + [(k+i,2*k+i) for i in range(k)]
    E += [(0,i) for i in range(3*k,n)]
    Y = set(range(0,k,2)) | set(range(k+1,2*k,2)) | set(range(2*k,3*k,2))
    A = [(b,a) if a in Y else (a,b) for a,b in E]
    D = [(u,v) for u in range(n) if u not in Y for v in Y]
    assert set(A) <= set(D)
    m = min(raw(n,U) for U in orientations(E))
    c,d = raw(n,A),raw(n,D)
    assert c == m == k+1+(r>0) and d == 2
    if n <= 7:
        assert min(raw(n,U) for U in orientations(D)) == 2
    print(k,r,c,m,d)


def cycle(v):
    return list(zip(v,v[1:]+v[:1]))


print('Cary: cycle, fixed and minimum, with sink, fixed and minimum')
for n in (4,5,6,7,8):
    E = cycle(list(range(n)))
    W = E + [(i,n) for i in range(n)]
    m = min(raw(n,A) for A in orientations(E))
    w = raw(n+1,W)
    assert raw(n,E) == n and w == 3+n%2
    mw = min(raw(n+1,A) for A in orientations(W)) if n <= 6 else 'untested'
    assert n>6 or mw == w
    print(n,n,m,w,mw)


def exceptions():
    # Boyer and Goddard, Fig. 2. Also check the hook construction locally.
    for b in range(2):
        yield 6, cycle([0,1,2])+cycle([3,4,5])+[(1,4),(2,5)]+[(0,3)]*b, [0,3]
    for b,c in product(range(2),repeat=2):
        yield 9, [(0,1),(0,4),(1,2),(3,4),(2,5),(2,6),(3,5),(3,6),
                  (5,7),(6,8),(7,8)]+[(1,4)]*b+[(2,3)]*c, [1,3,7]
    for k in range(3):
        yield 9, cycle(list(range(9)))+[(0,4),(0,5)][:k], [0,3,6]
    yield 9, cycle([0,1,2,3,4])+cycle([0,5,6,7,8]), [0,2,6]
    for k in range(3):
        E = [(0,6),(1,7)]+[(0,1),(6,7)][:k]
        for i in (0,6):
            E.extend((i+a,i+b) for a,b in [(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5)])
        yield 12,E,[2,3,8,9]


def certificate(n,E,S):
    adj = rows(n,E+[(v,u) for u,v in E])
    assert hit(n,[adj[u] | adj[v] for u,v in E]) == len(S)
    rest = [i for i in range(n) if i not in S]
    f = next(dict(zip(rest,bits)) for bits in product((0,1),repeat=len(rest))
             if all(u in S or v in S or bits[rest.index(u)]!=bits[rest.index(v)] for u,v in E))
    near = {i for i in rest if any(adj[i]>>s & 1 for s in S)}
    A = [(u,v) if v in S or (u not in S and u in near) else (v,u) for u,v in E]
    g = [i+2 if i in S else f[i] for i in range(n)]
    assert valid(n,A,g)
    assert raw(n,A) <= len(S)+2


print('exceptional graphs: order and singleton set')
for n,E,S in exceptions():
    certificate(n,E,S)
    print(n,S)
C = cycle(list(range(6)))
assert min(raw(6,A) for A in orientations(C)) == 3
for mask in range(1,32):
    neigh = [i for i in range(5) if mask>>i & 1]
    if any(i not in neigh and (i+1)%5 not in neigh for i in range(5)):
        certificate(6,cycle(list(range(5)))+[(i,5) for i in neigh],[5,(neigh[0]+2)%5])
print('all checks passed')
