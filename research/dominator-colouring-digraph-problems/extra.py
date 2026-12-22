"""Cross-check small cited cases and the worked example from the definition."""
from raw import orientations, raw, valid
from tree import solve
assert __debug__


def path(n):
    return [(i, i+1) for i in range(n-1)]


def check(n, E, least, fixed):
    assert raw(n,E) == fixed
    assert min(raw(n,A) for A in orientations(E)) == least
    print(n,least,fixed)


print('paths n, minimum, directed')
for n in range(4,11):
    check(n,path(n),3 if n == 6 else n//4+2+(n%4>=2),n)
print('cycles n, minimum, directed')
for n in range(3,11):
    check(n,path(n)+[(n-1,0)],{4:2,5:3,6:3}.get(n,(n+3)//4+2),n)
assert valid(5,[(1,0),(4,0),(2,1),(2,3),(4,3)],[0,1,2,1,2])
print('worked example n, minimum, directed spine')
E = path(6)+[(2,6)]
check(7,E,4,6)
assert valid(7,E,[0,1,2,3,4,5,3])
U = [(0,1),(2,1),(2,3),(4,3),(4,5),(2,6)]
assert valid(7,U,[0,1,0,2,0,2,3]) and raw(7,U)==4
for A,free,v in [(E,True,4),(U,False,4),(E,False,6)]:
    c,arcs,f = solve(7,A,free)
    assert c == len(set(f)) == v and valid(7,arcs,f)
print('worked example passed')


def minimum_certificate(n, A, expected):
    # Upper bound by the raw fixed solver. An exhaustive cheaper-palette
    # search applies to every orientation, as properness ignores directions.
    from itertools import product
    assert raw(n, A) == expected
    for f in product(range(expected-1), repeat=n):
        assert any(f[u] == f[v] for u,v in A)
    print(n, len(A), expected, (expected-1)**n)


print('all orientations via properness: order, edges, minimum, cheaper assignments')
for n in (7,8):
    minimum_certificate(n+1,path(n)+[(n-1,0)]+[(i,n) for i in range(n)],3+n%2)
for k,r in [(2,2),(3,0),(3,1),(3,2)]:
    n = 3*k+r
    Y = {i for i in range(3*k) if (i//k+i%k)%2 == 0}
    minimum_certificate(n,[(i,j) for i in range(n) if i not in Y for j in Y],2)
print('all checks passed')
