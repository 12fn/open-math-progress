"""Exact finite-field elimination and verification of the catalogue graph matches.

Standard library only. No network, CAS, heuristic tests or random choices.
Run under Python 3.10+ without -O.
"""
from itertools import combinations
from math import isqrt
from functools import cache

P = 65537
# Pins in isotropic coordinates, leg and side squares. Take a prefix for each n.
a = [13, 31, 79, 19, 58, 44]
b = [17, 27, 39, 73, 14, 25]
r = [37, 43, 29, 87, 80, 52]
t = [81, 51, 48, 91, 56, 32]

# n, one-based rank, adjacency integer, Laman number, pins and moving cycle
CAT = [
    (3, 4, 7916, 24, [1,4,5], [6,3,2]),
    (4, 380, 110888095, 112, [8,6,7,5], [3,1,4,2]),
    (5, 100585, 22163190449391, 480, [10,6,9,8,7], [5,4,1,2,3]),
    (6, 10055787, 46263522983743130878, 1984, [10,9,11,8,12,7], [1,2,6,3,5,4])
]

def catalogue(row):
    n, rank, code, count, pins, cycle = row
    assert sorted(pins+cycle) == list(range(1,2*n+1))
    pairs = list(combinations(range(1,2*n+1),2))
    assert code < 1 << len(pairs)
    edges = {e for k,e in enumerate(reversed(pairs)) if (code>>k)&1}
    for i,x in enumerate(cycle):
        edges.remove(tuple(sorted((x, cycle[i-1]))))
        edges.remove(tuple(sorted((x, pins[i]))))
    vertices = set(pins)
    assert all(set(e) <= vertices for e in edges)
    order = []
    base = 1
    while len(vertices)>2:
        v = min(v for v in vertices if sum(v in e for e in edges)==2)
        order.append(v)
        vertices.remove(v)
        edges = {e for e in edges if v not in e}
        base *= 2
    assert edges == {tuple(sorted(vertices))}
    print('  catalogue rank', rank, 'delete', order, 'to', sorted(vertices),
          'count', count, 'base', base)
    assert count % base == 0
    return count//base

# Polynomial coefficient lists in ascending order. Keep trailing zeros in
# fixed-degree resultants. Only the Euclidean algorithm needs trim().
def trim(h):
    while h and not h[-1]:
        h.pop()
    return h

def gcd_length(f,g):
    f,g = trim(f[:]),trim(g[:])
    while g:
        inv = pow(g[-1],-1,P)
        while len(f)>=len(g):
            q = f[-1]*inv % P
            offset = len(f)-len(g)
            for i,c in enumerate(g):
                f[i+offset] = (f[i+offset]-q*c)%P
            trim(f)
        f,g = g,f
    return len(f)

def coprime(f,g):
    return gcd_length(f,g)==1

def simple(h):
    return coprime(h, [i*h[i]%P for i in range(1,len(h))])

@cache
def basis(d):
    # binomial(x,d)
    if not d:
        return (1,)
    h = (0,)+basis(d-1)+(0,)
    return tuple((h[i]-(d-1)*h[i+1])*pow(d,-1,P)%P for i in range(d+1))

def interp(values):
    # Exact interpolation at 0,1,...,d by forward differences.
    out = [0]*len(values)
    for d in range(len(values)):
        for i,c in enumerate(basis(d)):
            out[i] = (out[i] + c*values[0])%P
        values = [(y-x)%P for x,y in zip(values,values[1:])]
    return out

def res(h,quad):
    # Res_z(h,c+b*z+a*z^2), nominal degrees m and 2. Use the norm in
    # F_p[z]/(a*z^2+b*z+c) with leading coefficient accounted for.
    c,b,a = quad
    m = len(h)-1
    if not a:
        # One root of the quadratic has gone to infinity.
        v = h[-1]
        d = 1
        for e in reversed(h[:-1]):
            d = -b*d%P
            v = (c*v+d*e)%P
        return h[-1]*v%P
    inv = pow(a,-1,P)
    B,C = b*inv%P,c*inv%P
    u,v = h[-1],0
    for e in reversed(h[:-1]):
        u,v = (e-C*v)%P,(u-B*v)%P
    return pow(a,m,P)*(u*u-B*u*v+C*v*v)%P

def edge(i,n,x,y):
    j = (i+1)%n
    return ((a[i]-a[j]+x-y)*((b[i]-b[j])*x*y+r[i]*y-r[j]*x)
            -t[i]*x*y)%P

def quadratic(f):
    h,plus,minus = f(0),f(1),f(-1)
    linear = (plus-minus)*((P+1)//2)%P
    return h,linear,(plus-h-linear)%P

def sample(n,x):
    h = quadratic(lambda y: edge(0,n,x,y))
    endpoints = [h[0],h[-1]]
    for i in range(1,n):
        def evaluate(y):
            return res(h,quadratic(lambda z: edge(i,n,z,y)))
        if i==n-1:
            return endpoints+[evaluate(x)]
        h = interp([evaluate(y) for y in range(2*(len(h)-1)+1)])
        endpoints += [h[0],h[-1]]

def eliminate(n):
    degree_bound = 2**(n+1)
    rows = [sample(n,x) for x in range(degree_bound+1)]
    *ends,closure = [interp(col) for col in zip(*rows)]
    assert closure[:2]==[0,0] and closure[-2:]==[0,0]
    h = closure[2:-2]
    assert h[0] and h[-1] and simple(h)
    # No branch at a root of h can encounter zero or infinity.
    for i,g in enumerate(ends):
        assert len(trim(g[:]))<=1+2**(i//2+1)
        assert coprime(g,h)
    # The remaining norm projects by the authors' squared distance.
    A,B = a[0]-a[1],b[0]-b[1]
    assert A*B*r[0]%P
    e = interp([res(h,(A*r[0]%P,(A*B+r[0]-s)%P,B%P))
                for s in range(len(h))])
    assert e[-1] and simple(e)
    print('  x degree',len(trim(closure[:]))-1,'zero order 2',
          'torus',len(h)-1,'s degree',len(e)-1,'both squarefree',
          'endpoint gcd tests',len(ends))
    return len(h)-1

def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    assert all(P % q for q in range(2,isqrt(P)+1))
    print('characteristic',P)
    for row in CAT:
        n = row[0]
        print('n =',n)
        computed = eliminate(n)
        assert computed == catalogue(row) == 2**(n+1)-4
    print('PASS')

if __name__=='__main__':
    main()
