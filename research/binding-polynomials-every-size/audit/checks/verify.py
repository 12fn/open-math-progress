"""Verify geometric solutions in F_p[z]/(f) from solve.cpp. Use plain Python."""
from itertools import combinations, permutations, product
from math import prod, isqrt
from collections import Counter
import sys

paper = sys.argv[1:] == ['paper']
p = 1000000123 if paper else 1000000007
assert all(p % k for k in range(2, isqrt(p)+1))

def coprime(a, b):
    a, b = list(a), list(b)
    while True:
        while b and not b[-1]:
            b.pop()
        if not b:
            return len(a) == 1 and a[0] != 0
        q = pow(b[-1], -1, p)
        while len(a) >= len(b):
            t = a.pop()*q % p
            k = len(a)-len(b)+1
            for i in range(len(b)-1):
                a[k+i] = (a[k+i]-t*b[i]) % p
        a, b = b, a

def subsets(n, a):
    return combinations(range(n), a)

def elt(v, k):
    return sum(prod(t) for t in combinations(v, k)) % p

def verify(line):
    data = iter(map(int,line.split()))
    def take(k):
        return tuple(next(data) for _ in range(k))
    n, depth, size, rank, d = take(5)
    g, h, u, v, y = take(n), take(3), take(n), take(3), take(2*(n-1))
    assert all(0 < a < p for a in g+h+u+v)
    assert all(len(set(x)) == len(x) for x in [g,h,u,v])
    assert (prod(g)*prod(v)-prod(h)*prod(u)) % p == 0
    f = [(-x) % p for x in take(d)] + [1]
    assert coprime(f, [i*x % p for i,x in enumerate(f)][1:])
    zero = [0]*d
    one = [1]+zero[:-1]

    def times(a,b):
        c = [0]*(2*d-1)
        for i,x in enumerate(a):
            if x:
                for j,t in enumerate(b):
                    c[i+j] += x*t
        for i in range(d-2,-1,-1):
            t = c[i+d] % p
            if t:
                for j in range(d):
                    c[i+j] -= t*f[j]
        return [x % p for x in c[:d]]

    def accum(a,b,r):
        return [(x+r*t) % p for x,t in zip(a,b)]

    def multiply(iterable, a=one):
        for b in iterable:
            a = times(a,b)
        return a

    w, iw = {}, {}
    for i,j in product(range(n-1), range(2)):
        w[i,j], iw[i,j] = list(take(d)), list(take(d))
        assert times(w[i,j],iw[i,j]) == one
    assert next(data,None) is None and w[0,0] == [0]+one[:-1]
    for i in range(n-1):
        w[i,2] = accum(zero, times(iw[i,0],iw[i,1]), u[i]*pow(g[i],-1,p)%p)
    for j in range(2):
        w[n-1,j] = accum(zero, multiply(iw[i,j] for i in range(n-1)), v[j]*pow(h[j],-1,p)%p)
    c = v[2]*pow(h[2],-1,p)*prod(g[:-1])*pow(prod(u[:-1]),-1,p)%p
    w[n-1,2] = accum(zero, multiply(w[i,j] for i,j in iw), c)
    for i in range(n):
        assert accum(zero,multiply(w[i,j] for j in range(3)),g[i]) == accum(zero,one,u[i])
    for j in range(3):
        assert accum(zero,multiply(w[i,j] for i in range(n)),h[j]) == accum(zero,one,v[j])
    # Direct microstates, including both axes, both opposite edges and constant.
    Jac = []
    target = []
    for a,b in product(range(n+1),range(4)):
        if a == 0: goal = elt(h,b)
        elif b == 0: goal = elt(g,a)
        elif a == n: goal = prod(g)*elt(v,b)%p
        elif b == 3: goal = prod(h)*elt(u,a)%p
        else: goal = y[2*(a-1)+b-1]
        target.append(goal)
        val = zero
        interior = 0<a<n and 0<b<3
        row = [zero]*len(iw)
        for I,J in product(subsets(n,a),subsets(3,b)):
            t = multiply(w[i,j] for i,j in product(I,J))
            s = prod(g[i] for i in I)*prod(h[j] for j in J)%p
            val = accum(val,t,s)
            if interior:
                for k,(i,j) in enumerate(iw):
                    e = ((i in I)-(n-1 in I))*((j in J)-(2 in J))
                    row[k] = accum(row[k],t,e*s)
        assert val == accum(zero,one,goal)
        if interior:
            Jac.append(row)
    # Determinant of the reduced logarithmic Jacobian must be a unit.
    det = zero
    for q in permutations(range(len(Jac))):
        sg = (-1)**sum(x>y for x,y in combinations(q,2))
        det = accum(det, multiply(Jac[i][j] for i,j in enumerate(q)), sg)
    assert coprime(f, det)
    return n, (g,h,tuple(target)), (u,v), (depth,size,rank,d)

targets, results = {}, ({2:{}} if paper else {2:{},3:{}})
for line in sys.stdin:
    n,target,pair,stat = verify(line)
    if paper:
        # Rows g = (11,13), columns h = (2,3,5), including constant and axes
        assert target == ((11,13),(2,3,5),(1,10,31,30,24,71,73,79,143,101,103,107))
    assert target == targets.setdefault(n,target) and pair not in results[n]
    results[n][pair] = stat
for n,tbl in results.items():
    u,v = next(iter(tbl))
    assert set(tbl) == set(product(permutations(u),permutations(v)))
    print('n', n, 'coefficients (a outer, b inner)', targets[n][2])
    print('distribution (depth, columns, rank, degree)', dict(Counter(tbl.values())))
    print(len(tbl),'assignments checked, total distinct simple solutions',sum(s[-1] for s in tbl.values()))
