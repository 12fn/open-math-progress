#!/usr/bin/env python3
"""Standalone Python 3 checker. No dependence on the programs in search/."""
import sys
from pathlib import Path

def require(ok, message):
    if not ok:
        raise ValueError(message)

def prime_power(q):
    if q < 2:
        return False
    p = next(i for i in range(2, q+1) if q%i == 0)
    while q%p == 0:
        q //= p
    return q == 1

def field(q, f):
    # Polynomial arithmetic, coefficient vectors constant term first.
    require(prime_power(q) and 1 <= f < q, 'bad field header')
    p = next(i for i in range(2, q+1) if q%i == 0)
    d = 1
    while p**d < q:
        d += 1
    V = [[i//p**j%p for j in range(d)] for i in range(q)]
    def encode(v):
        return sum(x%p * p**j for j,x in enumerate(v))
    def product(v,w):
        z = [0]*(2*d-1)
        for i,a in enumerate(v):
            for j,b in enumerate(w):
                z[i+j] += a*b
        for h in reversed(range(d,len(z))):
            for j,c in enumerate(V[f]):
                z[h-d+j] -= z[h]*c
        return encode(z[:d])
    mul = [[product(v,w) for w in V] for v in V]
    add = [[encode([a+b for a,b in zip(v,w)]) for w in V] for v in V]
    # F_p[X]/(X^d+f) is a commutative ring. Check it is a field.
    require(all(1 in row for row in mul[1:]), 'non-field')
    inv = [0]+[row.index(1) for row in mul[1:]]
    return mul, add, inv, [row.index(0) for row in add]

def incidence(q, f):
    M,A,I,D = field(q,f)
    # Homogeneous points and covectors, in certificate order.
    def norm(v):
        s=I[next(x for x in v if x)]
        return tuple(M[x][s] for x in v)
    P = [(x,y,1) for x in range(q) for y in range(q)]
    P += [(1,m,0) for m in range(q)]+[(0,1,0)]
    L = [(m,D[1],b) for m in range(q) for b in range(q)]
    L += [(1,0,D[x]) for x in range(q)]+[(0,0,1)]
    idx = {norm(v):i for i,v in enumerate(P)}
    n=q*q+q+1
    require(len(idx)==len(set(map(norm,L)))==n,'projective indexing')
    g=[[] for _ in range(2*n)]
    for l,u in enumerate(L,n):
        j=next(i for i,x in enumerate(u) if x)
        a,b=[i for i in range(3) if i!=j]
        for s,t in [(1,t) for t in range(q)]+[(0,1)]:
            v=[0]*3
            v[a],v[b]=s,t
            v[j]=M[I[u[j]]][D[A[M[s][u[a]]][M[t][u[b]]]]]
            r=idx[norm(v)]
            g[r].append(l)
            g[l].append(r)
    require(all(len(set(row))==len(row)==q+1 for row in g),'degrees')
    return g

def read(path):
    rows=Path(path).read_text().splitlines()
    require(len(rows)==3,'expected header and two rows')
    (q,k,f),P,L=[list(map(int,s.split())) for s in rows]
    require(len(P)==len(L)==q*q+q+1, 'vector length')
    return q,k,f,P+L

def verify(k, g, c):
    require(len(c)==len(g) and set(c)==set(range(k)), 'colour range')
    seen={}
    for i,row in enumerate(g):
        S=frozenset(c[j] for j in row)
        require(c[i] not in S, f'improper at {i}')
        key=(c[i],S)
        if key in seen:
            raise ValueError(f'signature collision at {seen[key]} and {i}')
        seen[key]=i

def check_one(path, expected=None):
    q,k,f,c=read(path)
    require(expected is None or q==expected, 'order')
    g=incidence(q,f)
    verify(k,g,c)
    print(f'{q:2}  {k:2}  {len(c):5} signatures OK')
    return k

if __name__=='__main__':
    if sys.argv[1:]:
        for filename in sys.argv[1:]:
            check_one(filename)
    else:
        for q in range(2,81):
            if prime_power(q):
                k=check_one(f'certificates/{q}.txt',q)
                target={2:5,3:5,4:6,5:6}.get(q, q if q<23 else (q+1)//2)
                require(k<=target, 'target')
