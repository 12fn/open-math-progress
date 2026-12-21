"""Replay each certificate with binomial expansion and the Euclidean resultant."""
import json
from fractions import Fraction
from math import gcd, comb, prod, isqrt
from pathlib import Path
from cases import CASES, PRIME, SINGULAR


def mul(f,g):
    v = [0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            v[i+j] += a*b
    return v


def power(u,v,n):
    # (u+v*x)^n, low coefficients first
    return [comb(n,i)*u**(n-i)*v**i for i in range(n+1)]


def specialize(case,t):
    mod,p,q,r,s,(a,b,c,d,m,n) = case
    # x = h1. The missing first force multiplier is 1-t-x.
    f = [0]*q + mul(power(a+(b-a)*(1-t),a-b,p),power(c+(d-c)*(1-t),c-d,p))
    g = mul(power(1-t,-1,s),mul(power(b,a-b,r),power(d,c-d,r)))
    f[0] -= m**q*t**(2*p)
    g[0] -= n**s*t**(2*r)
    if mod:
        return [a % mod for a in f], [a % mod for a in g]
    return list(map(Fraction,f)),list(map(Fraction,g))


def euclidean(f,g,mod):
    out = 1
    while len(g)>1:
        m,n = len(f)-1,len(g)-1
        inv = pow(g[-1],-1,mod) if mod else 1/g[-1]
        while len(f) >= len(g):
            c = f[-1]*inv
            j = len(f)-len(g)
            for i,a in enumerate(g):
                f[i+j] -= c*a
                if mod:
                    f[i+j] %= mod
            assert f[-1] == 0
            while f and not f[-1]:
                f.pop()
        if not f:
            return 0
        out *= (-1)**(m*n)*g[-1]**(m-len(f)+1)
        if mod:
            out %= mod
        f,g = g,f
    out *= g[0]**(len(f)-1)
    return out % mod if mod else out


def evaluate(a,t,mod=0):
    y = 0
    for c in reversed(a):
        y = t*y+c
        if mod:
            y %= mod
    return y


def check_singular(case,poly):
    # Direct witness for a nonreduced solution, independent of determinant interpolation.
    mod,p,q,r,s,(a,b,c,d,m,n) = case
    assert not mod and case[-1] == SINGULAR
    z,w,u,v = -64,-10,8,4
    assert u**q == (z-a)*(w-c) and v**s == (z-b)*(w-d)
    h,k = Fraction(m,u**p),Fraction(n,v**r)
    assert z == h*(z-a)+k*(z-b) and w == h*(w-c)+k*(w-d)
    e,j = Fraction(p,q),Fraction(r,s)
    diag = 1 + (e-1)*h + (j-1)*k
    upper = e*h*(z-a)/(w-c) + j*k*(z-b)/(w-d)
    lower = e*h*(w-c)/(z-a) + j*k*(w-d)/(z-b)
    assert diag**2 == upper*lower and upper != 0
    t = 1-h-k
    assert t == Fraction(9,2)
    for expected_zero in (True,True,False):
        assert (evaluate(poly,t) == 0) == expected_zero
        poly = [i*y for i,y in enumerate(poly) if i]


def verify(case,row):
    mod,p,q,r,s,(a,b,c,d,m,n) = case
    assert json.loads(json.dumps(case)) == row['input']
    assert p>q>0 and r>s>0 and gcd(p,q)==gcd(r,s)==1
    delta = prod([a,b,c,d,m,n,a-b,c-d,a*d-b*c])
    assert delta and (mod == 0 or mod == PRIME and delta % mod)
    bound = (2*p+q)*(2*r+s)
    poly = row['coeffs']
    assert 1 <= len(poly) <= bound+1 and poly[-1]
    assert all(type(y) is int and (not mod or 0 <= y < mod) for y in poly)
    assert not mod or bound < mod
    for t in range(-bound-1,0):
        f,g = specialize(case,t)
        assert f[-1] and g[-1]
        assert evaluate(poly,t,mod) == euclidean(f,g,mod), (case,t)
    degree = len(poly)-1
    order = next(i for i,c in enumerate(poly) if c)
    e,j = Fraction(p,q),Fraction(r,s)
    N = q*s*(1+(e+j)**2-(e-1)**2-(j-1)**2)
    assert degree-order == N
    assert degree == bound-2*q*s and order == 2*p*r
    if case[-1] == SINGULAR:
        check_singular(case,poly)
    return (str(e), str(j), mod or 'Q',degree,order,int(N))


def main():
    assert all(PRIME % k for k in range(2,isqrt(PRIME)+1))
    parts = [json.loads(Path(__file__).with_name(f'part{i}.json').read_text()) for i in range(3)]
    assert [len(part) for part in parts] == [len(CASES[i::3]) for i in range(3)]
    print('e1 e2 field deg ord length')
    for i,case in enumerate(CASES):
        print(*verify(case,parts[i%3][i//3]),flush=True)
    # A change at a non-extremal coefficient keeps degree and order untouched.
    for j in (0,2):
        bad = parts[j][0]
        bad['coeffs'][-2] += 1
        try:
            verify(CASES[j],bad)
        except AssertionError:
            continue
        raise RuntimeError('undetected polynomial mutation')
    print('Two-site certificates passed, including the double point and two mutation tests.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
