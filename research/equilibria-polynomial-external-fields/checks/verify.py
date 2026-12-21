"""Standalone exact certificate replay. Only inputs shared with generator."""
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import json
from cases import CASES

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def value(poly, x):
    a = 0
    for c in reversed(poly):
        a = a*x+c
    return a


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def resultant(f, g):
    # Exact Euclidean recurrence, keeping a primitive integer remainder.
    if not f or not g:
        return 0
    m, n = len(f)-1, len(g)-1
    if n == 0:
        return g[0]**m
    if m < n:
        return (-1)**(m*n)*resultant(g, f)
    r = f[:]
    scale = Fraction(1)
    while len(r) > n:
        b = r[-1]
        j = len(r)-1-n
        r = [c*g[-1] for c in r]
        for i, c in enumerate(g):
            r[i+j] -= b*c
        trim(r)
        if not r:
            return 0
        common = gcd(*r)
        r = [c//common for c in r]
        scale *= Fraction(g[-1], common)
    # r = scale * (f mod g)
    ans = (-1)**(m*n)*g[-1]**(m+1-len(r))*resultant(g, r)/scale**n
    assert ans.denominator == 1
    return ans.numerator


def interpolate(vals):
    # Lagrange via repeated synthetic divisions of product (x-i).
    product = [1]
    for i in range(len(vals)):
        product = [0]+product
        for k in range(len(product)-1):
            product[k] -= i*product[k+1]
    coeff = [Fraction(0)]*len(vals)
    for i, v in enumerate(vals):
        basis = product[1:]
        for k in range(len(basis)-2, -1, -1):
            basis[k] += i*basis[k+1]
        factor = Fraction(v, value(basis, i))
        for k, c in enumerate(basis):
            coeff[k] += c*factor
    assert all(c.denominator == 1 for c in coeff)
    return [c.numerator for c in coeff]


def ev(row, x, y):
    return sum(c*x**i*y**j for c, i, j in row)


def dx(row, x, y):
    return sum(i*c*x**(i-1)*y**j for c, i, j in row if i)


def check_special(name, case, poly):
    data, f, g = case
    if name == 'site':
        assert ev(f, 0, 0) == ev(g, 0, 0) == 0
    if name == 'repeated':
        assert ev(f, 0, 3) == 0 and ev(g, 0, 3) != 0
        assert sum(c*j*3**(j-1) for c, i, j in f if not i and j) == 0
    if name == 'singular':
        x, y = 2, 8
        weights, exps = [], []
        for i, ((p, q, m), r) in enumerate(zip(data, [4, 7])):
            assert r**q == (x-i)*(y-i)
            weights.append(Fraction(m, r**p))
            exps.append(Fraction(p, q))
        assert ev(f, x, y) == sum(h*(x-i) for i, h in enumerate(weights))
        assert ev(g, x, y) == sum(h*(y-i) for i, h in enumerate(weights))
        assert dx(f, x, y) == sum(h*(1-e) for h, e in zip(weights, exps))
        assert dx(g, x, y) == sum(-h*e*(y-i)/(x-i)
                                   for i, (h, e) in enumerate(zip(weights, exps)))
        for n in range(3):
            assert (value(poly, y-x) == 0) == (n < 2)
            poly = [i*c for i, c in enumerate(poly) if i]


def verify(name, case, poly):
    data, f, g = case
    assert len(data) == 2
    assert all(p > q >= 1 and gcd(p, q) == 1 and m for p, q, m in data)
    d = max(i+j for c, i, j in f if c)
    assert d >= 1 and d == max(i+j for c, i, j in g if c)
    # Top forms in these cases use just x^d and y^d.
    def extremes(row):
        assert all(c == 0 or i+j < d or not i*j for c, i, j in row)
        return (sum(c for c, i, j in row if i == d),
                sum(c for c, i, j in row if j == d))
    a, b = extremes(f)
    c, e = extremes(g)
    assert (a*e == b*c) == (name == 'outside')
    assert a+b != c+e
    for k in range(d):
        assert sum(v for v, i, j in f if i+j == k) == sum(v for v, i, j in g if i+j == k)
    # F(x,x)-G(x,x) = (a+b-c-e)x^d, so t=y-x is a unit.
    def degrees(i):
        fline = [sum(v*i**u for v, u, j in f if j == k) for k in range(d+1)]
        gline = [sum(v*i**u for v, j, u in g if j == k) for k in range(d+1)]
        l, h = len(trim(fline))-1, len(trim(gline))-1
        assert l in (d-1, d) and h in (d-1, d)
        return l+h
    sums = [degrees(i) for i in range(2)]
    degs = [(d+1)*q+2*p for p, q, m in data]
    D = prod(degs)
    assert poly and 0 < len(poly) <= D+1 and poly[-1]
    assert all(type(u) is int for u in poly)

    def specialize(i, t):
        p, q, m = data[i]
        def at(x):
            y = x+t
            F, G = ev(f, x, y), ev(g, x, y)
            P = (y-1)*F-(x-1)*G if i == 0 else x*G-y*F
            return P**q*((x-i)*(y-i))**p-(m*t)**q
        coeff = interpolate([at(x) for x in range(degs[i]+1)])
        assert coeff[-1] == ((-1)**i*(a+b-c-e))**q
        return coeff

    for t in range(-1, -D-2, -1):
        assert value(poly, t) == resultant(specialize(0, t), specialize(1, t)), (name, t)
    order = next(i for i, v in enumerate(poly) if v)
    length = len(poly)-1-order
    Q = prod(q for p, q, m in data)
    exp = [Fraction(p, q) for p, q, m in data]
    expected = Q*(d*d+sum(exp)**2-sum((e-1)**2 for e in exp)
                  + sum(e*s for e, s in zip(exp, sums)))
    if name == 'outside':
        assert length == 36 and expected == 38
    else:
        assert length == expected
    check_special(name, case, poly)
    return D, len(poly)-1, order, length


def main():
    print("case             bound degree order length")
    for name, case in CASES.items():
        cert = json.loads(Path('checks', name+'.json').read_text())
        print(f"{name:16s}", " ".join(f"{x:5d}" for x in verify(name, case, cert)), flush=True)
        if name == 'singular':
            # Same degree, same initial order, unchanged order at 6.
            cert[-4] += 36
            cert[-3] -= 12
            cert[-2] += 1
            try:
                verify(name, case, cert)
            except AssertionError as error:
                assert error.args == ((name, -1),)
            else:
                raise ValueError("corrupted certificate passed")
    print('All exact checks passed, including rejection of altered coefficients.')


if __name__ == '__main__':
    main()
