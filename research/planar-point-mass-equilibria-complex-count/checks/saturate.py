"""Exact localized coordinate-algebra dimensions. See README.md for the reduction."""
from fractions import Fraction
from itertools import product
from math import prod, factorial
import json
import sys
from pathlib import Path


# Integer polynomials, constant first. The empty list is zero.
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    a = list(p) + [0] * max(0, len(q) - len(p))
    for i, c in enumerate(q):
        a[i] += c
    return trim(a)


def scale(p, c):
    return trim([c * x for x in p])


def mul(p, q):
    a = [0] * (len(p) + len(q))
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            a[i+j] += c * d
    return trim(a)


def evaluate(p, x):
    v = 0
    for c in reversed(p):
        v = x * v + c
    return v


def divrem(p, q):
    assert q and q[-1]
    a = [0] * max(0, len(p) - len(q) + 1)
    while len(p) >= len(q):
        j = len(p) - len(q)
        a[j] = Fraction(p[-1], q[-1])
        p = add(p, [0]*j + scale(q, -a[j]))
    return trim(a), p


def gcd_degree(p, q):
    while q:
        p, q = q, divrem(p, q)[1]
    return len(p) - 1


def axis(p, m):
    """Report degrees on y=0, including gcd degrees testing overlap with L=0."""
    degrees, overlaps = [], []
    for eps in product((-1, 1), repeat=len(p)):
        fx, ell = [0, 1], [1]
        d2, d3 = [1], [1]
        for a, b, s in zip(p, m, eps):
            u = [-a, 1]
            u2 = mul(u, u)
            u3 = mul(u, u2)
            fx = add(mul(fx, u2), scale(d2, -b*s))
            ell = add(mul(ell, u3), scale(d3, -b*s))
            d2, d3 = mul(d2, u2), mul(d3, u3)
        assert all(evaluate(fx, a) != 0 for a in p)
        overlaps.append(gcd_degree(fx, ell))
        degrees.append(len(fx)-1)
    return degrees, overlaps


def det(a):
    """Fraction-free Bareiss elimination over Z with row pivoting."""
    n = len(a)
    last, sign = 1, 1
    for k in range(n-1):
        row = next((i for i in range(k, n) if a[i][k]), None)
        if row is None:
            return 0
        if row != k:
            a[k], a[row] = a[row], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                num = pivot*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(num, last)
                assert rem == 0
        last = pivot
    return sign * a[-1][-1]


def interpolate(values):
    """Recover a polynomial in Z[t] from evaluations at 0,...,d."""
    p, falling = [], [1]
    for k in range(len(values)):
        c, r = divmod(values[0], factorial(k))
        assert r == 0
        p = add(p, scale(falling, c))
        values = [b-a for a, b in zip(values, values[1:])]
        falling = mul(falling, [-k, 1])
    return p


def det_at(p, m, h):
    # Multiplication by H sum_i c_i (r_i^2 - p_i^2), e_i=h_i r_i^2,
    # e_i^3=m_i^2 h_i. No divisions here, so h_i=0 is allowed.
    c = [p[2]-p[1], p[0]-p[2], p[1]-p[0]]
    assert sum(c) == sum(a*b for a, b in zip(c, p)) == 0
    diag = -prod(h) * sum(a*b*b for a, b in zip(c, p))
    moments = list(product(range(3), repeat=3))
    index = {a: i for i, a in enumerate(moments)}
    mat = [[0]*27 for _ in moments]
    for j, a in enumerate(moments):
        mat[j][j] = diag
        for i in range(3):
            b = list(a)
            b[i] = (a[i] + 1) % 3
            v = c[i] * prod(h[:i] + h[i+1:])
            if a[i] == 2:
                v *= m[i]**2 * h[i]
            mat[index[tuple(b)]][j] += v
    return det(mat)


def compute(p, m):
    n = len(p)
    assert len(m) == len(set(p)) == n and all(b > 0 for b in m)
    degrees, overlaps = axis(p, m)
    row = dict(centers=p, masses=m, axis_degrees=degrees, gcd_degrees=overlaps)
    if n == 1:
        assert p[0] != 0
        dim = 0
    elif n == 2:
        dim = 9 if all(p) else 0
    else:
        assert n == 3 and p[1] - p[0] == 1
        h = [[p[1], p[2]-p[1]], [-p[0], p[0]-p[2]], [0, 1]]
        assert all(f[1] for f in h)
        assert add(add(h[0], h[1]), h[2]) == [1]
        assert not add(add(scale(h[0], p[0]), scale(h[1], p[1])), scale(h[2], p[2]))
        def sample(t):
            return det_at(p, m, [evaluate(f, t) for f in h])
        poly = interpolate([sample(t) for t in range(82)])
        assert poly and len(poly) <= 82
        assert all(evaluate(poly, t) == sample(t) for t in (-3, -1, 103))
        row['determinant'] = poly
        # Strip every factor supported at a pole. Some h_i can be proportional.
        roots = sorted({Fraction(-a, b) for a, b in h})
        row['removed'] = {}
        for x in roots:
            v = 0
            while evaluate(poly, x) == 0:
                poly, rem = divrem(poly, [-x.numerator, x.denominator])
                assert not rem and poly
                v += 1
            row['removed'][str(x)] = v
        dim = len(poly)-1
    row['L_zero_length'] = 2*dim
    row['length'] = sum(row['axis_degrees']) + 2*dim
    return row


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    samples = [([1,2,4][:i], [2,3,5][:i]) for i in range(1,4)]
    samples += [([0,1],[2,3]), ([0,1,4],[2,3,5]), ([0,1,4],[2,1,2])]
    results = [compute(*case) for case in samples]
    for r in results:
        print(r['centers'], r['masses'], sum(r['axis_degrees']), '+',
              r['L_zero_length'], '=', r['length'], r.get('removed', {}))
    cert = Path(__file__).with_name('saturation.json')
    if sys.argv[1:] == ['--generate']:
        cert.write_text(json.dumps(results, indent=2) + '\n')
    else:
        assert len(sys.argv) == 1
        assert json.loads(cert.read_text()) == results
        print('Exact saturation checks passed.')


if __name__ == '__main__':
    main()
