"""Exact certificates for the maximum sets beyond the self-testing decisions."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import json


def gram_forms(n):
    with open('base/grams.json') as f:
        _, G = json.load(f)[str(n)]
    for i, r in enumerate(G):
        indices = [u for u in range(16) if u.bit_count() % 2 == i//8]
        yield {u:c for u,c in zip(indices, r) if c}


def bound(n, d, mod=101):
    # Rows of the degree-(d,d,d,d) relations in the monomial basis.
    # Leading monomials are taken in lexicographic order on sine exponents.
    pivots = {}
    for f in gram_forms(n):
        for e in product(range(d), repeat=4):
            row = {tuple(a + (i >> j & 1) for j,a in enumerate(e)): c % mod
                   for i,c in f.items() if c % mod}
            while row:
                j = max(row)
                if j not in pivots:
                    inv = pow(row[j], -1, mod)
                    pivots[j] = {k:v*inv % mod for k,v in row.items()}
                    break
                a = row[j]
                for k,v in pivots[j].items():
                    w = (row.get(k,0)-a*v) % mod
                    if w:
                        row[k] = w
                    else:
                        row.pop(k, None)
    return (d+1)**4 - len(pivots)


def rank(forms):
    # Rational row rank on monomials indexed by four bits
    pivots = {}
    for f in forms:
        r = [Q(f.get(i,0)) for i in range(16)]
        for i,v in pivots.items():
            r = [x-r[i]*y for x,y in zip(r,v)]
        if any(r):
            j = next(i for i,x in enumerate(r) if x)
            pivots[j] = [x/r[j] for x in r]
    return len(pivots)


def same_span(n, equations):
    rows = list(gram_forms(n))
    assert rank(rows) == rank(equations) == rank(rows+equations) == len(equations)


def continuous():
    # 301: two trilinear equations for c, two for d.
    eqs = []
    for missing, f in [
            (8, {0:2, 3:-1, 5:-1, 6:-2}),
            (8, {1:2, 2:1, 4:-2, 7:-2}),
            (4, {0:4, 3:1, 9:2, 10:-2}),
            (4, {1:1, 2:-1, 8:1, 11:-2})]:
        assert all(i & missing == 0 for i in f)
        for bit in (0, missing):
            eqs.append({i+bit:x for i,x in f.items()})
    same_span(301, eqs)
    same_span(857, [
        {0:1,3:1,5:1,6:1,9:1,10:1,12:-1,15:-1},
        {1:1,2:-1,4:-1,7:1,8:1,11:-1,13:1,14:-1}])

    for n in (3, 15, 60, 831):
        # Check z0 is absent. Also z1 is absent for 15 or paired with z2 for 60.
        k = 2 if n in (15, 60) else 1
        for s in range(16):
            if sum((-1)**((n >> x & 1)+(s & x).bit_count()) for x in range(16)):
                assert not (s & 1)
                if n == 15:
                    assert not (s & 2)
                if n == 60:
                    assert (s >> 1 & 1) == (s >> 2 & 1)
        # Set the first k lines horizontal. Each restricted parity kernel
        # is one-dimensional since it contains the nonzero attaining vector.
        for j in range(2):
            rows = [{i:c for i,c in f.items() if i % (1 << k) == 0}
                    for f in list(gram_forms(n))[8*j:8*j+8]]
            assert rank(rows) == (1 << (3-k))-1


def rational_det(base, det, n, start):
    # F and all mixed F_ij in Q[h]/(h^2-d) using even powers of sqrt(k).
    d, k, w = base.tangents()[n]
    f = base.X**2-d

    def rotated(mask):
        val = base.P(0)
        for x in base.E:
            z = x ^ mask
            coeff = base.c(n,x) * (-1)**((mask & z).bit_count())
            val += coeff * k**(z.bit_count()//2) * prod(
                base.P(w[i]) for i in range(5) if z >> i & 1)
        return val % f

    F = rotated(0)
    I = range(start,5)
    H = [[F if i == j else -rotated((1<<i) | (1<<j)) for j in I] for i in I]
    D = {25:Q(11,27), 27:Q(32,81), 3:Q(512,625)}.get(n, Q(1))
    assert (det(H) - D*F**len(I)) % f == base.P(0)


def check(base, det):
    for n in (25,27,854):
        assert bound(n,4) == 4
        rational_det(base, det, n, 0)
    for n in (23,300,6014):
        assert bound(n,2) == 2
    continuous()
    for n in (3,15,60,831):
        k = 2 if n in (15,60) else 1
        w = base.tangents()[n][2]
        assert all((z == 0) == (i < k) for i,z in enumerate(w))
        rational_det(base, det, n, k)

