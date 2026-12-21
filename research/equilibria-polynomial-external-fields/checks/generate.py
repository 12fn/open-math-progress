"""Generate the full integer resultants using Sylvester determinants."""
from cases import CASES
from math import comb, factorial
import json


def add(a, b, sign=1):
    out = a[:] + [0]*max(0, len(b)-len(a))
    for i, x in enumerate(b):
        out[i] += sign*x
    return out


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def power(a, n):
    v = [1]
    for _ in range(n):
        v = mul(v, a)
    return v


def rows(case, t):
    data, f, g = case
    def poly(row):
        out = [0]
        for c, i, j in row:
            out = add(out, [0]*i + [c*comb(j, k)*t**(j-k) for k in range(j+1)])
        return out
    F, G = poly(f), poly(g)
    P = [add(mul(F, [t-1, 1]), mul(G, [-1, 1]), -1),
         add(mul(G, [0, 1]), mul(F, [t, 1]), -1)]
    def row(i):
        p, q, m = data[i]
        xy = mul([-i, 1], [t-i, 1])
        return add(mul(power(P[i], q), power(xy, p)), [-(m*t)**q])
    return row(0), row(1)


def resultant(f, g):
    m, n = len(f)-1, len(g)-1
    mat = [[0]*i + a[::-1] + [0]*(k-i-1)
           for a, k in ((f, n), (g, m)) for i in range(k)]
    N = m+n
    den, sign = 1, 1
    for i in range(N-1):
        if not mat[i][i]:
            j = next((k for k in range(i+1, N) if mat[k][i]), None)
            if j is None:
                return 0
            mat[i], mat[j] = mat[j], mat[i]
            sign *= -1
        row = mat[i]
        for j in range(i+1, N):
            r = mat[j]
            for k in range(i+1, N):
                r[k], rem = divmod(r[k]*row[i]-r[i]*row[k], den)
                assert not rem
        den = row[i]
    return sign*mat[-1][-1]


def interpolate(values):
    out, basis = [0], [1]
    i = 0
    while values:
        scale, rem = divmod(values[0], factorial(i))
        assert not rem
        out = add(out, [x*scale for x in basis])
        basis = mul(basis, [-i, 1])
        values = [b-a for a, b in zip(values, values[1:])]
        i += 1
    while out and not out[-1]:
        out.pop()
    assert out
    return out


def main():
    for name, case in CASES.items():
        f, g = rows(case, 0)
        bound = (len(f)-1)*(len(g)-1)
        cert = interpolate([resultant(*rows(case, t)) for t in range(bound+1)])
        with open(f'checks/{name}.json', 'w') as file:
            json.dump(cert, file)
            file.write('\n')
        order = next(i for i, a in enumerate(cert) if a)
        print(name, bound, len(cert)-1, order, len(cert)-1-order, flush=True)


if __name__ == '__main__':
    main()
