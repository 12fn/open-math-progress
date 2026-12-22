"""Integer polynomial certificate for (20), (22), (23) of timing.md."""
from math import comb


class P(dict):
    """Sparse coefficients of b^i r^j."""
    def __init__(self, value):
        if isinstance(value, int):
            value = {(0, 0): value}
        super().__init__((k, v) for k, v in value.items() if v)

    def __add__(self, z):
        z = P(z)
        return P({k: self.get(k, 0) + z.get(k, 0) for k in self.keys() | z.keys()})

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.items()})

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return (-self) + z

    def __mul__(self, z):
        d = {}
        for (i, j), x in self.items():
            for (m, n), y in P(z).items():
                k = i + m, j + n
                d[k] = d.get(k, 0) + x*y
        return P(d)

    __rmul__ = __mul__


b, r = P({(1, 0): 1}), P({(0, 1): 1})
a = 1-b
t = (1+b)*(2+b)
e = 1+b-a*r*r*(1-r)


def rows(d, k):
    # W*t, x*e*t from definition and (20)
    w = (d-a*k)*(2+b) + 2*a*r*k*(1+b)
    x = r*(2*d*t-a*(1-r*r)*(t*k+r*w)) + 2*a*b*r*r*k*(1+b)
    # (22) times e*t, (23) upper bound minus K times e*t*t
    f = (1-r)*(d-(1+b)*k)*e*t + w*e + r*(b+a*r)*(r*w*e-x)
    h = ((2+b)*d-k*t)*e*t + b*a*(d*e*t+a*r*x)
    return f, h


def check(name, p):
    # b=B/(1+B), r=R/(1+R), multiply by (1+B)^m (1+R)^n.
    m = max(i for i, j in p)
    n = max(j for i, j in p)
    coeff = [sum(v*comb(m-i, s-i)*comb(n-j, u-j)
                 for (i, j), v in p.items() if i <= s and j <= u)
             for s in range(m+1) for u in range(n+1)]
    if min(coeff) < 0 or max(coeff) <= 0:
        raise ArithmeticError((name, min(coeff), max(coeff)))
    print(name, 'degrees', m, n, 'positive terms', sum(v > 0 for v in coeff),
          'total', sum(coeff))


if __name__ == '__main__':
    f0, h0 = rows(1, 0)
    f1, h1 = rows(0, 1)
    check('-f1', -f1)
    check('-h1', -h1)
    check('f1*h0-f0*h1', f1*h0-f0*h1)
