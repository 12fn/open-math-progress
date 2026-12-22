"""Rational perturbations of the three-bit example in Theorem 4."""
from fractions import Fraction as F
from itertools import product
from math import log2, prod

cells = list(product(range(2), repeat=3))


def amounts(n):
    # The fitted law equals the observation by the parity product test.
    w = {(s, a, b): (5 + (2*a-1)*3*(s+b-1)) * (n + s*b)
         for s, a, b in cells}
    if prod(w[k] for k in cells if sum(k) % 2) != prod(w[k] for k in cells if not sum(k) % 2):
        raise ArithmeticError("fit failed")
    # The parameter epsilon = 3/10 of the page: P(A=1 | S=B=1) = 4/5.
    if F(w[1, 1, 1], w[1, 1, 1] + w[1, 0, 1]) != F(4, 5):
        raise ArithmeticError("not the published example")
    total = sum(w.values())

    def posterior(s, a=None, b=None):
        data = [(i, m) for (i, j, k), m in w.items()
                if a in (None, j) and b in (None, k)]
        return F(sum(m for i, m in data if i == s), sum(m for _, m in data))

    r, single = [0., 0.], [0., 0.]
    for (s, a, b), mass in w.items():
        prior = posterior(s)
        x, y, j = (posterior(s, a)/prior, posterior(s, b=b)/prior,
                   posterior(s, a, b)/prior)
        c = x*y/j
        for i, d in enumerate((1, -1)):
            if d*(y-1) > 0:
                single[i] += mass/total*d*log2(y)
                if all(d*(u-1) > 0 for u in (x, j, c)):
                    r[i] += mass/total*d*log2(c)
    return r, single


for n in (100, 10000, 1000000):
    r, b = amounts(n)
    if not all(v > .03 and 0 < t < .2/n for v, t in zip(r, b)):
        raise ArithmeticError((n, r, b))
    print(f"Weight factor 1 + 1/{n}, ratios (+, -) {r[0]/b[0]:.2f}, {r[1]/b[1]:.2f}")
