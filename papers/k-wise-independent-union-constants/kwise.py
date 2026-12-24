"""The one-variable problem in exact arithmetic. Standard library only.

A_k(S) is the largest P(Z = 0) for an integer variable Z >= 0 with E Z(Z-1)...(Z-j+1) = S^j for j = 1, ..., k.
For even k it is the minimum of mean(r) over the polynomials r that vanish on k/2 disjoint pairs {a, a+1} and have r(0) = 1.
Polynomials in z are given by their values at 0, 1, ..., k; the mean under the Poisson law is then a polynomial in S."""
from fractions import Fraction as F


def mean_poly(values):
    """Coefficients (in S) of the Poisson mean of the polynomial q with q(j) = values[j]: the j-th one is (difference of order j)/j!."""
    row, out, fact = list(values), [], 1
    for j in range(len(values)):
        fact *= max(j, 1)
        out.append(F(row[0]) / fact)
        row = [y - x for x, y in zip(row, row[1:])]
    return out


def at(poly, S):
    v = F(0)
    for a in reversed(poly):
        v = v * S + a
    return v


def test_poly(W):
    """Poisson mean of r(z) = product of (1 - z/x) over x in W, as a polynomial in S."""
    vals = []
    for z in range(len(W) + 1):
        v = F(1)
        for x in W:
            v *= F(x - z, x)
        vals.append(v)
    return mean_poly(vals)


def weights(W, S):
    """The weights on {0} and W of the signed law that has the right moments up to order k = len(W)."""
    out = {0: at(test_poly(W), S)}
    for x in W:
        vals = []
        for z in range(len(W) + 1):
            v = F(z, x)
            for y in W:
                if y != x:
                    v *= F(z - y, x - y)
            vals.append(v)
        out[x] = at(mean_poly(vals), S)
    return out


def best(k, S, start=None):
    """The best set W of k/2 pairs at the rational point S, by exchange steps. All weights of the result are >= 0, so it is optimal."""
    W = list(start) if start else list(range(1, k + 1))
    for _ in range(10000):
        w = weights(W, S)
        bad = min(W, key=lambda x: w[x])
        if w[bad] >= 0:
            return W, w
        low = high = bad
        while low - 1 in W:
            low -= 1
        while high + 1 in W:
            high += 1
        new = low - 1 if (bad - low) % 2 else high + 1
        W = sorted([y for y in W if y != bad] + [new])
    raise RuntimeError("no optimal pairs found")
