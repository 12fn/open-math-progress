"""Exact signed circular Hultman rows, using three auxiliary variables.

Only the Python standard library is needed. There are no input tables.
"""

import argparse
from math import comb, factorial
import sys


def triples(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            yield a, b, n - a - b


def moments(limit):
    """Yield lambda_n on all degree n monomials, starting at degree one."""
    old = {(1, 0, 0): 0, (0, 1, 0): 0, (0, 0, 1): -1}
    yield old
    for n in range(2, limit + 1):
        current = {}
        # Prefix for (i,k) at index (a,b,c) sums old entries with
        # the third coordinate fixed and i-coordinate from 0 to e_i-1.
        xy, xz, yz = {}, {}, {}
        for a, b, c in triples(n):
            left = old[a-1, b, c] if a else 0
            middle = old[a, b-1, c] if b else 0
            right = old[a, b, c-1] if c else 0
            xy[a,b,c] = xy[a-1,b+1,c] + left if a else 0
            xz[a,b,c] = xz[a-1,b,c+1] + left if a else 0
            yz[a,b,c] = yz[a,b-1,c+1] + middle if b else 0
            current[a,b,c] = (
                a*(2*a-1)*left + b*(2*b-1)*middle - c*(c+1)*right
                + 2*(a-b)*xy[a,b,c] - 2*(2*a+c)*xz[a,b,c]
                - 2*(2*b+c)*yz[a,b,c])
        old = current
        yield old


def factors(marks, h):
    """Integer polynomials 2^m m! [t^m] exp(h sum_j p_j t^j / (2j)).

    marks[j] is the exponent in p_j. Polynomials map exponents to coefficients.
    """
    f = [{0: 1}]
    for m in range(1, len(marks)):
        out = {}
        scale = h
        for j in range(1, m + 1):
            for e, value in f[m-j].items():
                key = e + marks[j]
                out[key] = out.get(key, 0) + scale * value
            scale *= 2 * (m - j)
        f.append({e: x for e, x in out.items() if x})
    return f


def add_product(out, left, right, scale):
    if scale:
        for i, x in left.items():
            sx = scale * x
            for j, y in right.items():
                out[i+j] = out.get(i+j, 0) + sx*y


def evaluate(n, weights, f, g):
    """Evaluate the integer formula in proof.md, checking exactness."""
    numerator = {}
    for c in range(n + 1):
        # First combine the two equal-charge factors for this c.
        pair = {}
        m = n - c
        for a in range(m//2 + 1):
            b = m - a
            weight = weights[a,b,c]
            if a != b:
                weight += weights[b,a,c]
            add_product(pair, f[a], f[b], weight * comb(m, a))
        add_product(numerator, pair, g[c], comb(n, c))
    denominator = (1 << n) * factorial(n) * factorial(n-1)
    result = {}
    for e, value in numerator.items():
        q, rem = divmod(value, denominator)
        if rem or q < 0:
            raise ArithmeticError((n, e, q, rem))
        if q:
            result[e] = q
    if sum(result.values()) != (1 << (n-1)) * factorial(n-1):
        raise ArithmeticError(f"wrong mass at {n}")
    return result


def series(limit, *, joint=False, all_sizes=False):
    """Yield (n, row3, row4, histogram). Histogram is None unless joint."""
    if limit < 1:
        raise ValueError("at least one gene required")
    base = limit + 1

    def tables(mark):
        marks = [mark(j) for j in range(limit + 1)]
        return factors(marks, 1), factors(marks, -2)

    if joint:
        full = tables(lambda j: (j % 2) + base*(j % 3 == 1) + base**2*(j % 3 == 2))
    else:
        third = tables(lambda j: j//2)
        fourth = tables(lambda j: 2*(j//3) + (j % 3 == 2))
    for n, weights in enumerate(moments(limit), start=1):
        if n != limit and not all_sizes:
            continue
        row3 = [0] * (n//2 + 1)
        row4 = [0] * ((n+1)//3 + 1)
        counts = None
        if joint:
            counts = {}
            for key, x in evaluate(n, weights, *full).items():
                rest, odd = divmod(key, base)
                r2, r1 = divmod(rest, base)
                counts[odd,r1,r2] = x
                row3[(n-odd)//2] += x
                row4[(n-r1-r2//2+2)//3] += x
        else:
            for d, x in evaluate(n, weights, *third).items():
                row3[d] = x
            for twice, x in evaluate(n, weights, *fourth).items():
                row4[(twice+1)//2] += x
        yield n, row3, row4, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of genes, at least 1")
    parser.add_argument("--joint", action="store_true",
                        help="include sparse histogram (odd, r1, r2, count)")
    parser.add_argument("--all", action="store_true", help="also print smaller sizes")
    args = parser.parse_args()
    if args.n < 1:
        parser.error("at least one gene required")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)  # allow decimal output for large n
    for n, row3, row4, counts in series(args.n, joint=args.joint, all_sizes=args.all):
        print(n, 3, *row3)
        print(n, 4, *row4)
        if counts is not None:
            for key in sorted(counts):
                print(n, "joint", *key, counts[key])


if __name__ == "__main__":
    main()
