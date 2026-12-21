"""Joint signed circular genome counts by chromosome number and k-break distance.

See proof.md. Standard library only. No input data or precomputed tables.
"""
import argparse
from collections import deque
from math import comb, factorial, prod
import sys


def triples(m):
    for a in range(m + 1):
        for b in range(m - a + 1):
            yield a, b, m - a - b


def moments(n):
    """Equation (9). Each tuple lists coefficients of u^1 through u^m."""
    old = {(1, 0, 0): (0,), (0, 1, 0): (0,), (0, 0, 1): (-1,)}
    for m in range(2, n + 1):
        current = {}
        xy, xz, yz = {}, {}, {}
        zero = (0,) * (m - 1)
        for a, b, c in triples(m):
            left = old[a-1, b, c] if a else zero
            mid = old[a, b-1, c] if b else zero
            right = old[a, b, c-1] if c else zero
            # Prefix in the first exponent of each pair, fixing the third.
            j = xy[a,b,c] = (tuple(x+y for x,y in zip(left, xy[a-1,b+1,c]))
                              if a else zero)
            l = xz[a,b,c] = (tuple(x+y for x,y in zip(left, xz[a-1,b,c+1]))
                              if a else zero)
            t = yz[a,b,c] = (tuple(x+y for x,y in zip(mid, yz[a,b-1,c+1]))
                              if b else zero)
            aa, bb, cc = a*(2*a-1), b*(2*b-1), -c*(c+1)
            ab, ac, bc = 2*(a-b), -2*(2*a+c), -2*(2*b+c)
            w = [0] * m
            for i in range(m - 1):
                w[i] += (aa*left[i] + bb*mid[i] + cc*right[i]
                         + ab*j[i] + ac*l[i] + bc*t[i])
                w[i+1] = a*left[i] + b*mid[i] + c*right[i]
            current[a,b,c] = tuple(w)
        old = current
    return old


def sequence(seed, v, shifts, limit):
    """Yield seed * F_m^(v) for 0 <= m <= limit by (14)."""
    yield seed
    q = len(shifts)
    # Random access circular buffer. At m the slot m % q holds m-q if m>=q.
    buf = [None] * q
    buf[0] = seed
    for m in range(1, limit + 1):
        out = {}
        scale = 1
        for j in range(1, min(m, q) + 1):
            factor = v * scale
            shift = shifts[j % q]
            for e, value in buf[(m-j) % q].items():
                key = e + shift
                out[key] = out.get(key, 0) + factor * value
            scale *= 2 * (m - j)
        if m > q:
            for e, value in buf[m % q].items():
                out[e] = out.get(e, 0) + scale * value
        buf[m % q] = {e:x for e,x in out.items() if x}
        yield buf[m % q]


def products(n, shifts):
    """One product for each triple with a<=b. Monomial indices in base n+1."""
    for c, z in enumerate(sequence({0:1}, -2, shifts, n)):
        for b, yz in enumerate(sequence(z, 1, shifts, n-c)):
            a = n - b - c
            if a <= b:
                (xyz,) = deque(sequence(yz, 1, shifts, a), maxlen=1)
                yield a, b, c, xyz


def marginal(n):
    """List the coefficients of u through u^n in (13)."""
    poly = [1]
    for i in range(1, n):
        poly = [2*i*x + y for x,y in zip(poly + [0], [0] + poly)]
    return poly


def decode(key, base, width):
    digits = []
    for _ in range(width):
        key, digit = divmod(key, base)
        digits.append(digit)
    if key:
        raise ArithmeticError("mark exponent overflow")
    return tuple(digits)


def inventory(n, q, *, omit_zero=False, weights=None):
    """Residue vector -> counts indexed by h-1. Optionally suppress p_0."""
    if n < 1 or q < 1:
        raise ValueError("n and modulus must be positive")
    if weights is None:
        weights = moments(n)
    base = n+1
    first = int(omit_zero)
    shifts = [0] * first + [base**i for i in range(q-first)]
    num = {}
    for a, b, c, poly in products(n, shifts):
        w = weights[a,b,c]
        if a != b:
            w = tuple(x+y for x,y in zip(w, weights[b,a,c]))
        scale = comb(n,c)*comb(n-c,a)
        factors = [(i, scale*x) for i,x in enumerate(w) if x]
        for key, x in poly.items():
            if key not in num:
                num[key] = [0] * n
            out = num[key]
            for i, f in factors:
                out[i] += f*x
    denominator = (1 << n)*factorial(n)*factorial(n-1)
    total = [0] * n
    result = {}
    for key, counts in num.items():
        digits = decode(key, base, q - first)
        for i, value in enumerate(counts):
            quotient, rem = divmod(value, denominator)
            if rem or quotient < 0:
                raise ArithmeticError((n, q, digits, i+1, quotient, rem))
            counts[i] = quotient
            total[i] += quotient
        if any(counts):
            result[digits] = tuple(counts)
    if total != marginal(n) or sum(total) != prod(range(1, 2*n, 2)):
        raise ArithmeticError(f"wrong chromosome totals at n={n}, q={q}")
    return result


def vectors(q, mass_limit, length_limit):
    """Counts on residues 2,...,q-1, budgeted by size and residue sum.

    Enumerate via nondecreasing lists with a stack of next choices.
    On entry to each node the stack records its ancestors and their cursors.
    """
    counts = [0] * (q-2)
    stack = []
    r, cost = 2, 0
    yield tuple(counts)
    while True:
        if r < q and cost + r <= mass_limit and len(stack) < length_limit:
            stack.append(r)
            cost += r
            counts[r-2] += 1
            yield tuple(counts)
        elif stack:
            r = stack.pop()
            counts[r-2] -= 1
            cost -= r
            r += 1
        else:
            break


def packing(n, q):
    """Equation (12) on the portion of the box with minimum weight <= n."""
    groups = []
    for g in vectors(q, n, q-1):
        mass = sum(r*x for r,x in enumerate(g, 2))
        if mass <= n and mass % q == 1:
            groups.append(g)
    # Enumerate vectors by cardinality using buckets. The zero vector is first.
    levels = [[] for _ in range(n+1)]
    for b in vectors(q, n, n):
        levels[sum(b)].append(b)
    best = {}
    for level in levels:
        for b in level:
            value = 0
            for g in groups:
                if all(x >= y for x,y in zip(b,g)):
                    rest = tuple(x-y for x,y in zip(b,g))
                    value = max(value, 1 + best[rest])
            best[b] = value
    return best


def distance(n, q, vector, table):
    """Use all digits for q=1, omit digit zero otherwise."""
    s = vector[0] + (table[vector[1:]] if q > 1 else 0)
    return (n - s + q - 1) // q


def rows(n, k, *, weights=None):
    """Return a square matrix indexed by h-1 and d including zero entries."""
    if n < 1 or k < 2:
        raise ValueError("need n >= 1 and k >= 2")
    result = [[0] * n for _ in range(n)]
    if k >= n:
        result[0][0] = 1
        if n > 1:
            for i, count in enumerate(marginal(n)):
                result[i][1] = count - int(i == 0)
        return result
    q = k-1
    hist = inventory(n, q, omit_zero=(q > 1), weights=weights)
    table = packing(n, q) if q > 1 else None
    for vector, counts in hist.items():
        d = distance(n, q, vector, table)
        if not 0 <= d < n:
            raise ArithmeticError((vector, d))
        for row, x in zip(result, counts):
            row[d] += x
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int, help="maximum break size")
    parser.add_argument("--residues", action="store_true",
                        help="print full residue inventory instead of distances")
    args = parser.parse_args()
    n, k = args.n, args.k
    if n < 1 or k < 2:
        parser.error("need n >= 1 and k >= 2")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if args.residues:
        for vector, counts in sorted(inventory(n, k-1).items()):
            print(n, k, ",".join(map(str, vector)), *counts)
    else:
        for h, row in enumerate(rows(n, k), 1):
            print(n, k, h, *row)


if __name__ == "__main__":
    main()
