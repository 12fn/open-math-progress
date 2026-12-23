"""Exact tests for the page on ratios of power sums. Standard library only.

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import sys
from fractions import Fraction as F
from math import comb, log


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def sigma(n, s):
    return sum(k ** s for k in range(1, n + 1))


def q(m, n, s):
    """q_{m,n}(s) for a whole number s >= 0, as a fraction."""
    r = F(1)
    for i in range(m + 1):
        r *= F(sigma(n + i, s)) ** (-(-1) ** i * comb(m, i))
    return r


def first_failure(m, n):
    """Smallest whole number s >= 1 with q(s-1) q(s+1) < q(s)^2."""
    a, b, s = q(m, n, 0), q(m, n, 1), 1
    while s < 400:
        c = q(m, n, s + 1)
        if a * c < b * b:
            return s
        a, b, s = b, c, s + 1
    return None


def variance(n, s):
    w = [k ** s for k in range(1, n + 1)]
    t = sum(w)
    mean = sum(x * log(k) for k, x in enumerate(w, 1)) / t
    return sum(x * (log(k) - mean) ** 2 for k, x in enumerate(w, 1)) / t


def second(m, n, s):
    """f''_{m,n}(s), in floating point."""
    return -sum((-1) ** i * comb(m, i) * variance(n + i, s) for i in range(m + 1))


def main():
    rows = [[sigma(n, s) for n in (1, 2, 3, 4)] for s in (6, 7, 8)]
    need(rows == [[1, 65, 794, 4890], [1, 129, 2316, 18700], [1, 257, 6818, 72354]], "table of power sums")
    two = [q(2, 1, s) for s in (6, 7, 8)]
    three = [q(3, 1, s) for s in (6, 7, 8)]
    need(two == [F(4225, 794), F(5547, 772), F(66049, 6818)], "fractions for m = 2")
    need(three == [F(671458125, 250283092), F(371695225, 115024912), F(614089850961, 158467787716)], "fractions for m = 3")
    for m, v in ((2, two), (3, three)):
        need(v[0] * v[2] < v[1] ** 2, f"example m = {m}, n = 1")
        print(f"m = {m}, n = 1: q(6) q(8) = {float(v[0] * v[2]):.6f} < {float(v[1] ** 2):.6f} = q(7)^2")

    # the definition (6.1) against the printed quotients for m = 2, 3, 4
    for n in range(1, 5):
        for s in range(6):
            g = [F(sigma(n + i, s)) for i in range(5)]
            need(q(2, n, s) == g[1] ** 2 / (g[0] * g[2]) and q(3, n, s) == g[1] ** 3 * g[3] / (g[0] * g[2] ** 3)
                 and q(4, n, s) == g[1] ** 4 * g[3] ** 4 / (g[0] * g[2] ** 6 * g[4]), "printed quotients")

    print("first whole number s with q(s-1) q(s+1) < q(s)^2, exact:")
    for m, last in ((2, 40), (3, 15), (4, 15), (5, 15), (6, 15), (7, 15)):
        found = [first_failure(m, n) for n in range(1, last + 1)]
        need(None not in found, f"failure for m = {m}")
        print(f"  m = {m}, n = 1..{last}:", *found)

    # where the second derivative becomes negative (floating point)
    line = []
    for n in (1, 2, 3, 4, 5, 10):
        s = 0.0
        while second(2, n, s) >= 0:
            s += 0.01
            need(s < 100, "sign change")
        line.append(f"n = {n}: {s:.1f}")
    print("m = 2, second derivative negative from about s =", "; ".join(line))

    # leading term in the proof of Theorem 1, and the limit in Theorem 2
    for n in (2, 3, 5):
        s = 20 * n
        lead = log(n / (n - 1)) ** 2 * ((n - 1) / n) ** s
        need(abs(variance(n, s) / lead - 1) < 1e-6, "leading term of the variance")
    for s in (0.5, 1.0, 3.0):
        need(abs(variance(20000, s) * (s + 1) ** 2 - 1) < 1e-2, "limit of the variance")
    print("ALL TESTS PASSED")


main()
