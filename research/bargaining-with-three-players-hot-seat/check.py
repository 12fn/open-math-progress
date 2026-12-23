"""Tests for the page on bargaining with the proposer in the hot seat. Standard library only.

u is the utility of a share between 0 and 1, d is the probability that a rejected proposer stays in the game.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import math
import sys
from fractions import Fraction as F


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def root(f, lo, hi):
    """Zero of an increasing function, by halving."""
    for _ in range(100):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def inverse(u, value):
    return root(lambda s: u(s) - value, 0.0, 1.0)


# ---------- the example with d = 1/3 ----------
SHARES = [F(0), F(3, 10), F(1, 2), F(7, 10), F(1)]
VALUES = [F(0), F(11, 20), F(17, 20), F(19, 20), F(1)]
SLOPES = [F(2), F(5, 3), F(1), F(1, 3), F(1, 12)]          # u' at the five shares


def pieces():
    """On each interval u' = p - (p - q) t^k with t from 0 to 1: p, q, k."""
    out = []
    for i in range(4):
        width = SHARES[i + 1] - SHARES[i]
        chord = (VALUES[i + 1] - VALUES[i]) / width
        p, q = SLOPES[i], SLOPES[i + 1]
        need(p > chord > q > 0, "slopes")
        k = (chord - q) / (p - chord)
        need(k > 0 and p - (p - q) / (k + 1) == chord, "the piece ends at the next value")
        out.append((p, q, k, width))
    return out


PIECES = pieces()


def five(s):
    """The utility function of the example."""
    i = max(j for j in range(4) if s >= SHARES[j])
    p, q, k, width = PIECES[i]
    t = (s - float(SHARES[i])) / float(width)
    return float(VALUES[i]) + float(width) * (float(p) * t - float(p - q) * t ** (float(k) + 1) / (float(k) + 1))


def example():
    u = dict(zip(SHARES, VALUES))
    d = F(1, 3)
    ann, bob = 1 - F(1, 2), F(3, 10)                       # what each keeps as proposer
    need(u[1 - ann] == d * u[bob] + 1 - d, "Bob is indifferent")
    need(u[1 - bob] == d * u[ann] + 1 - d, "Ann is indifferent")
    need(u[ann] >= d * u[1 - bob] and u[bob] >= d * u[1 - ann], "no proposer wants a rejection")
    print("example, d = 1/3: Ann proposing gets", u[ann], "and Bob", u[1 - ann], "| Bob proposing gets", u[bob], "and Ann", u[1 - bob])
    print("  exponents of the pieces of u':", *[k for _, _, k, _ in PIECES])
    for s, value in u.items():
        need(abs(five(float(s)) - value) < 1e-12, "u at the five shares")
    grid = [five(i / 1000) for i in range(1001)]
    step = [b - a for a, b in zip(grid, grid[1:])]
    need(all(a > b > 0 for a, b in zip(step, step[1:])), "u is increasing and strictly concave on a grid")


# ---------- two players ----------
def product_rises(u):
    p = [(1 - u(i / 4000)) * (1 - u(1 - i / 4000)) for i in range(2001)]
    return all(a < b for a, b in zip(p, p[1:]))


def symmetric(u, d):
    """The responder's share y in the symmetric stationary equilibrium."""
    return root(lambda y: u(y) - d * u(1 - y) - (1 - d), 0.0, 1.0)


def extremes(u, d):
    """Smallest and largest proposer payoff in stationary equilibria. The map x -> u(1 - offer) is decreasing,
    so its iterates from 0 close in on the two extreme values from outside."""
    def step(x):
        return u(1 - inverse(u, d * x + 1 - d))
    x = 0.0
    for _ in range(3000):
        new = step(step(x))
        if abs(new - x) < 1e-13:
            break
        x = new
    y = step(x)
    return min(x, y), max(x, y)


def poly(s):
    return 1 - (1 - s) / 10 - 9 * (1 - s) ** 10 / 10


def two_players():
    good = [(f"s^{p}", lambda s, p=p: s ** p) for p in (.1, .3, .5, .7, .9)]
    good += [("2s - s^2", lambda s: 2 * s - s * s)]
    good += [(f"1 - exp(-{a}s), scaled", lambda s, a=a: (1 - math.exp(-a * s)) / (1 - math.exp(-a))) for a in (1, 3, 5)]
    for name, u in good:
        need(product_rises(u), "condition for " + name)
        for d in (.1, 1 / 3, .6, .9):
            lo, hi = extremes(u, d)
            y = symmetric(u, d)
            need(hi - lo < 1e-7 and abs(lo - u(1 - y)) < 1e-7, f"one payoff for {name}, d = {d}")
            need(lo > d / (1 + d), "more than from perpetual disagreement")
    print("condition holds, and one payoff for d = 0.1, 1/3, 0.6, 0.9:", ", ".join(n for n, _ in good))
    # power functions: t^q - (1-t)^q + 1 - 2t > 0 for 0 < t < 1/2
    for q in (.05, .3, .5, .7, .95):
        need(all((i / 1000) ** q - (1 - i / 1000) ** q + 1 - i / 500 > 0 for i in range(1, 500)), "power functions")

    need(not product_rises(five), "condition fails in the example")
    lo, hi = extremes(five, 1 / 3)
    y = symmetric(five, 1 / 3)
    print(f"example: extreme proposer payoffs {lo:.4f} and {hi:.4f}, symmetric {five(1 - y):.4f}")
    need(lo <= .55 + 1e-9 and hi >= .85 - 1e-9 and lo + .01 < five(1 - y) < hi - .01, "three different payoffs")

    w = [(F(1, 10) * (1 - s) + F(9, 10) * (1 - s) ** 10) for s in (F(1, 4), F(3, 4), F(1, 2))]
    need(w[0] * w[1] > w[2] ** 2, "condition fails for the polynomial")
    top = max(range(1, 5000), key=lambda i: (1 - poly(i / 10000)) * (1 - poly(1 - i / 10000))) / 10000
    print(f"polynomial 1 - (1-s)/10 - 9(1-s)^10/10: largest product at t = {top:.3f}, payoffs there {poly(1 - top):.3f} and {poly(top):.3f}")
    # equilibria close to these payoffs for d close to 1
    def prod(t):
        return (1 - poly(t)) * (1 - poly(1 - t))
    for gap in (.05, .02, .005):
        c = top - gap
        b = root(lambda t: prod(c) - prod(t), top, .5)
        d = (1 - poly(b)) / (1 - poly(c))
        need(abs(d - (1 - poly(1 - c)) / (1 - poly(1 - b))) < 1e-9 and d < 1, "the same d twice")
        need(poly(1 - b) >= d * poly(1 - c) and poly(c) >= d * poly(b), "no proposer wants a rejection")
        print(f"  d = {d:.3f}: proposer payoffs {poly(1 - b):.3f} and {poly(c):.3f}")


# ---------- three players ----------
def three(a, d):
    """v0 = d v2, v1 = d v0 + (1-d) a0, v2 = d v1 + (1-d) a1"""
    v0 = d * (1 - d) * (d * a[0] + a[1]) / (1 - d ** 3)
    v1 = d * v0 + (1 - d) * a[0]
    v2 = d * v1 + (1 - d) * a[1]
    need(abs(v0 - d * v2) < 1e-12, "the linear system")
    return v0, v1, v2


def three_players():
    print("three players: disagreement utilities q, then what the proposer gets in the new equilibrium")
    for name, u in (("s^0.5", lambda s: s ** .5), ("2s - s^2", lambda s: 2 * s - s * s), ("s^0.1", lambda s: s ** .1), ("example", five)):
        for d in (.1, .5, .9):
            y = symmetric(u, d)
            q = three((u(1 - y), u(y)), d)
            shares = [inverse(u, x) for x in q]
            mean = three((1 - y, y), d)
            need(abs(sum(mean) - 1) < 1e-12 and all(s < e for s, e in zip(shares, mean)), "shares below the mean")
            keeps = 1 - shares[1] - shares[2]
            need(u(keeps) > q[0], "the proposer prefers the agreement")
            p = three((d / (1 + d), 1 / (1 + d)), d)
            need(all(a > b for a, b in zip(q, p)), "more than disagreement for ever")
            print(f"  {name}, d = {d}: q = " + ", ".join(f"{x:.4f}" for x in q) + f"; proposer {u(keeps):.4f}, shares {keeps:.4f} {shares[1]:.4f} {shares[2]:.4f}")


def main():
    example()
    two_players()
    three_players()
    print("ALL TESTS PASSED")


main()
