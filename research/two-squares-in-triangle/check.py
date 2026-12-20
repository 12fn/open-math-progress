#!/usr/bin/env python3
"""Independent exact verification of the finite data in certificate.json.

Read one optional path, or '-' for stdin. No optimizer or Lean dependencies.
A pair [a,b] of rational numbers denotes a+b*sqrt(3).
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def rational(x):
    require(type(x) in (int, str), "expected an exact rational")
    return F(x)


@dataclass(frozen=True)
class K:
    a: F
    b: F = F(0)

    def __add__(self, other):
        return K(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return K(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        return K(self.a*other.a + 3*self.b*other.b, self.a*other.b + self.b*other.a)

    def positive(self):
        # In the two opposite-sign quadrants compare magnitudes by squaring.
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        return (self.a > 0) == (self.a*self.a > 3*self.b*self.b)


zero, one, two, r = K(0), K(1), K(2), K(0, 1)
half = K(F(1, 2))


def pair(xs):
    require(type(xs) is list and len(xs) == 2, "expected pair")
    return xs


def scalar(xs):
    return K(*map(rational, pair(xs)))


def vector(xs):
    return tuple(map(scalar, pair(xs)))


def dot(v, w):
    return v[0]*w[0] + v[1]*w[1]


def square(obj, side):
    require(set(obj) == {"center", "e", "f"}, "bad square fields")
    center, e, f = (vector(obj[key]) for key in ("center", "e", "f"))
    require(dot(e, e) == dot(f, f) == side*side, "wrong edge length")
    require(dot(e, f) == zero, "edges not perpendicular")
    return [tuple(c + half*(K(i)*u + K(j)*v) for c, u, v in zip(center, e, f))
            for i, j in product((-1, 1), repeat=2)]


def check_triangle(vertices, floor):
    # Triangle with base (-1/2,0),(1/2,0) clipped to y >= floor.
    # Count vertices on each wall. The double contact identifies the alignment.
    counts = [0, 0, 0]
    for x, y in vertices:
        for i, slack in enumerate((y-floor, r*(half+x)-y, r*(half-x)-y)):
            require(slack == zero or slack.positive(), "vertex outside assigned triangle")
            counts[i] += int(slack == zero)
    require(sorted(counts) == [1, 1, 2], "incorrect contacts")
    return counts.index(2)


def verify(cert):
    require(set(cert) == {"q", "sum", "floor15", "slope", "loss", "base", "above"}, "bad fields")
    q, total = scalar(cert["q"]), scalar(cert["sum"])
    require(q.positive() and q*(two+r) == r, "wrong one-square bound")
    require(q + q*q == total == K(18, -10), "wrong objective")
    k = cert["floor15"]
    require(type(k) is int and (total-K(F(k, 10**15))).positive()
            and (K(F(k+1, 10**15))-total).positive(), "wrong decimal interval")
    # Rational slopes m,n for the two linear estimates in the proof.
    m, n = K(rational(cert["slope"])), K(rational(cert["loss"]))
    require(m.positive() and (r-m-m*m*half*half*half).positive(), "invalid near slope")
    require(n.positive() and (n*n-K(8)).positive(), "invalid far loss")
    require((m-n*q).positive(), "insufficient tradeoff")
    base = square(cert["base"], q)
    require(check_triangle(base, zero) == 0, "large square on wrong wall")
    require(all(y == q or (q-y).positive() for _, y in base), "large square crosses cut")
    require(type(cert["above"]) is list and len(cert["above"]) == 3, "missing witness")
    walls = [check_triangle(square(obj, q*q), q) for obj in cert["above"]]
    require(sorted(walls) == [0, 1, 2], "missing orientation")


if __name__ == "__main__":
    try:
        path = sys.argv[1] if len(sys.argv) > 1 else "certificate.json"
        if path == "-":
            data = json.load(sys.stdin)
        else:
            with open(path, encoding="utf-8") as inp:
                data = json.load(inp)
        verify(data)
    except (KeyError, TypeError, ValueError, ZeroDivisionError, OSError) as err:
        print("REJECT", err, file=sys.stderr)
        sys.exit(1)
    print("PASS exact constants and all three contact witnesses")
