"""Exact grid of proof.md. Python 3.10+, standard library only.

Example commands
    python3 -B solver.py 1 --eps 1/100
    python3 -B solver.py 4 --eps 1/3
    python3 -B solver.py 3 --grid 4 3 100
    python3 -B solver.py 5 --parameters 1/10

The full general grid is finite but usually far beyond practical computation.
--grid encloses the FIXED-horizon infimum. --eps bounds the unrestricted one.
Laws are tuples of (value, probability), in chronological order across laws.
"""
import argparse
import sys
from fractions import Fraction as Q
from math import ceil
from typing import NamedTuple

Law = tuple[tuple[Q, Q], ...]
ListOfLaws = tuple[Law, ...]
Rows = tuple[tuple[Q, ...], ...]


def law(pairs) -> Law:
    mass = {}
    for x, p in pairs:
        x, p = Q(x), Q(p)
        if x < 0 or p < 0:
            raise ValueError("negative offer or mass")
        if p:
            mass[x] = mass.get(x, Q(0)) + p
    if sum(mass.values()) != 1:
        raise ValueError("bad total mass")
    return tuple(sorted(mass.items()))


def trial(x, p) -> Law:
    return law([(0, 1-Q(p)), (x, p)])


def online(k, offers):
    """All capacity values, including capacity 0."""
    v = [Q(0)] * (k+1)
    for row in reversed(offers):
        v = [Q(0)] + [sum(p*max(v[j], x+v[j-1]) for x, p in row)
                      for j in range(1, k+1)]
    return tuple(v)


def prophet(k, offers):
    """Expected top k and expected kth largest, via layer counts."""
    value = last = prev = Q(0)
    for y in sorted({x for row in offers for x, _ in row if x > 0}):
        d = [Q(1)] + [Q(0)] * k
        for row in offers:
            p = sum((p for x, p in row if x >= y), Q(0))
            for j in range(k, 0, -1):
                d[j] += p * (d[j-1] - (d[j] if j < k else 0))
            d[0] *= 1-p
        value += (y-prev) * sum(j*u for j, u in enumerate(d))
        last += (y-prev) * d[k]
        prev = y
    return value, last


class Model(NamedTuple):
    offers: ListOfLaws
    a: tuple[Q, ...]
    A: Q
    D: Q
    displacement: Q

    def ratio(self):
        return self.A / self.D

    def witness(self, J):
        if J < 1:
            raise ValueError("J must be positive")
        return self.offers + (trial(J, Q(1, J)),)


def evaluate(k: int, rows: Rows) -> Model:
    """Free cumulative probabilities per row, in backwards order."""
    if k < 1:
        raise ValueError("positive capacity required")
    a = (Q(1),) + (Q(0),)*(k-1)
    offers = []
    for row in rows:
        if len(row) != k-1:
            raise ValueError("wrong dimension")
        q = (Q(0),) + tuple(map(Q, row)) + (Q(1),)
        offers.append(law((x, q[j+1]-q[j]) for j, x in enumerate(a)))
        a = (Q(1),) + tuple(a[j]+q[j]*(a[j-1]-a[j]) for j in range(1, k))
    offers = tuple(reversed(offers))
    P, last = prophet(k, offers)
    return Model(offers, a, sum(a), 1+P, last)


def arrays(k, h, M):
    """Lexicographic enumeration. No recursion or precomputed pools."""
    if min(k, h, M) < 1:
        raise ValueError("positive sizes required")
    n, d = h-1, k-1
    rows = [[0]*d for _ in range(n)]
    while True:
        yield tuple(tuple(Q(i, M) for i in row) for row in rows)
        for i in reversed(range(n)):
            for j in reversed(range(d)):
                if rows[i][j] < M:
                    rows[i][j:] = [rows[i][j]+1]*(d-j)
                    break
            else:
                rows[i] = [0]*d
                continue
            break
        else:
            return


class Certificate(NamedTuple):
    lower: Q
    upper: Q
    offers: ListOfLaws
    grid_min: Q | None = None


def checked(k, lo, offers, g=None):
    A = online(k, offers)[k]
    P, _ = prophet(k, offers)
    if not 0 < A <= P or not lo <= A/P:
        raise ArithmeticError("invalid certificate")
    return Certificate(lo, A/P, offers, g)


def grid(k, h, M, J):
    """Bound r_(k,h) by exhaustive rational minimization."""
    best = min((evaluate(k, q) for q in arrays(k, h, M)), key=Model.ratio)
    g = best.ratio()
    lo = max(Q(1, 2), g-Q(k*(h-1), M))
    c = checked(k, lo, best.witness(J), g)
    if c.upper != best.A/(best.D-best.displacement/J) or not g <= c.upper <= g+Q(1, J):
        raise ArithmeticError("terminal evaluation mismatch")
    return c


class Parameters(NamedTuple):
    tolerance: Q
    m: int
    R: int
    B: int
    M: int
    J: int


def parameters(k, eps):
    e = min(Q(1), Q(eps))
    if k < 1 or e <= 0:
        raise ValueError("positive k and tolerance required")
    m = 0
    while (1 << m)*e < 8:
        m += 1
    R = 2*(k+m)
    B = 1 + (8*R)//e
    return Parameters(e, m, R, B, max(1, ceil(4*k*(B-1)/e)), ceil(4/e))


def candidates(k, J):
    end = (trial(J, Q(1, J)),)
    yield (trial(1, 1),)*k + end
    middle = (trial(1, Q(1, 2)),)*(2*k) + end
    v = online(k, middle)
    yield (trial(v[k]-v[k-1], 1),)*k + middle


def exhaustive(k, eps):
    """Equations (10)-(12) with the extra universal floor of 1/2."""
    e, _, _, B, M, J = parameters(k, eps)
    c = grid(k, B, M, J)
    out = c._replace(lower=max(Q(1, 2), c.lower-3*e/8))
    if out.upper-out.lower > 7*e/8:
        raise ArithmeticError("enclosure too wide")
    return out


def solve(k, eps):
    params = parameters(k, eps)
    for offers in candidates(k, params.J):
        c = checked(k, Q(1, 2), offers)
        if c.upper-c.lower <= 7*params.tolerance/8:
            return c
    return exhaustive(k, params.tolerance)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("k", type=int)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--eps", type=Q, help="unrestricted enclosure, possibly enormous")
    mode.add_argument("--parameters", type=Q, help="only show full grid sizes for this tolerance")
    mode.add_argument("--grid", type=int, nargs=3, metavar=("h", "M", "J"),
                      help="fixed horizon h only")
    opt = ap.parse_args()
    if opt.parameters is not None:
        print(parameters(opt.k, opt.parameters))
        sys.exit()
    if opt.grid is not None:
        print("Fixed horizon", opt.grid[0])
        cert = grid(opt.k, *opt.grid)
    else:
        print("Unrestricted horizon", flush=True)
        cert = solve(opt.k, opt.eps)
    print("lower", cert.lower, "upper", cert.upper)
    if cert.grid_min is not None:
        print("grid minimum", cert.grid_min)
    print("Chronological laws as value@probability")
    for offer in cert.offers:
        print(*(f"{x}@{p}" for x, p in offer))
