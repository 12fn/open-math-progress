"""Exact ordinal schedules. Machine labels start at one. Standard library only."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, repeat
from math import ceil, lcm
import argparse
import json

ZERO, ONE = Q(0), Q(1)


def compositions(t, s):
    """All s nonnegative counts with sum t (stars and bars)."""
    for bars in combinations(range(1, t + s), s - 1):
        ends = (0, *bars, t + s)
        yield tuple(b - a - 1 for a, b in zip(ends, ends[1:]))


def sizes(rows):
    """Solve rows * x = 1. Return only independent systems, positive sorted x."""
    n = len(rows)
    a = [[*map(Q, row), ONE] for row in rows]
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return None
        a[j], a[k] = a[k], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for k in range(n):
            if k != j and a[k][j]:
                a[k] = [x - a[k][j] * y for x, y in zip(a[k], a[j])]
    x = tuple(row[-1] for row in a)
    if x[-1] > 0 and all(u > v for u, v in zip(x, x[1:])):
        return x
    return None


def tight_systems(h, s):
    """s distinct nonempty count rows using at most h jobs altogether."""
    # Sort rows by total count, then lexicographically within equal totals.
    # Generate possible sorted multisets of the s row totals via partitions.
    stack = [((), h)]
    while stack:
        head, left = stack.pop()
        if len(head) == s:
            yield head
            continue
        last = sum(head[-1]) if head else 1
        for t in range(last, left // (s - len(head)) + 1):
            for row in compositions(t, s):
                if head and t == last and row <= head[-1]:
                    continue
                stack.append((head + (row,), left - t))


def vertices(m, h):
    """Sorted packable lists at all vertices for all offline assignments."""
    if min(m, h) < 1:
        raise ValueError("positive m and horizon required")
    out = {(ZERO,) * h}
    for s in range(1, min(m, h) + 1):
        for rows in tight_systems(h, s):
            x = sizes(rows)
            if x is None:
                continue
            initial = tuple(map(sum, zip(*rows)))
            room = h - sum(initial)
            # Remaining bins can be empty. Counts add componentwise.
            totals = {initial}
            if room and m > s:
                options = [c for t in range(1, room + 1) for c in compositions(t, s)
                           if sum(u * v for u, v in zip(x, c)) <= 1]
                for _ in range(min(m - s, room)):
                    totals |= {tuple(a + b for a, b in zip(v, c))
                               for v in totals for c in options if sum(v) + sum(c) <= h}
            for v in totals:
                p = tuple(y for y, k in zip(x, v) for _ in range(k))
                out.add(p + (ZERO,) * (h - len(p)))
    return sorted(out)


def optimize_shares(loads, residual, r):
    """Minimize the fluid guarantee given the test loads for each machine."""
    m = len(loads)
    tests = [(j, d) for j, d in enumerate(residual) if d]
    while True:
        rows = [min(((r - a[j]) / d, j, d) for j, d in tests) for a in loads]
        total = sum(cap for cap, _, _ in rows)
        if total >= 1:
            # Scale down the feasible upper bounds to have sum one.
            return r, tuple(cap / total for cap, _, _ in rows)
        # Necessary: sum of these particular affine bounds must reach one.
        r += (ONE - total) / sum(ONE / d for _, _, d in rows)


def optimum(m, h, fluid):
    """Return the exact optimum, a minimizing word, and (if fluid) its shares."""
    tests = vertices(m, h)
    columns = list(zip(*tests))
    residual = [m - sum(p) for p in tests]
    empty = (ZERO,) * len(tests)
    start = (empty,) * m
    best = None
    # Restricted growth strings quotient out permutations of the machines.
    stack = [((), 0, start, ZERO)]
    while stack:
        word, used, loads, lower = stack.pop()
        if best and lower >= best[0]:
            continue
        if fluid:
            lower, f = optimize_shares(loads, residual, lower)
            if best and lower >= best[0]:
                continue
        else:
            f = ()
        j = len(word)
        if j == h:
            best = lower, word, f
            continue
        # Try lightly used labels first. All admissible branches are considered.
        for i in sorted(range(min(used + 1, m)), key=lambda i: -word.count(i + 1)):
            new = tuple(u + v for u, v in zip(loads[i], columns[j]))
            bound = max(lower, max(new))
            if not best or bound < best[0]:
                stack.append((word + (i + 1,), max(used, i + 1),
                              loads[:i] + (new,) + loads[i+1:], bound))
    return best


def caps(f, n):
    """First n greedy picks for shares f, whether or not n is a denominator."""
    counts = [0] * len(f)
    for j in range(1, n + 1):
        # An integer count is below ceil(j f_i) iff it is below j f_i.
        i = next(i for i, x in enumerate(f) if counts[i] < j * x)
        counts[i] += 1
        yield i + 1


def proportions(m, word):
    return tuple(Q(word.count(i), len(word)) for i in range(1, m + 1))


@dataclass(frozen=True)
class Plan:
    method: str
    m: int
    lower: Q
    upper: Q
    source: tuple
    k: int
    shares: tuple
    period_length: int

    def labels(self):
        """Infinite, lazy one-based machine labels. No job sizes needed."""
        yield from self.source[:self.k]
        for _ in repeat(None):
            yield from caps(self.shares, self.period_length)

    def record(self):
        """Materialize a certificate, including a whole period, for small examples."""
        return dict(method=self.method, m=self.m, lower=str(self.lower), upper=str(self.upper),
                    source=list(self.source), k=self.k, shares=list(map(str, self.shares)),
                    period=list(caps(self.shares, self.period_length)))


def finite_plan(m, h, k):
    """Plain finite optimum and the extension of Sections 2-4."""
    if not 1 <= k < h:
        raise ValueError("expected 1 <= k < h")
    r, a, _ = optimum(m, h, False)
    f = proportions(m, a[k:])
    upper = r + Q(m, k + 1) + max(f) * Q(m * (k + m - 1), h + m - 1)
    return Plan("finite", m, r, upper, a, k, f, h - k)


def fluid_plan(m, k, length=None):
    """Section 6, using exact shares or rounding them to a given denominator."""
    r, a, f = optimum(m, k, True)
    upper = r + Q(m, k + 1)
    if length is None:
        return Plan("fluid", m, r, upper, a, k, f, lcm(*(x.denominator for x in f)))
    if length < 1:
        raise ValueError("period length must be positive")
    g = proportions(m, tuple(caps(f, length)))
    return Plan("rounded", m, r, upper + Q(m, length), a, k, g, length)


def approximate(m, epsilon, method="fluid"):
    """A rational bracket of width at most epsilon and an infinite iterator."""
    e = min(ONE, Q(epsilon))
    if m < 1 or e <= 0:
        raise ValueError("expected positive m and epsilon")
    if method == "fluid":
        return fluid_plan(m, ceil(m / e))
    k = ceil(2 * m / e)
    if method == "rounded":
        return fluid_plan(m, k, k)
    if method == "finite":
        return finite_plan(m, k + ceil(4 * (k + m - 1) / e), k)
    raise ValueError("unknown method")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("machines", type=int)
    parser.add_argument("epsilon", type=Q)
    parser.add_argument("--method", choices=["fluid", "finite", "rounded"], default="fluid")
    args = parser.parse_args()
    plan = approximate(args.machines, args.epsilon, args.method)
    print(json.dumps(dict(method=plan.method, lower=str(plan.lower), upper=str(plan.upper),
                          prefix=plan.source[:plan.k], shares=list(map(str, plan.shares)),
                          period_length=plan.period_length)))
