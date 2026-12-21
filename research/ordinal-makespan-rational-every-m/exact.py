"""Exact ordinal makespan schedules, with positive machine and rank numbers.

Run with python3 -B. Uses the supplied rational finite routines. The search
is exhaustive and intended as a computability algorithm, even for modest m.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import count
from math import floor, lcm

from base.schedule import vertices, optimize_shares


@dataclass(frozen=True)
class Plan:
    m: int
    prescribed: tuple
    horizon: int
    ratio: Q
    cuts: tuple
    slopes: tuple
    prefix: tuple
    period: tuple

    def label(self, j):
        if j < 1:
            raise ValueError("ranks start at 1")
        if j <= len(self.prefix):
            return self.prefix[j-1]
        return self.period[(j-1-len(self.prefix)) % len(self.period)]

    def record(self):
        return dict(m=self.m, prescribed=self.prescribed, horizon=self.horizon,
                    ratio=str(self.ratio), cuts=self.cuts,
                    slopes=list(map(str, self.slopes)),
                    prefix=self.prefix, period=self.period)


def lower(m, h, prescribed, tests, residual):
    """Find B_h and all minimizing prefix representatives by branch and bound."""
    columns = list(zip(*tests))
    empty = (Q(0),) * len(tests)
    stack = [((), (empty,) * m, Q(0))]
    best, winners = Q(m), []
    while stack:
        word, loads, bound = stack.pop()
        if bound > best:
            continue
        bound, _ = optimize_shares(loads, residual, bound)
        if bound > best:
            continue
        j = len(word)
        if j == h:
            if bound < best:
                winners.clear()
                best = bound
            winners.append((word, loads))
            continue
        if j < len(prescribed):
            choices = [prescribed[j]]
        else:
            # Permuting unused labels fixes the prescribed beginning.
            used = set(word)
            if len(used) < m:
                used.add(next(i for i in range(1, m+1) if i not in used))
            choices = sorted(used)
        for letter in reversed(choices):
            i = letter - 1
            row = tuple(a+b for a, b in zip(loads[i], columns[j]))
            new = max(bound, max(row))
            if new <= best:
                stack.append((word+(letter,), loads[:i]+(row,)+loads[i+1:], new))
    return best, winners


def periodize(word, cap, q):
    """At equal phases, a componentwise rise in spare counts permits repetition."""
    a = list(word)
    m = len(cap(len(a)))
    used = [a.count(i+1) for i in range(m)]
    records = []
    while True:
        slack = [b-x for b, x in zip(cap(len(a)), used)]
        for j, prev in records:
            if all(x <= y for x, y in zip(prev, slack)):
                return tuple(a[:j]), tuple(a[j:])
        records.append((len(a), slack))
        for _ in range(q):
            i = next(i for i, b in enumerate(cap(len(a)+1)) if used[i] < b)
            a.append(i+1)
            used[i] += 1


def stage(m, h, prescribed=()):
    tests = vertices(m, h)
    residual = [m-sum(p) for p in tests]
    r, winners = lower(m, h, prescribed, tests, residual)
    partial = [(j, d, sum(x > 0 for x in tests[j]))
               for j, d in enumerate(residual) if d > 0]
    for word, loads in winners:
        # A tight finite vertex already gives (3) through h.
        lines = tuple(min(((r-row[j])/d, end) for j, d, end in partial)
                      for row in loads)
        slopes, cuts = zip(*lines)
        q = lcm(*(u.denominator for u in slopes))
        counts = tuple(word[:t].count(i+1) for i, t in enumerate(cuts))

        def cap(k):
            return tuple(c + floor(u*(k-t))
                         for c, (u, t) in zip(counts, lines))

        if any(word[:k].count(i+1) > counts[i] + u*(k-t)
               for i, (u, t) in enumerate(lines) for k in range(t, h+1)):
            raise ArithmeticError("a tight finite bound was violated")
        if sum(slopes) < 1:
            raise ArithmeticError("infeasible minimizer")
        if all(sum(cap(k)) >= k for k in range(h+1, h+q+1)):
            prefix, period = periodize(word, cap, q)
            return Plan(m, prescribed, h, r, cuts, slopes, prefix, period)
    return None


def solve(m, prescribed=()):
    prescribed = tuple(prescribed)
    if m < 1 or any(i < 1 or i > m for i in prescribed):
        raise ValueError("expected m >= 1 and machine numbers in 1..m")
    for h in count(max(1, len(prescribed))):
        plan = stage(m, h, prescribed)
        if plan is not None:
            return plan


def A(m, j):
    return solve(m).label(j)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("machines", type=int)
    parser.add_argument("--prescribed", type=int, nargs="*", default=[])
    parser.add_argument("--rank", type=int)
    args = parser.parse_args()
    plan = solve(args.machines, args.prescribed)
    print(json.dumps(plan.record()) if args.rank is None else plan.label(args.rank))
