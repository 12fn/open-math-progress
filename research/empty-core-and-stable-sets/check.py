"""Exact tests for the page on empty cores and strictly stable sets. Fractions only, standard library only.

A game is a function on coalitions (tuples of players). Every failed test stops the program with a non-zero exit code
(no 'assert' is used).
"""
import sys
from fractions import Fraction as F
from itertools import combinations, product

H = F(1, 2)
TRIPLES = ((1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4))


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def coalitions(n):
    return [c for size in range(1, n + 1) for c in combinations(range(1, n + 1), size)]


def market(n=4, triples=(F(1),) * 4):
    """Worth of every coalition. Players from 5 on never change the worth."""
    base = {(1, 2): H, (3, 4): H, (1, 4): H, (2, 3): H, (1, 2, 3, 4): F(1), **dict(zip(TRIPLES, triples))}
    return {c: base.get(tuple(i for i in c if i <= 4), F(0)) for c in coalitions(n)}


def total(x, c):
    return sum(x[i - 1] for i in c)


def superadditive(v):
    return all(v[c] + v[d] <= v[tuple(sorted(c + d))] for c in v for d in v if not set(c) & set(d))


def strong(x, y, v):
    return any(all(x[i - 1] > y[i - 1] for i in c) and total(x, c) <= w for c, w in v.items())


def weak(x, y, v):
    return any(all(x[i - 1] >= y[i - 1] for i in c) and total(y, c) < total(x, c) <= w for c, w in v.items())


def dual(x, y, v):
    everybody = range(1, len(x) + 1)
    for c, w in v.items():
        if all(x[i - 1] >= y[i - 1] for i in c) and total(x, c) <= w:
            if total(x, c) > total(y, c):
                return True
            rest = tuple(i for i in everybody if i not in c)
            if rest and total(y, rest) > total(x, rest) >= v[rest]:
                return True
    return False


def z(t, n=4):
    return (t, H - t, t, H - t) + (F(0),) * (n - 4)


def dominated_by_z(y, v):
    """Is y strongly dominated by some z(t), 0 <= t <= 1/2? All real t: only finitely many values of t matter."""
    n = len(y)
    marks = {F(0), H, y[0], y[2], H - y[1], H - y[3]}
    for c, w in v.items():                        # z(t)(c) = slope * t + rest
        slope = total(z(F(1), n), c) - total(z(F(0), n), c)
        if slope:
            marks.add((w - total(z(F(0), n), c)) / slope)
    marks = sorted(t for t in marks if 0 <= t <= H)
    tries = marks + [(a + b) / 2 for a, b in zip(marks, marks[1:])]
    return any(strong(z(t, n), y, v) for t in tries)


def grid(n, d):                                   # all x >= 0 with x(N) <= 1 and coordinates in (1/d)Z
    def rec(k, left):
        if k == 0:
            yield ()
            return
        for a in range(left + 1):
            for rest in rec(k - 1, left - a):
                yield (F(a, d),) + rest
    return rec(n, d)


def in_z(y):
    return y == z(y[0], len(y)) and y[0] <= H


def stable(v, n, d):
    points = [z(F(k, 24), n) for k in range(13)]
    need(not any(f(p, q, v) for p in points for q in points for f in (strong, weak, dual)), "inside Z")
    outside = inside = 0
    for y in grid(n, d):
        if in_z(y):
            inside += 1
            need(not dominated_by_z(y, v), f"{y} is in Z")
        else:
            outside += 1
            need(dominated_by_z(y, v), f"{y} is not dominated")
    return inside, outside


def main():
    for n, d in ((4, 16), (5, 8), (6, 6)):
        v = market(n)
        need(superadditive(v), "superadditive")
        need(sum(v[c] for c in TRIPLES) > 3 * v[tuple(range(1, n + 1))], "the core is empty")
        inside, outside = stable(v, n, d)
        print(f"{n} players: superadditive, core empty; of {inside + outside} imputations with denominator {d},"
              f" {inside} are in Z and {outside} are strongly dominated by Z")

    # the family: triples with any worths between 1/2 and 1
    empty = games = 0
    lines = [x for x in grid(4, 10) if sum(x) == 1]
    for w in product((H, F(3, 5), F(4, 5), F(1)), repeat=4):
        v = market(4, w)
        core = [x for x in lines if all(total(x, c) >= worth for c, worth in v.items())]
        rule = max(w[0], w[2]) + max(w[1], w[3]) > F(3, 2)
        need(superadditive(v) and (not core) == rule and all(map(in_z, core)), f"family, triples {w}")
        games += 1
        empty += rule
    print(f"family: {games} games, core empty in {empty} of them, always as the rule says")
    for w in ((F(1), F(1), H, H), (F(4, 5),) * 4):
        inside, outside = stable(market(4, w), 4, 12)
        print("  triples", *w, f": {outside} imputations outside Z, all strongly dominated by Z")

    # three players, not superadditive: v(12) = 2, v(N) = 1, all others 0
    v = {c: F(0) for c in coalitions(3)}
    v[1, 2], v[1, 2, 3] = F(2), F(1)
    need(not superadditive(v), "not superadditive")
    points = [(F(k, 12), 1 - F(k, 12), F(0)) for k in range(13)]
    need(not any(f(p, q, v) for p in points for q in points for f in (strong, weak, dual)), "three players, inside")
    count = 0
    for y in grid(3, 12):
        need(total(y, (1, 2)) < v[1, 2], "three players, core conditions")
        if y[2] or sum(y) < 1:
            count += 1
            t = (y[0] + 1 - y[1]) / 2
            need(strong((t, 1 - t, F(0)), y, v), "three players, outside")
    print(f"three players without superadditivity: no x with x(S) >= v(S) for all S, {count} imputations outside the segment"
          " dominated by it")
    print("ALL TESTS PASS")


if __name__ == "__main__":
    main()
