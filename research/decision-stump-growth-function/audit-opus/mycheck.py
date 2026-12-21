"""Independent referee checker (not derived from their check.py).
1. Re-verify every certificate line by building real coordinates and sweeping all
   real thresholds (midpoints) in both orientations, counting distinct dichotomies.
2. Random tie-heavy real samples: confirm the count never exceeds the formula.
"""
import random, sys
from math import comb

SYM = "0123456789ab"

def formula_splits(m, l):
    s = sum(min(2 * l, comb(m, k)) for k in range(1, m))
    assert s % 2 == 0
    return s // 2

def dichotomies(points):
    """points: list of m tuples of reals. returns set of labelings (tuples of 0/1) from stumps."""
    m = len(points); l = len(points[0])
    labs = set()
    for i in range(l):
        vals = sorted(set(p[i] for p in points))
        ths = [vals[0] - 1] + [(a + b) / 2 for a, b in zip(vals, vals[1:])] + [vals[-1] + 1]
        for t in ths:
            lab = tuple(1 if p[i] <= t else 0 for p in points)
            labs.add(lab)
            labs.add(tuple(1 - v for v in lab))
    return labs

def from_orders(m, orders):
    coords = [[0] * len(orders) for _ in range(m)]
    for f, o in enumerate(orders):
        assert sorted(o) == list(range(m)), o
        for pos, a in enumerate(o):
            coords[a][f] = float(pos) * 1.7 + 0.3 * f  # arbitrary monotone reals
    return [tuple(c) for c in coords]

def check_point_set(pts, m, l):
    assert len(set(pts)) == m
    labs = dichotomies(pts)
    exp = 2 + 2 * formula_splits(m, l)
    return len(labs), exp

def parse(word):
    return [SYM.index(ch) for ch in word]

def main():
    bad = 0; n = 0
    # matching.txt: m l orders...
    for line in open("../certs/matching.txt"):
        p = line.split()
        if not p: continue
        m, l = int(p[0]), int(p[1]); orders = [parse(w) for w in p[2:]]
        assert len(orders) == l
        got, exp = check_point_set(from_orders(m, orders), m, l)
        n += 1
        if got != exp: bad += 1; print("matching FAIL", m, l, got, exp)
    print("matching.txt lines", n, "failures", bad)
    # nested.txt: 35 orders for m=8 then 63 for m=9; every prefix of length l works
    lines = [x.strip() for x in open("../certs/nested.txt") if x.strip()]
    assert len(lines) == 98, len(lines)
    for m, block in ((8, lines[:35]), (9, lines[35:])):
        orders = [parse(w) for w in block]
        for l in range(1, len(orders) + 1):
            got, exp = check_point_set(from_orders(m, orders[:l]), m, l)
            n += 1
            if got != exp: bad += 1; print("nested FAIL", m, l, got, exp)
    print("total checked", n, "failures", bad)
    # coverage of the 88 intermediate cases
    cov = {(int(l.split()[0]), int(l.split()[1])) for l in open("../certs/matching.txt") if l.strip()}
    need = [(8, l) for l in range(5, 35)] + [(9, l) for l in range(5, 63)]
    print("88-case coverage in matching.txt:", all(c in cov for c in need), len(need))
    # random tie-heavy samples: never exceed
    rnd = random.Random(1)
    worst = 0
    for _ in range(20000):
        m = rnd.randint(2, 9); l = rnd.randint(1, 5); R = rnd.randint(1, m + 2)
        if (R + 1) ** l < m: continue
        pts = set()
        while len(pts) < m:
            pts.add(tuple(float(rnd.randint(0, R)) for _ in range(l)))
        pts = list(pts)
        got = len(dichotomies(pts)); exp = 2 + 2 * formula_splits(m, l)
        if got > exp: print("EXCEEDS", m, l, pts); bad += 1
    print("random tie samples done, failures", bad)

main()
