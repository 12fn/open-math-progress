"""Tests for the page on circle partitions of the 6 x 6 grid. Standard library only, exact arithmetic.

A grid point is (row, column), counted from 0. A set of points is stored as the bits of a whole number.
The partitions are found twice: the two methods list the circles in different ways and search in different ways.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def size(s):
    return bin(s).count("1")


def bits(s):
    while s:
        yield s & -s
        s &= s - 1


# ---------- method 1: circles from a determinant, search by the point with the fewest choices ----------

def circles_1(pts):
    """All sets of at least three grid points that are the grid points of one circle."""
    n, out = len(pts), set()
    for i, j, k in combinations(range(n), 3):
        (x0, y0), (x1, y1), (x2, y2) = pts[i], pts[j], pts[k]
        a, b, c, d = x1 - x0, y1 - y0, x2 - x0, y2 - y0
        det = a * d - b * c
        if det == 0:
            continue
        p, q = a * a + b * b, c * c + d * d
        s = 0
        for t, (x, y) in enumerate(pts):
            u, v = x - x0, y - y0
            # the points are on one circle (or the fourth is one of the three) if this determinant is 0
            if (u * u + v * v) * det - u * (p * d - q * b) + v * (p * c - q * a) == 0:
                s |= 1 << t
        out.add(s)
    return out


def search_1(circles, full, k):
    """All partitions of 'full' into k sets: circles, or any one or two points."""
    found = set()

    def go(rest, k, chosen, left):
        """left: the circles inside rest, the largest ones first"""
        n = size(rest)
        if not rest:
            if k == 0:
                found.add(frozenset(chosen))
            return
        top = [size(c) for c in left[:k]]         # left is sorted, the largest circles come first
        top += [2] * (k - len(top))
        if n > sum(top):
            return
        least = n - sum(top[:k - 1])              # the next set needs at least so many points
        usable = [c for c in left if size(c) >= least]
        count = dict.fromkeys(bits(rest), 0)
        for c in usable:
            for p in bits(c):
                count[p] += 1
        p = min(count, key=count.get)             # some set contains p: try all of them
        choices = [c for c in usable if c & p]
        if least <= 2:
            choices += [p | q for q in bits(rest & ~p)]
        if least <= 1:
            choices.append(p)
        for c in choices:
            go(rest & ~c, k - 1, chosen + [c], [d for d in left if not d & c])
    go(full, k, [], sorted(circles, key=size, reverse=True))
    return found


# ---------- method 2: circles from centre and radius, search from the largest set to the smallest ----------

def centre(p, q, r):
    """Centre and squared radius of the circle through three points, None for a line."""
    (x0, y0), (x1, y1), (x2, y2) = p, q, r
    d = 2 * ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0))
    if d == 0:
        return None
    n0, n1, n2 = x0 * x0 + y0 * y0, x1 * x1 + y1 * y1, x2 * x2 + y2 * y2
    x = F((n1 - n0) * (y2 - y0) - (n2 - n0) * (y1 - y0), d)
    y = F((x1 - x0) * (n2 - n0) - (x2 - x0) * (n1 - n0), d)
    return x, y, (x0 - x) ** 2 + (y0 - y) ** 2


def circles_2(pts):
    out = {}
    for t in combinations(range(len(pts)), 3):
        c = centre(*(pts[i] for i in t))
        if c is not None:
            out[c] = out.get(c, 0) | sum(1 << i for i in t)
    return out


def search_2(circles, full, k):
    order = sorted(circles, key=lambda s: (-size(s), s))
    sizes = [size(s) for s in order]
    found = set()

    def small(rest, k, chosen):
        """rest into exactly k sets of one or two points"""
        n = size(rest)
        if n < k or n > 2 * k:
            return
        if not rest:
            found.add(frozenset(chosen))
            return
        p = rest & -rest
        rest &= ~p
        small(rest, k - 1, chosen + [p])
        for q in bits(rest):
            small(rest & ~q, k - 1, chosen + [p | q])

    def go(rest, k, start, chosen):
        small(rest, k, chosen)
        n = size(rest)
        for i in range(start, len(order)):
            if k == 0 or sizes[i] * k < n:        # all further sets are not larger
                return
            if not order[i] & ~rest:
                go(rest & ~order[i], k - 1, i + 1, chosen + [order[i]])
    go(full, k, 0, [])
    return found


# ---------- symmetry ----------

def classes(solutions, rows, cols):
    """The solutions up to the symmetries of the grid: a dictionary representative -> size of its class."""
    maps = []
    for t in range(8 if rows == cols else 4):
        m = []
        for i in range(rows):
            for j in range(cols):
                a = rows - 1 - i if t & 1 else i
                b = cols - 1 - j if t & 2 else j
                if t & 4:
                    a, b = b, a
                m.append(1 << (a * cols + b))
        maps.append(m)
    out = Counter()
    for s in solutions:
        out[min(tuple(sorted(sum(m[p.bit_length() - 1] for p in bits(c)) for c in s)) for m in maps)] += 1
    return out


def picture(sets, rows, cols):
    """Rows of letters. The letters are given in the order in which the sets appear."""
    names, out = {}, []
    for i in range(rows * cols):
        s = next(c for c in sets if c >> i & 1)
        out.append(names.setdefault(s, "abcdefgh"[len(names)]))
    return " ".join("".join(out[i * cols:(i + 1) * cols]) for i in range(rows))


def solve(rows, cols, k):
    pts = [(i, j) for i in range(rows) for j in range(cols)]
    full = (1 << len(pts)) - 1
    one, two = circles_1(pts), circles_2(pts)
    need(one == set(two.values()) and len(one) == len(two), "the two lists of circles")
    a, b = search_1(one, full, k), search_2(set(two.values()), full, k)
    need(a == b, "the two searches")
    return two, a


def solve_fast(rows, cols, k):
    """Only method 2, for picture.py."""
    pts = [(i, j) for i in range(rows) for j in range(cols)]
    circ = circles_2(pts)
    return {s: c for c, s in circ.items()}, search_2(set(circ.values()), (1 << len(pts)) - 1, k)


def main():
    for rows, cols, k, number, up_to in ((5, 5, 4, 0, 0), (5, 5, 5, 8, 1), (6, 5, 5, 2, 1), (6, 6, 5, 0, 0)):
        _, sol = solve(rows, cols, k)
        cl = classes(sol, rows, cols)
        need((len(sol), len(cl)) == (number, up_to), f"{rows} x {cols} into {k}")
        print(f"{rows} x {cols} into {k} circles: {len(sol)}, up to symmetry {len(cl)}")

    circ, sol = solve(6, 6, 6)
    print("6 x 6: circles with at least 3 grid points:", len(circ), "of sizes",
          *(f"{s}:{c}" for s, c in sorted(Counter(map(size, circ.values())).items())))
    cl = classes(sol, 6, 6)
    print(f"6 x 6 into 6 circles: {len(sol)}, up to symmetry {len(cl)}")
    need((len(sol), len(cl)) == (45, 18), "the numbers 45 and 18")
    need(sorted(Counter(cl.values()).items()) == [(1, 1), (2, 12), (4, 5)], "sizes of the classes")
    need(all(size(c) >= 4 for s in sol for c in s), "all sets have at least four points")
    where = {s: c for c, s in circ.items()}
    pts = [(i, j) for i in range(6) for j in range(6)]
    rows = sorted((sorted(map(size, s), reverse=True), picture(s, 6, 6), s) for s in cl)
    for number, (sizes, text, s) in enumerate(reversed(rows), 1):
        for c in s:                                # test every circle again from its centre and radius
            x, y, r = where[c]
            need(sum(1 << i for i, (a, b) in enumerate(pts) if (a - x) ** 2 + (b - y) ** 2 == r) == c, "circle")
        print(f"{number:2}. {text}   sizes {''.join(map(str, sizes))}, {cl[s]} position{'s' if cl[s] > 1 else ''}")
        print("     " + "; ".join(f"({x}, {y}) {r}" for x, y, r in sorted(where[c] for c in s)))
    print("ALL TESTS PASSED")


if __name__ == "__main__":
    main()
