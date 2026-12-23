"""The ten-point example. Integers only, standard library only.
1. The colour table is tested without coordinates: points 0 to 8 are the corners of a convex nonagon in this order,
   and the diagonals 04, 37 and 16 separate point 9 from the corners 1 2 3, 4 5 6 and 7 8 0.
2. The same table is tested with coordinates for three sets: the grid set (points-grid.txt), the regular nonagon with
   its centre, rounded to integers (points-nonagon.txt), and the set of the original notes."""
from itertools import combinations

CLASSES = {  # name: (apex, segments)
    "A": (3, "14 24 34 35 36 39 49"),
    "B": (2, "12 13 23 26 27 29"),
    "C": (0, "07 08 18 28 38 48 78 89"),
    "D": (4, "05 15 25 45 46 56 57 58 59"),
    "E": (1, "01 02 03 04 09 16 17 19"),
    "F": (9, "06 37 47 67 68 69 79"),
}
NOTES = [(963, 266), (803, 595), (134, 990), (-480, 877), (-872, 488),
         (-988, -154), (-484, -874), (-62, -998), (888, -459), (-78, -33)]


def table():
    return {k: (apex, [(int(s[0]), int(s[1])) for s in text.split()]) for k, (apex, text) in CLASSES.items()}


def turn(a, b, c):
    v = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return (v > 0) - (v < 0)


def meet(P, e, f):
    """Do the closed segments e and f have a common point? (No three points of P on a line.)"""
    if set(e) & set(f):
        return True
    a, b, c, d = P[e[0]], P[e[1]], P[f[0]], P[f[1]]
    return turn(a, b, c) != turn(a, b, d) and turn(c, d, a) != turn(c, d, b)


def s(m):
    r = 0
    while (r + 1) * (r + 2) // 2 <= m:
        r += 1
    return r


def largest_convex(P):
    """Size of a largest subset in convex position: chains around each lowest point."""
    from functools import cmp_to_key
    best = 0
    for p in P:
        Q = [q for q in P if (q[1], q[0]) > (p[1], p[0])]
        Q.sort(key=cmp_to_key(lambda a, b: -turn(p, a, b)))
        longest = {}
        for j, b in enumerate(Q):
            for i in range(j):
                a = Q[i]
                longest[i, j] = max([longest[h, i] + 1 for h in range(i) if turn(Q[h], a, b) > 0], default=3)
        best = max([best] + list(longest.values()))
    return best


def read(name):
    with open(name) as f:
        return [tuple(map(int, line.split())) for line in f if line.strip()]


def without_coordinates():
    T = table()
    every = sorted(e for _, c in T.values() for e in c)
    assert every == list(combinations(range(10), 2))
    print("the six classes contain each of the 45 segments once")
    # For each of the three diagonals: the corners on the side away from point 9.
    away = {(0, 4): {1, 2, 3}, (3, 7): {4, 5, 6}, (1, 6): {7, 8, 0}}

    def far(e):
        """Corners that the diagonal e separates from point 9."""
        a, b = e
        for side in away.values():
            for arc in (set(range(a + 1, b)), set(range(b + 1, 9)) | set(range(a))):
                if arc <= side:
                    return arc
        return None                    # not decided by the three diagonals
    special = []
    for k, (_, c) in T.items():
        for e, f in combinations(c, 2):
            if set(e) & set(f):
                continue
            if 9 in e:
                e, f = f, e
            a, b = e
            if 9 in f:                 # e joins two corners, f = (j, 9)
                assert f[0] in far(e)
                special.append((k, f, e))
            else:                      # both join corners: they cross if their ends alternate
                assert (a < f[0] < b) != (a < f[1] < b)
    print("two segments of one class always meet; the pairs that use the position of point 9:")
    for k in T:
        print("  class", k + ":", ", ".join(f"{j}{n} crosses {a}{b}" for q, (j, n), (a, b) in special if q == k))
    print("  number of these pairs:", len(special))


def with_coordinates(title, P):
    T = table()
    assert all(turn(*t) for t in combinations(P, 3))
    assert all(turn(P[i], P[j], P[k]) == turn(P[0], P[1], P[2]) for i, j, k in combinations(range(9), 3))
    o = turn(P[0], P[1], P[2])
    assert turn(P[0], P[4], P[9]) == o and turn(P[3], P[7], P[9]) == o and turn(P[6], P[1], P[9]) == o
    assert all(meet(P, e, f) for _, c in T.values() for e, f in combinations(c, 2))
    m = largest_convex(P)
    print(f"{title}: no three on a line, 0 to 8 convex, 9 in the triangle, table valid with {len(T)} colours;"
          f" largest convex subset {m}, the rule gives {10 - s(m)}")


if __name__ == "__main__":
    without_coordinates()
    grid, nonagon = read("points-grid.txt"), read("points-nonagon.txt")
    with_coordinates("grid set", grid)
    with_coordinates("regular nonagon with centre", nonagon)
    with_coordinates("set of the notes", NOTES)
    same = all(turn(*(grid[i] for i in t)) == turn(*(NOTES[i] for i in t)) for t in combinations(range(10), 3))
    print("grid set and set of the notes have the same orientation of all 120 triples:", same)
    print("five colours cover at most", 5 * 9 - 10, "of the 36 segments between nine points in convex position")
