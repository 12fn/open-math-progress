"""Finds a sequence of switches from one grid of zeros and ones to another. A switch replaces 01/10 by 10/01 in two rows and
two columns, never the other way round. The program follows the proof of Theorem 1 in the paper and tests every claim of the
proof on the way. It works whenever the landscape T has no pits. Standard library only.

usage:  python3 switches.py 001/010/100 100/001/010        rows are separated by a stroke"""
import sys

DIR = ((0, 1), (-1, 0), (0, -1), (1, 0))        # right, up, left, down: anticlockwise. Vertices are (row, column)


class Failed(Exception):
    """A claim of the proof does not hold, or a condition of the theorem is not satisfied."""


def need(ok, what):
    if not ok:
        raise Failed(what)


def around(v):
    """The four cells at a vertex with their signs: NW +, NE -, SE +, SW -. Cell (i, k) lies between the rows i, i + 1."""
    r, c = v
    return (((r - 1, c - 1), 1), ((r - 1, c), -1), ((r, c), 1), ((r, c - 1), -1))


def sign(cell, v):
    return dict(around(v))[cell]


def landscape(M):
    """T: the partial sums of M. Only cells with T != 0 are kept."""
    T, p, q = {}, len(M), len(M[0])
    for i in range(p):
        for k in range(q):
            T[i, k] = M[i][k] + T.get((i - 1, k), 0) + T.get((i, k - 1), 0) - T.get((i - 1, k - 1), 0)
    need(all(T[i, q - 1] == 0 for i in range(p)) and all(T[p - 1, k] == 0 for k in range(q)), "row and column sums differ")
    return {x: t for x, t in T.items() if t}


def pits(T, p, q):
    """The cells that belong to a pit, with the level: cells with T <= level that are cut off from the outside."""
    out = []
    for level in range(max(T.values(), default=0)):
        seen, todo = {(-1, -1)}, [(-1, -1)]
        while todo:
            i, k = todo.pop()
            for d in DIR:
                x = (i + d[0], k + d[1])
                if -1 <= x[0] <= p - 1 and -1 <= x[1] <= q - 1 and x not in seen and T.get(x, 0) <= level:
                    seen.add(x)
                    todo.append(x)
        out += [(i, k, level) for i in range(p - 1) for k in range(q - 1) if T.get((i, k), 0) <= level and (i, k) not in seen]
    return out


def sides(v, d):
    """The cells to the left and to the right of the edge that leaves v in the direction d."""
    r, c = v
    ne, nw, sw, se = (r - 1, c), (r - 1, c - 1), (r, c - 1), (r, c)
    return ((ne, se), (nw, ne), (sw, nw), (se, sw))[d]


def proper(A, v, s):
    return A[v[0]][v[1]] == (0 if s > 0 else 1)


def corners(D):
    """{vertex: sign} for all corners of the set D of cells."""
    out = {}
    for v in {(i + a, k + b) for i, k in D for a in (0, 1) for b in (0, 1)}:
        inside = [s for x, s in around(v) if x in D]
        if len(inside) in (1, 3):
            out[v] = sum(inside)
        else:
            need(sum(inside) == 0, "D touches itself at a corner")
    return out


def find_disc(T, A, plant=0):
    """Lemma 7. Returns the disc and the number of reconnections."""
    def high(x):
        return T.get(x, 0)

    def arc(v, d):
        left, right = sides(v, d)
        return high(left) > high(right)

    def corner_sign(d, e, v):
        """Arrive at v in the direction d, leave in the direction e. The region lies on the left."""
        if e == d:
            return 0
        left, right = sides((v[0] - DIR[d][0], v[1] - DIR[d][1]), d)
        need((e - d) % 4 in (1, 3), "the walk turns back")
        return sign(left, v) if e == (d + 1) % 4 else -sign(right, v)

    def follow(v, d):
        w = (v[0] + DIR[d][0], v[1] + DIR[d][1])
        if arc(w, d):
            return w, d
        y, u = sides(v, d)
        y2, u2 = sides(w, d)
        m = sum(s * high(x) for x, s in around(w))
        need(m == sign(y, w) and high(y) == high(u) + 1 and high(u2) == high(y2), "walk rule, values at the vertex")
        e = (d + 1) % 4 if (high(y2) < high(y)) != (plant == 1) else (d - 1) % 4
        need(arc(w, e), "walk rule, the next edge is not an arc")
        need(corner_sign(d, e, w) == m and proper(A, w, m), "walk rule, the corner is not proper")
        return w, e

    i, k = min(T)                               # upper side of this cell, walked to the left
    a, where = ((i, k + 1), 2), {}
    need(arc(*a), "first arc")
    while a not in where:
        where[a] = len(where)
        a = follow(*a)
    walk = sorted(where, key=where.get)[where[a]:]
    joined = 0
    while True:                                 # every arc is stored with its first vertex
        first, twice = {}, None
        for n, (v, d) in enumerate(walk):
            if v in first:
                twice = first[v], n
                break
            first[v] = n
        if twice is None:
            break
        m, n = twice
        v = walk[n][0]
        need(walk[m - 1][1] == walk[m][1] and walk[n - 1][1] == walk[n][1], "a double vertex is not passed straight")
        parts = walk[m:n], walk[n:] + walk[:m]
        good = [proper(A, v, corner_sign(w[-1][1], w[0][1], v)) for w in parts]
        need(good[0] != good[1], "exactly one of the two new walks is good")
        walk = parts[good[0] != (plant != 2)]
        joined += 1
    turns = sum((walk[n][1] - walk[n - 1][1] + 1) % 4 - 1 for n in range(len(walk)))
    need(turns == 4, "the region is not on the left")
    upright = {(min(v[0], v[0] + DIR[d][0]), v[1]) for v, d in walk if d in (1, 3)}
    D = set()
    for i in {i for i, _ in upright}:           # the inside, row by row
        ends = sorted(k for j, k in upright if j == i)
        D.update((i, k) for a, b in zip(ends[::2], ends[1::2]) for k in range(a, b))
    need(all(proper(A, v, s) for v, s in corners(D).items()), "a corner of the disc is not proper")
    need(all(high(x) > high((x[0] + d[0], x[1] + d[1])) for x in D for d in DIR if (x[0] + d[0], x[1] + d[1]) not in D),
         "the disc is not higher than its surroundings")
    return D, joined


def split(D, v):
    """Cuts D along the horizontal chord from the reflex corner v. Returns the two parts and the other end of the chord."""
    missing = [x for x, _ in around(v) if x not in D][0]
    step = -1 if missing[1] == v[1] else 1      # away from the missing cell
    r, c, cut = v[0], v[1], set()
    while True:
        k = c if step == 1 else c - 1
        need((r - 1, k) in D and (r, k) in D, "the chord leaves the disc")
        cut.add(k)
        c += step
        if any(x not in D for x, _ in around((r, c))):
            break
    seen, todo = {(r, k)}, [(r, k)]
    while todo:
        i, j = todo.pop()
        for d in DIR:
            x = (i + d[0], j + d[1])
            if x in D and x not in seen and not (d[1] == 0 and j in cut and max(i, x[0]) == r):
                seen.add(x)
                todo.append(x)
    need((r - 1, k) not in seen, "the chord does not cut the disc")
    return seen, D - seen, (r, c)


def flip(A, D, out, plant=0):
    """Lemma 6. Changes A into A + dD and writes the switches to the list out."""
    c = corners(D)
    need(all(proper(A, v, s) for v, s in c.items()), "Lemma 6, a corner is not proper")
    reflex = sorted(v for v in c if sum(x in D for x, _ in around(v)) == 3)
    if not reflex:
        i, j = min(v[0] for v in c), max(v[0] for v in c)
        k, m = min(v[1] for v in c), max(v[1] for v in c)
        need(len(c) == 4 and len(D) == (j - i) * (m - k), "a disc without reflex corners is a rectangle")
        need((A[i][k], A[i][m], A[j][k], A[j][m]) == (0, 1, 1, 0), "the switch is not possible")
        A[i][k], A[i][m], A[j][k], A[j][m] = 1, 0, 0, 1
        out.append((i, j, k, m))
        return
    D1, D2, e = split(D, reflex[0])
    c1, c2 = corners(D1), corners(D2)
    both = set(c1) & set(c2)
    need(both <= {e} and all(c1.get(v, 0) + c2.get(v, 0) == c.get(v, 0) for v in {**c1, **c2, **c}), "corners of the two parts")
    if both:
        need(e not in c and c1[e] == -c2[e], "the free corner")
        if proper(A, e, c2[e]) != (plant == 3):
            D1, D2 = D2, D1
    flip(A, D1, out, plant)
    flip(A, D2, out, plant)


def path(A, B, plant=0, count=None):
    """The list of switches (i, j, k, l) from A to B: rows i < j, columns k < l, counted from 0."""
    p, q = len(A), len(A[0])
    A = [list(row) for row in A]
    T = landscape([[b - a for a, b in zip(x, y)] for x, y in zip(A, B)])
    need(all(t > 0 for t in T.values()), "T is negative somewhere: no sequence of switches exists")
    out = []
    while T:
        need(plant == 4 or not pits(T, p, q), "the landscape has a pit: the theorem says nothing")
        D, joined = find_disc(T, A, plant)
        need(all(x in T for x in D), "T = 0 inside the disc")
        flip(A, D, out, plant)
        T = {x: t - (x in D) for x, t in T.items() if t - (x in D)}
        if count is not None:
            count[0] += 1
            count[1] += joined
    need(A == [list(row) for row in B], "the target is not reached")
    return out


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    A, B = ([[int(z) for z in row] for row in s.split("/")] for s in sys.argv[1:])
    if any(len(row) != len(A[0]) or set(row) - {0, 1} for row in A + B) or len(A) != len(B):
        sys.exit("two grids of zeros and ones of the same size are needed")
    try:
        steps = path(A, B)
    except Failed as e:
        sys.exit(f"no answer: {e}")
    print("start   ", "/".join("".join(map(str, row)) for row in A))
    for i, j, k, m in steps:
        A[i][k], A[i][m], A[j][k], A[j][m] = 1, 0, 0, 1
        print(f"switch in rows {i + 1}, {j + 1} and columns {k + 1}, {m + 1}: ", "/".join("".join(map(str, row)) for row in A))


if __name__ == "__main__":
    main()
