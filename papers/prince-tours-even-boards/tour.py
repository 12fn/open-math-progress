"""Prints a closed tour of the k-prince on the 2n x 2n board.

    python3 tour.py n k        for example: python3 tour.py 3 5

The cells are numbered 1, 2, 3, ... in the order of the tour. Every step, also the one from the last cell
back to cell 1, goes from (x, y) to (u, v) with |x - u| + |y - v| = k. A tour exists exactly if k is odd
and k <= 2n - 1. The program follows the paper step by step. Python 3, no packages.
"""
import sys
from math import gcd


def tour_k1(n):
    """k = 1: along row 0, then up and down through the columns."""
    s = 2 * n
    t = [(x, 0) for x in range(s)]
    for c in range(s):
        rows = range(1, s) if c % 2 == 0 else range(s - 1, 0, -1)
        t += [(s - 1 - c, y) for y in rows]
    return t


def tight_tour(n):
    """Section 2: the board of side 2n = k + 1, n >= 2. The path H(n-1), whose ends are one step apart."""
    k = 2 * n - 1

    def turn(cell, j):
        for _ in range(j % 4):
            cell = (k - cell[1], cell[0])
        return cell

    def zigzag(j, c):                       # the path P^j(c): a_0, b_0, a_1, b_1, ..., b_{c-1}, a_c
        p = []
        for i in range(c + 1):
            p.append(turn((i, c - i), j))
            if i < c:
                p.append(turn((n + i, n + c - 1 - i), j))
        return p

    h = [turn((0, 0), j) for j in (0, 3, 2, 1)]
    for c in range(1, n):
        p = [zigzag(j, c) for j in range(4)]
        s1 = p[0] + [p[1][-1], p[2][-1]] + p[3][::-1] + p[2][:-1]
        s2 = p[1][:-1][::-1]
        h = s1 + h[::-1] + s2
    return h


def tour(n, k):
    """Section 3: start with the tight board in the middle and add frames of width 1."""
    if n < 1 or k < 1 or k % 2 == 0 or k > 2 * n - 1:
        raise ValueError("no tour: k must be odd and at most 2n - 1")
    if k == 1:
        return tour_k1(n)
    o = n - (k + 1) // 2                    # number of frames
    h = [(x + o, y + o) for x, y in tight_tour((k + 1) // 2)]
    near = {c: {h[i - 1], h[(i + 1) % len(h)]} for i, c in enumerate(h)}     # the two neighbours of each cell

    def join(u, v):
        near[u].add(v)
        near[v].add(u)

    def cut(u, v):
        near[u].remove(v)
        near[v].remove(u)

    for m in range(k + 2, 2 * n, 2):
        o -= 1
        ring = [(t, 0) for t in range(m)] + [(m, t) for t in range(m)] + \
               [(m - t, m) for t in range(m)] + [(0, m - t) for t in range(m)]
        lower_left = (m - k) // 2 % 2 == 1  # the paper turns the board after each frame; here the corner changes

        def at(x, y):                       # from the paper's coordinates to cells of the full board
            return (x + o, y + o) if lower_left else (m - x + o, m - y + o)

        for x, y in ring:
            near[x + o, y + o] = set()
        for p in range(4 * m):
            (x, y), (z, w) = ring[p], ring[(p + k) % (4 * m)]
            join((x + o, y + o), (z + o, w + o))

        def switch(u, v, uu, vv):
            u, v, uu, vv = at(*u), at(*v), at(*uu), at(*vv)
            cut(u, v)
            cut(uu, vv)
            join(u, uu)
            join(v, vv)

        g = gcd(k, m)
        for i in [(k + 1) // 2] if m == k + 2 else range(1, min(g, k - 1) + 1):
            switch((i, 0), (0, k - i), (1, k - i + 1), (i + 1, 1))           # (Q_i)
        if g == k:
            switch((0, 0), (k, 0), (k - 1, 1), (2 * k - 1, 1))               # (R)

    first = (0, 0)
    t, last, cell = [first], first, min(near[first])
    while cell != first:
        t.append(cell)
        a, b = near[cell]
        last, cell = cell, b if a == last else a
    return t


if __name__ == "__main__":
    try:
        n, k = (int(a) for a in sys.argv[1:])
    except ValueError:
        sys.exit("usage: python3 tour.py n k     (board of side 2n, steps of length k)")
    try:
        t = tour(n, k)
    except ValueError as e:
        sys.exit(str(e))
    number = {c: i + 1 for i, c in enumerate(t)}
    width = len(str(len(t)))
    for y in range(2 * n - 1, -1, -1):      # cell (0, 0) is at the lower left
        print(" ".join(str(number[x, y]).rjust(width) for x in range(2 * n)))
