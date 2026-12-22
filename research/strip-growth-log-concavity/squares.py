"""Two different integer counts at (1,0) on finite grids, and the bound on alpha_0."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json


def cycles(a, s):
    # A cut has a south plug for each column, and an east plug last.
    # A paired index is the other end of the same unfinished path.
    empty = (-1,) * (a + 1)
    states = {empty: 1}
    for r in range(s):
        for j in range(a):
            out = defaultdict(int)
            for t, mass in states.items():
                i, k = t[j], t[a]
                u = list(t)
                u[j] = u[a] = -1
                if i == k == -1:
                    out[t] += 3 * mass
                    if j + 1 < a and r + 1 < s:
                        u[j], u[a] = a, j
                        out[tuple(u)] += mass
                elif i == a:
                    assert k == j
                    out[tuple(u)] -= 2 * mass
                elif i != -1 and k != -1:
                    u[i], u[k] = k, i
                    out[tuple(u)] += mass
                else:
                    end = max(i, k)
                    for plug, ok in [(j, r + 1 < s), (a, j + 1 < a)]:
                        if ok:
                            z = u.copy()
                            z[plug], z[end] = end, plug
                            out[tuple(z)] += mass
            states = out
    assert states.keys() == {empty}
    return states[empty]


def connected(width, height):
    # Connected edge subsets with sign (-1)^number_of_edges.
    # Go through the primal grid row by row. Blocks are components on the active cut.
    @lru_cache(maxsize=None)
    def merge(t, j):
        # join horizontally at j-1,j
        u = list(t)
        l, r = sorted((u[j - 1], u[j]))
        if l == r:
            return t
        return tuple(l if x == r else x for x in u)

    def horizontal(inp, j):
        out = defaultdict(int)
        for t, mass in inp.items():
            u = merge(t, j)
            if t != u:    # opposite contributions otherwise cancel
                out[t] += mass
                out[u] -= mass
        return {t: x for t, x in out.items() if x}

    states = {tuple(range(width)): 1}
    for j in range(1, width):
        states = horizontal(states, j)
    for _ in range(1, height):
        for j in range(width):
            out = defaultdict(int)
            for t, mass in states.items():
                # present vertical edge, replace the old site by its successor
                out[t] -= mass
                # absent vertical edge, lose the old site and insert singleton
                if t.count(t[j]) == 1:
                    continue
                u = list(t)
                if u[j] == j:
                    k = u.index(j, j + 1)
                    u = [k if v == j else v for v in u]
                u[j] = j
                out[tuple(u)] += mass
            states = horizontal(out, j) if j else out
    return (-1)**(width * height - 1) * states[(0,) * width]


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    n = 9
    sq = {}
    for i, j in [(0, 5), (1, 7), (2, 2), (2, 3), (3, 5), (5, 6),
                 (n - 1, n - 1), (n - 1, n), (n, n)]:
        t = cycles(i, j)
        assert connected(i + 1, j + 1) == t and t > 0
        sq[i, j] = t
        print('A', i+1, j+1, t)
    R = Fraction(sq[n,n]*sq[n-1,n-1], sq[n-1,n]**2)
    # certified floor of 10^12 r_9, rechecked by ratios.py in the sibling folder
    path = Path(__file__).resolve().parent.parent / 'archimedean-lattice-orientation-bounds/ratios.json'
    floor = json.loads(path.read_text())[n - 1]
    assert floor == 2859326194195
    upper = Fraction(floor + 1, 10**12)**2 / R
    print('R', R, 'upper', upper, 'floor times 10^12', int(upper*10**12))
    assert 2858099204913 < upper*10**12 < 2858099204914


if __name__ == '__main__':
    main()
