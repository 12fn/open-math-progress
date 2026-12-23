"""Tests for the page on chordal graphs and BQP completability. Standard library only, exact fractions.

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import sys
from fractions import Fraction as F
from itertools import combinations, product


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def average(rows):
    """Average of the matrices x x^T."""
    n = len(rows[0])
    return [[sum(F(x[i] * x[j], len(rows)) for x in rows) for j in range(n)] for i in range(n)]


def rank(rows):
    rows = [[F(v) for v in r] for r in rows]
    r = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            q = rows[i][c] / rows[r][c]
            rows[i] = [a - q * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def example():
    one = average([(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 1)])       # nodes 1, 2, 3, 4
    two = average([(0, 0, 0, 1), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)])       # nodes 1, 2, 3, 5
    need(all(one[i][j] == two[i][j] for i in range(3) for j in range(3)), "the blocks agree on 1, 2, 3")
    given = {}
    for nodes, block in (((0, 1, 2, 3), one), ((0, 1, 2, 4), two)):
        for a, i in enumerate(nodes):
            for b, j in enumerate(nodes):
                if i <= j:
                    given[i, j] = block[a][b]
    print("given entries:", *(f"{i + 1}{j + 1}:{v}" for (i, j), v in sorted(given.items())))
    need(len(given) == 14 and (3, 4) not in given, "all entries but 45 are given")

    # f = [x1x2x3 = 000] + [x1x2x3 = 111] - x4-part - x5-part, written with the given products only
    f = {(0, 0): -1, (1, 1): -1, (2, 2): -1, (0, 1): 1, (0, 2): 1, (1, 2): 1,
         (3, 3): 2, (0, 3): -1, (1, 3): -1, (2, 3): -1, (4, 4): -1, (0, 4): 1, (1, 4): 1, (2, 4): 1}
    cube = list(product((0, 1), repeat=5))
    value = {x: 1 + sum(c * x[i] * x[j] for (i, j), c in f.items()) for x in cube}
    need(min(value.values()) == 0, "f >= 0 on the cube")
    at = 1 + sum(c * given[k] for k, c in f.items())
    need(at == F(-1, 4), "f on the partial matrix")
    print("f: smallest value on the 32 points of the cube is 0, value on the partial matrix is", at)
    zeros = [[1] + [x[i] * x[j] for i, j in sorted(given)] for x in cube if value[x] == 0]
    everything = [[1] + [x[i] * x[j] for i, j in sorted(given)] for x in cube]
    need((len(zeros), rank(zeros), rank(everything)) == (14, 14, 15), "f is a facet")
    print("f = 0 at", len(zeros), "points, which are affinely independent; the projected polytope has dimension 14")


def graphs(top):
    """For all graphs on up to 'top' numbered nodes: if chordal, compare the two descriptions."""
    total = 0
    for n in range(1, top + 1):
        pairs = list(combinations(range(n), 2))
        fives = list(combinations(range(n), 5))
        chordal = bad = 0
        for code in range(1 << len(pairs)):
            nb = [0] * n
            for t, (i, j) in enumerate(pairs):
                if code >> t & 1:
                    nb[i] |= 1 << j
                    nb[j] |= 1 << i
            # remove nodes whose neighbours form a clique
            left, cliques = (1 << n) - 1, []
            while left:
                for v in range(n):
                    if left >> v & 1:
                        c = nb[v] & left | 1 << v
                        if all(not c >> w & 1 or c & ~(nb[w] | 1 << w) == 0 for w in range(n)):
                            break
                else:
                    break
                cliques.append(c)
                left &= ~(1 << v)
            if left:
                continue
            chordal += 1
            maximal = [c for c in cliques if not any(c != d and c & d == c for d in cliques)]
            share = any(bin(c & d).count("1") >= 3 for c, d in combinations(maximal, 2))
            induced = any(sum(nb[i] >> j & 1 for i, j in combinations(s, 2)) == 9 for s in fives)
            bad += share != induced
        need(bad == 0, f"two maximal cliques with three common nodes <=> induced K5 minus an edge, n = {n}")
        total += chordal
        print(f"n = {n}: {chordal} chordal graphs on numbered nodes, the two descriptions agree")


example()
graphs(6)
print("ALL TESTS PASSED")
