#!/usr/bin/env python3
"""Standalone template checker. Reads certificate.txt or a file named on the command line."""
from itertools import combinations, permutations
from pathlib import Path
import sys


def require(p, msg):
    if not p:
        raise ValueError(msg)


def det(*rows):
    # Leibniz formula
    n = len(rows)
    total = 0
    for perm in permutations(range(n)):
        v = 1
        for i, j in enumerate(perm):
            v *= rows[i][j]
            if sum(k > j for k in perm[:i]) % 2:
                v = -v
        total += v
    return total


def check(path):
    lines = Path(path).read_text(encoding="ascii").splitlines()
    require(len(lines) == 32, "wrong number of lines")
    points = [tuple(map(int, line.split())) for line in lines[:16]]
    require(all(len(p) == 3 for p in points) and len(set(points)) == 16, "bad points")
    marks = []
    for r, line in enumerate(lines[16:], 1):
        name = f"row {r}: "
        word, *groups = line.split()
        require(len(groups) == 4 and len(word) == 16, name + "bad format")
        labels = ['+'] * 16
        normals = []
        for g in groups:
            require(len(g) == 3 and all(i in '0123456789ABCDEF' for i in g), name + "bad triple")
            I = [int(i, 16) for i in g]
            for i in I:
                require(labels[i] == '+', name + "repeated free index")
                labels[i] = '.'
            # The triangle's matrix M times n must be b * 1, b = |det M|.
            M = [points[i] for i in I]
            d = det(*M)
            require(d != 0, name + "singular triangle")
            n = []
            for j in range(3):
                A = [list(p) for p in M]
                for a in A:
                    a[j] = 1
                n.append(det(*A) * (1 if d > 0 else -1))
            normals.append(n)
        for i, p in enumerate(points):
            for g, n in zip(groups, normals):
                b = abs(det(*(points[int(j, 16)] for j in g)))
                val = sum(q * a for q, a in zip(p, n)) - b
                if format(i, 'X') in g:
                    require(val == 0, name + "failed incidence")
                else:
                    require(val != 0, name + "extra tie")
                    if val > 0:
                        require(labels[i] != '.', name + "free point already outside")
                        labels[i] = '-'
        require(word == ''.join(labels), name + "wrong pattern")
        # The oriented 4-by-4 system has columns (n_j, 1). Solve for (0,0,0,1).
        H = [v + [1] for v in normals]
        for j in range(4):
            Q = H.copy()
            Q[j] = [0, 0, 0, 1]
            require(det(*H) * det(*Q) > 0, name + "origin not strictly inside normal hull")
        marks.append(word)
    for a, b in combinations(marks, 2):
        require(any({x, y} == {'+', '-'} for x, y in zip(a, b)), "overlapping patterns")
    require(sum(2**s.count('.') for s in marks) == 2**16, "incomplete")
    print("PASS: 16 distinct points, 16 disjoint templates, 12 free labels each, full coverage.")


if __name__ == "__main__":
    try:
        check(sys.argv[1] if len(sys.argv) > 1 else "certificate.txt")
    except (ValueError, OSError) as e:
        sys.exit("REJECT: " + str(e))
