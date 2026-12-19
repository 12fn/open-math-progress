#!/usr/bin/env python3
"""Independent geometric recount, using only the Python standard library.
Usage: python3 check_counts.py [certificate].  No input from the generators.
"""
import itertools
import json
import math
from pathlib import Path
import sys

TARGETS = [(d, n) for d, end in {3:12, 4:8, 5:8, 6:8, 7:9, 8:10}.items()
           for n in range(d+2, end+1)]


def canonical(points):
    # Columns are coordinate axes translated to minimum zero. Group the
    # rows by the sorted lists of (absolute) coordinate differences to
    # other points. Only ties need permutation. Sorting the columns modulo
    # reversal then quotients out all signed coordinate permutations.
    cols = []
    for col in zip(*points):
        lo, hi = min(col), max(col)
        cols.append((tuple(v-lo for v in col), tuple(hi-v for v in col)))
    blocks = {}
    for i, p in enumerate(points):
        sig = tuple(sorted(tuple(sorted(abs(x-y) for x,y in zip(p,q))) for q in points))
        blocks.setdefault(sig, []).append(i)

    def reorder(order):
        return tuple(sorted(min(tuple(a[i] for i in order), tuple(b[i] for i in order))
                            for a,b in cols))
    permutations = [itertools.permutations(blocks[s]) for s in sorted(blocks)]
    return min(reorder(sum(perm, ())) for perm in itertools.product(*permutations))


def determinant(simplex):
    # Determinant with leading column 1. Integer fraction-free elimination.
    a = [[x-y for x,y in zip(row,simplex[0])] for row in simplex[1:]]
    n = len(a)
    denom = sign = 1
    for k in range(n-1):
        if a[k][k] == 0:
            for i in range(k+1,n):
                if a[i][k]:
                    a[i], a[k] = a[k], a[i]
                    sign *= -1
                    break
            else:
                return 0
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j] = (pivot*a[i][j] - a[i][k]*a[k][j]) // denom
        denom = pivot
    return sign * a[-1][-1]


def rotations(matrix):
    # A stabilizer acts by a permutation of the points. Keep only row
    # permutations preserving squared-distance signatures. Compare
    # orientations on a fixed affine basis by signed determinants.
    rows = list(zip(*matrix))
    blocks = {}
    for i,p in enumerate(rows):
        sig = tuple(sorted(sum((x-y)**2 for x,y in zip(p,q)) for q in rows))
        blocks.setdefault(sig,[]).append(i)
    base = next(a for a in itertools.combinations(range(len(rows)),len(matrix)+1)
                if determinant([rows[i] for i in a]))
    det = determinant([rows[i] for i in base])
    # Columns in the canonical matrix are sorted, with the smaller sign.
    perms = [itertools.permutations(group) for group in blocks.values()]
    for groups in itertools.product(*perms):
        image = dict(zip(itertools.chain(*blocks.values()),itertools.chain(*groups)))
        if det * determinant([rows[image[i]] for i in base]) >= 0:
            continue
        cols = list(zip(*(rows[image[i]] for i in range(len(rows)))))
        if tuple(sorted(min(c, tuple(max(c)-x for x in c)) for c in cols)) == matrix:
            return 1
    return 2


def volume(points):
    # Normalized volume. Lift point i by eps**i, eps positive infinitesimal.
    # Among d+2 points, cofactor signs that disagree with the first nonzero
    # sign identify bases whose hyperplane has a point strictly below it.
    dim = len(points[0])
    minors = {s: determinant(s) for s in itertools.combinations(points, dim+1)}
    reject = set()
    for big in itertools.combinations(points, dim+2):
        first = 0
        for j in range(dim+2):
            s = big[:j]+big[j+1:]
            coeff = (-1 if j%2 else 1)*minors[s]
            if not first:
                first = coeff
            if first * coeff < 0:
                reject.add(s)
    return sum(abs(v) for s,v in minors.items() if s not in reject)


def enumerate_counts():
    wanted = {}
    need = {()}
    for d, n in TARGETS:
        b, r = divmod(n-1, d)
        w = (b,)*(d-r) + (b+1,)*r
        wanted[w] = (d, n)
        for t in itertools.product(*(range(x+1) for x in w)):
            need.add(tuple(sorted(x for x in t if x)))

    # Keep *all* perfect sets, not just maximizers, for the smaller boxes.
    good = {(): {()}}
    answers = []
    for w in sorted(need - {()}, key=lambda t:(sum(t),t)):
        candidates = set()
        for a in set(w):
            parent = list(w)
            parent.remove(a)
            if a > 1:
                parent.append(a-1)
            for matrix in good[tuple(sorted(parent))]:
                rows = list(zip(*matrix)) if matrix else [()]
                if a == 1:
                    base = [p+(0,) for p in rows]
                    for p in rows:
                        candidates.add(canonical(base+[p+(1,)]))
                else:
                    for axis, col in enumerate(matrix):
                        if max(col) != a-1:
                            continue
                        for p in rows:
                            if p[axis] in (0,a-1):
                                new = -1 if p[axis] == 0 else a
                                candidates.add(canonical(rows+[p[:axis]+(new,)+p[axis+1:]]))
        good[w] = set()
        for m in candidates:
            # All proper projections follow by membership of the one-axis
            # deletions in earlier layers. For d=1 the empty projection is trivial.
            for j in range(len(w)) if len(w)>1 else ():
                reduced = m[:j]+m[j+1:]
                box = tuple(sorted(map(max,reduced)))
                proj = sorted(set(zip(*reduced)))
                if len(proj)!=sum(box)+1 or canonical(proj) not in good[box]:
                    break
            else:
                if volume(list(zip(*m))) == math.prod(w):
                    good[w].add(m)
        if w in wanted:
            row = [*wanted[w], len(good[w])]
            if len(w)<=4:
                row.append(sum(map(rotations,good[w])))
            print(*row, flush=True)
            answers.append(row)
    return sorted(answers)


if __name__ == '__main__':
    cert = json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates/counts.json').read_text())
    actual = enumerate_counts()
    if json.dumps(cert) != json.dumps(actual):
        sys.exit('REJECT: geometric counts differ')
    print('PASS: geometric counts')
