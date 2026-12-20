#!/usr/bin/env python3
"""Recheck the submitted 400-trial experiment. Independent map enumeration
and brute-force assignment tests live in enumerate.cpp, which never calls this."""
import runpy
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

def validate(faces, n):
    """Check the sphere, rotation and simplicity assumptions and 3-connectivity."""
    assert n >= 4 and 2*len(faces) == n+4
    link = [dict() for _ in range(n)]
    for f in faces:
        assert len(f) >= 3 and len(set(f)) == len(f)
        for i, v in enumerate(f):
            a, b = f[i-1], f[(i+1) % len(f)]
            assert 0 <= v < n and a not in link[v]
            link[v][a] = b
    for v, rot in enumerate(link):
        assert len(rot) == 3 and set(rot) == set(rot.values())
        assert all(v in link[w] and w != rot[w] for w in rot)
    for i, j in combinations(range(n), 2):
        seen = {i, j}
        todo = [next(v for v in range(n) if v not in seen)]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(link[v])
        assert len(seen) == n

def solve(faces, n):
    """Row reduce the face system over F_3. Only nonzero free variables
    need be tried, and a zero pivot variable disqualifies the assignment."""
    a = [[int(v in f) for v in range(n)] for f in faces]
    pivots = []
    for j in range(n):
        k = len(pivots)
        hit = next((i for i in range(k, len(a)) if a[i][j]), None)
        if hit is None:
            continue
        a[k], a[hit] = a[hit], a[k]
        a[k] = [(a[k][j]*t) % 3 for t in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                a[i] = [(u-row[j]*v) % 3 for u,v in zip(row, a[k])]
        pivots.append(j)
    free = [j for j in range(n) if j not in pivots]
    solutions = []
    for values in product((1, 2), repeat=len(free)):
        x = [0]*n
        for j, t in zip(free, values):
            x[j] = t
        for j, row in zip(pivots, a):
            x[j] = -sum(row[i]*x[i] for i in free) % 3
            if not x[j]:
                break
        else:
            assert all(sum(x[i] for i in f) % 3 == 0 for f in faces)
            solutions.append(sum(1 << i for i in range(n) if x[i] == 1))
    return solutions

def main():
    script = Path(__file__).resolve().parents[1] / 'comp' / 'zonal.py'
    sys.argv = [str(script), '1', '400']
    original = runpy.run_path(str(script))
    totals = Counter()
    odd = pairs = 0
    trials = original['tests']
    assert len(trials) == 408
    for faces, n, name in trials:
        validate(faces, n)
        masks = solve(faces, n)
        residues = Counter((2*x.bit_count()-n) % 4 for x in masks)
        assert dict(residues) == original['zonal_stats'](faces, n), name
        totals.update(residues)
        for x, y in combinations(masks, 2):
            pairs += 1
            odd += (x ^ y).bit_count() % 2
    print('Rechecked instances by order', dict(sorted(Counter(n for _,n,_ in trials).items())))
    print('Residue frequencies', dict(totals))
    print('Unordered pairs', pairs, 'odd distances', odd)

if __name__ == '__main__':
    main()
