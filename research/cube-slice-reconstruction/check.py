#!/usr/bin/env python3
"""Verify both cube sections directly in ambient coordinates. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

PAIR = Path(__file__).resolve().parent / 'certificates' / 'pair.json'

# Equalities A u = b. A row is stored together with its right hand side.
SYSTEMS = {
    'P': [(0, 1,-1, 1,-1, 0, 0), (1, 0, 1,-1, 0,-2,-1)],
    'Q': [(1, 2, 1, 0,-2, 0, 0), (1, 0, 1, 1, 0,-1, 1)]
}


def require(test, error):
    if not test:
        raise ValueError(error)


def det(matrix):
    """Leibniz formula, including determinant 1 for the empty matrix."""
    n = len(matrix)
    result = 0
    for p in permutations(range(n)):
        term = 1
        for i, j in enumerate(p):
            term *= matrix[i][j]
            for k in p[:i]:
                if k > j:
                    term = -term
        result += term
    return result


def submatrix(A, indices):
    return [[row[j] for j in indices] for row in A]


def rank(A, cols):
    for k in reversed(range(1, min(len(A), len(cols)) + 1)):
        for rows in combinations(A, k):
            if any(det(submatrix(rows, indices)) for indices in combinations(cols, k)):
                return k
    return 0


def ambient_vertices(A, b):
    n, c = len(A[0]), len(A)
    result = set()
    for J in combinations(range(n), c):
        B = submatrix(A, J)
        denom = det(B)
        if denom == 0:
            continue
        I = [i for i in range(n) if i not in J]
        for values in product([0, 1], repeat=len(I)):
            u = dict(zip(I, values))
            rhs = [t - sum(row[i] * u[i] for i in I) for t, row in zip(b, A)]
            for k, j in enumerate(J):
                M = [r[:] for r in B]
                for r, y in zip(M, rhs):
                    r[k] = y
                u[j] = F(det(M), denom)
            if all(0 <= x <= 1 for x in u.values()):
                result.add(tuple(u[i] for i in range(n)))
    return result


def dimension(A, points):
    # At the barycentre exactly the common cube bounds hold with equality.
    if not points:
        return -1
    free = [j for j, col in enumerate(zip(*points))
            if not (set(col) == {0} or set(col) == {1})]
    return len(free) - rank(A, free)


def lift(name, x, y, z, w):
    if name == 'P':
        return x, y, z, w, y-z+w, (1+x+z-w)/2
    return x, y, z, w, (x+2*y+z)/2, x+z+w-1


def verify_one(name, c, data):
    rows = SYSTEMS[name]
    A, b = [r[:-1] for r in rows], [r[-1] for r in rows]
    if c == 3:
        A = [r + (0,) for r in A] + [(0,)*6 + (2,)]
        b.append(1)
    n = 4+c
    require(len(A) == c and det(submatrix(A, range(4, n))), 'flat rank')
    def embed(coords):
        return lift(name, *coords) + (F(1, 2),)*(c-2)
    def on_flat(u):
        return all(sum(a*x for a, x in zip(row, u)) == t for row, t in zip(A, b))
    center = embed((F(1,4), F(1,4), F(1,2), F(1,2)))
    require(on_flat(center) and all(0 < t < 1 for t in center), 'strict feasibility')
    V = [embed(tuple(F(x, 2) for x in p)) for p in data[name+'2']]
    require(all(len(p) == 4 for p in data[name+'2']), 'coordinate list')
    require(all(on_flat(u) for u in V) and len(set(V)) == len(V) == 11
            and set(V) == ambient_vertices(A, b), name+' vertex list')
    require(dimension(A, V) == 4, 'section dimension')

    # Number coordinate bounds by 2*j + side. Include even redundant bounds.
    faces, traces = {}, {}
    idx = list(range(len(V))) if name == 'P' else data['image']
    for j, side in product(range(n), [0, 1]):
        I = tuple(i for i, u in enumerate(V) if u[j] == side)
        traces[2*j + side] = frozenset(i for i, k in enumerate(idx) if k in I)
        if dimension(A, [V[i] for i in I]) == 3:
            faces[2*j + side] = I
    require(len(set(faces.values())) == len(faces) == {'P':11,'Q':10}[name]
            and sorted(faces) == data[name+'facets'], name+' facets')
    maximal = [j for j,T in traces.items() if not any(T < W for W in traces.values())]
    require(maximal == sorted(faces), 'maximal traces')
    edges = [[i, j] for i, j in combinations(range(len(V)), 2)
             if dimension(A, [V[idx[i]], V[idx[j]]]) == 1]
    require(len(edges) == 29 and edges == data['edges'], name+' edges')
    return traces


def compare(P, Q):
    # Check the small combinatorial argument in proof.md as well.
    B = frozenset([6, 8, 9, 10])
    D = B | {4, 7}
    common = [(0,2), (2,0), (3,1), (4,10), (5,11), (6,6), (7,7), (8,5), (9,4)]
    require(all(P[i] == Q[j] for i,j in common), 'common rows')
    require(P[10] == Q[8] == {1} and Q[3] == {7}, 'singleton rows')
    require(P[1] == B | {7} and P[11] == B | {4} and Q[9] == D, 'special rows')
    triples = {frozenset(t) for t in product([4,7], [6,10], [8,9])}
    require(P[0] & D == {4} and {P[i] & D for i,_ in common[1:]} == triples,
            'restrictions to D')
    return common


def table_blocks(data, P, Q, common):
    def digits(v):
        return ''.join('0h1'[x] for x in v)
    def labels(T):
        return ' '.join(map(str, sorted(T)))
    lines = [' i   P      Q      larger neighbors']
    for i,j in enumerate(data['image']):
        N = labels(b for a,b in data['edges'] if a == i)
        lines.append(f"{i:2}   {digits(data['P2'][i])}   {digits(data['Q2'][j])}   {N or '-'}")
    yield '\n'.join(lines)
    lines = ['P row   Q row   labels']
    for a,b in common + [(1,None),(11,None),(None,9),(10,8),(None,3)]:
        T = P[a] if a is not None else Q[b]
        l, r = (str(x) if x is not None else '-' for x in (a,b))
        lines.append(f'{l:>5}   {r:>5}   {labels(T)}')
    yield '\n'.join(lines)


def integers(obj):
    return type(obj) is int or (type(obj) is list and all(map(integers, obj)))


def verify(path, paper=False):
    data = json.loads(Path(path).read_text())
    require(set(data) == {'P2','Q2','image','edges','Pfacets','Qfacets'}
            and all(integers(v) for v in data.values()), 'certificate format')
    require(sorted(data['image']) == list(range(11)), 'bijection')
    for c in [2, 3]:
        traces = {}
        for name in ['P', 'Q']:
            traces[name] = verify_one(name, c, data)
            count = len(data[name+'facets'])
            print(f'c={c} {name}: dim 4, 11 vertices, 29 edges, {count} facets')
        P,Q = traces['P'],traces['Q']
        common = compare(P,Q)
        if c == 2:
            for block in table_blocks(data,P,Q,common):
                print(block)
                if paper:
                    require('\n'+block+'\n' in (PAIR.parents[1]/'proof.md').read_text(),
                            'printed table')
    print('PASS: same graph under image, different numbers of facets')


if __name__ == '__main__':
    try:
        paths = [arg for arg in sys.argv[1:] if arg != '--paper']
        verify(paths[0] if paths else PAIR, '--paper' in sys.argv)
    except (ValueError, KeyError, TypeError, IndexError) as e:
        sys.exit(f'REJECT: {e}')
