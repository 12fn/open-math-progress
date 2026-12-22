"""Exhaustive direct check for h=3,4,5. No use of the ladder inequalities."""
from fractions import Fraction as F
from itertools import product


def attach(faces, cell, edge):
    u, v = faces[cell][edge], faces[cell][(edge+1) % 6]
    start = 4*len(faces)+2
    faces.append([v, u, *range(start, start+4)])


def systems(h):
    for turns in product((2, 3, 4), repeat=h-2):
        faces = [list(range(6))]
        for pos in (0, *turns):
            attach(faces, len(faces)-1, pos)
        yield faces, (h == 3 and turns[0] != 3)
    if h >= 4:
        for pos in ((3,) if h == 4 else (2, 3, 4)):
            faces = [list(range(6))]
            for edge in (0, 2, 4):
                attach(faces, 0, edge)
            if h == 5:
                attach(faces, 1, pos)
            yield faces, (pos == 3)


def index(faces):
    n = 4*len(faces)+2
    edges = {tuple(sorted((u, v))) for row in faces for u, v in zip(row, row[1:]+row[:1])}
    def count(unmatched):
        if not unmatched:
            return 1
        u = min(unmatched)
        return sum(count(unmatched-{u,v}) for v in unmatched if (u,v) in edges)
    V = set(range(n))
    M = count(V)
    r = n-1
    A = [[0]*r for _ in range(r)]
    for u,v in edges:
        w = count(V-{u,v})
        assert w > 0
        A[u][u] += w
        if v != r:
            A[v][v] += w
            A[u][v] = A[v][u] = -w
    assert all(A[i][i] == M for i in range(r))
    # Invert the grounded integer Laplacian and verify the inverse by multiplication.
    mat = [list(map(F, row+[int(j==i) for j in range(r)])) for i,row in enumerate(A)]
    for i in range(r):
        mat[i] = [z/mat[i][i] for z in mat[i]]
        for j in range(r):
            if j != i and mat[j][i]:
                mat[j] = [x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
    B = [row[r:] for row in mat]
    for i in range(r):
        for j in range(r):
            assert sum(x*B[k][j] for k,x in enumerate(A[i]) if x) == (i==j)
    return M*(n*sum(B[i][i] for i in range(r))-sum(map(sum,B)))


def check_small(star):
    for h in range(3,6):
        answer = star(*((h-1+i)//3 for i in range(3)))[1]
        rows = [(index(faces), balanced) for faces, balanced in systems(h)]
        assert any(flag for _,flag in rows)
        assert all((v == answer if flag else v < answer) for v,flag in rows)
        print('h', h, 'cases', len(rows), 'best', answer,
              'largest other', max(v for v,flag in rows if not flag))
