"""Distances on the surface of a tetrahedron, in floating point. Standard library only.

A tetrahedron is a table L of edge lengths, L[i][j] for the vertices 0, 1, 2, 3 (a, b, c, d in the paper). A point of the surface
is a tuple of four weights with sum 1, one of them 0. Planar points are complex numbers."""
import math

SEQUENCES = 4   # a shortest path meets a face in one segment, so it crosses at most 4 faces


def cross(z, w):
    return z.real * w.imag - z.imag * w.real


def place(P, Q, p, q, side):
    """The point at distance p from P and q from Q, to the left (side = 1) or to the right (side = -1) of the ray PQ."""
    l = abs(Q - P)
    x = (l * l + p * p - q * q) / (2 * l)
    return P + (x + side * 1j * math.sqrt(max(p * p - x * x, 0.0))) * (Q - P) / l


def other_side(P, Q, p, q, Z):
    """The same, on the side of PQ where Z is not."""
    return place(P, Q, p, q, -1 if cross(Q - P, Z - P) > 0 else 1)


def edges_from_points(points):
    return [[math.dist(P, Q) for Q in points] for P in points]


def normalise(L):
    """Relabel so that the edge 01 is a longest one, and scale so that it has length 1."""
    m, i, j = max((L[i][j], i, j) for i in range(4) for j in range(i))
    s = [j, i] + [k for k in range(4) if k not in (i, j)]
    return [[L[x][y] / m for y in s] for x in s]


def face_layout(L, omitted):
    """The face without the vertex `omitted`, in the plane."""
    u, v, w = [i for i in range(4) if i != omitted]
    return {u: 0j, v: complex(L[u][v]), w: place(0j, complex(L[u][v]), L[u][w], L[v][w], 1)}


def rho(L, x, y, faces=None, crossing=True):
    """Length of a shortest path from x to y: unfold all sequences of different faces and keep the straight segments that
    really cross the common edges (crossing=False leaves this test out: a planted error)."""
    faces, best = faces or SEQUENCES, math.inf

    def walk(omitted, pos, used, doors, X):
        nonlocal best
        if y[omitted] == 0:
            Y = sum(y[i] * pos[i] for i in pos)
            d = Y - X
            if abs(d) < best and (not crossing or all(cross(d, P - X) * cross(d, Q - X) <= 1e-12 and
                                                      cross(Q - P, X - P) * cross(Q - P, Y - P) <= 1e-12 for P, Q in doors)):
                best = abs(d)
        if len(used) == faces:
            return
        for g in pos:
            if g not in used:                       # go to the face without g, across the edge uv
                u, v = [i for i in pos if i != g]
                new = other_side(pos[u], pos[v], L[u][omitted], L[v][omitted], pos[g])
                walk(g, {u: pos[u], v: pos[v], omitted: new}, used | {g}, doors + [(pos[u], pos[v])], X)

    for f in range(4):
        if x[f] == 0:
            pos = face_layout(L, f)
            walk(f, pos, {f}, [], sum(x[i] * pos[i] for i in pos))
    return best


def vertex(i):
    return tuple(1.0 if j == i else 0.0 for j in range(4))


MID = (0.5, 0.5, 0.0, 0.0)


def images(L, v):
    """The face opposite to v in the plane, and the three images of v over its edges."""
    pos = face_layout(L, v)
    im = []
    for g in pos:
        i, j = [k for k in pos if k != g]
        im.append(other_side(pos[i], pos[j], L[i][v], L[j][v], pos[g]))
    return pos, im


def weights(pos, v, Y):
    i, j, k = sorted(pos)
    area = cross(pos[j] - pos[i], pos[k] - pos[i])
    b, c = cross(Y - pos[i], pos[k] - pos[i]) / area, cross(pos[j] - pos[i], Y - pos[i]) / area
    w = [0.0] * 4
    w[i], w[j], w[k] = 1 - b - c, b, c
    return tuple(w)


def farthest_from_vertex(L, v):
    """max of rho(v, .): the distance from v to y in the opposite face is the least distance of y from the three images, so the
    maximum is attained at a vertex or at the centre of the circle through the images."""
    best = max(L[v])
    pos, (A, B, C) = images(L, v)
    B, C = B - A, C - A
    D = 2 * cross(B, C)
    if abs(D) > 1e-12:
        O = A + complex(C.imag * abs(B) ** 2 - B.imag * abs(C) ** 2, B.real * abs(C) ** 2 - C.real * abs(B) ** 2) / D
        if min(weights(pos, v, O)[i] for i in pos) >= 0:
            best = max(best, abs(O - A))
    return best


def diameter(L):
    """The maximum over the four vertices (Lemma 4 of Itoh, Rouyer, Vilcu)."""
    return max(farthest_from_vertex(L, v) for v in range(4))
