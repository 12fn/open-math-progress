"""Makes a Goldberg polyhedron with flat faces, all corners on the unit sphere and full symmetry.

    python3 goldberg.py I 2 1 > gp21.csv       icosahedral type (2,1): pentagons and hexagons
    python3 goldberg.py O 3 0                  octahedral type (3,0): squares and hexagons
    python3 goldberg.py T 2 1                  tetrahedral type (2,1): triangles and hexagons

Standard library only, ordinary floating point numbers. The method is explained in PROOF.md, Section 7.
Practical up to about T = m*m + m*n + n*n = 25 (icosahedral).
"""
import math
import sys
from collections import defaultdict

SOLID = {
    "T": [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)],
    "O": [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1), (5, 2, 1), (5, 3, 2), (5, 4, 3), (5, 1, 4)],
    "I": [(0, i, i % 5 + 1) for i in range(1, 6)] + [(i, i + 5, i % 5 + 1) for i in range(1, 6)]
         + [(i % 5 + 1, i + 5, i % 5 + 6) for i in range(1, 6)] + [(11, i % 5 + 6, i + 5) for i in range(1, 6)],
}


def triangulation(kind, m, n):
    """The dual triangulation. Its corners are the lattice points on the surface of the solid, written as
    sets of pairs (corner of the solid, barycentric coordinate times T). Returns the neighbours of each point."""
    T = m * m + m * n + n * n
    third = {}
    for a, b, c in SOLID[kind]:
        third[a, b], third[b, c], third[c, a] = c, a, b
    nb = defaultdict(set)
    steps = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    span = range(-2 * (m + n) - 1, 2 * (m + n) + 2)
    for (a, b), c in third.items():
        d = third[b, a]
        # unfold the faces abc and bad: a = 0, b = (m, n), c = (-n, m + n), d = (m + n, -m)
        def name(i, j):
            y, x = i * (m + n) + j * n, j * m - i * n           # T times the coordinates with respect to b and c
            if x >= 0:
                q = {a: T - x - y, b: y, c: x}
            else:                                               # c = a + b - d as vectors
                q = {a: T - y, b: y + x, d: -x}
            return frozenset((k, v) for k, v in q.items() if v) if min(q.values()) >= 0 else None
        for i in span:
            for j in span:
                p = name(i, j)
                if p:
                    for s, t in steps:
                        q = name(i + s, j + t)
                        if q:
                            nb[p].add(q)
                            nb[q].add(p)
    return dict(nb), T


def three_cycles(nb):
    order = {v: k for k, v in enumerate(nb)}
    return [(u, v, w) for u in nb for v in nb[u] if order[v] > order[u]
            for w in nb[u] & nb[v] if order[w] > order[v]]


def oriented_faces(nb):
    """All facial triangles, turned the same way round (counterclockwise seen from outside)."""
    link = {frozenset(nb[v]) for v in nb if len(nb[v]) == 3}
    if len(nb) == 4:
        link = set()
    tri = [t for t in three_cycles(nb) if frozenset(t) not in link]
    at = defaultdict(list)
    for t in tri:
        for x in t:
            at[frozenset(t) - {x}].append(t)
    out, stack = {frozenset(tri[0]): tri[0]}, [tri[0]]
    while stack:
        a, b, c = stack.pop()
        for u, v in ((a, b), (b, c), (c, a)):
            for t in at[frozenset((u, v))]:
                if frozenset(t) not in out:
                    w = next(x for x in t if x != u and x != v)
                    out[frozenset(t)] = (v, u, w)
                    stack.append((v, u, w))
    return list(out.values())


CORNERS = {"T": [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)],
           "O": [(0, 0, 1), (1, 0, 0), (0, 1, 0), (-1, 0, 0), (0, -1, 0), (0, 0, -1)],
           "I": [(0, 0, math.sqrt(5) / 2)]
                + [(math.cos(0.4 * math.pi * k), math.sin(0.4 * math.pi * k), 0.5) for k in range(5)]
                + [(math.cos(0.4 * math.pi * (k + 0.5)), math.sin(0.4 * math.pi * (k + 0.5)), -0.5) for k in range(5)]
                + [(0, 0, -math.sqrt(5) / 2)]}


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def solve(A, b):
    """Gauss elimination with pivots."""
    k = len(b)
    A = [row[:] + [y] for row, y in zip(A, b)]
    for i in range(k):
        p = max(range(i, k), key=lambda r: abs(A[r][i]))
        A[i], A[p] = A[p], A[i]
        for r in range(i + 1, k):
            f = A[r][i] / A[i][i]
            if f:
                A[r] = [x - f * y for x, y in zip(A[r], A[i])]
    x = [0.0] * k
    for i in reversed(range(k)):
        x[i] = (A[i][k] - sum(A[i][j] * x[j] for j in range(i + 1, k))) / A[i][i]
    return x


def deflection(nb, faces):
    """For the tetrahedral types with T >= 7: the numbers d of PROOF.md, Section 5. The sum over all four triangles
    and all three starting edges is taken, so d has all the symmetries of the graph."""
    where = {frozenset(f): f for f in faces}
    d = defaultdict(float)                                      # keyed by dual edges
    for c in nb:
        if len(nb[c]) != 3:
            continue
        near = nb[c]
        ring = [f for f in where if c not in f and f & near]    # the closed walk of length 9
        link = [e for e in ({frozenset(f) - {c} for f in where if c in f})]
        for start in link:                                      # start = dual edge from the triangle to the ring
            f0 = next(f for f in ring if start < f)
            d[start] += 2
            a, b = start
            d[frozenset((c, a))] -= 1
            d[frozenset((c, b))] -= 1
            d[frozenset((c, next(iter(near - start))))] += 1
            walk, sign = [f0], -1
            while len(walk) < len(ring):
                step = [g for g in ring if g not in walk and len(g & walk[-1]) == 2 and not (g & walk[-1]) in link]
                d[step[0] & walk[-1]] += sign
                sign = -sign
                walk.append(step[0])
            d[walk[-1] & f0] += sign
    return d


def realise(kind, m, n, eps=0.02):
    """Coordinates of the corners, their faces (as dual points) and the neighbours."""
    nb, T = triangulation(kind, m, n)
    faces = oriented_faces(nb)
    pos = {v: tuple(sum(w * CORNERS[kind][k][i] for k, w in v) / T for i in range(3)) for v in nb}
    big = max(faces, key=lambda f: abs(det(*(pos[v] for v in f))))
    if det(*(pos[v] for v in big)) < 0:
        faces = [f[::-1] for f in faces]
    weight = defaultdict(lambda: 1 / 3)
    if kind == "T" and T > 1:
        if T == 4:
            raise SystemExit("The tetrahedral type (2,0) cannot be inscribed in a sphere.")
        if T == 3:
            raise SystemExit("The tetrahedral type (1,1) is the truncated tetrahedron.")
        for e, x in deflection(nb, faces).items():
            weight[e] = 1 / 3 + eps * x
    angle = {frozenset((u, v)): 2 * math.pi * weight[frozenset((u, v))] for u in nb for v in nb[u]}

    # circle pattern in the plane, with the first corner of the polyhedron at infinity
    index = {frozenset(f): k for k, f in enumerate(faces)}
    turn = {}                                                   # turn[v][u]: the neighbour of v after u
    for a, b, c in faces:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            turn.setdefault(x, {})[y] = z
    lines = set(faces[0])
    circ = [v for v in nb if v not in lines]
    no = {v: k for k, v in enumerate(circ)}

    def half(v, u, rho):
        """Half the angle at the centre of circle v that belongs to its neighbour u, and its derivative."""
        th = angle[frozenset((u, v))]
        if u in lines:
            return math.pi - th, 0.0
        e = math.exp(rho[no[v]] - rho[no[u]])
        return (math.atan2(math.sin(th), e - math.cos(th)),
                -math.sin(th) * e / ((e - math.cos(th)) ** 2 + math.sin(th) ** 2))

    rho = [0.0] * len(circ)
    for _ in range(100):
        F, J = [-math.pi] * len(circ), [[1.0] * len(circ) for _ in circ]
        for v in circ:
            for u in nb[v]:
                h, dh = half(v, u, rho)
                F[no[v]] += h
                if u not in lines:
                    J[no[v]][no[v]] += dh
                    J[no[v]][no[u]] -= dh
        if max(map(abs, F)) < 1e-13:
            break
        step = solve([[-x + 2 for x in row] for row in J], F)   # the matrix is -J', made regular by adding ones
        big = max(map(abs, step))
        rho = [r + s * min(1, 1 / big) for r, s in zip(rho, step)]
    rad = [math.exp(r) for r in rho]
    centre, point, stack = {circ[0]: 0j}, {}, [circ[0]]
    first = next(iter(nb[circ[0]]))
    point[index[frozenset((circ[0], first, turn[circ[0]][first]))]] = rad[0] + 0j
    while stack:
        v = stack.pop()
        k = len(nb[v])
        u = next(u for u in nb[v] if index[frozenset((v, u, turn[v][u]))] in point)
        z = point[index[frozenset((v, u, turn[v][u]))]] - centre[v]
        for _ in range(k):
            u = turn[v][u]
            h, _d = half(v, u, rho)
            q = index[frozenset((v, u, turn[v][u]))]
            z2 = z * complex(math.cos(2 * h), math.sin(2 * h))
            if q in point:
                assert abs(point[q] - centre[v] - z2) < 1e-6
            point.setdefault(q, centre[v] + z2)
            if u not in lines and u not in centre:
                back, _d = half(u, v, rho)
                way = z * complex(math.cos(h), math.sin(h)) / abs(z)
                centre[u] = centre[v] + way * (rad[no[v]] * math.cos(h) + rad[no[u]] * math.cos(back))
                stack.append(u)
            z = z2
    mean = sum(point.values()) / len(point)
    size = sorted(abs(z - mean) for z in point.values())[len(point) // 2]
    X = [(0.0, 0.0, 1.0)] * len(faces)
    for k, z in point.items():
        z = (z - mean) / size
        s = abs(z) ** 2
        X[k] = (2 * z.real / (1 + s), 2 * z.imag / (1 + s), (s - 1) / (1 + s))

    # move the sphere so that the mean of the corners is the centre: then the symmetries are rotations
    for _ in range(3000):
        a = [-0.9 * sum(x[i] for x in X) / len(X) for i in range(3)]
        aa = sum(t * t for t in a)
        if aa < 1e-32:
            break
        Y = []
        for x in X:
            s = sum((p + q) ** 2 for p, q in zip(x, a))
            y = [(1 - aa) * (p + q) / s + q for p, q in zip(x, a)]
            r = math.sqrt(sum(t * t for t in y))
            Y.append(tuple(t / r for t in y))
        X = Y

    # turn: the middle of a small face up, one of its corners over the x-axis; and the right hand
    v0 = min(nb, key=lambda v: (len(nb[v]), sorted(v)))
    mine = [k for k, f in enumerate(faces) if v0 in f]
    ez = [sum(X[k][i] for k in mine) for i in range(3)]
    ez = [t / math.sqrt(sum(s * s for s in ez)) for t in ez]
    h = sum(p * q for p, q in zip(X[mine[0]], ez))
    ex = [p - h * q for p, q in zip(X[mine[0]], ez)]
    ex = [t / math.sqrt(sum(s * s for s in ex)) for t in ex]
    ey = [ez[1] * ex[2] - ez[2] * ex[1], ez[2] * ex[0] - ez[0] * ex[2], ez[0] * ex[1] - ez[1] * ex[0]]
    X = [tuple(sum(p * q for p, q in zip(x, e)) for e in (ex, ey, ez)) for x in X]
    u = next(iter(nb[v0]))
    ring = [index[frozenset((v0, u, turn[v0][u]))], index[frozenset((v0, turn[v0][u], turn[v0][turn[v0][u]]))]]
    if X[ring[0]][0] * X[ring[1]][1] - X[ring[0]][1] * X[ring[1]][0] < 0:
        X = [(x, -y, z) for x, y, z in X]
    adj = [[index[frozenset((b, a, turn[b][a]))] for a, b in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))] for f in faces]
    return X, adj, [[len(nb[v]) for v in f] for f in faces]


def main():
    kind, m, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    X, adj, sizes = realise(kind, m, n)
    order = sorted(range(len(X)), key=lambda k: (-round(X[k][2], 9),
                                                 round(math.atan2(X[k][1], X[k][0]), 9) % (2 * math.pi)))
    new = {k: i + 1 for i, k in enumerate(order)}
    print("corner,x,y,z,neighbour1,neighbour2,neighbour3,in_small_face")
    for k in order:
        print(new[k], *("%.12f" % (t + 0.0 if abs(t) > 5e-13 else 0.0) for t in X[k]), *sorted(new[j] for j in adj[k]),
              "yes" if min(sizes[k]) < 6 else "no", sep=",")


if __name__ == "__main__":
    main()
