"""The doubled regular n-gon X_n (circumradius 1) and closed geodesics on it. Standard library only, double precision.

Both faces use the coordinates of the same polygon P. Edge e has the outward normal of angle -pi/2 + 2 pi e/n, so edge 0 is the
bottom edge. A geodesic is followed from edge to edge: at an edge the direction is reflected and the face changes.
Nothing in this file uses the theorems of the paper."""
from math import atan2, cos, hypot, pi, sin

BIG = 1e9


class Doubled:
    def __init__(self, n):
        self.n, self.theta = n, pi / n
        self.apothem, self.side = cos(pi / n), 2 * sin(pi / n)
        a = [-pi / 2 + 2 * pi * e / n for e in range(n)]
        self.normal = [(cos(t), sin(t)) for t in a]
        self.along = [(-sin(t), cos(t)) for t in a]                    # edge e runs from vertex[e] to vertex[e+1]
        self.vertex = [(cos(t - pi / n), sin(t - pi / n)) for t in a]
        self.middle = [(self.apothem * x, self.apothem * y) for x, y in self.normal]

    def inside(self, p, margin=1e-9):
        return all(p[0] * x + p[1] * y < self.apothem - margin for x, y in self.normal)

    def distance(self, f, p, g, q):
        """Distance in X_n of the point p on face f and q on face g. On different faces: the least |pz| + |zq| over all
        points z of the boundary, edge by edge (reflect q in the edge, cut with the edge, go to the nearest end if outside)."""
        if f == g:
            return hypot(p[0] - q[0], p[1] - q[1])
        best = BIG
        for (nx, ny), (dx, dy) in zip(self.normal, self.along):
            a, b = self.apothem - p[0] * nx - p[1] * ny, self.apothem - q[0] * nx - q[1] * ny
            x, y = p[0] * dx + p[1] * dy, q[0] * dx + q[1] * dy
            z = x + (y - x) * a / (a + b) if a + b > 1e-14 else (x + y) / 2
            z = min(max(z, -self.side / 2), self.side / 2)
            best = min(best, hypot(a, z - x) + hypot(b, z - y))
        return best

    def trace(self, p, u, limit=4000):
        """The geodesic from the interior point p of the top face in the direction u, until it closes up smoothly."""
        start, u0, face, last, length, pieces = p, u, 0, -1, 0.0, []
        left, right = (BIG, 0.0), (BIG, 0.0)                              # nearest vertices: (distance, foot on the geodesic)
        for step in range(limit):
            for x, y in self.vertex:
                off = (y - p[1]) * u[0] - (x - p[0]) * u[1]
                foot = length + (x - p[0]) * u[0] + (y - p[1]) * u[1]
                if face:
                    off = -off                                            # the bottom face is seen from inside
                if off > 0:
                    left = min(left, (off, foot))
                else:
                    right = min(right, (-off, foot))
            if step and not face and hypot(u[0] - u0[0], u[1] - u0[1]) < 1e-7:
                w = (start[0] - p[0], start[1] - p[1])
                t = w[0] * u[0] + w[1] * u[1]
                if t > 0 and abs(w[0] * u[1] - w[1] * u[0]) < 1e-7:
                    pieces.append((length, length + t, face, p, u))
                    return Geodesic(self, length + t, pieces, left, right)
            t, e = BIG, -1
            for i, (nx, ny) in enumerate(self.normal):
                c = nx * u[0] + ny * u[1]
                if i != last and c > 1e-12:
                    s = (self.apothem - nx * p[0] - ny * p[1]) / c
                    if s < t:
                        t, e = s, i
            pieces.append((length, length + t, face, p, u))
            length += t
            p = (p[0] + t * u[0], p[1] + t * u[1])
            nx, ny = self.normal[e]
            c = 2 * (nx * u[0] + ny * u[1])
            u, face, last = (u[0] - c * nx, u[1] - c * ny), 1 - face, e
        return None

    def directions(self, radius):
        """Directions (angles mod pi) of the straight segments between vertices of length at most radius, found by unfolding X_n
        over all edges that can be seen from a vertex. The direction of a closed geodesic occurs among them for some radius."""
        def cross(a, b):
            return a[0] * b[1] - a[1] * b[0]
        n, out = self.n, set()
        ox, oy = self.vertex[0]
        first = [(x - ox, y - oy) for x, y in self.vertex]
        todo = []
        for i in range(1, n - 1):
            a, b = first[i], first[i + 1]
            todo.append((first, i, a, b))
            out.update(round(atan2(q[1], q[0]) % pi, 10) for q in (a, b))
        while todo:
            poly, i, a, b = todo.pop()
            p, q = poly[i], poly[(i + 1) % n]
            d = ((q[0] - p[0]) / self.side, (q[1] - p[1]) / self.side)
            if cross(a, b) < 0:
                a, b = b, a
            m = (d[1], -d[0])
            h = p[0] * m[0] + p[1] * m[1]
            ka, kb = a[0] * m[0] + a[1] * m[1], b[0] * m[0] + b[1] * m[1]
            if min(abs(ka), abs(kb)) < 1e-12:
                continue
            xa, xb = sorted((h / ka * (a[0] * d[0] + a[1] * d[1]), h / kb * (b[0] * d[0] + b[1] * d[1])))
            if hypot(h, min(max(0.0, xa), xb)) > radius:
                continue
            new = []
            for x, y in poly:
                c = 2 * ((x - p[0]) * m[0] + (y - p[1]) * m[1])
                new.append((x - c * m[0], y - c * m[1]))
            for j in range(n):
                if j not in (i, (i + 1) % n) and cross(a, new[j]) > 1e-9 and cross(new[j], b) > 1e-9 and hypot(*new[j]) <= radius:
                    out.add(round(atan2(new[j][1], new[j][0]) % pi, 10))
            for j in range(n):
                if j != i:
                    r, s = new[j], new[(j + 1) % n]
                    if cross(r, s) < 0:
                        r, s = s, r
                    lo, hi = (a if cross(a, r) <= 0 else r), (b if cross(s, b) <= 0 else s)
                    if cross(lo, hi) > 1e-9:
                        todo.append((new, j, lo, hi))
        return sorted(out)


class Geodesic:
    """length: length; pieces: (start, end, face, point, direction); left, right: nearest vertex on each side, with its foot."""
    def __init__(self, X, length, pieces, left, right):
        self.X, self.length, self.pieces, self.left, self.right = X, length, pieces, left, right
        self.period = len(pieces) - 1
        self.height = left[0] + right[0]                                  # of the strip of parallel geodesics
        self.gap, self.foot = min(left, right)                            # distance to the nearest vertex, and its foot

    def at(self, s):
        s %= self.length
        lo, hi = 0, len(self.pieces) - 1
        while lo < hi:
            mid = (lo + hi) // 2
            if self.pieces[mid][1] < s:
                lo = mid + 1
            else:
                hi = mid
        a, _, f, p, u = self.pieces[lo]
        return f, (p[0] + (s - a) * u[0], p[1] + (s - a) * u[1])

    def excess(self, s, length):
        """Length of the arc from s to s + length, minus the distance of its ends. Positive: the arc is not a shortest path."""
        return length - self.X.distance(*self.at(s), *self.at(s + length))

    def minimizes(self, k, samples=400):
        """Do all sampled arcs of length L/k minimize? The samples contain arcs that end or are centred near every edge point
        and near the foot of the nearest vertex."""
        arc = self.length / k
        marks = [self.foot] + [b for _, b, *_ in self.pieces]
        starts = [self.length * i / samples for i in range(samples)]
        starts += [m - arc * t / 24 for m in marks for t in range(25)]
        return all(self.excess(s, arc) < 1e-9 for s in starts)

    def index(self, samples=400):
        k = 2
        while not self.minimizes(k, samples):
            k += 1
        return k
