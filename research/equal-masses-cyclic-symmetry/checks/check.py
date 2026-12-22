"""Independent interval proof of the small witnesses. Python >= 3.10."""
import math
from fractions import Fraction as F
from pathlib import Path

D = 10**70
R = D // 10**24


def require(test):
    if not test:
        raise ValueError("certificate check failed")


def up(x, y):
    return -((-x) // y)


class I:
    # endpoints in units of 1/D
    def __init__(self, l, u):
        require(type(l) == type(u) == int and l <= u)
        self.l, self.u = l, u

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, b):
        return I(self.l + b.l, self.u + b.u)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        p = (self.l*b.l, self.l*b.u, self.u*b.l, self.u*b.u)
        return I(min(p)//D, up(max(p), D))

    def div(self, n):
        require(type(n) == int and n > 0)
        return I(self.l//n, up(self.u, n))

    def inv(self):
        require(self.l > 0)
        return I(D*D//self.u, up(D*D, self.l))

    def sqrt(self):
        require(self.l > 0)
        return I(math.isqrt(D*self.l), math.isqrt(D*self.u)+1)

    def mag(self):
        return max(abs(self.l), abs(self.u))


def exact(x):
    return I(x*D, x*D)


def point(x):
    v = int(F(x)*D)
    return I(v, v)


zero, one = exact(0), exact(1)


def atan_inv(n):
    a = sum((F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(60)), F(0))
    return I(math.floor(a*D), math.ceil((a+F(1, 121*n**121))*D))


pi = exact(16)*atan_inv(5) - exact(4)*atan_inv(239)
require(pi.u < 7*D//2)


def rot(j, k):
    x = (exact(2*j)*pi).div(k)
    require(x.mag() <= 7*D)
    p, c, s = one, zero, zero
    for t in range(100):
        if t % 2 == 0:
            c = c+p
        else:
            s = s+p
            p = -p
        p = (p*x).div(t+1)
    e = up(7**100*D, math.factorial(100))
    c, s = c+I(-e, e), s+I(-e, e)
    return ((c, -s), (s, c))


def dot(x, y):
    require(len(x) == len(y))
    return sum((a*b for a, b in zip(x, y)), zero)


def evaluate(p, k, power, center):
    n = len(p)
    f = p.copy()
    a = [[exact(int(i == j)) for j in range(n)] for i in range(n)]
    rotations = [rot(j, k) for j in range(k)]
    for i in range(0, n, 2):
        for j in range(0, n+center, 2):
            for t, w in enumerate(rotations[:1] if j == n else rotations):
                if i == j and t == 0:
                    continue
                d = [p[i+b] - (zero if j == n else dot(w[b], p[j:j+2]))
                     for b in range(2)]
                r2 = dot(d, d)
                z = r2.inv()
                scale = z if power == 0 else z*z.sqrt()
                for b in range(2):
                    f[i+b] = f[i+b] - scale*d[b]
                    for l in range(2):
                        h = scale*(exact(int(b == l))-exact(power+2)*z*d[b]*d[l])
                        a[i+b][i+l] = a[i+b][i+l] - h
                        if j < n:
                            for u in range(2):
                                a[i+b][j+u] = a[i+b][j+u] + h*w[l][u]
    f[1] = p[1]
    a[1] = [exact(int(j == 1)) for j in range(n)]
    return f, a


def approximate_inverse(a):
    n = len(a)
    rows = [[F(x.l+x.u, 2*D) for x in row]+[F(i == j) for j in range(n)]
            for i, row in enumerate(a)]
    for i in range(n):
        t = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[t] = rows[t], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j:
                r = rows[j][i]
                rows[j] = [x-r*y for x, y in zip(rows[j], rows[i])]
    return [[point(x) for x in row[n:]] for row in rows]


def verify(line):
    info = line.split()
    k, m, s, center = map(int, info[:4])
    require(k >= 2 and m >= 3 and s in (0, 1) and center in (0, 1))
    require(all((F(x)*D).denominator == 1 for x in info[4:]))
    p = list(map(point, info[4:]))
    require(len(p) == 2*m)
    box = [x+I(-R, R) for x in p]
    require(box[0].l > 0)
    radii = []
    mirror_excluded = False
    for i in range(0, len(p), 2):
        x, y = box[i:i+2]
        u = x*x+y*y
        require(u.l > 0 and all(u.l > v.u or v.l > u.u for v in radii))
        radii.append(u)
        real, imag = one, zero
        for _ in range(k):
            real, imag = real*x-imag*y, real*y+imag*x
        mirror_excluded |= (imag.l > 0 or imag.u < 0)
    require(mirror_excluded)
    f, a = evaluate(p, k, s, center)
    _, jbox = evaluate(box, k, s, center)
    b = approximate_inverse(a)
    defect = max(dot(row, f).mag() for row in b)
    lip = max(sum((exact(int(i == j))-dot(row, col)).mag()
                  for j, col in enumerate(zip(*jbox))) for i, row in enumerate(b))
    require(2*defect < R and 2*lip < D)
    print(f"k={k:2} m={m} s={s} center={center} n={k*m+center:3} "
          f"defect/R <= {up(10**6*defect,R)} ppm, "
          f"Lipschitz <= {up(10**6*lip,D)} ppm")


if __name__ == "__main__":
    records = Path("witnesses.txt").read_text().splitlines()
    require(len(records) == 55)
    orders = {0: set(), 1: set()}
    for record in records:
        verify(record)
        k, m, s, center = map(int, record.split()[:4])
        require(m <= 7)
        orders[s].add(k)
    require(orders == {0: set(range(2, 8)), 1: set(range(2, 41))})

