"""Program 2 for the attracting cycles, written separately: Krawczyk's test and the trace-determinant test.  Reciprocal coordinates u = 1/x.

    u_{n+1} = u_n (B + C u_n + A u_{n-1}) / (b + g u_n + a u_{n-1}),   F(u, v) = (u', u),   (a, b, g) = (alpha, beta, gamma)

Only integers are used in the proof.  An interval is a pair of integers a <= b and means [a, b] / 2^400; every operation rounds outward.
Z is a box of relative radius 10^-30 round the approximate cycle point z0, G = F^k - id, and Y is an approximate inverse of DG(Z).
 1. If z0 - Y G(z0) + (1 - Y DG(Z)) (Z - z0) lies in the interior of Z, then F^k has exactly one fixed point in Z (Krawczyk).
 2. The enclosures of the other k - 1 points of the orbit are disjoint from the first one.  So the least period is k.
 3. For all points of Z the derivative of F^k has a determinant d and a trace t with |d| < 1 and |t| < 1 + d.  So both multipliers have
    modulus < 1, and the cycle is locally asymptotically stable.
The last line is about the limit case b = g = A = 0 (May's equation).  There d = 1 exactly, and |t| < 2 shows that the cycle is elliptic."""
import sys
from fractions import Fraction as Q

S = 400
ONE = 1 << S


class I:
    __slots__ = ("a", "b")

    def __init__(s, a, b=None):
        s.a, s.b = a, a if b is None else b

    @staticmethod
    def q(x):
        x = Q(x)
        n, d = x.numerator * ONE, x.denominator
        return I(n // d, -((-n) // d))

    def __add__(s, o): return I(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return I(s.a - o.b, s.b - o.a)

    def __mul__(s, o):
        p = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return I(min(p) >> S, -((-max(p)) >> S))

    def __truediv__(s, o):
        if o.a <= 0:
            sys.exit("FAILED: division by an interval that is not positive")
        c = [(x, y) for x in (s.a, s.b) for y in (o.a, o.b)]
        return I(min((x << S) // y for x, y in c), max(-(((-x) << S) // y) for x, y in c))

    def f(s): return float(Q(s.a + s.b, 2 * ONE))


one, zero = I.q(1), I.q(0)


def step(p, u, v):                                    # value, d/du, d/dv
    a, b, g, A, B, C = p
    N, D = B + C * u + A * v, b + g * u + a * v
    z = u * N / D
    return z, (N + C * u - g * z) / D, (A * u - a * z) / D


def run(p, u, v, k):
    m, pts, det = (one, zero, zero, one), [], one     # det: product of the determinants -du'/dv of the single steps
    for _ in range(k):
        pts.append(u)
        z, du, dv = step(p, u, v)
        m = (du * m[0] + dv * m[2], du * m[1] + dv * m[3], m[0], m[1])
        det = det * (zero - dv)
        u, v = z, u
    return u, v, m, pts, det


def mid(i):
    return I((i.a + i.b) // 2)


def solve(m, r):                                      # approximate solution of (m - 1) d = r, by integers
    a, b, c, d = m[0].a - ONE, m[1].a, m[2].a, m[3].a - ONE
    det = a * d - b * c
    return I(((d * r[0].a - b * r[1].a) << S) // det), I(((a * r[1].a - c * r[0].a) << S) // det)


def newton(p, u, v, k):                               # finds the centre z0; not a part of the proof
    for _ in range(14):
        x, y, m, _, _ = run(p, u, v, k)
        du, dv = solve([mid(t) for t in m], (mid(x - u), mid(y - v)))
        u, v = mid(u - du), mid(v - dv)
    return u, v


def cycle(name, par, x, y, k, elliptic=False):
    par = [Q(t) for t in par]
    a, b, g, A, B, C = par
    if not (A + C < a + g and b < B):
        sys.exit("FAILED: the equilibrium is not in the stable range")
    e = (B - b) / (a + g - A - C)                     # equilibrium, u-value
    p = [I.q(t) for t in par]
    u0, v0 = newton(p, I.q(1 / Q(x)), I.q(1 / Q(y)), k)
    rad = I.q(Q(1, 10 ** 30))
    R = I(-rad.b, rad.b)
    U, V = u0 + u0 * R, v0 + v0 * R
    dU, dV = U - u0, V - v0
    x1, y1, _, _, _ = run(p, u0, v0, k)
    G0 = (x1 - u0, y1 - v0)
    _, _, M, pts, det = run(p, U, V, k)
    h = [mid(t) for t in M]
    c1, c2 = solve(h, (one, zero)), solve(h, (zero, one))
    Y = (c1[0], c2[0], c1[1], c2[1])
    G = (M[0] - one, M[1], M[2], M[3] - one)
    E = (one - (Y[0] * G[0] + Y[1] * G[2]), zero - (Y[0] * G[1] + Y[1] * G[3]),
         zero - (Y[2] * G[0] + Y[3] * G[2]), one - (Y[2] * G[1] + Y[3] * G[3]))
    K1 = u0 - (Y[0] * G0[0] + Y[1] * G0[1]) + E[0] * dU + E[1] * dV
    K2 = v0 - (Y[2] * G0[0] + Y[3] * G0[1]) + E[2] * dU + E[3] * dV
    tr = M[0] + M[3]
    ee = I.q(e)
    tests = {"Krawczyk": U.a < K1.a and K1.b < U.b and V.a < K2.a and K2.b < V.b,
             f"least period {k}": all(q.b < pts[0].a or q.a > pts[0].b for q in pts[1:]),
             "not the equilibrium": all(q.b < ee.a or q.a > ee.b for q in pts)}
    if elliptic:
        if (b, g, A) != (0, 0, 0):
            sys.exit("FAILED: not the area-preserving case")
        tests["elliptic"] = tr.b < 2 * ONE and tr.a > -2 * ONE
    else:
        tests["attracting"] = det.b < ONE and det.a > -ONE and tr.b < ONE + det.a and -tr.a < ONE + det.a
    print(f"{name} ({', '.join(str(t) for t in par)}): " + ", ".join(f"{n}: {'yes' if ok else 'NO'}" for n, ok in tests.items()))
    s = max(range(k), key=lambda i: pts[i].a)
    print(f"    trace {tr.f():.6f}, det {det.f():.6f}; cycle x = 1/u:", " ".join(f"{1 / pts[(s + i) % k].f():.6g}" for i in range(k)))
    if not all(tests.values()):
        sys.exit("FAILED")


if __name__ == "__main__":
    print("name (alpha, beta, gamma, A, B, C)")
    U = Q(1, 2000)
    # x and y are approximate values of x_n and x_{n-1}: the smallest number of the cycle and the one before it, five digits
    for line in [("#13", (2000, 0, 1, 0, 1, 200), "1.5782", "3.3527", 8),
                 ("#14", (6, 1, 0, 0, 2000, 1), "1.4086e-5", "2.7958e-5", 8),
                 ("#23", (12000, 1, 1, 0, 2000, 2000), "0.028342", "0.053604", 8),
                 ("#24", (4000, 0, 1, 1, 1, 500), "6.9176", "14.296", 8),
                 ("#25", (6, 1, 0, U, 2000, 1), "1.4249e-5", "2.6857e-5", 8),
                 ("#27", (12000, 1, 1, 1, 2000, 2000), "0.028807", "0.051087", 8),
                 ("#13", (3000, 0, 1, 0, 1, 200), "21.704", "177.52", 7),
                 ("#13", (3000, 0, 1, 0, 1, 200), "0.60432", "1.4242", 8),
                 ("#14", (5, 1, 0, 0, 1200, 1), "3.5020e-6", "1.2247e-5", 9),
                 ("#14", (5, 1, 0, 0, 1500, 1), "1.8842e-7", "2.8382e-7", 10),
                 ("#23", (5000, 1, 1, 0, 2000, 1000), "0.0020974", "0.0079502", 9),
                 ("#25", (5, 1, 0, Q(1, 1000), 2000, 1), "2.1321e-6", "7.9797e-6", 9),
                 ("#27", (8000, 1, 1, 1, 2000, 2000), "0.00089047", "0.0013134", 10)]:
        cycle(*line)
    print("May's equation, the limit beta = gamma = A = 0")
    cycle("#8", (6, 0, 0, 0, 1, 1), "0.0274", "0.0632", 8, elliptic=True)
    print("ALL PROVED")
