"""Program 1 for the attracting cycles: a disc that is mapped into itself.  Printed equations, x-coordinates.

    x_{n+1} = (al x_n + be x_n x_{n-1} + ga x_{n-1}) x_n / (A x_n + B x_n x_{n-1} + C x_{n-1}),   F(x, y) = (x', x)

Only integers are used in the proof.  An interval is a pair of integers a <= b and means [a/T, b/T]; every operation rounds outward.

Part 1 (function disc).  Let z0 be a rational point, M a rational 2x2 matrix and D = {z0 + M w : |w| <= r}.  The program shows
    |M^-1 DF^k(z) M| <= L < 1 for all z in a box that contains D,   and   |M^-1 (F^k(z0) - z0)| <= (1 - L) r.
So F^k maps D into itself and is a contraction there (for the norm |M^-1 z|).  Hence D contains exactly one point with F^k(z) = z, and every
solution that starts in D tends to its cycle.  The least period is k, as the interval of x_0 is disjoint from those of x_1, ..., x_{k-1}.

Part 2 (function follow).  One solution with printed starting values is followed until it is inside D.  After n steps its state lies in a very
small set {c + N w : |w| <= rho}; at the start c is the exact state and rho = 0.  For the next k steps the program takes any new centre c' close
to F^k(c) and any new matrix N' close to DF^k(c) N.  If |N'^-1 DF^k(z) N| <= L for all z in a box around the old set, then by the mean value
theorem the new state lies in {c' + N' w : |w| <= L rho + |N'^-1 (F^k(c) - c')|}.  Here L is a little larger than 1.

The starting points for Newton's method, the matrices M and N, the centres and the radius r are only proposals.  They do not have to be right for the proof."""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q

getcontext().prec = 110
T = 10 ** 80                              # intervals have end points k/T; 'follow' uses a finer T


def need(ok, what):
    if not ok:
        sys.exit("FAILED: " + what)


class I:
    __slots__ = ("a", "b")

    def __init__(s, a, b):
        s.a, s.b = a, b

    @staticmethod
    def of(p, q=None):                    # smallest interval that contains [p, q]
        p = Q(p)
        q = p if q is None else Q(q)
        return I(p.numerator * T // p.denominator, -(-q.numerator * T // q.denominator))

    def __add__(s, o): return I(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return I(s.a - o.b, s.b - o.a)

    def __mul__(s, o):
        p = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return I(min(p) // T, -(-max(p) // T))

    def __truediv__(s, o):
        if o.b < 0:
            s, o = I(-s.b, -s.a), I(-o.b, -o.a)
        need(o.a > 0, "division by an interval that contains 0")
        return I(min(s.a * T // o.a, s.a * T // o.b), max(-(-s.b * T // o.a), -(-s.b * T // o.b)))

    def lo(s): return Q(s.a, T)
    def hi(s): return Q(s.b, T)


def step(P, x, y):                        # x', dx'/dx, dx'/dy
    al, be, ga, A, B, C = P
    n = al * x + be * x * y + ga * y
    d = A * x + B * x * y + C * y
    X = n * x / d
    return X, ((al + be * y) * x + n - X * (A + B * y)) / d, ((be * x + ga) * x - X * (B * x + C)) / d


def times(p, q):
    return (p[0] * q[0] + p[1] * q[2], p[0] * q[1] + p[1] * q[3], p[2] * q[0] + p[3] * q[2], p[2] * q[1] + p[3] * q[3])


def iterate(P, x, y, k, one, zero):       # F^k(x, y), its derivative, and x_0, ..., x_{k-1}
    J, orbit = (one, zero, zero, one), []
    for _ in range(k):
        orbit.append(x)
        X, p, q = step(P, x, y)
        J = (p * J[0] + q * J[2], p * J[1] + q * J[3], J[0], J[1])
        x, y = X, x
    return x, y, J, orbit


def newton(P, x, y, k):                   # floating point with 110 digits, not a part of the proof
    P = [Decimal(p.numerator) / p.denominator for p in P]
    x, y, one, zero = Decimal(x), Decimal(y), Decimal(1), Decimal(0)
    for _ in range(100):
        X, Y, J, _o = iterate(P, x, y, k, one, zero)
        a, b, c, d = J[0] - 1, J[1], J[2], J[3] - 1
        det = a * d - b * c
        dx, dy = (d * (X - x) - b * (Y - y)) / det, (a * (Y - y) - c * (X - x)) / det
        size = max(abs(dx / x), abs(dy / y))
        s = min(one, Decimal("0.2") / size) if size else one
        x, y = x - s * dx, y - s * dy
        if size < Decimal(10) ** -85:
            return x, y, J
    need(False, "Newton's method did not converge")


def rational(d, digits=40):
    return Q(f"{d:.{digits}e}")


def norm_bound(E):                        # smallest m/10^6 with |E| <= m/10^6, tested by m^2/10^12 - E^T E > 0
    s, t, u = E[0] * E[0] + E[2] * E[2], E[0] * E[1] + E[2] * E[3], E[1] * E[1] + E[3] * E[3]

    def ok(m):
        l = I.of(Q(m * m, 10 ** 12))
        return (l - s).a > 0 and (l - u).a > 0 and ((l - s) * (l - u) - t * t).a > 0
    lo, hi = 0, 1
    while not ok(hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    return Q(hi, 10 ** 6)


def length(Mi, dx, dy):                   # upper bound for |M^-1 (dx, dy)|, by the sum of the two coordinates
    a, b = Mi[0] * dx + Mi[1] * dy, Mi[2] * dx + Mi[3] * dy
    return max(abs(a.lo()), abs(a.hi())) + max(abs(b.lo()), abs(b.hi()))


def inverse(M):
    d = M[0] * M[3] - M[1] * M[2]
    return M[3] / d, I(-M[1].b, -M[1].a) / d, I(-M[2].b, -M[2].a) / d, M[0] / d


def middle(t):
    return Q((t.a + t.b) // 2, T)


def box(M, x, y, r):                      # a box that contains {(x, y) + M w : |w| <= r}
    rx, ry = (abs(M[0]) + abs(M[1])) * r, (abs(M[2]) + abs(M[3])) * r
    return I.of(x - rx, x + rx), I.of(y - ry, y + ry)


def disc(P, x, y, k, r):
    P, r = [Q(p) for p in P], Q(r)
    x, y, J = newton(P, x, y, k)
    trace, det = J[0] + J[3], J[0] * J[3] - J[1] * J[2]
    al, be, ga, A, B, C = P                # the equilibrium, with exact fractions
    S, K = A + C - al - ga, be - B
    need(S < 0 and K < 0 and al > 0 and be + ga + A > 0, "locally asymptotically stable equilibrium")
    e = S / K                             # as an x-value
    # M: columns from an eigenvector of J, so that M^-1 J M is a rotation times a factor
    w2 = det - trace * trace / 4
    need(w2 > 0, "multipliers are not real")
    s = abs(J[1]) / x
    M = [rational(J[1] / s), Q(0), rational((trace / 2 - J[0]) / s), rational(-w2.sqrt() / s)]
    dm = M[0] * M[3] - M[1] * M[2]
    Mi = [M[3] / dm, -M[1] / dm, -M[2] / dm, M[0] / dm]
    x0, y0 = rational(x, 70), rational(y, 70)
    IP, IM, IMi = [I.of(p) for p in P], [I.of(m) for m in M], [I.of(m) for m in Mi]
    one, zero = I.of(1), I.of(0)
    bx, by = box(M, x0, y0, r)
    need(bx.a > 0 and by.a > 0, "the box is positive")
    _, _, G, orbit = iterate(IP, bx, by, k, one, zero)
    L = norm_bound(times(IMi, times(G, IM)))
    need(L < 1, "contraction")
    X, Y, _, _ = iterate(IP, I.of(x0), I.of(y0), k, one, zero)
    need(length(IMi, X - I.of(x0), Y - I.of(y0)) <= (1 - L) * r, "the disc is mapped into itself")
    need(all(p.b < orbit[0].a or orbit[0].b < p.a for p in orbit[1:]), "least period")
    need(all(not p.lo() <= e <= p.hi() for p in orbit), "the equilibrium is not in the cycle")
    return dict(e=e, L=L, trace=trace, det=det, M=M, Mi=Mi, x0=x0, y0=y0, r=r, orbit=[(p.lo() + p.hi()) / 2 for p in orbit])


def follow(P, y, x, k, r="1e-9", limit=20000):
    """Prove that the solution with x_{-1} = y, x_0 = x enters the disc of a k-cycle.  Returns the disc and the number of steps."""
    global T
    P, x, y = [Q(p) for p in P], Q(x), Q(y)
    f, u, v = [float(p) for p in P], float(x), float(y)        # floating point, only to propose the point z0 of the cycle
    for _ in range(limit // k * k):
        u, v = (f[0] * u + f[1] * u * v + f[2] * v) * u / (f[3] * u + f[4] * u * v + f[5] * v), u
    c = disc(P, repr(u), repr(v), k, r)
    old, T = T, 10 ** 150
    IP, IMi, one, zero = [I.of(p) for p in P], [I.of(m) for m in c["Mi"]], I.of(1), I.of(0)
    N, rho = [Q(1), Q(0), Q(0), Q(1)], Q(0)
    for n in range(k, limit + 1, k):
        bx, by = box(N, x, y, rho)
        need(bx.a > 0 and by.a > 0, "the box is positive")
        X, Y, _, _ = iterate(IP, I.of(x), I.of(y), k, one, zero)
        _, _, G, _ = iterate(IP, bx, by, k, one, zero)
        G = times(G, [I.of(m) for m in N])
        x, y, N = middle(X), middle(Y), [middle(t) for t in G]
        IN = [I.of(m) for m in N]
        inv = inverse(IN)
        rho = norm_bound(times(inv, G)) * rho + length(inv, X - I.of(x), Y - I.of(y))
        rho = Q(-(-rho.numerator * T // rho.denominator), T)      # round up
        if length(IMi, I.of(x) - I.of(c["x0"]), I.of(y) - I.of(c["y0"])) + norm_bound(times(IMi, IN)) * rho <= c["r"]:
            T = old
            need(rho < Q(1, 10 ** 60), "the state is known very precisely")
            return c, n
    need(False, "the solution did not reach the disc")


SIX = [                                   # Table 2 of the paper: name, parameters, x_{-1}, x_0, period
    ("#13", (2000, 0, 1, 0, 1, 200), "2", "100", 8),
    ("#14", (6, 1, 0, 0, 2000, 1), "1/50", "1/5", 8),
    ("#23", (12000, 1, 1, 0, 2000, 2000), "1", "1/100", 8),
    ("#24", (4000, 0, 1, 1, 1, 500), "10", "3", 8),
    ("#25", (6, 1, 0, Q(1, 2000), 2000, 1), "1/100", "1/5", 8),
    ("#27", (12000, 1, 1, 1, 2000, 2000), "1/100", "1/20", 8)]
OTHERS = [                                # other periods
    ("#13", (3000, 0, 1, 0, 1, 200), "2", "3", 7),
    ("#13", (3000, 0, 1, 0, 1, 200), "5", "500", 8),
    ("#14", (5, 1, 0, 0, 1200, 1), "5", "10", 9),
    ("#14", (5, 1, 0, 0, 1500, 1), "1/1000", "50", 10),
    ("#23", (5000, 1, 1, 0, 2000, 1000), "2", "1/100", 9),
    ("#25", (5, 1, 0, Q(1, 1000), 2000, 1), "2", "1/10", 9),
    ("#27", (8000, 1, 1, 1, 2000, 2000), "1/20", "3", 10)]


def show(name, P, y, x, k):
    c, n = follow(P, y, x, k)
    print(f"{name} (alpha, beta, gamma, A, B, C) = ({', '.join(str(p) for p in P)}): equilibrium {c['e']}")
    print(f"    attracting cycle of least period {k}: contraction factor {float(c['L']):.3f} on the disc, r = {float(c['r']):.0e}; "
          f"trace {c['trace']:.6f}, det {c['det']:.6f}, modulus {c['det'].sqrt():.6f}")
    s = min(range(k), key=lambda i: c["orbit"][i])
    print("    cycle from its smallest number:", " ".join(f"{float(c['orbit'][(s + i) % k]):.6g}" for i in range(k)))
    print(f"    the solution with x_(-1) = {y}, x_0 = {x} is inside the disc after {n} steps", flush=True)


if __name__ == "__main__":
    print("The six equations of Theorem 2, period 8")
    for line in SIX:
        show(*line)
    print("Other parameters and other periods")
    for line in OTHERS:
        show(*line)
    print("ALL PROVED")
