"""Checks for whole-class-n3.md. Standard library only. Parts 1 to 4 are exact: fractions, and
enclosures between two fractions. Part 5 uses floating point. Part 6 plants errors, and each of them must be caught.
Stops with a message at the first failure. The program reads the two tables of the proof from the page itself."""
import cmath
import math
import random
import sys
from fractions import Fraction as F
from math import isqrt

rnd = random.Random(11)
PAGE = "whole-class-n3.md"


class Failed(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Failed(what)


class C:
    """Complex number with rational parts."""
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = F(r), F(i)

    def __add__(s, o):
        return C(s.r + o.r, s.i + o.i)

    def __sub__(s, o):
        return C(s.r - o.r, s.i - o.i)

    def __mul__(s, o):
        if not isinstance(o, C):
            return C(s.r * o, s.i * o)
        return C(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

    __rmul__ = __mul__

    def __truediv__(s, o):
        return s * o.conjugate() * (1 / o.sq()) if isinstance(o, C) else s * (1 / F(o))

    def __eq__(s, o):
        return s.r == o.r and s.i == o.i

    def conjugate(s):
        return C(s.r, -s.i)

    def sq(s):
        return s.r * s.r + s.i * s.i


ONE = C(1)


def small():
    return C(F(rnd.randint(-9, 9), 13), F(rnd.randint(-9, 9), 13))


def unit():
    a, b = rnd.randint(1, 9), rnd.randint(-9, 9)
    return C(F(a * a - b * b, a * a + b * b), F(2 * a * b, a * a + b * b))


def coefficients(p, count, one):
    """a_1, a_2, ... for f = z/p, where p = [1, p_1, p_2, ...]. The list starts with a_0 = 0."""
    a = [one * 0, one]
    while len(a) <= count:
        n = len(a)
        a.append(sum((p[j] * a[n - j] for j in range(1, min(n, len(p)))), one * 0) * -1)
    return a


def c_numbers(a, top):
    """c_n = a_(n+1)^2 - a_n a_(n+2) for n = 0, ..., top."""
    return [a[n + 1] * a[n + 1] - a[n] * a[n + 2] for n in range(top + 1)]


# ---------- 1. the formulas ----------
def formulas(sigma2_divisor=3):
    for _ in range(200):
        w, x0, x1, x2 = small() * 2, small(), small(), small()
        p = [ONE, w * -1, x0, x1 / 2, x2 / 3]
        a = coefficients(p, 5, ONE)
        for k in range(5):                                            # p - z p' = 1 - z^2 (X_0 + X_1 z + ...)
            need(p[k] * (1 - k) == [ONE, C(0), x0 * -1, x1 * -1, x2 * -1][k], "z/f and s")
        need(a[3] == w * w - x0, "a_3")
        c = c_numbers(a, 3)
        s0, s1, s2 = x0, w * x1 / 2, x1 * x1 / 4 + x2 * (w * w - x0) / sigma2_divisor
        need(c[0] == ONE and c[1] == s0 and c[2] == s1 + s0 * c[1], "c_1 and c_2")
        need(c[3] == s2 + s1 * c[1] + s0 * c[2], "c_3")
        # Step 5: the identity for sigma_2/d + conj(D) h^2, and the function with these first coefficients
        dd, g, gg = small(), small(), small()
        q, d, m = dd.sq(), 1 - dd.sq(), 1 - g.sq()
        x1, x2, h = g * d, (gg * m - dd.conjugate() * g * g) * d, w * g / 2
        s1, s2 = w * x1 / 2, x1 * x1 / 4 + x2 * (w * w - dd) / 3
        left = s2 / d + dd.conjugate() * h * h
        need(left == g * g * (C(3 + q) - dd.conjugate() * w * w) / 12 + gg * m * (w * w - dd) / 3, "Step 5")
        if h.sq() < 1:
            k = left / (1 - h.sq())
            tau = [h, k * (1 - h.sq())]                               # (h + k t)/(1 + conj(h) k t)
            sig = [dd, tau[0] * d, (tau[1] - dd.conjugate() * tau[0] * tau[0]) * d]
            need(sig[1] == s1 and sig[2] == s2, "the function with the coefficients sigma_0, sigma_1, sigma_2")
        # Step 2: from (2) to (1)
        mm = small()
        need(mm.sq() * -6 + 3 * (ONE + mm).sq() == 6 - 3 * (ONE - mm).sq(), "Step 2")
        need((ONE + mm) * (ONE + mm) == (ONE - mm) * (ONE - mm) + mm * 4, "Step 2")
        # Step 4: division by e
        e, mu = F(rnd.randint(1, 9), 100), small() * 5
        n, r = ONE - mu * e, 1 - e
        need(C(3 + r * r) - n * 4 * r == (C(2 + e) + mu * 4 * (1 - e)) * e, "Step 4")
        need(6 * (1 - n.sq()) == (12 * mu.r - 6 * e * mu.sq()) * e, "Step 4")
        # Step 3: the terms with T cancel; c, rho and E are free here, with E = 3 + q - 4 q c
        r, c, rho = F(rnd.randint(1, 9), 10), F(rnd.randint(1, 9), 10), F(rnd.randint(1, 9), 10)
        q, ee = r * r, 3 + r * r - 4 * r * r * c
        t = F(rnd.randint(-9, 9), 9)
        root2 = ee * ee + 16 * q * rho * rho - 8 * r * ee * rho * t
        big = root2 * 3 * c / (2 * ee) + ee / (6 * c) + 6 * (q * c * c + rho * rho + 2 * r * c * rho * t) - 6
        need(big == (3 + q) * rho * 6 * rho / ee - (6 + 2 * q / 3 - (3 + q) * (3 * c / 2 + 1 / (6 * c))), "Step 3")


# ---------- 2. enclosures ----------
B = 10 ** 20


def down(x):
    return F(x.numerator * B // x.denominator, B)


def up(x):
    return -down(-x)


def wide(lo, hi):
    return down(lo), up(hi)


def plus(*xs):
    return wide(sum(x[0] for x in xs), sum(x[1] for x in xs))


def times(x, y):
    v = [a * b for a in x for b in y]
    return wide(min(v), max(v))


def scale(x, c):
    return times(x, (F(c), F(c)))


def over(x, y):
    need(y[0] > 0, "division")
    return times(x, (1 / y[1], 1 / y[0]))


def root(x):
    n = isqrt(x[0].numerator * B * B // x[0].denominator), isqrt(x[1].numerator * B * B // x[1].denominator) + 1
    return F(n[0], B), F(n[1], B)


def odd_series(x, sign, terms=90):
    """Sum of sign^k x^(2k+1)/(2k+1): artanh for sign 1, arctan for sign -1; |x| <= 4/5."""
    need(abs(x) <= F(4, 5), "series")
    lo = hi = F(0)
    p = (x, x)
    for k in range(terms):
        term = scale(p, F(sign ** k, 2 * k + 1))
        lo, hi = down(lo + term[0]), up(hi + term[1])
        p = scale(p, x * x)
    rest = max(abs(p[0]), abs(p[1])) / (1 - x * x)
    return wide(lo - rest, hi + rest)


LN2 = scale(odd_series(F(1, 3), 1), 2)
PI = plus(scale(odd_series(F(1, 5), -1), 16), scale(odd_series(F(1, 239), -1), -4))


def ln(z):
    k = 0
    while z > F(3, 2):
        z, k = z / 2, k + 1
    return plus(scale(LN2, k), scale(odd_series((z - 1) / (z + 1), 1), 2))


def row_a(q):
    """Enclosures of c, rho, E, U, V, R at the rational number q, 0 <= q < 0.91, from the power series in q."""
    c, rho, p, k = (F(2, 3), F(2, 3)), (F(1, 2), F(1, 2)), (F(1), F(1)), 0
    while k < 500:
        k += 1
        p = scale(p, q)
        c = plus(c, scale(p, F(2, (2 * k + 1) * (2 * k + 3))))
        rho = plus(rho, scale(p, F(-1, 2 * k * (k + 1))))
    rest = p[1] / (1 - q)
    c, rho = wide(c[0], c[1] + rest), wide(rho[0] - rest, rho[1])
    e = plus((3 + q, 3 + q), scale(c, -4 * q))
    psi = plus(scale(c, F(3, 2)), over((F(1, 6), F(1, 6)), c))
    u = plus((6 + 2 * q / 3,) * 2, scale(psi, -(3 + q)))
    return c, rho, e, u, scale(rho, 3 + q), over(scale(rho, 6), e)


def row_b(t):
    """Enclosures of x, y, S, 10.3 x at theta = 2 arctan t."""
    co, si = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
    two_l = plus(scale(LN2, 2), scale(ln(1 + t * t), -1))             # 2 ln(2 cos(theta/2))
    if t == 0:
        x, y = plus((F(-1),) * 2, two_l), (F(0), F(0))
    else:
        s = (t - 1) / (t + 1)
        theta = plus(scale(PI, F(1, 2)), scale(odd_series(s, -1), 2))
        x = plus((F(-1),) * 2, scale(two_l, co), scale(theta, si))
        y = plus(scale(two_l, si), scale(theta, -co))
    return x, y, big_s(x, y), scale(x, F(103, 10))


def big_s(x, y, two=2):
    re = plus((F(two),) * 2, scale(x, 4))
    return plus(root(plus(times(re, re), scale(times(y, y), 16))), scale(times(y, y), F(3, 10)))


def tables(text):
    """The rows of the two tables of the proof as lists of the printed strings."""
    out = {"q": [], "τ": []}
    key = None
    for line in text.splitlines():
        cells = [x.strip() for x in line.strip().strip("|").split("|")]
        if not line.startswith("|"):
            key = None
        elif cells[0] in out:
            key = cells[0]
        elif key and cells[0][0].isdigit():
            out[key].append(cells)
    return out["q"], out["τ"]


ROOM = F(1, 100)


def check_tables(rows_q, rows_t, room=ROOM):
    def printed(cells, exact):
        for s, x in zip(cells, exact):
            need(len(s.split(".")[1]) == 4 and max(abs(F(s) - x[0]), abs(F(s) - x[1])) <= F(1, 10 ** 4) / 2,
                 f"printed number {s}")

    need(len(rows_q) > 1 and F(rows_q[0][0]) == 0 and F(rows_q[-1][0]) == F(95, 100) ** 2, "ends of table A")
    rows = [(F(r[0]), row_a(F(r[0]))) for r in rows_q]
    worst_a = F(-9)
    for cells, (q, v) in zip(rows_q, rows):
        printed(cells[1:], v)
    for (qa, a), (qb, b) in zip(rows, rows[1:]):
        need(qa < qb, "order of table A")
        worst_a = max(worst_a, times(a[4], b[5])[1] - b[3][0])        # V(a) R(b) - U(b)
    need(worst_a < -room, "table A")
    need(len(rows_t) > 1 and F(rows_t[0][0]) == 0, "start of table B")
    rows = [(F(r[0]), row_b(F(r[0]))) for r in rows_t]
    worst_b = F(-9)
    for cells, (t, v) in zip(rows_t, rows):
        printed(cells[1:], v)
    for (ta, a), (tb, b) in zip(rows, rows[1:]):
        need(ta < tb, "order of table B")
        worst_b = max(worst_b, b[2][1] - a[3][0])                     # S(b) - 10.3 x(a)
    last = rows[-1][1][0]                                             # the tail: y < pi, x >= the last x
    worst_b = max(worst_b, big_s((last[0], last[0]), PI)[1] - F(103, 10) * last[0])
    need(worst_b < -room, "table B")
    return worst_a, worst_b


# ---------- 5. floating point ----------
def gauss(n):
    out = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(60):
            a, b = 1.0, x
            for k in range(2, n + 1):
                a, b = b, ((2 * k - 1) * x * b - (k - 1) * a) / k
            der = n * (x * b - a) / (x * x - 1)
            x -= b / der
        out.append((x, 2 / ((1 - x * x) * der * der)))
    return out


ENDS = [0.0] + [1 - 2.0 ** -j for j in range(1, 24)] + [1.0]
NODES = [((a + b) / 2 + (b - a) / 2 * x, (b - a) / 2 * v) for a, b in zip(ENDS, ENDS[1:]) for x, v in gauss(8)]


def turn():
    return cmath.exp(2j * math.pi * rnd.random())


def product(zeros, factor):
    def big_x(z):
        v = factor
        for a in zeros:
            v *= (z - a) / (1 - a.conjugate() * z)
        return v
    return big_x


def taylor(zeros, factor, count):
    s = [factor] + [0j] * (count - 1)
    for a in zeros:
        out, last, before = [], 0j, 0j
        for x in s:
            last = a.conjugate() * last + before - a * x
            before = x
            out.append(last)
        s = out
    return s


def pivots(c, size):
    """Pivots of the matrix (c_(i-j)) of the given size, by elimination."""
    m = [[c[i - j] if i >= j else c[j - i].conjugate() for j in range(size)] for i in range(size)]
    out = []
    for k in range(size):
        p = m[k][k].real
        out.append(p)
        if p < 1e-7:
            break
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                m[i][j] -= m[i][k] * m[k][j] / p
    return out


def toeplitz3(a, b, c):
    return a * a * a + b * b * c * 2 - a * c * c - a * b * b * 2


def member(zeros, factor, dilate, count):
    """A function of U whose z/f vanishes at 1 (dilate = 1), or f(dilate z)/dilate for such a function."""
    big_x = product(zeros, factor)
    m = sum(v * big_x(u) for u, v in NODES)
    w = 1 + m
    x = taylor(zeros, factor, count)
    p = [1, -w] + [x[k] / (k + 1) for k in range(count)]
    return m, [y * dilate ** k for k, y in enumerate(p)], w * dilate, x[0] * dilate ** 2


def floats(trials, bound=12.0, shift=0.0, long=0):
    top, room, t33, longs = 0.0, 9.0, 0.0, 0
    for trial in range(trials):
        kind = trial % 4
        zeros = [(1 - 10 ** -rnd.uniform(0.3, 5) if kind else rnd.random()) * turn() for _ in range(rnd.randint(1, 4))]
        factor = turn() * (rnd.random() if kind == 1 else 1)
        if kind == 3:                                                 # X(0) near 1: near the Koebe function
            zeros = [(1 - 10 ** -rnd.uniform(1, 5)) * turn() for _ in range(rnd.randint(1, 4))]
            factor = cmath.exp(1j * rnd.gauss(0, 0.05))
            for a in zeros:
                factor *= -a.conjugate() / abs(a)
        dilate = 1.0 if trial % 3 else rnd.uniform(0.8, 1)
        m, p, w, dd = member(zeros, factor, dilate, 12)
        if shift:
            p[1] -= shift * cmath.exp(1j * cmath.phase(w))            # a_2 pushed out of the permitted set
        r = abs(dd)
        a = coefficients(p, 13, 1 + 0j)
        c = c_numbers(a, 11)
        need(max(abs(c[1]), abs(c[2]), abs(c[3])) <= 1 + 1e-9, "|H_2(n)| <= 1 for n = 1, 2, 3")
        need(min(pivots(c, 4)) > -1e-6, "the 4 x 4 matrix")
        need(abs(3 + r * r - dd.conjugate() * w * w) + 3 * abs(w) ** 2 <= bound - (1 - r) / 100 + 1e-9, "(1)")
        need(abs(a[3]) <= 3 + 1e-9 and abs(w) <= 2 + 1e-9, "|a_3| <= 3")
        top = max(top, abs(c[3]))
        if dilate == 1:
            n = m * dd.conjugate() / r
            gap = 6 * (1 - abs(n) ** 2) - abs(3 + r * r - 4 * r * n)
            need(gap >= (1 - r) / 100 - 1e-9, "(2)")
            if 1 - r > 1e-6:
                room = min(room, gap / (1 - r))
        z = turn() if trial % 2 else 1j * cmath.exp(1j * rnd.gauss(0, 0.1))      # f(z x)/z for |z| = 1
        value = abs(toeplitz3(a[3] * z ** 2, a[4] * z ** 3, a[5] * z ** 4))
        need(value <= 208 + 1e-6, "|T_33| <= 208")
        t33 = max(t33, value)
        if trial < long:
            need(min(pivots(c, 12)) > -1e-5, "the 12 x 12 matrix")
            longs += 1
    return top, room, t33, longs


def equality():
    for _ in range(60):
        x, y = unit(), unit()
        a = coefficients([ONE, (x + y) * -1, x * y], 5, ONE)
        c = c_numbers(a, 3)
        need(c[1] == x * y and c[2] == c[1] * c[1] and c[3] == c[1] * c[2] and c[3].sq() == 1, "equality")
        need((x == y) == (a[3].sq() == 9), "|a_3| = 3 only for x = y")
    for b in (C(0, 1), C(0, -1)):
        a = coefficients([ONE, b * -2, b * b], 5, ONE)
        need([a[3], a[4], a[5]] == [C(-3), b * -4, C(5)], "the coefficients of z/(1 - iz)^2")
        need(toeplitz3(a[3], a[4], a[5]) == C(-208), "T_33 = -208")
    for _ in range(60):
        a, b, c = small(), small(), small()
        need(toeplitz3(a, b, c) == (a - c) * (a * a - b * b + (a * c - b * b)), "the factors of T_33")


def caught(name, run):
    try:
        run()
    except Failed as x:
        print(f"   {name}: caught ({x})")
        return
    print("FAILED: not caught:", name)
    sys.exit(1)


try:
    formulas()
    print("1. Formulas of Steps 0 and 2 to 5: exact, 200 random choices")
    need(PI[1] - PI[0] < F(1, 10 ** 15) and abs(float(PI[0]) - math.pi) < 1e-15, "pi")
    with open(PAGE, encoding="utf-8") as fh:
        table_q, table_t = tables(fh.read())
    worst = check_tables(table_q, table_t)
    print(f"2. Table A: {len(table_q)} rows, every printed number right, largest V(a)R(b) - U(b) = {float(worst[0]):.4f}")
    print(f"   Table B: {len(table_t)} rows, every printed number right, largest S(b) - 10.3 x(a) = {float(worst[1]):.4f}")
    v = row_a(F(95, 100) ** 2)
    k = 6 * (1 - F(95, 100) * v[0][0] + v[1][1])
    need(k < F(17, 10) and row_b(F(0))[0][0] > F(1, 4), "the constants 1.7 and 1/4 of Step 4")
    print(f"3. Step 4: 6(1 - rc + rho) at r = 0.95 is {float(k):.4f} < 1.7, and 2 ln 2 - 1 > 1/4")
    equality()
    print("4. Equality for z/((1 - xz)(1 - yz)), and T_33 = -208 for z/(1 - iz)^2: exact")
    top, room, t33, longs = floats(40000, long=5000)
    need(top > 0.999 and t33 > 200, "the random functions come near the bounds")
    print("5. Floating point: 40000 random functions of U, a_2 free: |H_2(1)|, |H_2(2)|, |H_2(3)| <= 1,")
    print("   no negative pivot of the 4 x 4 matrix, (1), (2) and |T_33| <= 208 hold (up to rounding)")
    print(f"   smallest room in (2) divided by 1 - r: {room:.2f} (the proof has 0.01)")
    print(f"   no negative pivot of the 12 x 12 matrix of c_0, ..., c_11 for {longs} functions (an open question, no proof)")
    print("6. Planted errors")
    caught("a wrong constant in sigma_2", lambda: formulas(sigma2_divisor=4))
    caught("a row of table A left out", lambda: check_tables(table_q[:5] + table_q[6:], table_t))
    caught("a row of table B left out", lambda: check_tables(table_q, table_t[:3] + table_t[4:]))
    caught("table B stops too early", lambda: check_tables(table_q, table_t[:-2]))
    changed = [list(r) for r in table_q]
    changed[4][2] = f"{float(changed[4][2]) + 0.001:.4f}"
    caught("a changed digit in table A", lambda: check_tables(changed, table_t))
    caught("more room than there is", lambda: check_tables(table_q, table_t, room=F(1, 20)))
    caught("11.9 in place of 12 in (1)", lambda: floats(2000, bound=11.9))
    caught("a_2 outside the permitted set", lambda: floats(2000, shift=0.05))
except Failed as x:
    print("FAILED:", x)
    sys.exit(1)
print("ALL TESTS PASS")
