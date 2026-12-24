"""Section 9, second program; shares no code with check_fixed_servers.py.  Workloads (1-1/N^2, 2, 2), 7 servers, all choices
at ties.  Throughput from the generating function in 60-digit decimals, so the comparisons are not exact but every
strict one has a margin above 1e-20, far above the rounding error.  The limits 5/9 (of N^2 (TH(2,2,2)-TH(1,3,2))) and
1 (of N^2 times the loss), and the two terms of 1-TH before them, are read off by extrapolation in 1/N.
The logarithmic derivatives 4/3 and 43/18 are computed exactly.  A test, not the proof."""
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
getcontext().prec = 60

def TH(rho, c, N):
    """Normalising constants from the generating function: a polynomial, then one division by 1 - rho z/c per station.
    Only sums and products of positive numbers occur, about 10 N of them, so the relative error is below 1e-55."""
    num = [D(1)]
    for r, m in zip(rho, c):
        p = []; w = D(1)
        for j in range(m): p.append(w * (m - j) / m); w = w * r / (j + 1)
        num = [sum(num[i] * p[n - i] for i in range(max(0, n - m + 1), min(n, len(num) - 1) + 1)) for n in range(len(num) + m - 1)]
    g = num + [D(0)] * (N + 1 - len(num)); g = g[:N + 1]
    for r, m in zip(rho, c):
        for n in range(1, N + 1): g[n] += r / m * g[n - 1]
    return g[N - 1] / g[N]

strict = ties = 0
def ends(N):
    global strict, ties
    rho = (1 - D(1) / (N * N), D(2), D(2)); memo = {}
    def v(c):
        c = (c[0],) + tuple(sorted(c[1:]))                 # stations 2 and 3 are alike
        if c not in memo: memo[c] = TH(rho, c, N)
        return memo[c]
    now = {(1, 1, 1)}
    for _ in range(4):
        new = set()
        for c in now:
            o = [tuple(x + (i == j) for j, x in enumerate(c)) for i in range(3)]; m = max(map(v, o))
            for a in o:
                if v(a) == m: new.add(a)
                else: assert m - v(a) > D(10)**-20, "margin"; strict += 1
            ties += sum(v(a) == m for a in o) > 1
        now = new
    return now, v

for N, beaten in ((10, False), (15, False), (16, True), (25, True), (50, True), (80, True), (120, True), (1000, True), (5000, True)):
    e, v = ends(N); d = v((1, 3, 3)) - max(map(v, e)); assert abs(d) > D(10)**-20 and (d > 0) == beaten, (N, d)
    if beaten: assert e == {(2, 3, 2), (2, 2, 3)}
assert (strict, ties) == (72, 18), (strict, ties)
print("beaten by (1,3,3) at N = 16, 25, 50, 80, 120, 1000, 5000, not at 10, 15;", strict, "strict comparisons,", ties, "steps with a tie")

def limit(g, Ns):                 # polynomial in 1/N through the points, value at 0
    xs = [D(1) / n for n in Ns]; ys = [g(n) for n in Ns]; s = D(0)
    for i, x in enumerate(xs):
        w = D(1)
        for j, y in enumerate(xs):
            if j != i: w *= y / (y - x)
        s += w * ys[i]
    return s
Ns = (300, 400, 500, 600, 700, 800); rho = lambda N: (1 - D(1) / (N * N), D(2), D(2)); val = {}
def t(c, N):
    if (c, N) not in val: val[c, N] = TH(rho(N), c, N)
    return val[c, N]
gap = limit(lambda N: N * N * (t((2, 2, 2), N) - t((1, 3, 2), N)), Ns)
loss = limit(lambda N: N * N * (1 - t((2, 3, 2), N) / t((1, 3, 3), N)), Ns)
one = [limit(lambda N: N * (1 - t(c, N)), Ns) for c in ((2, 2, 2), (1, 3, 2))]
assert abs(gap - D(5) / 9) < D("1e-4") and abs(loss - 1) < D("1e-6") and all(abs(x - 1) < D("1e-6") for x in one), (gap, loss, one)
print("extrapolated limits: %.5f (5/9 = 0.55556), loss %.7f, first terms %.7f and %.7f" % (gap, loss, *one))

def series(c, n):                 # F_c(y) as a polynomial p_c(y) divided by 1-y/c
    return [F(c - j, c) / f for j, f in zip(range(c), n)]
fac = [1, 1, 2, 6]
def dlogE(c):                     # E_c(z) = F_{c+1}(cz)/((1-z)F_c(cz)) at z = 1
    p, q = series(c + 1, fac), series(c, fac); y = F(c)
    val_ = lambda s: sum(x * y**j for j, x in enumerate(s)); der = lambda s: sum(j * x * y**(j - 1) for j, x in enumerate(s) if j)
    return c * (der(p) / val_(p) + F(1, c + 1) / (1 - y / (c + 1)) - der(q) / val_(q))
assert dlogE(1) == F(4, 3) and dlogE(2) == F(43, 18) and dlogE(2) - dlogE(1) - F(1, 2) == F(5, 9)
print("(log E_1)'(1) = 4/3, (log E_2)'(1) = 43/18"); print("CHECK PASSED")
