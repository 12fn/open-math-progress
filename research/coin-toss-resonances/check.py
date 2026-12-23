"""Tests for README.md. Standard Python only, one process, a few seconds.

The simulation knows nothing about W: it integrates Euler's equations for the angular momentum in
the frame of the coin together with the position of the coin in space (a 3 x 3 matrix), and counts
how far the normal n goes round the fixed axis l. Then this is compared with the integral W.
"""
import math
import random
import sys
from fractions import Fraction as F

PI2 = 2 * math.pi
random.seed(20231004)


def need(ok, text):
    if not ok:
        print("FAILED:", text)
        sys.exit(1)


# ---------- the formulas of the page ----------
def mean(f, n):
    """(1/2pi) times the integral over the circle; the trapezoidal rule is very exact here."""
    return math.fsum(f(PI2 * k / n) for k in range(n)) / n


def points(gap, width):
    return 40 + int(20 / math.sqrt(min(1.0, gap / width)))


def acute(a, b, c, e):
    """Period T and rotation number W for c < e < b."""
    n = points(b - e, a - c)
    q = lambda t: a * math.cos(t) ** 2 + b * math.sin(t) ** 2
    T = PI2 * mean(lambda t: 1 / math.sqrt((q(t) - c) * (q(t) - e)), n)
    return T, mean(lambda t: q(t) / math.sqrt((q(t) - c) * (q(t) - e)), n)


def tumbling(a, b, c, e):
    """Period T and rotation number W for b < e < a."""
    n = points(e - b, a - c)
    p = lambda t: b * math.cos(t) ** 2 + c * math.sin(t) ** 2
    T = PI2 * mean(lambda t: 1 / math.sqrt((a - p(t)) * (e - p(t))), n)
    return T, 1 + mean(lambda t: p(t) / math.sqrt((a - p(t)) * (e - p(t))), n)


# ---------- the simulation ----------
def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def rate(s, m):
    """s = (l in the frame of the coin, rows of R). Rows of R are fixed vectors in space, seen
    from the coin. So each of these four vectors v obeys v' = v x omega."""
    w = (m[0] * s[0], m[1] * s[1], m[2] * s[2])
    return [x for i in (0, 3, 6, 9) for x in cross(s[i:i + 3], w)]


def simulate(m, phi, theta, time, steps):
    """Returns the final state, the initial state, and the advances of phi and psi."""
    l = (math.cos(phi) * math.sin(theta), math.sin(phi) * math.sin(theta), math.cos(theta))
    # rows of R: an orthonormal frame in space whose third vector is l
    u = cross((0.0, 0.0, 1.0), l)
    r = math.sqrt(sum(x * x for x in u))
    u = tuple(x / r for x in u)
    s = [*l, *u, *cross(l, u), *l]
    start, h, dphi, dpsi = s[:], time / steps, 0.0, 0.0
    angles = lambda s: (math.atan2(s[1], s[0]), math.atan2(s[8], s[5]))
    old = angles(s)
    for _ in range(steps):
        k1 = rate(s, m)
        k2 = rate([x + h / 2 * y for x, y in zip(s, k1)], m)
        k3 = rate([x + h / 2 * y for x, y in zip(s, k2)], m)
        k4 = rate([x + h * y for x, y in zip(s, k3)], m)
        s = [x + h / 6 * (p + 2 * q + 2 * r + t) for x, p, q, r, t in zip(s, k1, k2, k3, k4)]
        new = angles(s)
        dphi += math.remainder(new[0] - old[0], PI2)
        dpsi += math.remainder(new[1] - old[1], PI2)
        old = new
    return s, start, dphi, dpsi


def energy(a, b, c, phi, theta):
    q = a * math.cos(phi) ** 2 + b * math.sin(phi) ** 2
    return c + math.sin(theta) ** 2 * (q - c)


def random_coin():
    while True:
        c, b, a = sorted(random.uniform(0.2, 2) for _ in range(3))
        if min(a - b, b - c) > 0.1:
            return a, b, c


count = {"acute": 0, "obtuse": 0, "tumbling": 0}
while min(count.values()) < 5:
    m = a, b, c = random_coin()
    phi, theta = random.uniform(0, PI2), random.uniform(0.15, math.pi - 0.15)
    e = energy(a, b, c, phi, theta)
    kind = "tumbling" if e > b else "acute" if theta < math.pi / 2 else "obtuse"
    if abs(e - b) < 0.02 or count[kind] == 5:
        continue
    count[kind] += 1
    T, W = (tumbling if e > b else acute)(a, b, c, e)
    s, start, dphi, dpsi = simulate(m, phi, theta, T, 2500)
    need(max(abs(x - y) for x, y in zip(s[:3], start[:3])) < 1e-7, "T is not the period")
    h = {"acute": PI2, "obtuse": -PI2, "tumbling": 0}[kind]
    need(abs(dphi - h) < 1e-7, "advance of phi, " + kind)
    need(abs(dpsi / PI2 - W) < 1e-7, "advance of psi against W, " + kind)
print("1. W against a simulation of the coin: 5 acute, 5 obtuse, 5 tumbling cases, 7 decimals")

for _ in range(200):
    a, b, c = random_coin()
    es = sorted(random.uniform(0.01, 0.99) for _ in range(10))
    up = [acute(a, b, c, c + (b - c) * x)[1] for x in es]
    down = [tumbling(a, b, c, b + (a - b) * x)[1] for x in es]
    need(all(x < y for x, y in zip(up, up[1:])), "W is not increasing below b")
    need(all(x > y for x, y in zip(down, down[1:])), "W is not decreasing above b")
    low, high = 1 + c / math.sqrt((a - c) * (b - c)), a / math.sqrt((a - b) * (a - c))
    need(low < up[0] and high < down[-1], "W is below its limit")
    need(abs(acute(a, b, c, c + 1e-9)[1] - low) < 1e-6, "limit at e = c")
    need(abs(tumbling(a, b, c, a - 1e-9)[1] - high) < 1e-6, "limit at e = a")
    for f, d in ((acute, c - b), (tumbling, a - b)):
        near = [f(a, b, c, b + d * 10.0 ** -k)[1] for k in (1, 2, 3)]
        need(near[0] + 0.1 < near[1] < near[2] - 0.1, "no growth near e = b")
print("2. 200 random coins: W increasing below b, decreasing above b, limits as stated")

a, b, c = 1 / 6.68, 1 / 7.35, 1 / 13.24
print("3. Half dollar (6.68, 7.35, 13.24): W > %.4f acute and obtuse, W > %.4f tumbling"
      % (1 + c / math.sqrt((a - c) * (b - c)), a / math.sqrt((a - b) * (a - c))))

# ---------- a resonant motion: the flat coin with moments 2, 3, 5 and W = 5/2 ----------
a, b, c = 1 / 2, 1 / 3, 1 / 5
need(abs(1 + c / math.sqrt((a - c) * (b - c)) - 2) < 1e-12, "limit 2 of a flat coin")
lo, hi = c, b
for _ in range(60):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if acute(a, b, c, mid)[1] < 2.5 else (lo, mid)
e = lo
theta = math.asin(math.sqrt((e - c) / (a - c)))
T = acute(a, b, c, e)[0]
s, start, dphi, dpsi = simulate((a, b, c), 0.0, theta, 2 * T, 6000)
need(max(abs(x - y) for x, y in zip(s, start)) < 1e-7, "the resonant motion does not close")
need(abs(dpsi / PI2 - 5) < 1e-7 and abs(dphi / PI2 - 2) < 1e-7, "5 turns in 2 wobbles")
print("4. Coin 2 : 3 : 5, phi_0 = 0, theta_0 = %.2f degrees: W = 5/2, and after 2 wobbles and "
      "5 turns\n   the coin is back in its first position" % math.degrees(theta))

# ---------- formulas (27) to (33) of the source ----------
for _ in range(300):
    Ix, Iy, Iz = sorted(random.sample(range(1, 60), 3))
    a, b, c = F(1, Ix), F(1, Iy), F(1, Iz)
    e = c + (b - c) * F(random.randint(1, 99), 100)
    w = F(random.randint(0, 100), 100)  # w = z^2
    a0 = e - c
    x2 = (a0 - (b - c) * (1 - w)) / (a - b)
    y2 = ((a - c) * (1 - w) - a0) / (a - b)
    need(x2 + y2 + w == 1 and a * x2 + b * y2 + c * w == e, "corrected (27)")
    A = -(a - c) * (b - c)
    B = 2 * (a - c) * (b - c) - a0 * (a + b - 2 * c)
    C = -(a0 - (a - c)) * (a0 - (b - c))
    need(A * w * w + B * w + C == (a - b) ** 2 * x2 * y2, "corrected (30), (31)")
a, b, c = F(100, 668), F(100, 735), F(100, 1324)
a0 = F(6, 10) * (b - c)
c1, c2 = (b - c - a0) / (b - c), (a - c - a0) / (a - c)
A, B = -(a - c) * (b - c), a * (b - c) + b * (a - c) - a0 * (a + b - 2 * c)
C = -(a0 - a) * (a0 - b)
top = min(max(-B / (2 * A), c1), c2)
need(A * top * top + B * top + C < 0, "the printed quartic is not negative everywhere")
print("5. Source, (27), (30), (31): the corrected forms are exact identities; the printed quartic")
print("   is negative on the whole range of integration for the half dollar and e = c + 0.6(b - c)")

a, b, c = 0.5, 1 / 3, 0.2
e = c + 0.6 * (b - c)
T, W = acute(a, b, c, e)
q = lambda t: a * math.cos(t) ** 2 + b * math.sin(t) ** 2
share = PI2 / T * mean(lambda t: math.cos(2 * t) / math.sqrt((q(t) - c) * (q(t) - e)), 400)
need(share < -0.1, "mean of cos 2 phi")
print("6. The angle phi is not uniform: for the coin 2 : 3 : 5 and e = c + 0.6(b - c) the mean of")
print("   cos(2 phi) over the time is %.4f and not 0" % share)
print("ALL TESTS PASS")
