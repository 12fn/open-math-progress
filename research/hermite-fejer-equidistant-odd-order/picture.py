"""Draws picture.svg: the conjectured and the true growth rate for m = 3, and the error for growing n at two points.
Standard Python only. Run: python3 picture.py > picture.svg"""
from fractions import Fraction as F
from math import cos, factorial, log, pi

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Order m = 3: conjectured and true growth rate of the error, and the error itself</title>
<desc id="d">Left: two curves over x from 0 to 1. The conjectured rate (3/2) phi(x) is positive for every x above 0. The true rate is 0 up to
x = 0.523 and then runs parallel to the conjectured curve, 0.432 lower. Right: the exact error at x = 0.3 and x = 0.85 for n = 5, 7, ..., 59 on a
logarithmic scale. At x = 0.3 it falls slowly, below 0.01. At x = 0.85 it grows above 10 to the power 17.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.c{fill:none;stroke:#8a8a8a;stroke-width:2.5;stroke-dasharray:7 5}.v{fill:none;stroke:#257de0;stroke-width:3}.p{fill:#257de0}.q{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.c{stroke:#9a9a9a}.v{stroke:#4a9bf0}.p{fill:#4a9bf0}.q{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="470"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD, END, MID = ' font-size="16" font-weight="600"', ' text-anchor="end"', ' text-anchor="middle"'
phi = lambda x: (1 + x) * log(1 + x) + ((1 - x) * log(1 - x) if x < 1 else 0)
loss = -3 * log(cos(pi / 6))
xm = 0.52306647

text(30, 32, "Growth rate of the error, m = 3", "ink", BOLD)
X, Y = lambda x: 70 + 350 * x, lambda r: 410 - 155 * r
for r in (0, .5, 1, 1.5, 2):
    add(f'<path class="{"axis" if r == 0 else "rule"}" d="M70 {Y(r):.1f}H420"/>')
    text(60, Y(r) + 5, r, "sub", END)
for x in (0, .2, .4, .6, .8, 1):
    text(X(x), 432, x, "sub", MID)
text(245, 456, "x", "sub", MID)
line = lambda f, a, b: 'M' + 'L'.join(f'{X(a + (b - a) * i / 100):.1f} {Y(f(a + (b - a) * i / 100)):.1f}' for i in range(101))
add(f'<path class="c" d="{line(lambda x: 1.5 * phi(x), 0, 1)}"/>')
add(f'<path class="v" d="{line(lambda x: 0, 0, xm)}{line(lambda x: 1.5 * phi(x) - loss, xm, 1).replace("M", "L", 1)}"/>')
text(X(.70), Y(1.12), "conjectured", "sub", END)
text(X(.83), Y(.55), "true")
text(X(.03), Y(.52), "converges")
text(X(.03), Y(.40), "up to 0.523")


def error(n, x):
    """|x - H(x)| for m = 3, exact"""
    y, P, s = n * (1 + x) / 2, F(1), F(0)
    if y.denominator == 1:                     # x is a node
        return F(0)
    for j in range(n + 1):
        P *= y - j
    for k in range(n + 1):
        u, w = y - k, F((-1) ** (n - k), factorial(k) * factorial(n - k))
        s += w ** 3 * (1 / u ** 2 - 3 * sum(F(1, k - j) for j in range(n + 1) if j != k) / u)
    return abs(P ** 3 * s) * F(2, n)


text(480, 32, "Largest error for n and n + 1, m = 3", "ink", BOLD)
U, V = lambda n: 540 + 5.5 * n, lambda g: 350 - 15 * g
for g in (-4, 0, 4, 8, 12, 16, 20):
    add(f'<path class="{"axis" if g == 0 else "rule"}" d="M540 {V(g):.1f}H870"/>')
    text(530, V(g) + 5, 1 if g == 0 else f'10<tspan dy="-5" font-size="10">{str(g).replace("-", chr(8722))}</tspan>', "sub", END)
for n in (0, 10, 20, 30, 40, 50, 60):
    text(U(n), 432, n, "sub", MID)
text(705, 456, "n", "sub", MID)
for x, cls in ((F(3, 10), "p"), (F(17, 20), "q")):
    e = {n: error(n, x) for n in range(5, 61)}
    for n in range(5, 60, 2):
        v = max(e[n], e[n + 1])
        g = (log(v.numerator) - log(v.denominator)) / log(10)
        add(f'<circle class="{cls}" cx="{U(n):.1f}" cy="{V(g):.1f}" r="4"/>')
text(U(38), V(13), "x = 0.85", "ink", END)
text(U(45), V(-1.2), "x = 0.3", "ink", MID)
add("</svg>")
print("\n".join(out))
