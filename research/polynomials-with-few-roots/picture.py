"""Draws picture.svg: |P| on the unit circle for two polynomials of degree 6 with 3 distinct roots, and the idea of the proof.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import sin, tan, pi, log, exp

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 700" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The largest value of a polynomial with three distinct roots</title>
<desc id="d">Top: the absolute value on the unit circle, as a function of the angle, for two monic polynomials of degree 6 with three
distinct roots on the circle. For (z^3 - 1)^2 all three hills have the height 4, which is 2 to the power 6/3. For roots at 0, 80 and 200
degrees with multiplicities 3, 1 and 2 the hills are lower and higher, and the highest one is above 4. Bottom: the slope function h
for the second polynomial. It falls from plus to minus infinity on each of the three arcs. The parts of the three arcs where h is above
the level t have lengths x1, x2, x3, and their sum is pi minus 2 arctan t, for every choice of points and weights.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.p{stroke:#257de0}.q{stroke:#c2570c}.pf{fill:#257de0}.qf{fill:#c2570c}.line{fill:none;stroke-width:2.5}.lev{stroke:#666;stroke-dasharray:6 5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.p{stroke:#4a9bf0}.q{stroke:#ea7a2f}.pf{fill:#4a9bf0}.qf{fill:#ea7a2f}.lev{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="700"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


X0, X1 = 70, 860
X = lambda deg: X0 + (X1 - X0) * deg / 360
rad = pi / 180
A = [(0, 1 / 3), (120, 1 / 3), (240, 1 / 3)]
B = [(0, 3 / 6), (80, 1 / 6), (200, 2 / 6)]


def size(x, S):
    p = 1.0
    for a, w in S:
        p *= (2 * abs(sin((x - a) * rad / 2))) ** (6 * w)
    return p


def h(x):
    return sum(w / tan((x - a) * rad / 2) for a, w in B)


def curve(pts, cls):
    add(f'<path class="line {cls}" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + '"/>')


BOLD = ' font-size="16" font-weight="600"'
MID = ' text-anchor="middle"'
text(40, 30, "Size of two polynomials of degree 6 with 3 distinct roots, on the unit circle", "ink", BOLD)
top = max(size(x / 4, B) for x in range(1441))
Y = lambda v: 330 - 250 * v / 10
for v in (0, 2, 4, 6, 8):
    add(f'<path class="{"axis" if v == 0 else "lev" if v == 4 else "rule"}" d="M{X0} {Y(v):.1f}H{X1}"/>')
    text(X0 - 10, Y(v) + 5, v, "sub", ' text-anchor="end"')
for d in range(0, 361, 60):
    text(X(d), 350, f"{d}\u00b0", "sub", MID)
curve([(X(x / 2), Y(size(x / 2, A))) for x in range(721)], "p")
curve([(X(x / 2), Y(size(x / 2, B))) for x in range(721)], "q")
text(X0 + 14, Y(4) - 9, "4 = 2^(6/3)", "ink", ' font-weight="600"')
text(X(56), 62, "(z\u00b3 \u2212 1)\u00b2: all three hills have the height 4", "pf", ' font-weight="600"')
text(X(56), 84, f"roots at 0\u00b0, 80\u00b0, 200\u00b0, multiplicities 3, 1, 2: largest value {top:.1f}", "qf", ' font-weight="600"')
add('<path class="rule" d="M40 372H860"/>')

text(40, 402, "The idea of the proof: the slope h for the second polynomial", "ink", BOLD)
V = lambda v: 560 - 34 * v
add(f'<path class="axis" d="M{X0} {V(0)}H{X1}"/>')
t = 0.6
ends = [a for a, _ in B] + [360]
add(f'<path class="lev" d="M{X0} {V(t):.1f}H{X1}"/>')
text(X0 - 10, V(t) + 4, "t", "ink", ' text-anchor="end" font-style="italic"')
text(X0 - 10, V(0) + 5, "0", "sub", ' text-anchor="end"')
total = 0
for k in range(3):
    a, b = ends[k], ends[k + 1]
    curve([(X(x), V(h(x))) for x in (a + (b - a) * i / 1200 for i in range(1, 1200)) if -3.2 <= h(x) <= 3.6], "q")
    lo, hi = a + 1e-9, b - 1e-9
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if h(m) > t else (lo, m)
    total += lo - a
    add(f'<path class="rule" d="M{X(a):.1f} 425V676"/>')
    add(f'<path class="p" stroke-width="7" d="M{X(a):.1f} {V(t):.1f}H{X(lo):.1f}"/>')
    text((X(a) + X(lo)) / 2, V(t) + 20, f"x<tspan font-size=\"10\" dy=\"4\">{k + 1}</tspan>", "pf", MID + ' font-weight="600"')
add(f'<path class="rule" d="M{X(360):.1f} 425V676"/>')
text(X(250), 440, "x\u2081 + x\u2082 + x\u2083 = \u03c0 \u2212 2 arctan t", "pf", ' font-weight="600"')
text(X(250), 462, "for all points and all weights", "sub")
assert abs(total * rad - (pi - 2 * __import__("math").atan(t))) < 1e-6
add("</svg>")
print("\n".join(out))
