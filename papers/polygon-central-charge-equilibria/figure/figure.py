"""Draws the two figures, in black, white and grey, with the standard library only.
balance.svg (README) and balance.tikz (paper): the equilibria of the square with beta = 1 for four central charges.
profile.tikz (paper): the function Q on a side ray and on a corner ray of the octagon with beta = 1/2."""
import os
from math import cos, cosh, exp, log, pi, sin, sinh, sqrt

here = os.path.dirname(os.path.abspath(__file__))


def Q(n, b, t, theta):
    "The function Q of the paper at the radius exp(t). A central charge q gives an equilibrium where Q = q"
    g = [2 * cosh(t) - 2 * cos(theta - 2 * pi * j / n) for j in range(n)]
    w, wt = sum(x**-b for x in g), -2 * b * sinh(t) * sum(x ** (-b - 1) for x in g)
    return exp(b * t) * (wt - b * w) / (2 * b)


def bisect(f, lo, hi):
    up = f(hi) > f(lo)
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if (f(m) > 0) == up else (m, hi)
    return (lo + hi) / 2


def equilibria(n, b, q, turn):
    """(radius, angle, kind) on one corner ray and one side ray: every sign change of Q - q on a fine grid.
    Where Q increases along a side ray the point is a minimum. Everywhere else it is a saddle"""
    out = []
    grid = [-5 + 0.0101 * k for k in range(991)]      # the grid does not meet t = 0, the corner
    for theta in (0, pi / n):
        for x, y in zip(grid, grid[1:]):
            if theta == 0 and x < 0 < y:
                continue
            f = lambda t: Q(n, b, t, theta) - q
            if (f(x) > 0) != (f(y) > 0):
                kind = "minimum" if theta and f(y) > f(x) else "saddle"
                out.append((exp(bisect(f, x, y)), theta, kind))
    return [(r * cos(a + turn + 2 * pi * j / n), r * sin(a + turn + 2 * pi * j / n), k) for r, a, k in out for j in range(n)]


# four central charges for the square
CASES = ((0.2, "q = 0.2", 1.3), (0.06, "q = 0.06", 1.3), (-2, "q = \u22122", 1.3), (-5, "q = \u22125", 3.7))
P, H = 330, 356
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {2 * P} {2 * H + 40}" width="{2 * P}" height="{2 * H + 40}" font-family="Helvetica,Arial,sans-serif" font-size="15" fill="black">',
       "<title>Balance points for four unit charges at the corners of a square and a charge q at the centre</title>",
       f'<rect width="{2 * P}" height="{2 * H + 40}" fill="white"/>']
tikz = []


def svg_mark(kind, x, y):
    if kind == "minimum":
        return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6" fill="white" stroke="black" stroke-width="2"/>'
    if kind == "saddle":
        return f'<path d="M{x - 6:.1f},{y - 6:.1f} l12,12 m0,-12 l-12,12" stroke="black" stroke-width="2.4" fill="none"/>'
    return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6.5" fill="{"black" if kind == "charge" else "#999"}" stroke="black"/>'


def tikz_mark(kind, x, y):
    if kind == "minimum":
        return rf"\draw[thick,fill=white] ({x:.3f},{y:.3f}) circle (0.075);"
    if kind == "saddle":
        return rf"\draw[very thick] ({x - .075:.3f},{y - .075:.3f}) -- ({x + .075:.3f},{y + .075:.3f}) ({x - .075:.3f},{y + .075:.3f}) -- ({x + .075:.3f},{y - .075:.3f});"
    return rf"\draw[fill={'black' if kind == 'charge' else 'gray!60'}] ({x:.3f},{y:.3f}) circle (0.08);"


for i, (q, name, size) in enumerate(CASES):
    points = equilibria(4, 1, q, 0)
    minima = sum(k == "minimum" for _, _, k in points)
    saddles = len(points) - minima
    text = f"{saddles} saddles" + (f", {minima} minima" if minima else "")
    marks = [(cos(j * pi / 2), sin(j * pi / 2), "charge") for j in range(4)] + [(0, 0, "centre")] + points
    ox, oy, s = P * (i % 2) + P / 2, H * (i // 2) + 34 + 155, 145 / size
    svg.append(f'<rect x="{ox - 155}" y="{oy - 155}" width="310" height="310" fill="none" stroke="#bbb"/>')
    svg.append(f'<text x="{ox}" y="{oy - 163}" text-anchor="middle"><tspan font-weight="bold">{name}</tspan>: {text}</text>')
    svg.append('<path d="M' + " L".join(f"{ox + s * x:.1f},{oy - s * y:.1f}" for x, y, k in marks[:4]) + ' Z" fill="none" stroke="#888" stroke-dasharray="4 3"/>')
    svg += [svg_mark(k, ox + s * x, oy - s * y) for x, y, k in marks]
    ox, s = 3.75 * i, 1.6 / size
    tikz.append(rf"\draw[gray!60] ({ox - 1.75:.2f},-1.75) rectangle ({ox + 1.75:.2f},1.75);")
    tikz.append(rf"\node[above] at ({ox:.2f},1.78) {{\small $q={q:g}$}};")
    tikz.append(rf"\node[below] at ({ox:.2f},-1.78) {{\small {text}}};")
    tikz.append(r"\draw[gray,dashed] " + " -- ".join(f"({ox + s * x:.3f},{s * y:.3f})" for x, y, k in marks[:4]) + " -- cycle;")
    tikz += [tikz_mark(k, ox + s * x, s * y) for x, y, k in marks]
y = 2 * H + 20
for x, k, word in ((40, "charge", "unit charge"), (170, "centre", "charge q"), (290, "saddle", "saddle"), (390, "minimum", "minimum of the potential")):
    svg += [svg_mark(k, x, y), f'<text x="{x + 14}" y="{y + 5}">{word}</text>']
with open(os.path.join(here, "balance.svg"), "w", encoding="utf-8") as out:
    out.write("\n".join(svg + ["</svg>"]) + "\n")
with open(os.path.join(here, "balance.tikz"), "w", encoding="utf-8") as out:
    out.write("\n".join(tikz) + "\n")

# the function Q for the octagon with beta = 1/2
n, b = 8, 0.5
slope = lambda t: Q(n, b, t + 1e-6, pi / n) - Q(n, b, t - 1e-6, pi / n)
tc = bisect(slope, -1.5, -0.05)
top, bottom = Q(n, b, tc, pi / n), Q(n, b, -tc, pi / n)
sx, sy, X = 2.6, 0.22, 2.4
out = [rf"\draw[->] ({-X * sx:.2f},0) -- ({X * sx + .3:.2f},0) node[right] {{$\log r$}};",
       rf"\draw[->] ({-X * sx:.2f},{-16 * sy:.2f}) -- ({-X * sx:.2f},{6.2 * sy:.2f}) node[above] {{$q$}};",
       rf"\draw[gray] (0,{-16 * sy:.2f}) -- (0,{6 * sy:.2f});",
       rf"\node[above] at (0,{6 * sy:.2f}) {{\small $r=1$}};"]
for value, name in ((top, "q_+"), (0, "0"), (-n, "-n"), (bottom, "-q_-")):
    out.append(rf"\node[left] at ({-X * sx:.2f},{value * sy:.3f}) {{\small ${name}$}};")
    if value:
        out.append(rf"\draw[gray,densely dotted] ({-X * sx:.2f},{value * sy:.3f}) -- ({X * sx:.2f},{value * sy:.3f});")
for t, value, name, place in ((tc, top, r"\log r_c", "below left"), (-tc, bottom, r"-\log r_c", "below right")):
    out.append(rf"\draw[gray,densely dotted] ({t * sx:.3f},{value * sy:.3f}) -- ({t * sx:.3f},0) node[{place},black] {{\small ${name}$}};")
curve = lambda theta, ts: " -- ".join(f"({t * sx:.3f},{Q(n, b, t, theta) * sy:.3f})" for t in ts)
out.append(rf"\draw[very thick] {curve(pi / n, [-X + X * k / 60 for k in range(121)])};")
corner = [-X + X * k / 200 for k in range(401) if k != 200]
for part in ([t for t in corner if t < 0 and Q(n, b, t, 0) < 6], [t for t in corner if t > 0 and Q(n, b, t, 0) > -16]):
    out.append(rf"\draw[thick,dashed] {curve(0, part)};")
with open(os.path.join(here, "profile.tikz"), "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("octagon, beta = 1/2: r_c = %.4f, q+ = %.4f, q- = %.4f" % (exp(tc), top, -bottom))
