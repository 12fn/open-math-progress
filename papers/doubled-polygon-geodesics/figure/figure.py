"""Draws the figure: the doubled pentagon with the over-under curve (left) and with a longer closed geodesic (right).
Standard library only. Writes image.svg (README) and image.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys
from math import atan2, cos, pi, sin, tan

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(here), "check"))
from geo import Doubled  # noqa: E402

BLUE, RED, GOLD, BLACK = "#1f5fa8", "#b5361c", "#f3dfa6", "#000000"
W, HEIGHT, R = 760, 402, 158
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Two closed geodesics on the doubled regular pentagon</title>", f'<rect width="{W}" height="{HEIGHT}" fill="white"/>']
tikz = ["% written by figure/figure.py"] + [rf"\definecolor{{c{c[1:]}}}{{HTML}}{{{c[1:].upper()}}}" for c in (BLUE, RED, GOLD, BLACK, "#ffffff")]
tikz.append(r"\begin{tikzpicture}[x=0.0195cm,y=-0.0195cm]")


def path(points, color, width, dash=False, fill=None, close=False):
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + ("Z" if close else "") + f'" fill="{fill or "none"}" '
               + (f'stroke="{color}" stroke-width="{width}" stroke-linejoin="round"' if width else "")
               + (' stroke-dasharray="7 5"' if dash else "") + "/>")
    draw = [f"draw=c{color[1:]},line width={width * 0.42:.2f}pt,line join=round"] if width else []
    draw += [f"fill=c{fill[1:]}"] if fill else []
    draw += ["dash pattern=on 3.2pt off 2.3pt"] if dash else []
    tikz.append(rf"\path[{','.join(draw)}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + (" -- cycle;" if close else ";"))


def dot(p):
    svg.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="4.5"/>')
    tikz.append(rf"\fill ({p[0]:.1f},{p[1]:.1f}) circle[radius=4.5];")


def text(x, y, s, tex):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="16" text-anchor="middle">{s}</text>')
    tikz.append(rf"\node[font=\small,inner sep=0pt] at ({x:.1f},{y:.1f}) {{{tex}}};")


def panel(cx, g, away, caption, tex, labels):
    """away: distance by which the two faces are drawn apart; labels: offsets of the letters V, A, B"""
    X, cy = g.X, 194

    m = g.gap / tan(pi / X.n)
    ends = [g.at(g.foot - m), g.at(g.foot + m)]
    # the vertex and the triangle V A B: V is the vertex around which the turn by half its angle exchanges A and B
    f, foot = g.at(g.foot)
    vertex = min(X.vertex, key=lambda v: abs((v[0] - foot[0]) ** 2 + (v[1] - foot[1]) ** 2 - g.gap ** 2))
    axis = atan2(vertex[1], vertex[0])

    def at(p, f=None, u=None):
        c, z = cos(pi / 2 - axis), sin(pi / 2 - axis)                     # turned so that V is at the top
        p = (c * p[0] - z * p[1], z * p[0] + c * p[1])
        u = u and (c * u[0] - z * u[1], z * u[0] + c * u[1])
        s = 0 if f is None else away * (1 - 2 * f)
        nx, ny = (0, 0) if u is None else (-u[1], u[0])
        if p[0] * nx + p[1] * ny < 0:
            nx, ny = -nx, -ny
        return cx + R * p[0] + s * nx, cy - R * p[1] - s * ny
    path([at(v) for v in X.vertex], BLACK, 0, fill="#ffffff", close=True)
    arc = sorted({g.foot - m, g.foot + m} | {b + z * g.length for _, b, *_ in g.pieces for z in (-1, 0, 1) if abs(b + z * g.length - g.foot) < m})

    def turned(p):
        c = 2 * (p[0] * cos(axis) + p[1] * sin(axis))
        return c * cos(axis) - p[0], c * sin(axis) - p[1]
    pairs = list(zip(arc, arc[1:]))
    for s, t in pairs:                                                    # wide band under the arc A B and under the turned arc
        e = 1e-7
        p, q = g.at(s + e)[1], g.at(t - e)[1]
        path([at(p), at(q)], GOLD, 11)
        path([at(turned(p)), at(turned(q))], GOLD, 11)
    path([at(v) for v in X.vertex], BLACK, 2.2, close=True)
    for a, b, face, p, u in g.pieces:
        q = (p[0] + (b - a) * u[0], p[1] + (b - a) * u[1])
        path([at(p, face, u), at(q, face, u)], RED if face else BLUE, 2.4, dash=bool(face))
    for name, p, (dx, dy) in zip("VAB", (vertex, ends[0][1], ends[1][1]), labels):
        dot(at(p))
        x, y = at(p)
        text(x + dx, y + dy, name, f"${name}$")
    text(cx, 354, caption[0], tex[0])
    text(cx, 378, caption[1], tex[1])


X = Doubled(5)
unit = lambda p, q: tuple((b - a) / (((q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2) ** 0.5) for a, b in zip(p, q))  # noqa: E731
a, b = X.middle[2], X.middle[3]
over = X.trace(((a[0] + b[0]) / 2 + 0.0 * b[0], (a[1] + b[1]) / 2), unit(a, b))
assert over.period == 10 and over.index() == 10
PERIOD, INDEX = 10, 34
found = {}
for angle in X.directions(8):
    for i in range(12):
        p = (0.61 * cos(1 + 2.4 * i) * (i + 1) / 13, 0.61 * sin(1 + 2.4 * i) * (i + 1) / 13)
        g = X.trace(p, (cos(angle), sin(angle)))
        if g:
            s = (g.left[0] - g.right[0]) / 2
            p = (p[0] - s * sin(angle), p[1] + s * cos(angle))
            g = X.trace(p, (cos(angle), sin(angle))) if X.inside(p) else None
            if g and g.period == PERIOD:
                found.setdefault(round(angle, 4), g)
longer = found[min(k for k, g in found.items() if g.index() == INDEX)]
assert longer.period == PERIOD and longer.index() == INDEX
panel(190, over, 3.0, ("over-under curve: 10 segments,", "every piece of length L/10 is shortest"),
      (r"over-under curve: 10 segments,", r"every piece of length $L/10$ is shortest"), ((0, -17), (18, -8), (-18, -8)))
panel(570, longer, 0.0, ("a longer closed geodesic: 10 segments,", "here one has to go down to L/34"),
      (r"a longer closed geodesic: 10 segments,", r"here one has to go down to $L/34$"), ((0, -17), (-18, -8), (18, -8)))

for name, new in (("image.svg", "\n".join(svg + ["</svg>"]) + "\n"), ("image.tikz", "\n".join(tikz + [r"\end{tikzpicture}"]) + "\n")):
    file = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(file) or open(file, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        with open(file, "w", encoding="utf-8") as out:
            out.write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
