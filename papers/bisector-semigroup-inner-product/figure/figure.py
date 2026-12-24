"""Figure 1: the points closer to a than to 0 in the plane, for the Euclidean norm and for the norm (x^4+y^4)^(1/4). Black, white and grey.
Standard library only. Writes bisector.svg (README) and bisector.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
W, H, U = 760, 330, 62                  # size of the picture and length of the unit, in pixels
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>The points closer to a than to 0, for two norms in the plane</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.016cm,y=-0.016cm]"]


def path(points, width, fill=None, dashed=False):
    d = " L".join(f"{x:.1f},{y:.1f}" for x, y in points)
    style = f'fill="{fill}" stroke="none"' if fill else f'fill="none" stroke="black" stroke-width="{width}"' + (' stroke-dasharray="4 3"' if dashed else "")
    svg.append(f'<path d="M{d}" {style}/>')
    t = " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points)
    tikz.append(rf"\fill[black!14] {t} -- cycle;" if fill else rf"\draw[line width={width * 0.55:.2f}pt{',densely dashed' if dashed else ''}] {t};")


def dot(p, s, tex, dx, dy, anchor):
    x, y = p
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="black"/>')
    tikz.append(rf"\fill ({x:.1f},{y:.1f}) circle[radius=0.066cm];")
    text(x + dx, y + dy, s, tex, anchor)


def text(x, y, s, tex, anchor="start"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\small{side}] at ({x:.1f},{y:.1f}) {{{tex}}};")


a = (0.75, 1.5)
euclid = lambda x, y: x * x + y * y
four = lambda x, y: x * x * x * x + y * y * y * y
gap = lambda n, x, y: n(x, y) - n(x - a[0], y - a[1])      # >= 0 exactly if (x, y) is in S_a


def bisector(n, s):
    """The point s*e + m*a of M_a, with e = (1, 0). There is exactly one."""
    lo, hi = -20.0, 20.0
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if gap(n, s + m * a[0], m * a[1]) >= 0 else (m, hi)
    return s + hi * a[0], hi * a[1]


for cx, n, name, tex in ((200, euclid, "Euclidean norm", "Euclidean norm"), (570, four, "norm ⁴√(x⁴ + y⁴)", r"norm $(x_1^4+x_2^4)^{1/4}$")):
    cy = 250
    left, right, top = cx - 160, cx + 160, 36
    P = lambda p: (cx + U * p[0], cy - U * p[1])
    curve = [bisector(n, k / 20) for k in range(-90, 91)]
    at = lambda p, q, v: (v, p[1] + (q[1] - p[1]) * (v - p[0]) / (q[0] - p[0]))      # where the line pq has the abscissa v
    points = [P(q) for q in curve]
    seen = [q for q in points if left < q[0] < right]
    i, j = points.index(seen[0]), points.index(seen[-1])
    ends = [at(points[i - 1], points[i], left), at(points[j], points[j + 1], right)]
    assert all(p[0] < q[0] for p, q in zip(points, points[1:])) and all(top < q[1] < H for q in seen)
    path([ends[0]] + seen + [ends[1], (right, top), (left, top)], 0, fill="#dcdcdc")
    path([ends[0]] + seen + [ends[1]], 2.2)
    ball = [(1.0, k / 24) for k in range(-24, 24)] + [(-k / 24, 1.0) for k in range(-24, 24)] + [(-1.0, -k / 24) for k in range(-24, 24)] + [(k / 24, -1.0) for k in range(-24, 25)]
    power = 0.5 if n is euclid else 0.25
    path([P((x / n(x, y) ** power, y / n(x, y) ** power)) for x, y in ball], 0.9, dashed=True)
    x, y = bisector(n, -1.65), bisector(n, 1.3)
    z = (x[0] + y[0], x[1] + y[1])
    assert abs(gap(n, *x)) < 1e-9 and abs(gap(n, *y)) < 1e-9 and gap(n, *z) > 0.5
    path([P(x), P(z), P(y)], 0.9)
    path([P(x), P((0, 0)), P(y)], 0.9)
    dot(P((0, 0)), "0", "$0$", 0, 17, "middle")
    dot(P(a), "a", "$a$", 9, 0, "start")
    dot(P(x), "x", "$x$", -9, 13, "middle")
    dot(P(y), "y", "$y$", -3, 17, "middle")
    dot(P(z), "x + y", "$x+y$", -14, -13, "middle")
    text(cx, 14, name, tex, "middle")
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, lines in (("bisector.svg", svg), ("bisector.tikz", tikz)):
    file, new = os.path.join(here, name), "\n".join(lines) + "\n"
    if sys.argv[1:] == ["check"]:
        if open(file, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} differs")
    else:
        open(file, "w", encoding="utf-8").write(new)
if sys.argv[1:] == ["check"]:
    print("figure: output matches")
