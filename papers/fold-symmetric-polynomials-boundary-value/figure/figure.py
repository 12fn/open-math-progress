"""Draws the figure of the paper, black and white: the image of the unit circle under F for T = 3, N = 3, with the circle
that it touches. Standard library only. Writes image.svg (README) and image.tikz (paper). With the argument "check" it
writes nothing and compares."""
import os
import sys
from math import cos, pi, sin

T, N = 3, 3
M = T * N + 2


def coefficient(s):
    """Formulas (4) and (5) of the paper"""
    p, n, t = 1.0, T * s + 1, pi / M
    for k in range(1, s + 1):
        p *= sin((N - k + 1) * T * t) / sin(k * T * t)
    return p * ((1 - n / M) * cos(n * t) / cos(t) + sin(n * t) / (M * sin(t)))


A = [coefficient(s) for s in range(N)]


def F(t):
    return (sum(a * cos((T * s + 1) * t) for s, a in enumerate(A)), sum(a * sin((T * s + 1) * t) for s, a in enumerate(A)))


S = sum((-1) ** s * a for s, a in enumerate(A))
LIMIT = 4 ** (-1 / T)
W, H = 760, 380
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>The image of the unit circle for T = 3, N = 3, and the circle of radius 0.6903 inside it</title>",
       f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0185cm,y=-0.0185cm]"]


def path(points, width, dash=False, grey=0):
    c = "#%02x%02x%02x" % ((round(255 * grey),) * 3)
    d = ' stroke-dasharray="6 4"' if dash else ""
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points)
               + f'" fill="none" stroke="{c}" stroke-width="{width}" stroke-linejoin="round"{d}/>')
    t = f"line width={width * 0.5:.2f}pt,line join=round,draw=black!{round(100 * (1 - grey))}"
    t += ",dash pattern=on 3pt off 2pt" if dash else ""
    tikz.append(rf"\draw[{t}] " + "\n -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def dot(p):
    svg.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="4.5"/>')
    tikz.append(rf"\fill ({p[0]:.1f},{p[1]:.1f}) circle[radius=4.5];")


def text(x, y, s, tex, anchor="middle"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[font=\small,inner sep=0pt{where}] at ({x:.1f},{y:.1f}) {{{tex}}};")


def circle(r, lo=0.0, hi=2 * pi, n=180):
    return [(r * cos(lo + (hi - lo) * k / n), r * sin(lo + (hi - lo) * k / n)) for k in range(n + 1)]


# left: the whole image
def left(p):
    return 175 + 112 * p[0], 185 - 112 * p[1]


path([left((-1.4, 0)), left((1.65, 0))], 0.8, grey=0.6)
path([left((0, -1.5)), left((0, 1.5))], 0.8, grey=0.6)
path([left(F(2 * pi * k / 360)) for k in range(361)], 2.6)
path([left(p) for p in circle(S)], 1.4)
path([left(p) for p in circle(LIMIT)], 1.2, dash=True)
for k in (1, 3, 5):
    dot(left((S * cos(k * pi / 3), S * sin(k * pi / 3))))
text(*left((1.56, -0.13)), "1.50", "$1.50$", "start")

# right: the part around the point -S, enlarged
X0, X1, Y = -0.8, -0.6, 0.1


def right(p):
    return 420 + 1630 * (p[0] - X0), 185 - 1630 * p[1]


def inside(points):
    return [right(p) for p in points if X0 <= p[0] <= X1 and abs(p[1]) <= Y]


frame = [(X0, Y), (X1, Y), (X1, -Y), (X0, -Y), (X0, Y)]
path([left(p) for p in frame], 0.8)
path([right(p) for p in frame], 0.8)
half = [F(pi * k / 2400) for k in range(2401)]
path(inside(half + [(x, -y) for x, y in reversed(half)]), 2.6)
path(inside(circle(S, pi - 0.3, pi + 0.3, 200)), 1.4)
path(inside(circle(LIMIT, pi - 0.3, pi + 0.3, 200)), 1.2, dash=True)
dot(right((-S, 0)))
text(*right((-S - 0.008, -0.07)), "radius 0.6903", "radius $0.6903$", "end")
text(*right((-LIMIT - 0.003, 0.07)), "0.6300", "$0.6300$", "end")

here = os.path.dirname(os.path.abspath(__file__))
for name, new in (("image.svg", "\n".join(svg + ["</svg>"]) + "\n"), ("image.tikz", "\n".join(tikz + [r"\end{tikzpicture}"]) + "\n")):
    file = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(file) or open(file, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        open(file, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
