"""Figure 1: the extremal numbers zeta_v for n = 5 at rho = 1/2 and at rho = 3/2. Black and white. Standard library only.
Writes extremal.svg (README) and extremal.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys
from fractions import Fraction as Q
from math import sqrt

here = os.path.dirname(os.path.abspath(__file__))
W, H, R, m = 760, 350, 118, 2
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>The best five numbers for radius 1/2 and for radius 3/2</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0185cm,y=-0.0185cm]"]


def line(x, y, a, b):
    svg.append(f'<path d="M{x:.1f},{y:.1f} L{a:.1f},{b:.1f}" stroke="black" stroke-width="0.8"/>')
    tikz.append(rf"\draw[line width=0.4pt] ({x:.1f},{y:.1f}) -- ({a:.1f},{b:.1f});")


def circle(x, y, r, fill, width, dashed=False):
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="black" stroke-width="{width}"' + (' stroke-dasharray="5 4"' if dashed else "") + "/>")
    tikz.append(rf"\draw[line width={width * 0.55:.2f}pt,fill={fill}] ({x:.1f},{y:.1f}) circle[radius={r * 0.0185:.4f}cm];")


def text(x, y, s, tex, anchor="start"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\small{side}] at ({x:.1f},{y:.1f}) {{{tex}}};")


for cx, rho, name in ((180, Q(1, 2), "1/2"), (560, Q(3, 2), "3/2")):
    u = min(Q(1), m * rho / (m + 1))
    a = -u / (2 * m)
    b = sqrt(1 - a * a)
    assert u + 4 * a == 0
    cy = 190
    text(cx, 20, f"ρ = {name}", rf"$\rho={name}$", "middle")
    line(cx - R - 22, cy, cx + R + 22, cy)
    line(cx, cy - R - 22, cx, cy + R + 22)
    svg.append(f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="none" stroke="black" stroke-width="1.4"/>')
    tikz.append(rf"\draw[line width=0.8pt] ({cx},{cy}) circle[radius={R * 0.0185:.4f}cm];")
    for s in (1, -1):
        x, y = cx + R * float(a), cy - s * R * b
        circle(x, y, 9, "white", 1.2)
        circle(x, y, 4.5, "black", 1.0)
        text(x - 16, y - s * 14, "twice", "twice", "end")
    circle(cx + R * float(u), cy, 4.5, "black", 1.0)
    if u < 1:
        text(cx + R * float(u), cy + 20, f"{u}, once", rf"${u}$, once", "middle") if u > Q(1, 2) else text(cx + R * float(u) - 8, cy + 20, f"{u}, once", rf"${u}$, once")
    else:
        text(cx + R + 8, cy + 18, "1, once", "$1$, once")
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, lines in (("extremal.svg", svg), ("extremal.tikz", tikz)):
    path, new = os.path.join(here, name), "\n".join(lines) + "\n"
    if sys.argv[1:] == ["check"]:
        if open(path, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} differs")
    else:
        open(path, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
