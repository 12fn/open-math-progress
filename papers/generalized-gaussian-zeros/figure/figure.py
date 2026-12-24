"""Draws the figure of the paper, black and white: phi_3 and phi_4, each multiplied by a positive function that removes the
decay and does not change the zeros. Standard library only. Writes image.svg (README) and image.tikz (paper).
With the argument "check" it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(here), "check"))
from hp import D, dec, Fraction, gamma, phi, zero

W, HEIGHT = 760, 300
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Characteristic functions for p = 3 (three positive zeros) and p = 4 (infinitely many), rescaled</title>",
       f'<rect width="{W}" height="{HEIGHT}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0205cm,y=-0.0205cm]"]


def path(points, width, dash=False, grey=0.0):
    c = "#%02x%02x%02x" % ((round(255 * grey),) * 3)
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points)
               + f'" fill="none" stroke="{c}" stroke-width="{width}" stroke-linejoin="round"'
               + (' stroke-dasharray="6 4"' if dash else "") + "/>")
    tikz.append(rf"\draw[line width={width * 0.5:.2f}pt,line join=round,draw=black!{round(100 * (1 - grey))}"
                + (",dash pattern=on 3pt off 2pt" if dash else "") + "] "
                + "\n -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def dot(x, y):
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3"/>')
    tikz.append(rf"\fill ({x:.1f},{y:.1f}) circle[radius=3];")


def text(x, y, s, tex, anchor="middle"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[font=\small,inner sep=0pt{where}] at ({x:.1f},{y:.1f}) {{{tex}}};")


def panel(left, f, zeros, scale, title, tex, limit=None):
    """t from 0 to 16; the zero line is at height 150"""
    def at(t, v):
        return left + 20 * float(t), 150 - scale * float(v)
    path([at(0, 0), at(D("16.6"), 0)], 0.8, grey=0.5)
    path([(left, 45), (left, 260)], 0.8, grey=0.5)
    for t in (5, 10, 15):
        path([(left + 20 * t, 147), (left + 20 * t, 153)], 0.8, grey=0.5)
        text(left + 20 * t, 275, str(t), f"${t}$")
    if limit is not None:
        path([at(8, limit), at(D("16.4"), limit)], 1.2, dash=True)
    path([at(D(n) / 16, f(D(n) / 16)) for n in range(0, 16 * 16 + 5)], 2.2)
    for z in zeros:
        dot(*at(z, 0))
    text(left + 170, 22, title, tex)


third, quarter = Fraction(1, 3), D(1) / 4
c3 = 1 / (2 * D(2) ** dec(third) * gamma(1 + third))
z3 = [zero(3, D(a), D(b)) for a, b in (("2.5", "3.5"), ("5.5", "6.25"), ("6.25", 7))]
z4 = [zero(4, D(a), D(a) + 1) for a in (2, 5, 8, 10, 12, 14)] + [zero(4, D("15.5"), D("16.4"))]
growth = D(3) / 8 / D(2) ** dec(third)                              # sin(theta)/rho * lambda^rho
panel(30, lambda t: phi(3, t)[0] * (1 + t ** 4), z3, 9,
      "p = 3: three positive zeros", "$p=3$: three positive zeros", -6 * c3)
panel(405, lambda t: phi(4, t)[0] * (1 + t) ** dec(third) * (growth * t ** dec(Fraction(4, 3))).exp(), z4, 42,
      "p = 4: infinitely many zeros", "$p=4$: infinitely many zeros")

for name, new in (("image.svg", "\n".join(svg + ["</svg>"]) + "\n"), ("image.tikz", "\n".join(tikz + [r"\end{tikzpicture}"]) + "\n")):
    file = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(file) or open(file, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        open(file, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
