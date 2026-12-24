"""Draws the figure of the paper. Left: the star of the example, masses 1, 1, -2. Right: the constant for metric spaces.
Standard library only. Writes constant.svg (README) and constant.tikz (paper). With the argument "check" it writes nothing
and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from constants import constant_metric, kappa  # noqa: E402

W, H = 780, 330
BLUE, ORANGE, GREY = "#1f5fa8", "#c2571a", "#777777"
PSTAR = 0.617339377
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Left: a star with arms 1, 1, 10 and masses 1, 1, -2. Right: the constant for metric spaces as a function of p</title>",
       f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py"] + [rf"\definecolor{{fig{n}}}{{HTML}}{{{c[1:].upper()}}}"
                                            for n, c in (("blue", BLUE), ("orange", ORANGE), ("grey", GREY))]
tikz.append(r"\begin{tikzpicture}[x=0.0208cm,y=-0.0208cm]")
NAME = {BLUE: "figblue", ORANGE: "figorange", GREY: "figgrey", "black": "black"}


def line(pts, colour="black", width=1.0, dash=False):
    svg.append('<polyline points="' + " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
               + f'" fill="none" stroke="{colour}" stroke-width="{width}"' + (' stroke-dasharray="6 5"' if dash else "") + "/>")
    tikz.append(rf"\draw[{NAME[colour]},line width={width * 0.55:.2f}pt{',dashed' if dash else ''}] "
                + " -- ".join(f"({x:.2f},{y:.2f})" for x, y in pts) + ";")


def dot(x, y, r, colour="black", hollow=False):
    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{"white" if hollow else colour}" stroke="{colour}" stroke-width="1.6"/>')
    tikz.append(rf"\draw[{NAME[colour]},fill={'white' if hollow else NAME[colour]},line width=0.8pt] ({x:.2f},{y:.2f}) circle[radius={r * 0.59:.2f}pt];")


def text(x, y, s, tex, anchor="middle", colour="black", size=15):
    svg.append(f'<text x="{x:.2f}" y="{y + 5:.2f}" font-size="{size}" text-anchor="{anchor}" fill="{colour}">{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[font=\small,text={NAME[colour]},inner sep=0pt{where}] at ({x:.2f},{y:.2f}) {{{tex}}};")


def it(s):
    return f'<tspan font-style="italic">{s}</tspan>'


# left: the star
z, x1, x2, x3 = (92, 150), (48, 106), (48, 194), (300, 150)
for e in (x1, x2, x3):
    line([z, e], BLUE, 2.2)
line([x1, x3], GREY, 1.0, True)
line([x2, x3], GREY, 1.0, True)
line([x1, x2], GREY, 1.0, True)
for e in (x1, x2, x3):
    dot(*e, 5)
dot(*z, 5, BLUE, True)
text(92, 170, it("z"), "$z$", colour=BLUE)
text(48, 84, "mass 1", "mass $1$")
text(48, 218, "mass 1", "mass $1$")
text(300, 126, "mass −2", "mass $-2$")
text(60, 134, "1", "$1$", colour=BLUE)
text(60, 167, "1", "$1$", colour=BLUE)
text(150, 139, "10", "$10$", colour=BLUE)
text(190, 105, "11", "$11$", colour=GREY)
text(190, 196, "11", "$11$", colour=GREY)
text(34, 150, "2", "$2$", colour=GREY)
text(170, 262, "a star with junction " + it("z"), "a star with junction $z$")

# right: the curve
X0, X1, Y0, Y1 = 420, 750, 262, 40                    # the frame
P0, P1, C0, C1 = 0.5, 1.0, 0.90, 1.07


def at(p, c):
    return X0 + (p - P0) / (P1 - P0) * (X1 - X0), Y0 + (c - C0) / (C1 - C0) * (Y1 - Y0)


for c in (0.90, 0.95, 1.00, 1.05):
    x, y = at(P0, c)
    line([(x - 5, y), (x, y)])
    text(x - 9, y, f"{c:.2f}", f"${c:.2f}$", "end", size=13)
for k in range(5, 11):
    x, y = at(k / 10, C0)
    line([(x, y), (x, y + 5)])
    text(x, y + 17, f"{k / 10:.1f}", f"${k / 10:.1f}$", size=13)
line([(X0, Y1), (X0, Y0), (X1, Y0)])
low = [k / 1000 for k in range(500, 618) if kappa(k / 1000) ** (1000 / k) >= C0]
line([at(p, kappa(p) ** (1 / p)) for p in low] + [at(PSTAR, 1)], ORANGE, 1.6, True)
line([at(P0, 1), at(PSTAR, 1)] + [at(k / 1000, constant_metric(k / 1000)) for k in range(620, 1000, 5)] + [at(0.9995, constant_metric(0.9995)), at(1, 1)],
     BLUE, 2.4)
dot(*at(PSTAR, 1), 4, BLUE)
x, y = at(PSTAR, 1)
text(x + 9, y + 14, it("p") + "* = 0.61734", "$p^*=0.61734$", "start")
text(*at(0.68, 1.057), "constant", "constant", colour=BLUE)
text(*at(0.605, 0.945), "bound of Cúth and Raunig", r"bound of C\'uth and Raunig", "start", ORANGE, 14)
text((X0 + X1) / 2, 300, "exponent " + it("p"), "exponent $p$")

svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, rows in (("constant.svg", svg), ("constant.tikz", tikz)):
    path, body = os.path.join(here, name), "\n".join(rows) + "\n"
    if sys.argv[1:] == ["check"]:
        if open(path, encoding="utf-8").read() != body:
            sys.exit(name + " differs")
    else:
        with open(path, "w", encoding="utf-8") as f:
            f.write(body)
