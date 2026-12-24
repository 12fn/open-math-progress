"""Draws the figure: the smallest possible ratio (1 - A_k(S))/(1 - e^(-S)) as a function of S, for k = 2, 4, 6.
Standard library only. Writes ratio.svg (README) and ratio.tikz (paper). With the argument "check" it writes nothing and compares."""
import math
import os
import sys
from fractions import Fraction as F

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from kwise import best  # noqa: E402

W, H = 780, 400
BLUE, ORANGE, GREEN, GREY = "#1f5fa8", "#c2571a", "#2b7a4b", "#8a8a8a"
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>The smallest possible ratio of the two probabilities as a function of S, for k = 2, 4 and 6</title>",
       f'<rect width="{W}" height="{H}" fill="white"/>']
NAME = {BLUE: "figblue", ORANGE: "figorange", GREEN: "figgreen", GREY: "figgrey", "black": "black"}
tikz = ["% written by figure/figure.py"] + [rf"\definecolor{{{n}}}{{HTML}}{{{c[1:].upper()}}}" for c, n in NAME.items() if c != "black"]
tikz.append(r"\begin{tikzpicture}[x=0.0190cm,y=-0.0190cm]")


def line(pts, colour="black", width=1.0, dash=False):
    svg.append('<polyline points="' + " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
               + f'" fill="none" stroke="{colour}" stroke-width="{width}"' + (' stroke-dasharray="5 5"' if dash else "") + "/>")
    tikz.append(rf"\draw[{NAME[colour]},line width={width * 0.55:.2f}pt{',dashed' if dash else ''}] "
                + " -- ".join(f"({x:.2f},{y:.2f})" for x, y in pts) + ";")


def dot(x, y, r, colour):
    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{colour}"/>')
    tikz.append(rf"\fill[{NAME[colour]}] ({x:.2f},{y:.2f}) circle[radius={r * 0.54:.2f}pt];")


def text(x, y, s, tex, anchor="middle", colour="black", size=15):
    svg.append(f'<text x="{x:.2f}" y="{y + 5:.2f}" font-size="{size}" text-anchor="{anchor}" fill="{colour}">{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[font=\small,text={NAME[colour]},inner sep=0pt{where}] at ({x:.2f},{y:.2f}) {{{tex}}};")


def it(s):
    return f'<tspan font-style="italic">{s}</tspan>'


def sub(s, i):
    return f'{it(s)}<tspan font-size="11" dy="4">{i}</tspan><tspan dy="-4">&#8203;</tspan>'


X0, X1, Y0, Y1, SMAX, LOW = 70, 750, 335, 25, 7, 0.73


def at(S, r):
    return X0 + float(S) / SMAX * (X1 - X0), Y0 + (r - LOW) / (1 - LOW) * (Y1 - Y0)


for i in range(6):
    r = 0.75 + 0.05 * i
    x, y = at(0, r)
    line([(x - 5, y), (x, y)])
    text(x - 9, y, f"{r:.2f}", f"${r:.2f}$", "end", size=13)
for S in range(SMAX + 1):
    x, y = at(S, LOW)
    line([(x, y), (x, y + 5)])
    text(x, y + 17, str(S), f"${S}$", size=13)
line([at(0, 1), at(SMAX, 1)], GREY, 1.0, True)
line([(X0, Y1), (X0, Y0), (X1, Y0)])
special = {2: [], 4: [F("2.650629"), F("3.444240")], 6: [F("3.117135"), F("4.099990"), F("4.811100")]}
curve = {}
for k, colour in ((2, ORANGE), (4, BLUE), (6, GREEN)):
    pairs, rows = None, [at(0, 1)]
    for S in sorted([F(i, 25) for i in range(1, 25 * SMAX + 1)] + special[k]):
        pairs, w = best(k, S, pairs)
        curve[k, S] = (1 - float(w[0])) / (1 - math.exp(-S))
        rows.append(at(S, curve[k, S]))
    line(rows, colour, 2.2)
for k, S, colour in ((2, F(2), ORANGE), (4, F(2), BLUE), (6, F("3.117135"), GREEN)):
    dot(*at(S, curve[k, S]), 4.5, colour)
x, y = at(2, curve[2, F(2)])
text(x, y + 19, f"minimum {sub('c', 2)} = 0.7710", "minimum $c_2=0.7710$", colour=ORANGE)
x, y = at(2, curve[4, F(2)])
text(x, y + 19, f"minimum {sub('c', 4)} = 0.9252", "minimum $c_4=0.9252$", colour=BLUE)
x, y = at(F("3.117135"), curve[6, F("3.117135")])
text(x + 14, y + 17, f"minimum {sub('c', 6)} = 0.9735", "minimum $c_6=0.9735$", colour=GREEN)
for k, S, dy, colour in ((2, F(6), 19, ORANGE), (4, F(6), 19, BLUE)):
    x, y = at(S, curve[k, S])
    text(x + 20, y + dy, f"{it('k')} = {k}", f"$k={k}$", "start", colour)
x, y = at(F(5), curve[6, F(5)])
text(x + 8, y + 15, f"{it('k')} = 6", "$k=6$", "start", GREEN)
text((X0 + X1) / 2, 375, f"{it('S')}, the expected number of events", "$S$, the expected number of events")

svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, body in (("ratio.svg", svg), ("ratio.tikz", tikz)):
    path, body = os.path.join(here, name), "\n".join(body) + "\n"
    if sys.argv[1:] == ["check"]:
        if open(path, encoding="utf-8").read() != body:
            sys.exit(name + " differs")
    else:
        with open(path, "w", encoding="utf-8") as f:
            f.write(body)
