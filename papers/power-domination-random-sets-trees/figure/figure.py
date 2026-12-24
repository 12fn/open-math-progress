"""Draws the figure of the paper. Left: a good and a bad choice of sensors in the binary tree with 7 vertices. Right: exact share
of the sets that observe the binary tree with 2047 vertices, and the formula. Standard library only. Writes figure.svg (README)
and figure.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys
from math import comb

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from power_trees import counts, law, neighbours, observed  # noqa: E402

W, H = 760, 372
BLUE, ORANGE, INK, GREY = "#257de0", "#f47230", "#191919", "#666666"
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       f'font-family="Helvetica,Arial,sans-serif" fill="{INK}">',
       "<title>Two choices of sensors in a tree with 7 vertices, and the share of working sets in the tree with 2047 vertices</title>",
       f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py"] + [rf"\definecolor{{{k}}}{{HTML}}{{{c[1:].upper()}}}" for k, c in
                                            (("fblue", BLUE), ("forange", ORANGE), ("fink", INK), ("fgrey", GREY))]
tikz += [r"\begin{tikzpicture}[x=0.0222cm,y=-0.0222cm]"]
NAME = {BLUE: "fblue", ORANGE: "forange", INK: "fink", GREY: "fgrey", "white": "white", "#dddddd": "black!14"}


def line(pts, col=INK, w=1.5, arrow=False):
    d = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
    svg.append(f'<polyline points="{d}" fill="none" stroke="{col}" stroke-width="{w}" stroke-linejoin="round"/>')
    tikz.append(rf"\draw[{'-{Latex[length=5pt]},' if arrow else ''}draw={NAME[col]},line width={w * 0.6:.2f}pt,line join=round] "
                + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + ";")
    if arrow:                                       # head for the svg
        (x0, y0), (x, y) = pts[-2:]
        r = ((x - x0) ** 2 + (y - y0) ** 2) ** 0.5
        a, b = (x - x0) / r, (y - y0) / r
        svg.append(f'<polygon points="{x:.1f},{y:.1f} {x - 9 * a + 4 * b:.1f},{y - 9 * b - 4 * a:.1f} '
                   f'{x - 9 * a - 4 * b:.1f},{y - 9 * b + 4 * a:.1f}" fill="{col}"/>')


def dot(x, y, r, fill, edge=INK, w=1.5):
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="{edge}" stroke-width="{w}"/>')
    tikz.append(rf"\filldraw[fill={NAME[fill]},draw={NAME[edge]},line width={w * 0.6:.2f}pt] ({x:.1f},{y:.1f}) circle[radius={r}];")


def text(x, y, s, tex=None, anchor="middle", size=14, col=INK, bold=False):
    svg.append(f'<text x="{x}" y="{y + 5}" font-size="{size}" text-anchor="{anchor}" fill="{col}"'
               f'{" font-weight=" + chr(34) + "bold" + chr(34) if bold else ""}>{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tex = s if tex is None else tex
    tikz.append(rf"\node[font=\{'small' if size >= 14 else 'footnotesize'}{chr(92) + 'bfseries' if bold else ''},text={NAME[col]},"
                rf"inner sep=0pt{where}] at ({x},{y}) {{{tex}}};")


# left: two trees with 7 vertices (0 root, 1 2 children, 3 4 5 6 leaves)
def small(x, y, sensors, title, forced=()):
    pos = {0: (150, 0), 1: (75, 48), 2: (225, 48), 3: (37, 98), 4: (113, 98), 5: (187, 98), 6: (263, 98)}
    pos = {v: (x + a, y + b + 26) for v, (a, b) in pos.items()}
    seen = observed(neighbours(2, 2), sum(1 << v for v in sensors))
    text(x + 150, y, title, bold=True)
    for v in range(1, 7):
        line([pos[(v - 1) // 2], pos[v]], GREY)
    for a, b in forced:                             # a step of rule 2, drawn beside the edge
        (x0, y0), (x1, y1) = pos[a], pos[b]
        r = ((x1 - x0) ** 2 + (y1 - y0) ** 2) ** 0.5
        c, d = (x1 - x0) / r, (y1 - y0) / r
        line([(x0 + 14 * c + 9 * d, y0 + 14 * d - 9 * c), (x1 - 13 * c + 9 * d, y1 - 13 * d - 9 * c)], INK, 2, True)
    for v, (a, b) in pos.items():
        if v in sensors:
            dot(a, b, 11, BLUE)
        elif seen >> v & 1:
            dot(a, b, 11, "white")
        else:
            dot(a, b, 11, ORANGE)
            text(a, b, "?", bold=True)
    return seen == 127


assert small(0, 16, {2, 3}, "2 sensors, everything is observed", [(1, 4)])
assert not small(0, 180, {0, 2, 5, 6}, "4 sensors, two vertices stay unobserved")
for x, c, s in ((14, BLUE, "sensor"), (92, "white", "observed"), (185, ORANGE, "never observed")):
    dot(x, 344, 8, c)
    text(x + 15, 344, s, anchor="start", size=13)

# right: the curve for m = 2, n = 2047
n, X, Y, PW, PH, top = 2047, 392, 44, 340, 250, 450
a = counts(2, 10, top)


def at(u, p):
    return X + PW * u / top, Y + PH * (1 - p)


for q in (0, 25, 50, 75, 100):
    line([at(0, q / 100), at(top, q / 100)], "#dddddd" if q else INK, 1)
    text(X - 8, at(0, q / 100)[1], f"{q}%", rf"{q}\%", "end", 13, GREY)
for u in range(0, top + 1, 100):
    text(round(at(u, 0)[0], 1), Y + PH + 16, str(u), None, "middle", 13, GREY)
text(X + PW / 2, Y + PH + 38, "number of vertices without a sensor (of 2047)", size=13)
text(X + PW / 2, 16, "Share of sets that work, 2047 vertices", bold=True)
line([at(u, law(2, n, u)) for u in range(0, top + 1, 5)], BLUE, 2)
for u in range(0, top + 1, 15):
    dot(*at(u, a[u] / comb(n, u)), 3.5, INK, "white", 1)
x, y = at(226, a[226] / comb(n, 226))
line([(x + 6, y - 3), (x + 24, y - 12)], GREY, 1)
text(round(x + 28, 1), round(y - 16, 1), "226 missing: 50.2%", r"$226$ missing: $50.2\%$", "start", 13)
x = X + 180
line([(x, Y + 18), (x + 24, Y + 18)], BLUE, 2)
text(x + 32, Y + 18, "formula of Theorem 1", None, "start", 13)
dot(x + 12, Y + 38, 3.5, INK, "white", 1)
text(x + 32, Y + 38, "exact share", None, "start", 13)

for name, new in (("figure.svg", "\n".join(svg + ["</svg>"]) + "\n"), ("figure.tikz", "\n".join(tikz + [r"\end{tikzpicture}"]) + "\n")):
    file = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(file) or open(file, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        with open(file, "w", encoding="utf-8") as f:
            f.write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
