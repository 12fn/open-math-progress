"""Draws rates.tikz (paper) and rates.svg (README) from data.json, which compute.py writes.
Left: the sum rate divided by the total power. Right: the critical number of users against the total power.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import json
import os
import sys
from math import erf, log, log1p, log10, sqrt

here = os.path.dirname(os.path.abspath(__file__))
DATA = json.load(open(os.path.join(here, "data.json")))
INK, SOFT, GRID = "#191919", "#666666", "#dddddd"
BASE, SOME, MANY, SAFE = "#191919", "#257de0", "#f47230", "#dff3ec"
WIDTH, HEIGHT = 800, 318


class Tikz:
    def __init__(self):
        self.o, self.colors = [r"\begin{tikzpicture}[x=.0198cm,y=-.0198cm,line join=round,line cap=round,font=\footnotesize]"], {}

    def color(self, c):
        name = "c" + "".join(chr(97 + int(d, 16)) for d in c[1:])
        if name not in self.colors:
            self.colors[name] = 1
            self.o.append(rf"\definecolor{{{name}}}{{HTML}}{{{c[1:].upper()}}}")
        return name

    def path(self, pts, color, width=2., dash=False):
        c = self.color(color)
        self.o.append(rf"\draw[{c},line width={width * .5:.2f}pt{',dash pattern=on 3pt off 2pt' if dash else ''}] "
                      + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + ";")

    def area(self, x0, y0, x1, y1, color):
        self.o.append(rf"\fill[{self.color(color)}] ({x0:.1f},{y0:.1f}) rectangle ({x1:.1f},{y1:.1f});")

    def dot(self, x, y, color):
        self.o.append(rf"\fill[white] ({x:.1f},{y:.1f}) circle[radius=2.8pt]; \fill[{self.color(color)}] ({x:.1f},{y:.1f}) circle[radius=2pt];")

    def text(self, x, y, tex, svg, anchor="start", color=INK):
        a = {"start": "base west", "middle": "base", "end": "base east"}[anchor]
        self.o.append(rf"\node[anchor={a},inner sep=0pt,text={self.color(color)}] at ({x:.1f},{y:.1f}) {{{tex}}};")

    def end(self):
        return "\n".join(self.o + [r"\end{tikzpicture}", ""])


class Svg:
    def __init__(self):
        self.o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {HEIGHT}" font-family="sans-serif" font-size="13">',
                  f'<rect width="{WIDTH}" height="{HEIGHT}" fill="#ffffff"/>']

    def path(self, pts, color, width=2., dash=False):
        d = "M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts)
        self.o.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{width:g}" stroke-linejoin="round"'
                      + (' stroke-dasharray="6 4"' if dash else ' stroke-linecap="round"') + "/>")

    def area(self, x0, y0, x1, y1, color):
        self.o.append(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{x1 - x0:.1f}" height="{y1 - y0:.1f}" fill="{color}"/>')

    def dot(self, x, y, color):
        self.o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.5" fill="{color}" stroke="#ffffff" stroke-width="2"/>')

    def text(self, x, y, tex, svg, anchor="start", color=INK):
        self.o.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}" fill="{color}">{svg}</text>')

    def end(self):
        return "\n".join(self.o + ["</svg>", ""])


def g(P):
    """rate of time division in bits"""
    x = erf(sqrt(P / 2))
    return .5 * ((1 + x) * log1p(x) + (1 - x) * log1p(-x)) / log(2)


class Panel:
    """Axes with a logarithmic scale for the power and, if wanted, for the other axis."""
    def __init__(self, g, box, xs, ys, xticks, yticks, logy):
        self.g, self.box, self.xs, self.ys, self.logy = g, box, xs, ys, logy
        x0, x1, y0, y1 = box
        for v, tex, svg in yticks:
            y = self.at(xs[0], v)[1]
            g.path([(x0, y), (x1, y)], GRID, 1)
            g.text(x0 - 7, y + 4.5, tex, svg, "end", SOFT)
        for v, tex, svg in xticks:
            x = self.at(v, ys[0])[0]
            g.path([(x, y1), (x, y1 + 4)], SOFT, 1)
            g.text(x, y1 + 18, tex, svg, "middle", SOFT)
        g.path([(x0, y1), (x1, y1)], SOFT, 1)
        g.text((x0 + x1) / 2, y1 + 37, "total power $P$ (logarithmic scale)", "total power P (logarithmic scale)", "middle", SOFT)

    def at(self, x, y):
        x0, x1, y0, y1 = self.box
        f = log10 if self.logy else float
        (a, b), (c, d) = self.xs, self.ys
        return x0 + (x1 - x0) * log10(x / a) / log10(b / a), y1 - (y1 - y0) * (f(y) - f(c)) / (f(d) - f(c))


def left(g0):
    q = Panel(g0, (40, 372, 34, 262), (1e-5, 10), (0, .5), [(10.**k, f"$10^{{{k}}}$", f"{10.**k:g}") for k in (-5, -4, -3, -2, -1, 0, 1)],
              [(k / 10, f"{k / 10:g}", f"{k / 10:g}") for k in range(6)], False)
    g0.text(206, 16, "bits per unit of power, $C/P$", "bits per unit of power, C / P", "middle")
    ps = [10 ** (-5 + i / 16) for i in range(97)]
    for key, color in (("0", MANY), ("1000000", SOME)):
        g0.path([q.at(p, r) for p, r in DATA["rate"][key] if p < .05], color)
    g0.path([q.at(p, g(p) / p) for p in ps], BASE)
    for k, (color, tex, svg) in enumerate(((MANY, "limit $K\\to\\infty$", "limit K → ∞"), (SOME, "$K=10^6$ equal users", "K = 1,000,000 equal users"),
                                           (BASE, "time division", "time division, idle users silent"))):
        y = 135 + 14.5 * k
        g0.path([(56, y), (78, y)], color)
        g0.text(85, y + 4.5, tex if k < 2 else "time division, idle users silent", svg)


def right(g0):
    q = Panel(g0, (456, 788, 34, 262), (1e-4, .1), (7e4, 3e6), [(10.**k, f"$10^{{{k}}}$", f"{10.**k:g}") for k in (-4, -3, -2, -1)],
              [(1e5, "$10^5$", "100,000"), (1e6, "$10^6$", "1,000,000")], True)
    x0, y0 = q.at(1e-4, 102328)
    x1, y1 = q.at(.1, 7e4)
    g0.area(x0, y0, x1, y1, SAFE)
    g0.path([(x0, y1), (x1, y1)], SOFT, 1)
    g0.text(622, 16, "number $K$ of equal users", "number K of equal users", "middle")
    g0.path([q.at(p, k) for p, k in DATA["critical"]], MANY)
    g0.dot(*q.at(.0107766, 102328.76), MANY)
    g0.text(474, 122, "a small constant of the", "a small constant of the")
    g0.text(474, 139, "idle users helps", "idle users helps")
    g0.text(622, y0 + 15.5, "$K\\le102328$: time division is optimal", "K ≤ 102328: time division is optimal", "middle")


def draw(g0):
    left(g0)
    right(g0)
    return g0.end()


if __name__ == "__main__":
    bad = 0
    for name, text in (("rates.tikz", draw(Tikz())), ("rates.svg", draw(Svg()))):
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            same = os.path.exists(path) and open(path, encoding="utf-8").read() == text
            print(("ok   " if same else "DIFFERENT  ") + "figure/" + name)
            bad |= not same
        else:
            open(path, "w", encoding="utf-8").write(text)
    sys.exit(bad)
