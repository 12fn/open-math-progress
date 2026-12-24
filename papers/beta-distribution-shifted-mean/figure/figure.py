"""Draws shapes.tikz (paper) and shapes.svg (README). Left: p as a function of a for b = 5 and five shifts u.
Right: the border U(a,b), that is, the shift for which p has its maximum at a.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from math import log10

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "check"))
import beta as B

DOWN, PEAK, UP = "#f47230", "#257de0", "#00b894"
SHADES = {1: "#8fbdf0", 5: "#257de0", None: "#12478a"}
INK, SOFT, GRID = "#191919", "#666666", "#dddddd"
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

    def dot(self, x, y, color):
        self.o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.5" fill="{color}" stroke="#ffffff" stroke-width="2"/>')

    def text(self, x, y, tex, svg, anchor="start", color=INK):
        self.o.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}" fill="{color}">{svg}</text>')

    def end(self):
        return "\n".join(self.o + ["</svg>", ""])


class Panel:
    """Axes with a logarithmic scale for a."""
    def __init__(self, g, x0, x1, y0, y1, a0, a1, top, xticks, yticks):
        self.g, self.box, self.a, self.top = g, (x0, x1, y0, y1), (log10(a0), log10(a1)), top
        for v, name in yticks:
            y = self.at(a0, v)[1]
            g.path([(x0, y), (x1, y)], GRID, 1)
            g.text(x0 - 7, y + 4.5, name, name, "end", SOFT)
        for v in xticks:
            x = self.at(v, 0)[0]
            g.path([(x, y1), (x, y1 + 4)], SOFT, 1)
            g.text(x, y1 + 18, f"{v:g}", f"{v:g}", "middle", SOFT)
        g.path([(x0, y1), (x1, y1)], SOFT, 1)
        g.text((x0 + x1) / 2, y1 + 37, "$a$ (logarithmic scale)", "a (logarithmic scale)", "middle", SOFT)

    def at(self, a, v):
        x0, x1, y0, y1 = self.box
        return x0 + (x1 - x0) * (log10(a) - self.a[0]) / (self.a[1] - self.a[0]), y1 - (y1 - y0) * v / self.top


def place(b, u):
    lo, hi = u * (1 + 1e-9), 1e6
    for _ in range(100):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if B.dlogp(m, b, u) > 0 else (lo, m)
    return lo


def left(g):
    q = Panel(g, 40, 372, 34, 262, .18, 40, 1, (.2, 1, 5, 20), [(k / 4, f"{k / 4:g}") for k in range(5)])
    b = 5
    g.text(206, 16, "$p(a)$ for $b=5$", "p(a) for b = 5", "middle")
    limit = 1 - B.pgamma(b, 0)
    g.path([q.at(.18, limit), q.at(40, limit)], SOFT, 1.5, True)
    for u, color in ((0, DOWN), (.2, PEAK), (1 / 3, PEAK), (.5, UP), (1, UP)):
        lo = max(u + 1e-9, .18)
        pts = [lo * (40 / lo) ** (k / 160) for k in range(161)]
        if u >= .18:
            pts = sorted(set(pts + [u * (1 + 10 ** (k / 5 - 8)) for k in range(41)]))
        curve = [(a, B.p(a, b, u)) for a in pts if .18 <= a <= 40]
        g.path([q.at(*c) for c in curve], color)
        if color == PEAK:
            a = place(b, u)
            g.dot(*q.at(a, B.p(a, b, u)), PEAK)
    for a, v, name, svg in ((.27, .77, "$u=0$", "u = 0"), (.212, .03, ".2", ".2"), (.343, .03, "1/3", "1/3"),
                            (.525, .03, "1/2", "1/2"), (1.12, .03, "$u=1$", "u = 1")):
        g.text(*q.at(a, v), name, svg)
    g.text(*q.at(40, limit + .06), "limit $0.4405$", "limit 0.4405", "end", SOFT)
    for k, (color, name) in enumerate(((DOWN, "falls"), (PEAK, "one maximum"), (UP, "rises"))):
        y = 48 + 18 * k
        g.path([(262, y), (284, y)], color)
        g.text(291, y + 4.5, name, name)


def right(g):
    q = Panel(g, 456, 788, 34, 262, .05, 100, .5, (.1, 1, 10, 100), [(k / 10, f"{k / 10:g}") for k in range(6)])
    g.text(622, 16, "the maximum of $p$ is at $a$ for the shift $u=U(a,b)$", "the maximum of p is at a for the shift u = U(a,b)", "middle")
    g.path([q.at(.05, 1 / 3), q.at(100, 1 / 3)], SOFT, 1.5, True)
    g.text(*q.at(.055, .345), "$u=1/3$", "u = 1/3", "start", SOFT)
    for b in (None, 5, 1):
        g.path([q.at(a, B.U(a, b)) for a in (.05 * 2000 ** (k / 100) for k in range(101))], SHADES[b])
        g.dot(*q.at(1, B.U(1, b)), SHADES[b])
    for a, v, name, svg, anchor in ((1.5, .445, "$b=1$", "b = 1", "end"), (6.5, .4, "$b=5$", "b = 5", "start"), (100, .285, "gamma law ($b\\to\\infty$)", "gamma law (b → ∞)", "end")):
        g.text(*q.at(a, v), name, svg, anchor)


def draw(g):
    left(g)
    right(g)
    return g.end()


if __name__ == "__main__":
    bad = 0
    for name, text in (("shapes.tikz", draw(Tikz())), ("shapes.svg", draw(Svg()))):
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            same = os.path.exists(path) and open(path, encoding="utf-8").read() == text
            print(("ok   " if same else "DIFFERENT  ") + "figure/" + name)
            bad |= not same
        else:
            open(path, "w", encoding="utf-8").write(text)
    sys.exit(bad)
