"""Draws gamma.tikz (paper) and gamma.svg (README): for which Gamma laws does the bound of order 2 hold?
The curve is computed in floating point. It is an illustration, not part of a proof.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from math import log, sqrt

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "check"))
from gammalaw import gamma_moments

HOLDS, FAILS, INK, SOFT, GRID = "#257de0", "#f47230", "#191919", "#666666", "#d9d9d9"


def factor(s):
    """least value of D(P||Q) / (mu^2/2) over all P with moment mu < 0. The minimum is attained at a tilted law:
    2 (t m - L(t)) / m^2 with L(t) = log E e^(-tK), m = L'(t)"""
    best = 1.0
    for i in range(4, 81):
        t = i * 0.02 * max(2.0, 1 / sqrt(2 * s))
        A, B = gamma_moments(s, t)
        m = -B / A
        if m > 0.2:
            best = min(best, 2 * (t * m - log(A)) / (m * m))
    return best


class Tikz:
    def __init__(self):
        self.o = [r"\begin{tikzpicture}[x=1pt,y=-1pt,line cap=round,font=\footnotesize]"]
        for n, c in (("holds", HOLDS), ("fails", FAILS), ("ink", INK), ("soft", SOFT), ("grid", GRID)):
            self.o.append(rf"\definecolor{{{n}}}{{HTML}}{{{c[1:].upper()}}}")
        self.name = {HOLDS: "holds", FAILS: "fails", INK: "ink", SOFT: "soft", GRID: "grid"}

    def line(self, pts, c, w, dash=False):
        self.o.append(rf"\draw[{self.name[c]},line width={w}pt,line join=round{',dashed' if dash else ''}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + ";")

    def bar(self, x1, x2, y, c, pale):
        fill = f"{self.name[c]}!35" if pale else self.name[c]
        self.o.append(rf"\fill[{fill}] ({x1:.1f},{y - 4:.1f}) rectangle ({x2:.1f},{y + 4:.1f});")

    def dot(self, x, y, c):
        self.o.append(rf"\fill[{self.name[c]}] ({x:.1f},{y:.1f}) circle[radius=2.6pt];")

    def text(self, x, y, s, where, c=INK):
        a = {"left": "anchor=mid west", "right": "anchor=mid east", "mid": "anchor=mid"}[where]
        s = s.replace("α", r"$\alpha$").replace("−", "$-$").replace("≥", r"$\ge$")
        self.o.append(rf"\node[{a},inner sep=0pt,text={self.name[c]}] at ({x:.1f},{y:.1f}) {{{s}}};")

    def end(self):
        return "\n".join(self.o + [r"\end{tikzpicture}", ""])


class Svg:
    Z = 1.8

    def __init__(self, w, h):
        z = self.Z
        self.o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w * z:.0f}" height="{h * z:.0f}" viewBox="0 0 {w * z:.0f} {h * z:.0f}" font-family="Helvetica, Arial, sans-serif" font-size="15">',
                  f'<rect width="{w * z:.0f}" height="{h * z:.0f}" fill="#ffffff"/>']

    def line(self, pts, c, w, dash=False):
        p = " ".join(f"{x * self.Z:.1f},{y * self.Z:.1f}" for x, y in pts)
        self.o.append(f'<polyline points="{p}" fill="none" stroke="{c}" stroke-width="{w * self.Z:.1f}" stroke-linejoin="round"{" stroke-dasharray=" + chr(34) + "6 5" + chr(34) if dash else ""}/>')

    def bar(self, x1, x2, y, c, pale):
        z = self.Z
        self.o.append(f'<rect x="{x1 * z:.1f}" y="{(y - 4) * z:.1f}" width="{(x2 - x1) * z:.1f}" height="{8 * z:.1f}" fill="{c}"{" fill-opacity=" + chr(34) + "0.35" + chr(34) if pale else ""}/>')

    def dot(self, x, y, c):
        self.o.append(f'<circle cx="{x * self.Z:.1f}" cy="{y * self.Z:.1f}" r="{2.6 * self.Z:.1f}" fill="{c}"/>')

    def text(self, x, y, s, where, c=INK):
        a = {"left": "start", "right": "end", "mid": "middle"}[where]
        self.o.append(f'<text x="{x * self.Z:.1f}" y="{y * self.Z + 5:.1f}" text-anchor="{a}" fill="{c}">{s}</text>')

    def end(self):
        return "\n".join(self.o + ["</svg>", ""])


def num(v):
    return f"{v:g}".replace("-", "−")


def draw(c, curve):
    # upper part: alpha from -1 to 8
    X = lambda a: 92 + (a + 1) * 32
    c.text(0, 8, "Where the bound is proved", "left")
    for a in range(-1, 9):
        c.line([(X(a), 20), (X(a), 50)], GRID, 0.4)
        c.text(X(a), 60, num(a), "mid", SOFT)
    c.text(X(8) + 14, 60, "α", "left", SOFT)
    c.text(0, 26, "known in 2011", "left", SOFT)
    c.text(0, 44, "this paper", "left", SOFT)
    for i in range(-1, 13):
        c.dot(X(i / 2), 26, HOLDS)
    c.bar(X(6.5), X(8) + 8, 26, HOLDS, False)
    c.bar(X(-0.8), X(8) + 8, 44, HOLDS, False)
    # lower part: alpha from -1 to -0.75
    Y = lambda v: 200 - 100 * v
    X = lambda a: 92 + (a + 1) * 1180
    c.text(0, 82, "Close to −1: the best constant in place of 1", "left")
    for v in (0, 0.5, 1):
        c.line([(X(-1), Y(v)), (X(-0.75), Y(v))], GRID, 0.4)
        c.text(X(-1) - 6, Y(v), num(v), "right", SOFT)
    c.line([(X(a), Y(v)) for a, v in curve], INK, 1.4)
    c.text(X(-0.925), Y(0.86), "the bound holds: constant 1", "left")
    c.text(X(-0.968), Y(0.36), "the bound fails", "left")
    c.text(0, 214, "this paper", "left", SOFT)
    c.bar(X(-1), X(-0.94) - 0.5, 214, FAILS, False)
    c.bar(X(-0.94) + 0.5, X(-0.934), 214, FAILS, True)
    c.bar(X(-0.933), X(-0.8) - 0.5, 214, HOLDS, True)
    c.bar(X(-0.8) + 0.5, X(-0.75), 214, HOLDS, False)
    for a in (-1, -0.94, -0.9, -0.85, -0.8, -0.75):
        c.line([(X(a), 219), (X(a), 222)], SOFT, 0.4)
        c.text(X(a), 230, num(a), "mid", SOFT)
    c.text(X(-0.75) + 14, 230, "α", "left", SOFT)
    x = 92
    for col, pale, s, w in ((HOLDS, False, "holds, by hand", 82), (HOLDS, True, "holds, computer", 86), (FAILS, False, "fails, by hand", 78), (FAILS, True, "fails, computer", 60)):
        c.bar(x, x + 10, 250, col, pale)
        c.text(x + 14, 250, s, "left")
        x += w
    return c.end()


def main():
    curve = [(-1 + s, factor(s)) for s in [0.0025 * i for i in range(1, 26)] + [0.0635, 0.0645, 0.0655, 0.0665, 0.07, 0.08, 0.1, 0.15, 0.2, 0.25]]
    curve.insert(0, (-1.0, 0.0))
    ok = True
    for name, c in (("gamma.tikz", Tikz()), ("gamma.svg", Svg(436, 262))):
        text, path = draw(c, curve), os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            ok = ok and open(path, encoding="utf-8").read() == text
        else:
            open(path, "w", encoding="utf-8").write(text)
    if sys.argv[1:] == ["check"]:
        print("figures agree with the stored files" if ok else "FIGURES DIFFER")
    else:
        print([(round(a, 4), round(v, 3)) for a, v in curve])
    return 0 if ok else 1


sys.exit(main())
