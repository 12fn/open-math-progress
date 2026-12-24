"""Draws bound.tikz (paper) and bound.svg (README): 1/c^2, the bound of the theorem, and the normal tail P(|N| >= c).
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from math import cos, erfc, exp, pi, sqrt

here = os.path.dirname(os.path.abspath(__file__))
CHEB, BOUND, NORMAL = "#f47230", "#257de0", "#00b894"
INK, SOFT, GRID = "#191919", "#666666", "#dddddd"
W, H, X0, X1, Y0, Y1 = 760, 330, 52, 745, 14, 278          # canvas and plot box
C0, C1 = .5, 4.


def bound(c):
    lam = 1 / c ** 2                                       # e^(-lam) I_0(lam) is a mean over the circle
    return 1 - sum(exp(-lam * (1 - cos(pi * (k + .5) / 64))) for k in range(64)) / 64


CURVES = [(CHEB, lambda c: min(1, 1 / c ** 2)), (BOUND, bound), (NORMAL, lambda c: erfc(c / sqrt(2)))]
LABELS = [(1.13, .87, "Chebyshev, $1/c^2$", "Chebyshev, 1/c²", "start"),
          (.69, .755, "Theorem 1", "Theorem 1", "start"),
          (.55, .27, "normal law", "normal law", "start")]


def at(c, p):
    return X0 + (c - C0) / (C1 - C0) * (X1 - X0), Y1 - p * (Y1 - Y0)


def grid():
    return sorted([C0 + (C1 - C0) * i / 140 for i in range(141)] + [1.])


def tikz():
    o = [r"\begin{tikzpicture}[x=.0195cm,y=-.0195cm,line join=round,line cap=round,font=\footnotesize]"]
    name = {}
    for i, c in enumerate((CHEB, BOUND, NORMAL, INK, SOFT, GRID)):
        name[c] = "fig" + "abcdef"[i]
        o.append(rf"\definecolor{{{name[c]}}}{{HTML}}{{{c[1:].upper()}}}")

    def path(pts, c, w):
        o.append(rf"\draw[{name[c]},line width={w}pt] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + ";")

    def text(x, y, t, anchor, c):
        o.append(rf"\node[anchor=base{anchor},inner sep=0pt,text={name[c]}] at ({x:.1f},{y:.1f}) {{{t}}};")
    for p in (0, .2, .4, .6, .8, 1):
        path([at(C0, p), at(C1, p)], GRID if p else SOFT, .4)
        text(X0 - 8, at(0, p)[1] + 4, f"${p:g}$", " east", SOFT)
    for c in (.5, 1, 1.5, 2, 2.5, 3, 3.5, 4):
        text(at(c, 0)[0], Y1 + 19, f"${c:g}$", "", SOFT)
    text((X0 + X1) / 2, Y1 + 40, "$c$, in standard deviations", "", SOFT)
    for c, f in CURVES:
        path([at(u, f(u)) for u in grid()], c, 1.)
    for c, f in CURVES:
        for u in (1, 2, 3):
            x, y = at(u, f(u))
            o.append(rf"\fill[white] ({x:.1f},{y:.1f}) circle[radius=2.6pt]; \fill[{name[c]}] ({x:.1f},{y:.1f}) circle[radius=1.8pt];")
    for u, p, t, _, a in LABELS:
        text(*at(u, p), t, {"start": " west", "end": " east"}[a], INK)
    return "\n".join(o + [r"\end{tikzpicture}", ""])


def svg():
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" font-family="sans-serif" font-size="13" role="img">',
         "<title>Three upper curves for the probability of at least c standard deviations: Chebyshev, the theorem, the normal law</title>",
         f'<rect width="{W}" height="{H}" fill="#ffffff"/>']

    def path(pts, c, w):
        o.append('<path d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + f'" fill="none" stroke="{c}" stroke-width="{w}" stroke-linejoin="round"/>')

    def text(x, y, t, anchor, c):
        o.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{anchor}" fill="{c}">{t}</text>')
    for p in (0, .2, .4, .6, .8, 1):
        path([at(C0, p), at(C1, p)], GRID if p else SOFT, 1)
        text(X0 - 8, at(0, p)[1] + 4.5, f"{p:g}", "end", SOFT)
    for c in (.5, 1, 1.5, 2, 2.5, 3, 3.5, 4):
        text(at(c, 0)[0], Y1 + 19, f"{c:g}", "middle", SOFT)
    text((X0 + X1) / 2, Y1 + 40, "c, in standard deviations", "middle", SOFT)
    for c, f in CURVES:
        path([at(u, f(u)) for u in grid()], c, 2)
    for c, f in CURVES:
        for u in (1, 2, 3):
            x, y = at(u, f(u))
            o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.5" fill="{c}" stroke="#ffffff" stroke-width="2"/>')
    for u, p, _, t, a in LABELS:
        text(*at(u, p), t, a, INK)
    return "\n".join(o + ["</svg>", ""])


if __name__ == "__main__":
    ok = True
    for name, text in (("bound.tikz", tikz()), ("bound.svg", svg())):
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            same = open(path, encoding="utf-8").read() == text
            print(name, "agrees with the stored file" if same else "DIFFERS")
            ok = ok and same
        else:
            open(path, "w", encoding="utf-8").write(text)
    sys.exit(0 if ok else 1)
