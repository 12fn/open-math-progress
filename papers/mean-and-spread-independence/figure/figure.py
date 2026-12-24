"""Draws scatter.tikz (paper) and scatter.svg (README): mean and relative spread of two numbers. Standard library only.
  python3 figure.py          writes the two files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from math import log
from random import Random

COUNT = 900
MMAX = (3.0, 1.0)            # range of the horizontal axis, left and right
TITLE = ("exponential law: independent", "uniform law on (0,1): not independent")
TICKS = ((0, 1, 2, 3), (0, 0.5, 1))


def points():
    rng = Random(20261223)
    out = []
    for law in (lambda u: -log(1 - u), lambda u: u):
        pts = []
        while len(pts) < COUNT:
            x, y = law(rng.random()), law(rng.random())
            m = (x + y) / 2
            if m < MMAX[len(out)]:
                pts.append((m, abs(x - y) / m))
        out.append(pts)
    return out


def border():
    """Upper border of the possible points for the uniform law: V = 2 for m <= 1/2 and V = 2(1-m)/m after that."""
    return [(0, 2), (0.5, 2)] + [(0.5 + i / 40, 2 * (0.5 - i / 40) / (0.5 + i / 40)) for i in range(1, 21)]


def tikz(data):
    w, h = 6.4, 1.75
    o = [r"\begin{tikzpicture}[font=\small,line cap=round]"]
    for k, pts in enumerate(data):
        s = w / MMAX[k]
        o.append(rf"\begin{{scope}}[xshift={k * 8.0:.1f}cm]")
        region = " -- ".join(f"({m * s:.3f},{v * h:.3f})" for m, v in (border() if k else [(0, 2), (3, 2), (3, 0)]))
        o.append(rf"\fill[black!7] (0,0) -- {region} -- cycle;")
        o += [rf"\fill[blue!65!black] ({m * s:.2f},{v * h:.2f}) circle (.021);" for m, v in pts]
        o.append(rf"\draw[->] (0,0) -- ({w + .25:.2f},0) node[right] {{$m$}};")
        o.append(rf"\draw[->] (0,0) -- (0,{2 * h + .3:.2f}) node[above] {{$v$}};")
        o += [rf"\draw ({t * s:.2f},0) -- +(0,-.07) node[below] {{${t}$}};" for t in TICKS[k]]
        o += [rf"\draw (0,{t * h:.2f}) -- +(-.07,0) node[left] {{${t}$}};" for t in (1, 2)]
        o.append(rf"\node at ({w / 2:.2f},{2 * h + .35:.2f}) {{{TITLE[k]}}};")
        o.append(r"\end{scope}")
    return "\n".join(o + [r"\end{tikzpicture}", ""])


def svg(data):
    w, h = 340, 100
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 840 300" font-family="sans-serif" font-size="14">',
         '<rect width="840" height="300" fill="#ffffff"/>']
    for k, pts in enumerate(data):
        x0, y0, s = 50 + k * 410, 245, w / MMAX[k]
        region = " ".join(f"{x0 + m * s:.1f},{y0 - v * h:.1f}" for m, v in
                          [(0, 0)] + (border() if k else [(0, 2), (3, 2), (3, 0)]))
        o.append(f'<polygon points="{region}" fill="#ececec"/>')
        o += [f'<circle cx="{x0 + m * s:.1f}" cy="{y0 - v * h:.1f}" r="1.3" fill="#1f3f8f"/>' for m, v in pts]
        o.append(f'<path d="M{x0} 35V{y0}H{x0 + w + 10}" fill="none" stroke="#111111"/>')
        for t in TICKS[k]:
            o.append(f'<text x="{x0 + t * s:.1f}" y="{y0 + 18}" text-anchor="middle">{t}</text>')
        for t in (0, 1, 2):
            o.append(f'<text x="{x0 - 8}" y="{y0 - t * h + 5}" text-anchor="end">{t}</text>')
        o.append(f'<text x="{x0 + w / 2}" y="22" text-anchor="middle">{TITLE[k]}</text>')
        o.append(f'<text x="{x0 + w / 2}" y="{y0 + 40}" text-anchor="middle">average of the two numbers</text>')
        o.append(f'<text x="{x0 - 30}" y="{y0 - h}" text-anchor="middle" '
                 f'transform="rotate(-90 {x0 - 30} {y0 - h})">difference / average</text>')
    return "\n".join(o + ["</svg>", ""])


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    data = points()
    bad = 0
    for name, text in (("scatter.tikz", tikz(data)), ("scatter.svg", svg(data))):
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            same = os.path.exists(path) and open(path).read() == text
            print(("ok   " if same else "DIFFERENT  ") + "figure/" + name)
            bad |= not same
        else:
            open(path, "w").write(text)
    sys.exit(bad)
