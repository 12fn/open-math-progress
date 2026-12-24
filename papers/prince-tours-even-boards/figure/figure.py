"""Draws the figures of the paper, black and white. Standard library only.
Writes tour6.svg, levels.svg, frame.svg (README) and the same pictures as .tikz (paper). With the argument "check"
it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from tour import tour

DASH = {"solid": "", "dashed": "6 4", "dotted": "1.5 4"}
TIKZ = {"solid": "", "dashed": ",dash pattern=on 3.2pt off 2.2pt", "dotted": ",dash pattern=on 0.8pt off 2.1pt"}


class Picture:
    """One unit is one pixel in the svg file. y counts downwards. grey: 0 is white, 1 is black."""

    def __init__(self, name, title, w, h, cm):
        self.name = name
        self.svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
                    'font-family="Helvetica,Arial,sans-serif" fill="black">', f"<title>{title}</title>",
                    f'<rect width="{w}" height="{h}" fill="white"/>']
        self.tikz = ["% written by figure/figure.py", rf"\begin{{tikzpicture}}[x={cm}cm,y=-{cm}cm]"]

    def path(self, pts, width=1.0, style="solid", grey=1.0, bend=None):
        c = "#%02x%02x%02x" % ((round(255 * (1 - grey)),) * 3)
        d = f' stroke-dasharray="{DASH[style]}"' if DASH[style] else ""
        t = f"line width={width * 0.55:.2f}pt,line join=round,draw=black!{round(100 * grey)}{TIKZ[style]}"
        if bend:                                # one arc with the control point bend
            (x, y), (z, w) = pts
            (p, q) = bend
            self.svg.append(f'<path d="M{x:.1f},{y:.1f} Q{p:.1f},{q:.1f} {z:.1f},{w:.1f}" fill="none" stroke="{c}" stroke-width="{width}"{d}/>')
            c1 = (x + 2 * (p - x) / 3, y + 2 * (q - y) / 3)
            c2 = (z + 2 * (p - z) / 3, w + 2 * (q - w) / 3)
            self.tikz.append(rf"\draw[{t}] ({x:.1f},{y:.1f}) .. controls ({c1[0]:.1f},{c1[1]:.1f}) and ({c2[0]:.1f},{c2[1]:.1f}) .. ({z:.1f},{w:.1f});")
        else:
            self.svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts) + f'" fill="none" stroke="{c}" stroke-width="{width}" stroke-linejoin="round"{d}/>')
            self.tikz.append(rf"\draw[{t}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + ";")

    def box(self, x, y, w, h, grey):
        self.svg.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" fill="#%02x%02x%02x"/>' % ((round(255 * (1 - grey)),) * 3))
        self.tikz.append(rf"\fill[black!{round(100 * grey)}] ({x:.1f},{y:.1f}) rectangle ({x + w:.1f},{y + h:.1f});")

    def dot(self, x, y, r=4.0, full=True):
        self.svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{"black" if full else "white"}" stroke="black" stroke-width="1.2"/>')
        self.tikz.append(rf"\filldraw[line width=0.6pt,fill={'black' if full else 'white'}] ({x:.1f},{y:.1f}) circle[radius={r}];")

    def text(self, x, y, s, tex=None, size=15):
        self.svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="middle">{s}</text>')
        self.tikz.append(rf"\node[font=\{'small' if size >= 15 else 'footnotesize'},inner sep=0pt] at ({x:.1f},{y:.1f}) {{{tex or s}}};")

    def grid(self, x0, y0, side, s, grey=0.35):
        for i in range(side + 1):
            self.path([(x0, y0 + i * s), (x0 + side * s, y0 + i * s)], 0.7, grey=grey)
            self.path([(x0 + i * s, y0), (x0 + i * s, y0 + side * s)], 0.7, grey=grey)

    def files(self):
        yield self.name + ".svg", "\n".join(self.svg + ["</svg>"]) + "\n"
        yield self.name + ".tikz", "\n".join(self.tikz + [r"\end{tikzpicture}"]) + "\n"


def place(x0, y0, side, s):
    """Cell (x, y), counted from the lower left, to the middle of its square."""
    return lambda c: (x0 + (c[0] + 0.5) * s, y0 + (side - c[1] - 0.5) * s)


# ---------------------------------------------------------------- the 6 x 6 tour for k = 5
p1, s = Picture("tour6", "A closed tour of the 5-prince on the 6 x 6 board", 620, 290, 0.0180), 45
t = tour(3, 5)
at, at2 = place(10, 10, 6, s), place(340, 10, 6, s)
p1.grid(10, 10, 6, s, 1)
p1.grid(340, 10, 6, s)
for i, c in enumerate(t):
    p1.text(*at(c), str(i + 1), size=18)
p1.path([at2(c) for c in t + t[:1]], 1.3)
for c in t:
    p1.dot(*at2(c), 3.4)

# ---------------------------------------------------------------- the levels, and the four paths of level 2, for k = 7
n, k, level = 4, 7, 2
p2, s = Picture("levels", "Levels on the 8 x 8 board, and the four paths of level 2", 800, 380, 0.0180), 45


def turn(c, j):
    for _ in range(j):
        c = (k - c[1], c[0])
    return c


def a(j, c, i):
    return turn((i, c - i), j)


def b(j, c, i):
    return turn((n + i, n + c - 1 - i), j)


at, at2 = place(10, 10, 8, s), place(430, 10, 8, s)
for c in [a(j, level, i) for j in range(4) for i in range(level + 1)] + [b(j, level, i) for j in range(4) for i in range(level)]:
    p2.box(at(c)[0] - s / 2, at(c)[1] - s / 2, s, s, 0.18)
p2.grid(10, 10, 8, s, 1)
p2.grid(430, 10, 8, s)
for c in range(n):
    for j in range(4):
        for i in range(c + 1):
            p2.text(*at(a(j, c, i)), str(c), size=18)
        for i in range(c):
            p2.text(*at(b(j, c, i)), f"{c}'", rf"${c}'$", size=18)
for j, style in enumerate(("solid", "dashed", "dotted", "solid")):
    path = [q for i in range(level) for q in (a(j, level, i), b(j, level, i))] + [a(j, level, level)]
    p2.path([at2(q) for q in path], 2.6 if j != 3 else 0.9, style)
for j in range(4):
    for i in range(level + 1):
        p2.dot(*at2(a(j, level, i)), 5)
    for i in range(level):
        p2.dot(*at2(b(j, level, i)), 5, False)

# ---------------------------------------------------------------- a frame with one switch (k = 5, m = 7), and switch (R) (k = 3, m = 9)
p3 = Picture("frame", "Left: one frame and the switch Q3. Right: the switch R", 800, 400, 0.0185)


def ring(m):
    return [(t, 0) for t in range(m)] + [(m, t) for t in range(m)] + [(m - t, m) for t in range(m)] + [(0, m - t) for t in range(m)]


def frame_picture(pic, x0, y0, m, k, s, removed, added, names):
    to = place(x0, y0, m + 1, s)
    pic.box(x0 + s, y0 + s, (m - 1) * s, (m - 1) * s, 0.12)
    pic.grid(x0, y0, m + 1, s)
    r = ring(m)
    cut = [frozenset(e) for e in removed]
    for p in range(4 * m):
        c, d = r[p], r[(p + k) % (4 * m)]
        style = ("dashed", 2.2) if frozenset((c, d)) in cut else ("solid", 0.8)
        side = c[0] == d[0] or c[1] == d[1]
        if side:                                # arcs outside the board, so that they can be told apart
            (x, y), (z, w) = to(c), to(d)
            out = {(0, -1): (0, 1), (1, 0): (1, 0), (0, 1): (0, -1), (-1, 0): (-1, 0)}[
                (0, -1) if c[1] == d[1] == 0 else (1, 0) if c[0] == d[0] == m else (0, 1) if c[1] == d[1] == m else (-1, 0)]
            h = s * 1.45
            pic.path([(x, y), (z, w)], style[1], style[0], bend=((x + z) / 2 + out[0] * h, (y + w) / 2 + out[1] * h))
        else:
            pic.path([to(c), to(d)], style[1], style[0])
    for c, d in removed:
        if frozenset((c, d)) not in {frozenset((r[p], r[(p + k) % (4 * m)])) for p in range(4 * m)}:
            if c[1] == d[1]:
                (x, y), (z, w) = to(c), to(d)
                pic.path([(x, y), (z, w)], 2.2, "dashed", bend=((x + z) / 2, y - s * 1.1))
            else:
                pic.path([to(c), to(d)], 2.2, "dashed")
    for c, d in added:
        pic.path([to(c), to(d)], 3)
    for c in r:
        pic.dot(*to(c), 3.4)
    for c, (name, tex, dx, dy) in names.items():
        pic.dot(*to(c), 5, False)
        pic.text(to(c)[0] + dx, to(c)[1] + dy, name, tex)


frame_picture(p3, 30, 35, 7, 5, 42, [((3, 0), (0, 2)), ((1, 3), (4, 1))], [((3, 0), (1, 3)), ((0, 2), (4, 1))],
              {(3, 0): ("u", "$u$", 14, 8), (0, 2): ("v", "$v$", 0, 17), (1, 3): ("u'", "$u'$", 0, -17), (4, 1): ("v'", "$v'$", 14, -12)})
frame_picture(p3, 440, 35, 9, 3, 34, [((0, 0), (3, 0)), ((2, 1), (5, 1))], [((0, 0), (2, 1)), ((3, 0), (5, 1))],
              {(0, 0): ("u", "$u$", 1, -15), (3, 0): ("v", "$v$", -6, -14), (2, 1): ("u'", "$u'$", -4, -17), (5, 1): ("v'", "$v'$", 12, -13)})

for pic in (p1, p2, p3):
    for name, new in pic.files():
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            if not os.path.isfile(path) or open(path, encoding="utf-8").read() != new:
                sys.exit(f"figure: {name} is missing or differs")
        else:
            open(path, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
