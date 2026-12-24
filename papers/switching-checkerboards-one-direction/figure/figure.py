"""Draws the figures of the paper, black and white. Standard library only.
Writes every picture as .svg (README) and as .tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from switches import DIR, around, corners, find_disc, pits, sides, split

DASH = {"solid": "", "dashed": "6 4", "dotted": "1.5 4"}
TIKZ = {"solid": "", "dashed": ",dash pattern=on 3.2pt off 2.2pt", "dotted": ",dash pattern=on 0.8pt off 2.1pt"}


def shade(grey):
    return "#%02x%02x%02x" % ((round(255 * (1 - grey)),) * 3)


class Picture:
    """One unit is one pixel in the svg file. y counts downwards. grey: 0 is white, 1 is black."""

    def __init__(self, name, title, w, h, cm):
        self.name = name
        self.svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
                    'font-family="Helvetica,Arial,sans-serif" fill="black">', f"<title>{title}</title>",
                    f'<rect width="{w}" height="{h}" fill="white"/>']
        self.tikz = ["% written by figure/figure.py", rf"\begin{{tikzpicture}}[x={cm}cm,y=-{cm}cm]"]

    def path(self, pts, width=1.0, style="solid", grey=1.0):
        d = f' stroke-dasharray="{DASH[style]}"' if DASH[style] else ""
        self.svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in pts)
                        + f'" fill="none" stroke="{shade(grey)}" stroke-width="{width}" stroke-linejoin="round"{d}/>')
        self.tikz.append(rf"\draw[line width={width * 0.55:.2f}pt,line join=round,draw=black!{round(100 * grey)}{TIKZ[style]}] "
                         + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + ";")

    def area(self, pts, fill, line=0.0):
        s = f' stroke="black" stroke-width="{line}" stroke-linejoin="round"' if line else ""
        self.svg.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in pts) + f'" fill="{shade(fill)}"{s}/>')
        t = rf"\filldraw[line width={line * 0.55:.2f}pt,line join=round,fill=black!{round(100 * fill)}]" if line else rf"\fill[black!{round(100 * fill)}]"
        self.tikz.append(t + " " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in pts) + " -- cycle;")

    def head(self, a, b, size=7.0):
        """An arrow head at b, pointing from a to b."""
        n = ((b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2) ** 0.5
        u, v = (b[0] - a[0]) / n, (b[1] - a[1]) / n
        self.area([b, (b[0] - size * u + size * 0.42 * v, b[1] - size * v - size * 0.42 * u),
                   (b[0] - size * u - size * 0.42 * v, b[1] - size * v + size * 0.42 * u)], 1)

    def dot(self, x, y, r=4.0, full=True):
        self.svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{"black" if full else "white"}" stroke="black" stroke-width="1.2"/>')
        self.tikz.append(rf"\filldraw[line width=0.6pt,fill={'black' if full else 'white'}] ({x:.1f},{y:.1f}) circle[radius={r}];")

    def text(self, x, y, s, tex=None, size=15, white=False):
        """white: on a white disc, so that lines do not run through the text."""
        if white:
            self.svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{size * 0.55:.1f}" fill="white"/>')
        self.svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="middle">{s}</text>')
        font = "small" if size >= 15 else "footnotesize" if size >= 13 else "scriptsize"
        self.tikz.append(rf"\node[font=\{font},inner sep={'0.9pt,circle,fill=white' if white else '0pt'}] at ({x:.1f},{y:.1f}) {{{tex or s}}};")

    def files(self):
        yield self.name + ".svg", "\n".join(self.svg + ["</svg>"]) + "\n"
        yield self.name + ".tikz", "\n".join(self.tikz + [r"\end{tikzpicture}"]) + "\n"


def cells(rows):
    return {(i, k): int(t) for i, row in enumerate(rows.split("/")) for k, t in enumerate(row) if t != "0"}


def cell(p, x0, y0, s, x, grey):
    i, k = x
    p.area([(x0 + k * s, y0 + i * s), (x0 + (k + 1) * s, y0 + i * s), (x0 + (k + 1) * s, y0 + (i + 1) * s), (x0 + k * s, y0 + (i + 1) * s)], grey)


def lines(p, x0, y0, s, rows, columns, grey=0.45):
    for i in range(rows + 1):
        p.path([(x0, y0 + i * s), (x0 + columns * s, y0 + i * s)], 0.7, grey=grey)
    for k in range(columns + 1):
        p.path([(x0 + k * s, y0), (x0 + k * s, y0 + rows * s)], 0.7, grey=grey)


def border(p, x0, y0, s, D, width):
    """The boundary of the set D of cells."""
    for i, k in sorted(D):
        for (a, b), e in (((-1, 0), ((0, 0), (0, 1))), ((1, 0), ((1, 0), (1, 1))), ((0, -1), ((0, 0), (1, 0))), ((0, 1), ((0, 1), (1, 1)))):
            if (i + a, k + b) not in D:
                p.path([(x0 + (k + v) * s, y0 + (i + u) * s) for u, v in e], width)


def blocks(p, x0, y0, s, h, T, rows, columns, dark=()):
    """The landscape: a tower of T blocks on every cell, seen from the lower right corner."""
    def at(i, k, t):
        return x0 + (k - i) * s * 0.87, y0 + (k + i) * s * 0.5 - t * h
    for i in range(rows):
        for k in range(columns):
            t = T.get((i, k), 0)
            for n in range(t):
                if T.get((i + 1, k), 0) <= n:
                    p.area([at(i + 1, k, n), at(i + 1, k + 1, n), at(i + 1, k + 1, n + 1), at(i + 1, k, n + 1)], 0.45, 0.8)
                if T.get((i, k + 1), 0) <= n:
                    p.area([at(i, k + 1, n), at(i + 1, k + 1, n), at(i + 1, k + 1, n + 1), at(i, k + 1, n + 1)], 0.25, 0.8)
            p.area([at(i, k, t), at(i, k + 1, t), at(i + 1, k + 1, t), at(i + 1, k, t)], 0.75 if (i, k) in dark else 0.0, 0.8)


HILL, ROWS, COLUMNS = cells("011111/133321/011110/010011"), 4, 6
START = [[int(z) for z in row] for row in "1001011/0011111/1100000/0010001/1100110".split("/")]
RING = cells("111/101/111")
TAB = cells("0111/1101/0111")
DISC, JOINED = find_disc(HILL, START)
assert not pits(HILL, 5, 7) and pits(RING, 4, 4) == [(1, 1, 0)] and len(DISC) == 11 and JOINED == 1

# ---------------------------------------------------------------- 1. the landscape
p1, s = Picture("landscape", "Left, a matrix M and its heights T. Middle, T as a landscape. Right, a landscape with a pit", 920, 270, 0.0158), 45
x0, y0 = 25, 45
lines(p1, x0, y0, s, ROWS, COLUMNS)
for i in range(ROWS):
    for k in range(COLUMNS):
        p1.text(x0 + (k + 0.5) * s, y0 + (i + 0.5) * s, str(HILL.get((i, k), 0)), size=17)
for r in range(ROWS + 1):
    for c in range(COLUMNS + 1):
        m = sum(e * HILL.get(x, 0) for x, e in around((r, c)))
        assert abs(m) <= 1
        if m:
            p1.text(x0 + c * s, y0 + r * s, "+" if m > 0 else "−", "$+$" if m > 0 else "$-$", size=16, white=True)
        else:
            p1.dot(x0 + c * s, y0 + r * s, 2.0)
blocks(p1, 492, 72, 38, 21, HILL, ROWS, COLUMNS)
blocks(p1, 806, 90, 38, 21, RING, 3, 3, {(1, 1)})

# ---------------------------------------------------------------- 2. the walk
p2, s = Picture("walk", "Left, the rule of the walk at a vertex. Right, the arcs of a landscape and a closed walk", 920, 285, 0.0158), 44


def local(x, y, names, paths, s=44):
    """The four cells at a vertex: names NW, NE, SW, SE, and passages (points in units of s)."""
    lines(p2, x, y, s, 2, 2)
    for (a, b), n in zip(((0, 0), (0, 1), (1, 0), (1, 1)), names):
        p2.text(x + (b + 0.5) * s, y + (a + 0.5) * s, n, "$" + n.replace("′", "'") + "$", size=15)
    for pts in paths:
        q = [(x + a * s, y + b * s) for a, b in pts]
        p2.path(q, 3.4)
        p2.head(q[-2], q[-1], 13)


Y = ("y′", "u′", "y", "u")
local(25, 25, Y, [[(1, 2), (1, 0)]])
local(165, 25, Y, [[(1, 2), (1, 1), (0, 1)]])
local(305, 25, Y, [[(1, 2), (1, 1), (2, 1)]])
for x, a in ((25, "straight"), (165, "left"), (305, "right")):
    p2.text(x + 44, 131, a, size=13)
W = ("y", "x", "z", "w")
local(95, 165, W, [[(0, 1), (2, 1)], [(1, 2), (1, 0)]])
local(235, 165, W, [[(0, 1), (0.9, 1), (0.9, 0)], [(1.1, 2), (1.1, 1), (2, 1)]])
p2.path([(195, 209), (222, 209)], 1.2)
p2.head((195, 209), (225, 209), 9)
p2.text(209, 271, "a double vertex", size=13)
x0, y0, s = 500, 25, 57
for x in sorted(DISC):
    cell(p2, x0, y0, s, x, 0.14)
lines(p2, x0, y0, s, ROWS, COLUMNS, 0.25)
for r in range(ROWS + 1):
    for c in range(COLUMNS + 1):
        for d, (a, b) in enumerate(DIR):
            left, right = sides((r, c), d)
            if HILL.get(left, 0) > HILL.get(right, 0):
                e, f = (x0 + c * s, y0 + r * s), (x0 + (c + b) * s, y0 + (r + a) * s)
                bold = left in DISC and right not in DISC
                p2.path([e, f], 3.4 if bold else 1.1)
                m = tuple(u + (v - u) * (0.66 if bold else 0.6) for u, v in zip(e, f))
                p2.head(e, m, 13 if bold else 9)
for i in range(ROWS):
    for k in range(COLUMNS):
        p2.text(x0 + (k + 0.5) * s, y0 + (i + 0.5) * s, str(HILL.get((i, k), 0)), size=17)

# ---------------------------------------------------------------- 3. the two kinds of chords
p3, s = Picture("chord", "A region cut along a chord. Left, the free corner e. Right, both ends are reflex corners", 700, 222, 0.0135), 56
for x0, c in ((25, (3, 2)), (395, (3, 4))):
    y0 = 25
    A, B, e = split(DISC, c)
    lower, upper = (A, B) if min(i for i, _ in A) == 3 else (B, A)
    for D, g in ((upper, 0.12), (lower, 0.3)):
        for x in sorted(D):
            cell(p3, x0 - s, y0 - s, s, x, g)
    p3.path([(x0 + (v[1] - 1) * s, y0 + (v[0] - 1) * s) for v in (c, e)], 2.0, "dashed")
    border(p3, x0 - s, y0 - s, s, DISC, 2.4)
    free = e not in corners(DISC)
    assert free == (c == (3, 2))
    for v, n in ((c, "c"), (e, "e")):
        p3.dot(x0 + (v[1] - 1) * s, y0 + (v[0] - 1) * s, 4.5, not (free and n == "e"))
        side = {(3, 1): -1, (3, 2): 1, (3, 4): -1, (3, 5): 1}[v]
        p3.text(x0 + (v[1] - 1) * s + 13 * side, y0 + (v[0] - 1) * s + (12 if v != (3, 5) else -12), n, f"${n}$")
    signs = [(v, sign) for D in (upper, lower) for v, sign in sorted(corners(D).items()) if v in (c, e)]
    for D in (upper, lower):
        for v, sign in sorted(corners(D).items()):
            if v in (c, e):
                near = [x for x, _ in around(v) if x in D]
                x = near[0] if len(near) == 1 else [x for x in near if (x[0], 2 * v[1] - 1 - x[1]) in near and (2 * v[0] - 1 - x[0], x[1]) in near][0]
                p3.text(x0 + (v[1] - 1 + (0.3 if x[1] >= v[1] else -0.3)) * s, y0 + (v[0] - 1 + (0.27 if x[0] >= v[0] else -0.27)) * s,
                        "+" if sign > 0 else "−", "$+$" if sign > 0 else "$-$", size=16)

# ---------------------------------------------------------------- 4. the ring with a tab
p4, s = Picture("tab", "The ring with a tab: the four orders of the switches", 920, 190, 0.0150), 48
PARTS = {"first": {(1, 0), (1, 1)}, "top": {(0, 1), (0, 2), (0, 3)}, "mid": {(1, 3)}, "bot": {(2, 1), (2, 2), (2, 3)}}
PLACE = {"first": (1.0, 1.5), "top": (2.5, 0.5), "mid": (3.5, 1.5), "bot": (2.5, 2.5)}
GREY = {"first": 0.0, "top": 0.12, "mid": 0.3, "bot": 0.12}
assert set().union(*PARTS.values()) == set(TAB)
for n, ((d, e), order) in enumerate((((0, 0), "top mid bot"), ((0, 1), "bot top mid"), ((1, 0), "mid top bot"), ((1, 1), "bot mid top"))):
    x0, y0 = 10 + 232 * n, 10
    for name, D in PARTS.items():
        for x in sorted(D):
            cell(p4, x0, y0, s, x, GREY[name])
    for name, D in PARTS.items():
        border(p4, x0, y0, s, D, 2.2)
        k, i = PLACE[name]
        p4.text(x0 + k * s, y0 + i * s, str((["first"] + order.split()).index(name) + 1), size=19)
    for r, v in ((1, d), (2, e)):
        p4.text(x0 + 4 * s, y0 + r * s, str(v), size=15, white=True)
    p4.text(x0 + 2 * s, y0 + 3 * s + 20, f"d = {d}, e = {e}", f"$d={d}$, $e={e}$", size=15)

bad = 0
for p in (p1, p2, p3, p4):
    for name, content in p.files():
        file = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            old = open(file, encoding="utf-8").read() if os.path.exists(file) else None
            if old != content:
                print("DIFFERENT:", name)
                bad = 1
        else:
            with open(file, "w", encoding="utf-8") as f:
                f.write(content)
if sys.argv[1:] == ["check"] and not bad:
    print("figures: all files agree with figure.py")
sys.exit(bad)
