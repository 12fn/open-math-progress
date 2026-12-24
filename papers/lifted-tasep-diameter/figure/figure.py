"""Draws paths.tikz (paper) and paths.svg (README), two paths of the lifted TASEP, and blocks.tikz (paper), the notation.
The configurations of the paths come from executed steps.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "check"))
from tasep import Walk

RED, GREY = "#c23b22", "#a8a8a8"


def record(x, a, L, stages):
    """Positions and pointer label after each stage."""
    w = Walk(x, a, L)
    rows = [(tuple(w.w), w.p)]
    for stage in stages:
        stage(w)
        rows.append((tuple(w.w), w.p))
    return rows, len(w.word)


def left():
    """From A to B for N = 4, L = 7 (labels 0..3 here, 1..4 in the picture)."""
    def sweep(w):
        for o in (3, 2, 1, 0):
            w.move(o, o + 3, o > 0)
    rows, n = record((0, 1, 2, 3), 0, 7, [lambda w: w.push(0, 3), sweep, lambda w: w.push(0, 2)])
    assert n == 17 and rows[-1] == ((3, 4, 5, 6), 2)
    return rows


def right():
    """The same sites 0, 1, 4, 5 of 9, but the pointer goes from label 2 to label 3, across the free sites."""
    def room(w):
        w.move(1, 2, True)
    def others(w):
        w.move(0, 1, True), w.move(-1, 0, True), w.move(-2, -4, True)
    def follow(w):
        w.move(1, 4), w.hand(1)
    rows, n = record((0, 1, 4, 5), 1, 9, [room, others, follow])
    assert n == 10 and rows[-1] == ((1, 4, 5, 9), 2)
    return rows


class Tikz:
    def __init__(self):
        self.o = [r"\begin{tikzpicture}[x=.41cm,y=-.41cm,line cap=round,font=\footnotesize]",
                  r"\definecolor{ptr}{HTML}{C23B22}"]

    def line(self, x1, y1, x2, y2, kind):
        style = {"site": "black!30,thin", "move": "black!45,thin", "ring": "black!55,dashed,thin"}[kind]
        self.o.append(rf"\draw[{style}] ({x1:.2f},{y1:.2f}) -- ({x2:.2f},{y2:.2f});")

    def ball(self, x, y, text, kind):
        style = {"ptr": "draw=ptr,fill=ptr,text=white", "own": "draw=black!75,fill=white", "copy": "draw=black!25,fill=white,text=black!35",
                 "ptrcopy": "draw=ptr!45,fill=ptr!12,text=ptr!60"}[kind]
        self.o.append(rf"\node[circle,inner sep=0pt,minimum size=.35cm,font=\scriptsize,{style}] at ({x:.2f},{y:.2f}) {{{text}}};")

    def text(self, x, y, text, mid=False):
        self.o.append(rf"\node[{'anchor=mid' if mid else 'anchor=mid west'},inner sep=0pt] at ({x:.2f},{y:.2f}) {{{text}}};")

    def end(self):
        return "\n".join(self.o + [r"\end{tikzpicture}", ""])


class Svg:
    U = 22

    def __init__(self):
        self.o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 226" font-family="sans-serif" font-size="13">',
                  '<rect width="800" height="226" fill="#ffffff"/>']

    def at(self, x, y):
        return 16 + self.U * x, 34 + self.U * y

    def line(self, x1, y1, x2, y2, kind):
        (a, b), (c, d) = self.at(x1, y1), self.at(x2, y2)
        style = {"site": 'stroke="#cccccc"', "move": 'stroke="#999999"', "ring": 'stroke="#777777" stroke-dasharray="4 3"'}[kind]
        self.o.append(f'<path d="M{a:.1f} {b:.1f}L{c:.1f} {d:.1f}" {style}/>')

    def ball(self, x, y, text, kind):
        a, b = self.at(x, y)
        fill, stroke, ink = {"ptr": (RED, RED, "#ffffff"), "own": ("#ffffff", "#333333", "#222222"), "copy": ("#ffffff", "#cccccc", GREY),
                             "ptrcopy": ("#f8e7e4", "#e0a498", "#d08a7c")}[kind]
        self.o.append(f'<circle cx="{a:.1f}" cy="{b:.1f}" r="9.5" fill="{fill}" stroke="{stroke}"/>')
        self.o.append(f'<text x="{a:.1f}" y="{b + 4.2:.1f}" text-anchor="middle" font-size="12" fill="{ink}">{text}</text>')

    def text(self, x, y, text, mid=False):
        a, b = self.at(x, y)
        self.o.append(f'<text x="{a:.1f}" y="{b + 4.5:.1f}"{" text-anchor=" + chr(34) + "middle" + chr(34) if mid else ""}>{text}</text>')

    def end(self):
        return "\n".join(self.o + ["</svg>", ""])


def panel(g, x0, rows, L, first, last, notes, title):
    """Sites first..last of the unrolled ring, one row for each configuration. Copies of the particles are pale."""
    gap, N = 2.6, len(rows[0][0])
    g.text(x0 + (last - first) / 2, -1.15, title, True)
    ends = [s - .5 for s in range(0, last + 2, L) if first < s <= last]
    for s in ends:
        g.line(x0 + s - first, -.6, x0 + s - first, gap * (len(rows) - 1) + .6, "ring")
    for r, (w, p) in enumerate(rows):
        y = gap * r
        for s in range(first, last + 1):
            g.line(x0 + s - first - .32, y + .56, x0 + s - first + .32, y + .56, "site")
        if r + 1 < len(rows):
            for i in range(-N, 2 * N):
                u, v = (q[i % N] + i // N * L for q in (w, rows[r + 1][0]))
                if first <= u and v <= last:
                    dx, dy = v - u, gap
                    n = (dx * dx + dy * dy) ** .5
                    k = .5 / n
                    g.line(x0 + u - first + dx * k, y + dy * k + .1, x0 + v - first - dx * k, y + gap - dy * k, "move")
        for i in range(-N, 2 * N):
            s = w[i % N] + i // N * L
            if first <= s <= last:
                kind = "own" if 0 <= s < L else "copy"
                if i % N == p:
                    kind = "ptr" if kind == "own" else "ptrcopy"
                g.ball(x0 + s - first, y, i % N + 1, kind)
        if r:
            g.text(x0 + last - first + 1, y - gap / 2, notes[r - 1])


def blocks():
    """Start X above, target Y below, for L = 14: a block of size 3, a static label, a block of size 2, and two walls."""
    x, y, L = (0, 1, 3, 6, 9, 10), (2, 4, 5, 6, 11, 12), 14
    J = [i for i in range(6) if y[i] < (x + (L,))[i + 1]]
    holes = [(x + (L,))[i + 1] - 1 - y[i] for i in J]
    assert J == [2, 3, 5] and holes == [0, 2, 1] and (3 + 0 + 2) + sum(holes) == L - 6
    g = Tikz()
    for v in (0, 2.6):
        for s in range(L + 1):
            g.line(s - .32, v + .56, s + .32, v + .56, "site")
    g.line(L - .5, -.6, L - .5, 3.2, "ring")
    for i in range(6):
        dx, n = y[i] - x[i], ((y[i] - x[i]) ** 2 + 2.6 ** 2) ** .5
        g.line(x[i] + dx * .5 / n, 1.4 / n, y[i] - dx * .5 / n, 2.6 - 1.3 / n, "move")
        g.ball(x[i], 0, i + 1, "own")
        g.ball(y[i], 2.6, i + 1, "own")
    g.ball(L, 0, 7, "copy")
    g.text(-1.6, 0, "$X$")
    g.text(-1.6, 2.6, "$Y$")
    for first, last, text in ((0, 5, "block, $h=3$"), (6, 6, "static"), (9, 12, "block, $h=2$")):
        g.o.append(rf"\draw[black!70] ({first - .4},3.55) -- ({first - .4},3.8) -- ({last + .4},3.8) -- ({last + .4},3.55);")
        g.text((first + last) / 2, 4.45, text, True)
    for s, text in ((7.5, "$e_4=2$"), (13, "$e_6=1$")):
        g.text(s, -1.1, text, True)
    for s in (7, 8, 13):
        g.o.append(rf"\fill[ptr!18] ({s - .4},-.5) rectangle ({s + .4},3.12);")
    k = next(n for n, t in enumerate(g.o) if "fill[ptr!18]" in t)
    g.o = g.o[:2] + g.o[k:] + g.o[2:k]
    return g.end()


def draw(g):
    panel(g, 0, left(), 7, 0, 6, ("3 passes", "12 advances", "2 passes"), "from A to B")
    panel(g, 12.2, right(), 9, 0, 14, ("1 advance", "6 advances", "2 advances, 1 pass"), "one extra turn")
    return g.end()


if __name__ == "__main__":
    bad = 0
    for name, text in (("paths.tikz", draw(Tikz())), ("paths.svg", draw(Svg())), ("blocks.tikz", blocks())):
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            same = os.path.exists(path) and open(path, encoding="utf-8").read() == text
            print(("ok   " if same else "DIFFERENT  ") + "figure/" + name)
            bad |= not same
        else:
            open(path, "w", encoding="utf-8").write(text)
    sys.exit(bad)
