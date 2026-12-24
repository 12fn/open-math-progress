"""Draws the two figures: levels (C_3 and K_5 with the levels of the current) and chords (two chord diagrams with their
interlace graphs). Standard library only. Writes *.svg (README) and *.tikz (paper). With "check" it only compares."""
import os
import sys
from math import cos, pi, sin

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from critgroups import interlace, jacobian, plus_one, quasi_trees, smith  # noqa: E402

BLUE, RED, GREY = "#1f5fa8", "#b5361c", "#8a8a8a"
BANDS = ("#ffffff", "#eef3fa", "#dbe7f5")


class Picture:
    def __init__(self, name, w, h, title, scale=0.0175):
        self.name = name
        self.svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
                    'font-family="Helvetica,Arial,sans-serif" fill="black">', f"<title>{title}</title>",
                    f'<rect width="{w}" height="{h}" fill="white"/>']
        self.tikz = ["% written by figure/figure.py", rf"\begin{{tikzpicture}}[x={scale}cm,y=-{scale}cm]"]
        for c in (BLUE, RED, GREY) + BANDS:
            self.tikz.insert(1, rf"\definecolor{{c{c[1:]}}}{{HTML}}{{{c[1:].upper()}}}")

    def rect(self, x, y, w, h, fill):
        self.svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}"/>')
        self.tikz.append(rf"\fill[c{fill[1:]}] ({x},{y}) rectangle ({x + w},{y + h});")

    def line(self, p, q, color, width=2.0, bend=None, dash=False):
        """Straight, or a quadratic curve with control point bend."""
        path = f"M {p[0]:.1f} {p[1]:.1f} " + (f"L {q[0]:.1f} {q[1]:.1f}" if bend is None else
                                              f"Q {bend[0]:.1f} {bend[1]:.1f} {q[0]:.1f} {q[1]:.1f}")
        self.svg.append(f'<path d="{path}" fill="none" stroke="{color}" stroke-width="{width}"'
                        + (' stroke-dasharray="6 5"' if dash else "") + "/>")
        opt = f"c{color[1:]},line width={width * 0.45:.2f}pt" + (",dashed" if dash else "")
        if bend is None:
            self.tikz.append(rf"\draw[{opt}] ({p[0]:.1f},{p[1]:.1f}) -- ({q[0]:.1f},{q[1]:.1f});")
        else:                                       # the same curve as a cubic
            c1 = [p[i] + 2 * (bend[i] - p[i]) / 3 for i in (0, 1)]
            c2 = [q[i] + 2 * (bend[i] - q[i]) / 3 for i in (0, 1)]
            self.tikz.append(rf"\draw[{opt}] ({p[0]:.1f},{p[1]:.1f}) .. controls ({c1[0]:.1f},{c1[1]:.1f}) and "
                             rf"({c2[0]:.1f},{c2[1]:.1f}) .. ({q[0]:.1f},{q[1]:.1f});")

    def circle(self, x, y, r, fill="none", stroke="black", width=1.6):
        self.svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>')
        f = "" if fill == "none" else f"fill={'black' if fill == 'black' else 'white'},"
        self.tikz.append(rf"\draw[{f}line width={width * 0.45:.2f}pt] ({x:.1f},{y:.1f}) circle[radius={r}];")

    def text(self, x, y, s, tex, anchor="middle", size=16, color=None):
        fill = f' fill="{color}"' if color else ""
        self.svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="{size}" text-anchor="{anchor}"{fill}>{s}</text>')
        where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
        c = f",text=c{color[1:]}" if color else ""
        self.tikz.append(rf"\node[font=\small,inner sep=0pt{where}{c}] at ({x:.1f},{y:.1f}) {{{tex}}};")

    def finish(self):
        for ext, body in (("svg", self.svg + ["</svg>"]), ("tikz", self.tikz + [r"\end{tikzpicture}"])):
            file, new = os.path.join(here, f"{self.name}.{ext}"), "\n".join(body) + "\n"
            if sys.argv[1:] == ["check"]:
                if not os.path.isfile(file) or open(file, encoding="utf-8").read() != new:
                    sys.exit(f"figure: {self.name}.{ext} is missing or differs")
            else:
                with open(file, "w", encoding="utf-8") as f:
                    f.write(new)


# ---- levels
assert jacobian(3, [(0, 1), (0, 2), (1, 2)]) == (3,)
assert jacobian(5, [(i, j) for j in range(5) for i in range(j)]) == (5, 5, 5)
P = Picture("levels", 780, 372, "The triangle and K5 with the levels of the potential", 0.0145)
Y = {2: 78, 1: 186, 0: 294}
P.rect(0, 40, 780, 92, BANDS[2])
P.rect(0, 132, 780, 108, BANDS[1])
for k, y in Y.items():
    P.text(4, y, f"potential {k}", f"potential ${k}$", "start", 15)


def number(x, y, s, color=BLUE):
    P.text(x, y, s, f"${s}$", color=color)


A, B, C = (190, Y[2]), (190, Y[0]), (134, Y[1])
P.line(A, B, RED, 5)
P.line(A, C, BLUE, 2.4)
P.line(C, B, BLUE, 2.4)
number(207, 186, "2", RED)
number(149, 130, "1")
number(149, 242, "1")
for (x, y), s, dx, dy in ((A, "a", 0, -20), (B, "b", 0, 22)):
    P.circle(x, y, 5, "black")
    P.text(x + dx, y + dy, s, f"${s}$")
P.circle(*C, 5, "black")
P.text(168, 20, "triangle: d = 3, 3 trees", "triangle: $d=3$, three trees")
P.text(168, 350, "each level: 2 + 1 = 3", "each level: $2+1=3$")

A, B = (500, Y[2]), (500, Y[0])
M = [(360, Y[1]), (470, Y[1]), (580, Y[1])]
P.line(M[0], M[1], GREY, 1.6, dash=True)
P.line(M[1], M[2], GREY, 1.6, dash=True)
P.line(M[0], M[2], GREY, 1.6, bend=(470, Y[1] + 62), dash=True)
P.line(A, B, RED, 5, bend=(800, Y[1]))
for c in M:
    P.line(A, c, BLUE, 2.4)
    P.line(c, B, BLUE, 2.4)
number(668, 186, "2", RED)
for x, y in ((414, 130), (474, 130), (551, 130), (414, 246), (474, 246), (551, 246)):
    number(x, y, "1")
for x, y in [A, B] + M:
    P.circle(x, y, 5, "black")
P.text(500, Y[2] - 20, "a", "$a$")
P.text(500, Y[0] + 22, "b", "$b$")
P.text(520, 20, "complete graph on five points: d = 5, 125 trees", r"complete graph $K_5$: $d=5$, $125$ trees")
P.text(520, 350, "each level: 2 + 1 + 1 + 1 = 5", "each level: $2+1+1+1=5$")
P.finish()

# ---- chords
P = Picture("chords", 780, 250, "Two chord diagrams and their interlace graphs", 0.0165)
R = 82


def diagram(cx, cy, word):
    P.circle(cx, cy, R)
    at = {}
    for i, c in enumerate(word):
        t = -pi / 2 - pi / 6 + 2 * pi * i / len(word)
        at.setdefault(c, []).append((cx + R * cos(t), cy + R * sin(t), t))
    for (c, (p, q)), col in zip(at.items(), (BLUE, RED, GREY)):
        P.line(p[:2], q[:2], col, 3)
        for x, y, t in (p, q):
            P.text(cx + (R + 15) * cos(t), cy + (R + 15) * sin(t), c, f"${c}$", color=col)


def interlace_graph(cx, cy, word):
    M = interlace(word)
    pts = [(cx - 42, cy + 32), (cx, cy - 38), (cx + 42, cy + 32)]
    for i in range(3):
        for j in range(i):
            if M[i][j]:
                P.line(pts[i], pts[j], "#8a8a8a", 2.2)
    for (x, y), c, dx, dy in zip(pts, "abc", (-16, 0, 16), (8, -18, 8)):
        P.circle(x, y, 5, "black")
        P.text(x + dx, y + dy, c, f"${c}$")


for cx, word, group, tex, trees in ((112, "abcabc", (2, 2), r"$K=\mathbb Z/2\oplus\mathbb Z/2$", 4), (512, "abacbc", (3,), r"$K=\mathbb Z/3$", 3)):
    assert smith(plus_one(interlace(word))) == group and len(quasi_trees(word)) == trees
    diagram(cx, 118, word)
    interlace_graph(cx + 172, 108, word)
    P.text(cx + 172, 176, "crossing pairs", "crossing pairs", size=14)
    P.text(cx + 86, 236, "K = " + " + ".join(f"Z/{g}" for g in group) + f", {trees} quasi-trees",
           tex + f", {['three', 'four'][trees - 3]} quasi-trees")
P.finish()
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
