"""The two figures, black and white. Standard library only.
covers.svg (README): the plane and the octahedron. proof.svg and proof.tikz (paper, Figure 1): the chains e_0, e_1, e_2 for d = 3, and the closed path of Lemma 3.
With the argument "check" it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
SUB = {"0": "₀", "1": "₁", "2": "₂"}


class Picture:
    def __init__(self, name, W, H, title, scale):
        self.name, self.scale = name, scale
        self.svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
                    f"<title>{title}</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
        self.tikz = ["% written by figure/figure.py", rf"\begin{{tikzpicture}}[x={scale}cm,y=-{scale}cm]"]

    def polygon(self, points, fill=None, width=0.8, closed=True, dashed=False):
        d = " L".join(f"{x:.1f},{y:.1f}" for x, y in points)
        grey = {None: "none", "light": "#dddddd", "dark": "#bbbbbb"}[fill]
        self.svg.append(f'<path d="M{d}{" Z" if closed else ""}" fill="{grey}" stroke="black" stroke-width="{width}"' + (' stroke-dasharray="5 4"' if dashed else "") + ' stroke-linejoin="round"/>')
        style = f"line width={width * 0.5:.2f}pt,line join=round" + (",dashed" if dashed else "") + {None: "", "light": ",fill=black!13", "dark": ",fill=black!27"}[fill]
        self.tikz.append(rf"\draw[{style}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + (" -- cycle;" if closed else ";"))

    def dot(self, x, y, r=4.5, open_=False):
        self.svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" stroke="black" stroke-width="1.4" fill="{"white" if open_ else "black"}"/>')
        self.tikz.append(rf"\draw[line width=0.7pt,fill={'white' if open_ else 'black'}] ({x:.1f},{y:.1f}) circle[radius={r}];")

    def text(self, x, y, s, tex, anchor="middle"):
        self.svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="16" text-anchor="{anchor}">{s}</text>')
        side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
        self.tikz.append(rf"\node[inner sep=0pt,font=\small{side}] at ({x:.1f},{y:.1f}) {{{tex}}};")

    def done(self, kinds):
        return [(f"{self.name}.{k}", "\n".join(self.svg + ["</svg>"] if k == "svg" else self.tikz + [r"\end{tikzpicture}"]) + "\n") for k in kinds]


def covers():
    p = Picture("covers", 800, 340, "Left: a diamond covered by four diamonds of half the size. Right: an octahedron, its six vertices and its eight face centres", 0.02)
    at = lambda x, y: (190 + 130 * x, 155 - 130 * y)
    for cx, cy, fill in ((0, 0.5, "light"), (0, -0.5, "light"), (0.5, 0, "dark"), (-0.5, 0, "dark")):
        p.polygon([at(cx + a / 2, cy + b / 2) for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1))], fill)
    p.polygon([at(1, 0), at(0, 1), at(-1, 0), at(0, -1)], width=2.6)
    for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1)):
        p.dot(*at(a, b))
    for a in (0.5, -0.5):
        for b in (0.5, -0.5):
            p.dot(*at(a, b), open_=True)
    p.dot(*at(0, 0), open_=True)
    p.text(190, 318, "4 to 8 copies: ratio 1/2", "")

    def view(x, y, z):                  # parallel projection; x to the right, y to the back, z up
        return 590 + 130 * (x + 0.36 * y), 155 - 130 * (z + 0.22 * y)
    V = {(i, s): view(*(s if i == j else 0 for j in range(3))) for i in range(3) for s in (1, -1)}
    hidden = [((1, 1), k) for k in ((0, 1), (0, -1), (2, 1), (2, -1))]
    for a, b in hidden:
        p.polygon([V[a], V[b]], closed=False, dashed=True)
    for a, b in [((1, -1), k) for k in ((0, 1), (0, -1), (2, 1), (2, -1))] + [((0, s), (2, t)) for s in (1, -1) for t in (1, -1)]:
        p.polygon([V[a], V[b]], closed=False, width=2.2)
    C = {(a, b, c): view(a / 3, b / 3, c / 3) for a in (1, -1) for b in (1, -1) for c in (1, -1)}
    for a in C:
        for b in C:
            if a < b and sum(s != t for s, t in zip(a, b)) == 1:
                p.polygon([C[a], C[b]], closed=False, width=0.9)
    for v in V.values():
        p.dot(*v)
    for c in C.values():
        p.dot(*c, open_=True)
    p.text(590, 318, "6 to 9 copies: ratio 2/3", "")
    return p.done(["svg"])


def proof():
    p = Picture("proof", 800, 350, "Left: a cube with a path of three edges from one corner to the opposite corner, and three shaded faces. Right: a square with a closed path through six of its eight values", 0.0165)

    def view(x, y, z):                  # x1 to the right, x2 to the back, x3 up
        return 175 + 88 * x + 46 * y, 175 - 88 * z - 34 * y
    m, q = -1, 1
    face = lambda *c: [view(*v) for v in c]
    p.polygon(face((m, m, m), (q, m, m), (q, m, q), (m, m, q)), "light")          # x2 = -1: [1,3]
    p.polygon(face((q, m, m), (q, q, m), (q, q, q), (q, m, q)), "dark")           # x1 = +1: [2,3]
    p.polygon(face((m, m, q), (q, m, q), (q, q, q), (m, q, q)), "light")          # x3 = +1: [1,2]
    p.polygon(face((m, m, m), (q, m, m), (q, q, m), (q, q, q)), width=5, closed=False)
    p.dot(*view(q, q, q), r=5.5)
    p.dot(*view(m, m, m), r=5.5, open_=True)
    x, y = view(m, m, m)
    p.text(x - 8, y + 18, "(−,−,−)", r"$(-,-,-)$")
    x, y = view(q, q, q)
    p.text(x + 12, y - 16, "(+,+,+)", r"$(+,+,+)$")
    x, y = view(0, m, m)
    p.text(x, y + 18, "[1]", "$[1]$")
    x, y = view(q, 0, m)
    p.text(x + 18, y + 10, "[2]", "$[2]$")
    x, y = view(q, q, 0)
    p.text(x + 20, y, "[3]", "$[3]$")
    x, y = view(0, m, 0)
    p.text(x, y, "[1,3]", "$[1,3]$")
    x, y = view(q, 0, 0)
    p.text(x, y, "[2,3]", "$[2,3]$")
    x, y = view(0, 0, q)
    p.text(x, y, "[1,2]", "$[1,2]$")

    a, b, t, u, k = 500, 690, 265, 75, 24          # left, right, bottom, top, half the distance of the two values at a corner
    p.polygon([(a, t), (b, t), (b, u), (a, u)], width=0.8, dashed=True)
    P = {"f00": (a - k, t + k), "g00": (a + k * 0.55, t - k * 0.55), "f10": (b - k * 0.8, t + k * 0.8), "g10": (b + k * 0.8, t - k * 0.8),
         "f01": (a - k * 0.8, u + k * 0.8), "g01": (a + k * 0.8, u - k * 0.8), "f11": (b - k * 0.55, u + k * 0.55), "g11": (b + k, u - k)}
    p.polygon([P[n] for n in ("g00", "f10", "g10", "f11", "g01", "f01")], width=2.6)
    shift = {"f00": (-20, 8), "g00": (16, -14), "f10": (-6, 18), "g10": (24, 2), "f01": (-22, 0), "g01": (6, -18), "f11": (-14, 14), "g11": (22, -6)}
    for n, (x, y) in P.items():
        p.dot(x, y, open_=n[0] == "g")
        dx, dy = shift[n]
        p.text(x + dx, y + dy, n[0] + "".join(SUB[c] for c in n[1:]), f"${n[0]}_{{{n[1:]}}}$")
    p.text(175, 338, "(a)", "(a)")
    p.text(595, 338, "(b)", "(b)")
    return p.done(["svg", "tikz"])


for name, new in covers() + proof():
    path = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(path) or open(path, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        open(path, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
