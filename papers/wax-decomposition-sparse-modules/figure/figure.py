"""Draws the figure of the paper: the matrix At of Algorithm 1 for (M_P, T_P) = (9, 6), and the rectangle cut into squares.
Standard library only. Writes matrix.svg (README) and matrix.tikz (paper). With the argument "check" it writes nothing and
compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from wax import combining  # noqa: E402

MP, TP = 9, 6
q, p = MP - TP, TP - 1
At = combining(MP, TP, [1] * q)
U = 34                                      # side of one cell
W, H = 760, 400
FILL = {"alpha": "#f6e3b4", 0: "#cfe3f5", 1: "#f8d3c5", 2: "#d5ebcf", "top": "#eeeeee"}
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>The 9 x 6 combining matrix of Algorithm 1, and the 3 x 5 rectangle cut into squares of sides 3, 2, 1, 1</title>",
       f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py"] + [rf"\definecolor{{c{k}}}{{HTML}}{{{c[1:].upper()}}}" for k, c in FILL.items()]
tikz += [r"\begin{tikzpicture}[x=0.0168cm,y=-0.0168cm]"]


def box(x, y, w, h, fill=None, line=1.0, grey=False):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{FILL.get(fill, "none")}" '
               f'stroke="{"#aaaaaa" if grey else "black"}" stroke-width="{line}"/>')
    f = f"fill=c{fill}," if fill in FILL else ""
    tikz.append(rf"\draw[{f}draw=black{'!35' if grey else ''},line width={line * 0.5:.2f}pt] ({x},{y}) rectangle ({x + w},{y + h});")


def text(x, y, s, tex, anchor="middle", size=15):
    svg.append(f'<text x="{x}" y="{y + 5}" font-size="{size}" text-anchor="{anchor}">{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[font=\{'small' if size < 18 else 'normalsize'},inner sep=0pt{where}] at ({x},{y}) {{{tex}}};")


def squares():
    """The squares of the greedy cutting: row, column, side, number of the step."""
    out, row, col, step = [], 0, 0, 0
    while row < q and col < p:
        h, w = q - row, p - col
        s = min(h, w)
        for _ in range(max(h, w) // s):
            out.append((row, col, s, step))
            row, col = (row + s, col) if h >= w else (row, col + s)
        step += 1
    return out


def sub(a, b):
    return f'{a}<tspan font-size="11" dy="4">{b}</tspan>'


# left: the matrix
X, Y = 70, 56
box(X, Y, TP * U, TP * U, "top", 0)
box(X, Y + TP * U, U, q * U, "alpha", 0)
for r, c, s, k in squares():
    box(X + (c + 1) * U, Y + (TP + r) * U, s * U, s * U, k, 0)
for i in range(MP):
    for j in range(TP):
        box(X + j * U, Y + i * U, U, U, None, 0.7, True)
        a = i >= TP and j == 0
        one = At[i][j] == 1
        text(X + j * U + U // 2, Y + i * U + U // 2, sub("α", i - TP + 1) if a else "1" if one else "·",
             rf"$\alpha_{i - TP + 1}$" if a else "$1$" if one else r"$\cdot$")
    text(X - 10, Y + i * U + U // 2, sub("e", i) if i < TP else sub("f", i - TP + 1),
         f"$e_{i}$" if i < TP else f"$f_{i - TP + 1}$", "end")
box(X, Y, TP * U, TP * U, None, 2)
box(X, Y + TP * U, U, q * U, None, 2)
for r, c, s, k in squares():
    box(X + (c + 1) * U, Y + (TP + r) * U, s * U, s * U, None, 2)
text(X + TP * U // 2, Y - 22, "the matrix, 9 rows (panels), 6 columns", "$\\widetilde{A}$: nine rows (panels), six columns")

# right: the rectangle cut into squares
X, Y, V = 400, 108, 54
for r, c, s, k in squares():
    box(X + c * V, Y + r * V, s * V, s * V, k, 2)
    name = sub("I", s) if s > 1 else "1"
    text(X + c * V + s * V // 2, Y + r * V + s * V // 2, name, f"$I_{s}$" if s > 1 else "$1$", size=18)
text(X + p * V // 2, Y - 74, "the 3 × 5 rectangle, cut into squares", r"the $3\times5$ rectangle, cut into squares")
text(X + p * V // 2, Y - 18, sub("T", "P") + '<tspan dy="-4"> − 1 = 5</tspan>', r"$T_{\mathrm P}-1=5$")
text(X + p * V + 12, Y + q * V // 2, "Φ = 3", r"$\Phi=3$", "start")
for i, (a, b) in enumerate([("5 = 1 · 3 + 2", r"$5=1\cdot3+2$"), ("3 = 1 · 2 + 1", r"$3=1\cdot2+1$"), ("2 = 2 · 1", r"$2=2\cdot1$")]):
    y = Y + q * V + 34 + 28 * i
    box(X + 4, y - 9, 18, 18, i, 1)
    text(X + 34, y, a, b, "start")
    text(X + 160, y, ("one square of side 3", "one square of side 2", "two squares of side 1")[i],
         ("one square of side $3$", "one square of side $2$", "two squares of side $1$")[i], "start")

for name, new in (("matrix.svg", "\n".join(svg + ["</svg>"]) + "\n"), ("matrix.tikz", "\n".join(tikz + [r"\end{tikzpicture}"]) + "\n")):
    file = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(file) or open(file, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        with open(file, "w", encoding="utf-8") as f:
            f.write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
