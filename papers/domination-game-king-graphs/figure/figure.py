"""Figure 1: a position after three rounds of phase 1 on the 15 x 15 board, and the four tiles that a window can meet.
Writes tiles.svg (README) and tiles.tikz (paper). Black, white and grey. Standard library only."""
import os

here = os.path.dirname(os.path.abspath(__file__))
C = 26                                      # side of a cell
W, H = 800, 452
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>A position after three rounds on the 15 x 15 board, and the four tiles around an inner point</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0196cm,y=-0.0196cm]"]


def tone(grey):
    v = round(255 * (1 - grey))
    return f"rgb({v},{v},{v})"


def rect(x, y, w, h, fill=None, width=0.0, dash=False):
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{"none" if fill is None else tone(fill)}"' + (f' stroke="black" stroke-width="{width}"' if width else "") + (' stroke-dasharray="7 4"' if dash else "") + "/>")
    o = [] if fill is None else [f"fill=black!{round(100 * fill)}"]
    o += [f"draw,line width={width * 0.6:.2f}pt"] if width else []
    o += ["dash pattern=on 4pt off 2.4pt"] if dash else []
    tikz.append(rf"\path[{','.join(o)}] ({x},{y}) rectangle ({x + w},{y + h});")


def line(x, y, u, v, width):
    svg.append(f'<path d="M{x},{y} L{u},{v}" stroke="black" stroke-width="{width}"/>')
    tikz.append(rf"\draw[line width={width * 0.6:.2f}pt] ({x},{y}) -- ({u},{v});")


def dot(x, y, r, full):
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{"black" if full else "white"}" stroke="black" stroke-width="2"/>')
    tikz.append(rf"\path[draw,line width=1.1pt,fill={'black' if full else 'white'}] ({x},{y}) circle[radius={r * 0.0196:.3f}cm];")


def text(x, y, s, size=14, anchor="middle", bold=False, tex=None):
    svg.append(f'<text x="{x}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="{anchor}"' + (' font-weight="bold"' if bold else "") + f">{s}</text>")
    side = {"middle": "", "start": ",anchor=west"}[anchor]
    t = tex or s
    tikz.append(rf"\node[inner sep=0pt,font=\{'small' if size > 13 else 'footnotesize'}{side}] at ({x},{y}) {{{r'\textbf{' + t + '}' if bold else t}}};")


def hatch(x, y, side):
    step = side // 6
    for j in range(1, 12):
        a, b = max(0, j - 6), min(j, 6)
        line(x + a * step, y + b * step, x + b * step, y + a * step, 0.7)


def window(r, c, n):
    return {(a, b) for a in range(r - 1, r + 2) for b in range(c - 1, c + 2) if 1 <= a <= n and 1 <= b <= n}


# left: three rounds. Rows and columns count from 1.
n, k, X0, Y0 = 15, 5, 14, 40
tile = lambda cell: ((cell[0] + 2) // 3, (cell[1] + 2) // 3)
rounds = [((3, 3), (9, 9)), ((1, 1), (1, 3)), ((5, 3), (9, 12))]    # (tile of Dominator, cell of Staller)
used, done = set(), set()
hit, new = set(), {}
for (i, j), s in rounds:
    assert i % 2 and j % 2 and not any(tile(c) == (i, j) for c in done)      # a clean (odd, odd) tile
    used.add((i, j))
    done |= window(3 * i - 1, 3 * j - 1, n)
    fresh = window(*s, n) - done
    assert fresh and not any(tile(c) in used for c in fresh)
    for c in fresh:
        new[tile(c)] = new.get(tile(c), 0) + 1
    done |= fresh
W_ = sum(2**d - 1 for d in new.values())
r, h = len(rounds), sum(1 for t in new if t[0] % 2 and t[1] % 2)
print("dominated cells in unused tiles:", dict(sorted(new.items())))
print(f"r = {r}, h = {h}, W = {W_}, 5W = {5 * W_}, 14r + 9h = {14 * r + 9 * h}")
assert (r, h, W_) == (3, 1, 80)             # the numbers in the caption

text(X0, 18, "After three rounds", 15, "start", True)
for i in range(1, k + 1):
    for j in range(1, k + 1):
        x, y = X0 + 3 * C * (j - 1), Y0 + 3 * C * (i - 1)
        if (i, j) in used:
            rect(x, y, 3 * C, 3 * C, 0.42)
        elif i % 2 and j % 2 and (i, j) not in new:
            hatch(x, y, 3 * C)
for a, b in sorted(done):
    if tile((a, b)) not in used:
        rect(X0 + C * (b - 1), Y0 + C * (a - 1), C, C, 0.16)
for q in range(n + 1):
    width = 2.0 if q % 3 == 0 else 0.4
    line(X0 + C * q, Y0, X0 + C * q, Y0 + C * n, width)
    line(X0, Y0 + C * q, X0 + C * n, Y0 + C * q, width)
centre = lambda cell: (X0 + C * cell[1] - C // 2, Y0 + C * cell[0] - C // 2)
for (i, j), s in rounds:
    dot(*centre((3 * i - 1, 3 * j - 1)), 8, True)
    dot(*centre(s), 8, False)

# right: a window around an inner point, and the legend
X1, Y1, B = 480, 40, 32
text(X1, 18, "A window at an inner point", 15, "start", True)
for a in range(1, 4):
    for b in range(1, 4):
        rect(X1 + B * b, Y1 + B * a, B, B, 0.16)
for q in range(7):
    width = 2.0 if q % 3 == 0 else 0.4
    line(X1 + B * q, Y1, X1 + B * q, Y1 + 6 * B, width)
    line(X1, Y1 + B * q, X1 + 6 * B, Y1 + B * q, width)
rect(X1 + B, Y1 + B, 3 * B, 3 * B, None, 3.2, True)
for x, y, s in ((0.5, 0.5, "Y"), (5.5, 0.5, "P"), (0.5, 5.5, "Q"), (5.5, 5.5, "X")):
    text(X1 + int(B * x), Y1 + int(B * y), s, 16, bold=True, tex=f"${s}$")
for x, y, s in ((1.5, 1.5, "4"), (3.5, 1.5, "2"), (1.5, 3.5, "2"), (3.5, 3.5, "1")):
    text(X1 + int(B * x), Y1 + int(B * y), s, 15)
text(X1 + 6 * B + 10, Y1 + B // 2, "cells of the window", 13, "start")
text(X1 + 6 * B + 10, Y1 + B // 2 + 18, "in each tile", 13, "start")

Y2, S = 256, 24
rows = [("dominator", "king of Dominator, in the centre of a tile"), ("used", "used tile, no longer counted"), ("hatch", "clean (odd, odd) tile, free for Dominator"), ("staller", "king of Staller"), ("light", "cell dominated by Staller in an unused tile")]
for q, (what, label) in enumerate(rows):
    y = Y2 + 34 * q
    if what == "dominator":
        dot(X1 + 12, y + 12, 8, True)
    elif what == "staller":
        dot(X1 + 12, y + 12, 8, False)
    else:
        if what == "hatch":
            hatch(X1, y, S)
        rect(X1, y, S, S, {"used": 0.42, "light": 0.16, "hatch": None}[what], 1.0)
    text(X1 + 36, y + 12, label, 13, "start")
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
open(os.path.join(here, "tiles.svg"), "w", newline="\n").write("\n".join(svg) + "\n")
open(os.path.join(here, "tiles.tikz"), "w", newline="\n").write("\n".join(tikz) + "\n")
