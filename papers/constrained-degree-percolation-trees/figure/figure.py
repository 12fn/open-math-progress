"""Figure 1: the example with eight pipes, and d t_c(T_d,k) against d for k = 3, 4, 5.
Writes percolation.svg (README) and percolation.tikz (paper). Black, white and grey. Standard library only."""
import math
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "check"))
from short import scaled

W, H = 800, 400
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Pipes that open at random times: an example, and the critical times on trees</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0198cm,y=-0.0180cm,line join=round]"]


def line(points, width=1.0, dash="", grey=0.0):
    v = round(255 * grey)
    d = f' stroke-dasharray="{dash}"' if dash else ""
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + f'" fill="none" stroke="rgb({v},{v},{v})" stroke-width="{width}"{d}/>')
    on = dash.split()
    d = ",dash pattern=" + " ".join(f"{'on' if i % 2 == 0 else 'off'} {float(v) * 0.6:.1f}pt" for i, v in enumerate(on)) if on else ""
    tikz.append(rf"\draw[line width={width * 0.6:.2f}pt,black!{round(100 * (1 - grey))}{d}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def dot(x, y, radius, shape):
    if shape == "square":
        svg.append(f'<rect x="{x - radius:.1f}" y="{y - radius:.1f}" width="{2 * radius}" height="{2 * radius}" fill="black"/>')
        tikz.append(rf"\node[fill=black,inner sep=0pt,minimum size={radius * 1.12:.1f}pt] at ({x:.1f},{y:.1f}) {{}};")
    else:
        fill = "white" if shape == "open" else "black"
        svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{radius}" fill="{fill}" stroke="black" stroke-width="1.3"/>')
        tikz.append(rf"\node[circle,draw=black,line width=0.7pt,fill={fill},inner sep=0pt,minimum size={radius * 1.12:.1f}pt] at ({x:.1f},{y:.1f}) {{}};")


def text(x, y, s, size=14, anchor="middle", bold=False, tex=None, paper=False):
    back = ' stroke="white" stroke-width="5" paint-order="stroke"' if paper else ""
    svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="{anchor}"' + (' font-weight="bold"' if bold else "") + back + f">{s}</text>")
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    t = tex or s
    tikz.append(rf"\node[inner sep={'1.2pt,fill=white' if paper else '0pt'},font=\{'small' if size > 13 else 'footnotesize'}{side}] at ({x:.1f},{y:.1f}) {{{r'\textbf{' + t + '}' if bold else t}}};")


# left: the example, for the limits 2 and 3
text(10, 18, "Eight pipes, opening times 1 to 8", 15, "start", True)
for k, top in ((2, 52), (3, 226)):
    at = {"v": (150, top + 50), "u": (150, top), "a": (62, top + 100), "b": (150, top + 100), "c": (222, top + 100),
          "p": (30, top + 146), "q": (92, top + 146), "r": (122, top + 146), "s": (182, top + 146)}
    pipes = ["ap", "aq", "br", "bs", "va", "vb", "vc", "vu"]
    used = dict.fromkeys(at, 0)
    result = []
    for number, (x, y) in enumerate(pipes, 1):
        is_open = used[x] < k and used[y] < k
        if is_open:
            used[x] += 1
            used[y] += 1
            result.append(number)
        line([at[x], at[y]], 3.4 if is_open else 1.1, "" if is_open else "2 4", 0.0 if is_open else 0.35)
        text((at[x][0] + at[y][0]) / 2, (at[x][1] + at[y][1]) / 2, str(number), 13, paper=True)
    assert result == {2: [1, 2, 3, 4, 7, 8], 3: [1, 2, 3, 4, 5, 6, 7]}[k]
    for name, (x, y) in at.items():
        dot(x, y, 4, "full")
    text(178, top + 6, f"limit k = {k}", 14, "start", tex=f"limit $k={k}$")
    text(178, top + 24, f"pipe 8 is {'open' if 8 in result else 'closed'}", 13, "start")
text(10, 390, "thick: open, dotted: closed", 12, "start")

# right: the scaled critical times
L, Rr, T, B = 372, 690, 48, 346
px = lambda d: L + (Rr - L) * math.log(d / 1.8) / math.log(130 / 1.8)
py = lambda v: B - (B - T) * (v - 0.985) / (1.26 - 0.985)
text(L - 42, 18, "Critical time, multiplied by d", 15, "start", True, tex=r"Critical time, multiplied by $\boldsymbol d$")
for v in (1.05, 1.10, 1.15, 1.20, 1.25):
    line([(L, py(v)), (Rr, py(v))], 0.6, "", 0.86)
for v in (1.0, 1.05, 1.10, 1.15, 1.20, 1.25):
    text(L - 7, py(v), f"{v:.2f}", 12, "end")
line([(L, T), (L, B), (Rr, B)], 1.0)
for d in (2, 3, 5, 10, 20, 50, 100):
    line([(px(d), B), (px(d), B + 5)], 1.0)
    text(px(d), B + 16, str(d), 12)
text((L + Rr) / 2, B + 38, "number d of children of a vertex (logarithmic scale)", 13, tex="number $d$ of children of a vertex (logarithmic scale)")
line([(L, py(1)), (Rr, py(1))], 1.0)
text(Rr + 6, py(1) + 7, "unconstrained: 1", 13, "start")
limits = {3: 1.243784, 4: 1.041131, 5: 1.007307}      # first digits, certain, from check/critical.py
steps = [2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 19, 24, 30, 38, 48, 60, 76, 100]
for k, shape, radius in ((5, "square", 3), (4, "open", 3.6), (3, "full", 3.6)):
    data = [(px(d), py(scaled(d, k, 1000))) for d in steps if d >= k - 1]
    c = limits[k]
    line([(L, py(c)), (Rr, py(c))], 1.1, "6 4", 0.25)
    line(data, 1.0)
    for x, y in data:
        dot(x, y, radius, shape)
    sub = "₃₄₅"[k - 3]
    text(Rr + 6, py(c) - (5 if k == 5 else 0), f"c{sub} = {c:.4f}", 13, "start", tex=f"$c_{k}={c:.4f}$")
text(px(17), py(1.185), "k = 3", 14, "start", tex="$k=3$")
text(px(17), py(1.060), "k = 4", 14, "start", tex="$k=4$")
text(px(17), py(1.0215), "k = 5", 14, "start", tex="$k=5$")

svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, rows in (("percolation.svg", svg), ("percolation.tikz", tikz)):
    with open(os.path.join(here, name), "w") as f:
        f.write("\n".join(rows) + "\n")
print("figure: written")
