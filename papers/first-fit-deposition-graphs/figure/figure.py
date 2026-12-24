"""Figure 1: eight cars on four sites, and the density of the centre site layer by layer.
Writes first-fit.svg (README) and first-fit.tikz (paper). Black, white and grey. Standard library only.
n = 3 and n = 4: exact formulas. n = 5 and n = 25: simulation, read from long/logs/centre.log."""
import math
import os

here = os.path.dirname(os.path.abspath(__file__))
W, H = 800, 380
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>First-fit parking in layers: an example with four sites, and densities by layer</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0196cm,y=-0.0172cm,line join=round]"]


def line(points, width=1.0, dash="", grey=0):
    colour = "#%02x%02x%02x" % ((int(255 * grey),) * 3)
    d = f' stroke-dasharray="{dash}"' if dash else ""
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + f'" fill="none" stroke="{colour}" stroke-width="{width}"{d}/>')
    on = dash.split()
    d = ",dash pattern=" + " ".join(f"{'on' if i % 2 == 0 else 'off'} {float(v) * 0.6:.1f}pt" for i, v in enumerate(on)) if on else ""
    tikz.append(rf"\draw[line width={width * 0.6:.2f}pt,black!{round(100 * (1 - grey))}{d}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def box(x, y, w, h, grey):
    v = int(255 * grey)
    svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" fill="rgb({v},{v},{v})" stroke="black" stroke-width="1.3"/>')
    tikz.append(rf"\draw[rounded corners=2pt,line width=0.8pt,fill=black!{round(100 * (1 - grey))}] ({x},{y}) rectangle ({x + w},{y + h});")


def text(x, y, s, size=14, anchor="middle", bold=False, tex=None):
    svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="{anchor}"' + (' font-weight="bold"' if bold else "") + f">{s}</text>")
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    t = tex or s
    tikz.append(rf"\node[inner sep=0pt,font=\{'small' if size > 13 else 'footnotesize'}{side}] at ({x:.1f},{y:.1f}) {{{r'\textbf{' + t + '}' if bold else t}}};")


# left: the example
CARS = (2, 3, 1, 4, 1, 4, 2, 3)
used, place = [], []
for x in CARS:
    r = next((r for r, layer in enumerate(used) if not layer & {x - 1, x, x + 1}), len(used))
    if r == len(used):
        used.append(set())
    used[r].add(x)
    place.append(r)
assert place == [0, 1, 1, 0, 2, 2, 3, 4]    # the layers in the text of the paper and the README
text(24, 20, "Eight cars on four sites", 15, "start", True)
X, Y = lambda x: 40 + 56 * x, lambda r: 296 - 46 * r
for r in range(5):
    text(66, Y(r) - 19, f"layer {r + 1}", 13, "end")
for r in range(6):
    line([(X(1) - 24, Y(r) + 4), (X(4) + 24, Y(r) + 4)], 0.8, "" if r == 0 else "2 3", 0.0 if r == 0 else 0.5)
for number, (x, r) in enumerate(zip(CARS, place), 1):
    box(X(x) - 21, Y(r) - 36, 42, 35, 0.86)
    text(X(x), Y(r) - 18.5, str(number), 16)
for x in range(1, 5):
    text(X(x), Y(0) + 20, str(x), 14)
text((X(1) + X(4)) / 2, Y(0) + 42, "site", 13)
text((X(1) + X(4)) / 2, 366, "number on a car = order of arrival", 12)

# right: densities
L, Rr, T, B, TOP = 390, 690, 48, 316, 4000
px = lambda layer: L + (Rr - L) * math.log(layer) / math.log(TOP)
py = lambda p: B - (B - T) * (p - 0.32) / (0.52 - 0.32)
text(L - 40, 20, "Density of the centre site", 15, "start", True)
for k in range(5):
    p = 0.34 + 0.04 * k
    line([(L, py(p)), (Rr, py(p))], 0.6, "", 0.85)
    text(L - 7, py(p), f"{p:.2f}", 12, "end")
line([(L, py(0.5)), (Rr, py(0.5))], 1.0, "6 4", 0.35)
line([(L, T), (L, B), (Rr, B)], 1.0)
for k in range(4):
    line([(px(10**k), B), (px(10**k), B + 5)], 1.0)
    text(px(10**k), B + 16, str(10**k), 12)
text((L + Rr) / 2, B + 36, "layer (logarithmic scale)", 13)

steps = sorted({round(TOP ** (j / 60)) for j in range(61)})
logf = math.lgamma


def three(r):
    "layer r+1, formula in the text after Theorem 6"
    return (1 - sum(math.exp(logf(r + k + 1) - 2 * logf(k + 1) - logf(r - k + 1) - (r + k + 1) * math.log(3)) for k in range(r + 1))) / 2


four = lambda r: 0.5 - math.exp(logf(2 * r + 1) - 2 * logf(r + 1) - (r + 1) * math.log(4))
rows = [s.split() for s in open(os.path.join(here, "..", "long", "logs", "centre.log")) if s[0] != "#"]
sim = lambda n: [(math.sqrt(int(a) * int(b)), float(p)) for m, a, b, p in rows if int(m) == n]
curves = [("n = 3, exact", [(r, three(r - 1)) for r in steps], 1.6, "2 3"), ("n = 4, exact", [(r, four(r)) for r in steps], 2.6, ""),
          ("n = 5, simulation", sim(5), 1.6, "8 3"), ("n = 25, simulation", sim(25), 1.0, "")]
svg.append('<rect x="534" y="199" width="180" height="92" fill="white"/>')
tikz.append(r"\fill[white] (534,199) rectangle (714,291);")
for k, (name, data, width, dash) in enumerate(curves):
    line([(px(a), py(p)) for a, p in data], width, dash)
    y = 210 + 23 * k
    line([(540, y), (580, y)], width, dash)
    text(590, y, name, 13, "start", tex=name.replace("n = ", "$n=").replace(",", "$,"))
text(Rr + 6, py(0.5), "1/2", 13, "start")

svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, rows in (("first-fit.svg", svg), ("first-fit.tikz", tikz)):
    with open(os.path.join(here, name), "w") as f:
        f.write("\n".join(rows) + "\n")
print("figure: written")
