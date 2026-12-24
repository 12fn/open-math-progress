"""Figure 1: two orbits of x_{n+1} = (12 + x_{n-1})/(1 + x_n x_{n-1} + x_{n-1}) and the function V along them.
Writes orbits.svg (README) and orbits.tikz (paper). Black, white and grey. Standard library only."""
import os

here = os.path.dirname(os.path.abspath(__file__))
W, H, STEPS = 800, 350, 21
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Two orbits of one recurrence, and the falling energy V</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0196cm,y=-0.0172cm,line join=round]"]


def line(points, width=1.0, dash="", grey=0.0):
    c = "#%02x%02x%02x" % ((int(255 * grey),) * 3)
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + f'" fill="none" stroke="{c}" stroke-width="{width}"' + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")
    on = dash.split()
    d = ",dash pattern=" + " ".join(f"{'off' if i % 2 else 'on'} {float(v) * 0.6:.1f}pt" for i, v in enumerate(on)) if on else ""
    tikz.append(rf"\draw[line width={width * 0.6:.2f}pt,black!{round(100 * (1 - grey))}{d}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def dot(x, y, full):
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="{"black" if full else "white"}" stroke="black" stroke-width="1.3"/>')
    tikz.append(rf"\draw[line width=0.8pt,fill={'black' if full else 'white'}] ({x:.1f},{y:.1f}) circle[radius=1.9pt];")


def text(x, y, s, size=13, anchor="middle", tex=None):
    svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\{'small' if size > 13 else 'footnotesize'}{side}] at ({x:.1f},{y:.1f}) {{{tex or s}}};")


def orbit(y, x):
    s = [y, x]
    while len(s) < STEPS + 1:
        s.append((12 + s[-2]) / (1 + s[-1] * s[-2] + s[-2]))
    return s


def V(x, y):
    return x * y + x + y + 12 / x + 12 / y


full, empty = orbit(5.0, 0.5), orbit(1.0, 2.0)


def panel(left, title, tex, low, high, ticks, rest, rest_label, data, first):
    X = lambda n: left + 14 + 15.4 * n
    Y = lambda v: 300 - 236 * (v - low) / (high - low)
    text(left, 20, title, 15, "start", tex)
    line([(left, 300), (left + 340, 300)], 1.1)
    line([(left, 300), (left, 52)], 1.1)
    for v in ticks:
        line([(left - 5, Y(v)), (left, Y(v))], 1.0)
        text(left - 9, Y(v), str(v), 12, "end")
    for n in range(0, STEPS + 1, 5):
        line([(X(n), 300), (X(n), 305)], 1.0)
        text(X(n), 316, str(n), 12)
    text(left + 170, 336, "step", 12)
    line([(left, Y(rest)), (left + 340, Y(rest))], 1.1, "7 4", 0.45)
    text(left + 340, Y(rest) + (19 if rest == 20 else -58), rest_label, 12, "end")
    for s, f in data:
        line([(X(n + first), Y(v)) for n, v in enumerate(s)], 1.0, "" if f else "2 3")
        for n, v in enumerate(s):
            dot(X(n + first), Y(v), f)


pairs = lambda s: [V(s[i + 1], s[i]) for i in range(len(s) - 1)]
assert all(b < a for s in (full, empty) for a, b in zip(pairs(s), pairs(s)[1:]))
panel(45, "The numbers of two sequences", None, 0, 6, range(0, 7), 2, "both settle down at 2", [(full, True), (empty, False)], 0)
panel(445, "The energy V of neighbouring numbers", r"The energy $V$ of neighbouring numbers", 16, 38, range(20, 39, 5), 20, "lowest possible value: 20", [(pairs(full), True), (pairs(empty), False)], 1)
dot(520, 62, True)
text(532, 62, "start 5, 1/2", 12, "start")
dot(640, 62, False)
text(652, 62, "start 1, 2", 12, "start")
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
open(os.path.join(here, "orbits.svg"), "w").write("\n".join(svg) + "\n")
open(os.path.join(here, "orbits.tikz"), "w").write("\n".join(tikz) + "\n")
print("written: orbits.svg, orbits.tikz; largest terms", round(max(full), 3), round(max(empty), 3), "; V starts at", round(pairs(full)[0], 3), round(pairs(empty)[0], 3))
