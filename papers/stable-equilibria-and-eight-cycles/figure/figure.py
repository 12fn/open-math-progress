"""Figure 1: two solutions of x_{n+1} = (2000 x_n + x_{n-1}) x_n/(x_n x_{n-1} + 200 x_{n-1}), logarithmic scale.
Writes cycles.svg (README) and cycles.tikz (paper) into the folder given as argument (default: the folder of this file).
Black, white and grey, standard library only.  Floating point: the picture is an illustration."""
import os
import sys
from math import log10

out = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
W, H, LATE, SHOWN = 852, 372, 40000, 25
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Two solutions of one recurrence: one repeats eight numbers, one settles down at 1801</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0183cm,y=-0.0165cm,line join=round]"]


def line(points, width=1.0, dash="", grey=0.0):
    c = "#%02x%02x%02x" % ((int(255 * grey),) * 3)
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + f'" fill="none" stroke="{c}" stroke-width="{width}"' + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")
    d = ",dash pattern=" + " ".join(f"{'off' if i % 2 else 'on'} {float(v) * 0.6:.1f}pt" for i, v in enumerate(dash.split())) if dash else ""
    tikz.append(rf"\draw[line width={width * 0.6:.2f}pt,black!{round(100 * (1 - grey))}{d}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def dot(x, y, full):
    svg.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="{"black" if full else "white"}" stroke="black" stroke-width="1.3"/>')
    tikz.append(rf"\draw[line width=0.7pt,fill={'black' if full else 'white'}] ({x:.1f},{y:.1f}) circle[radius=1.8pt];")


def text(x, y, s, size=13, anchor="middle", tex=None):
    svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\{'small' if size > 13 else 'footnotesize'}{side}] at ({x:.1f},{y:.1f}) {{{tex or s}}};")


def solution(y, x):                       # terms number -1, 0, ..., LATE + SHOWN
    s = [y, x]
    while len(s) < LATE + SHOWN + 2:
        x, y = (2000 * x + y) * x / (x * y + 200 * y), x
        s.append(x)
    return s


full, empty = solution(2.0, 100.0), solution(1000.0, 1000.0)
TOP, BOTTOM, LOW, HIGH = 56, 312, -0.45, 6.35
Y = lambda v: BOTTOM - (BOTTOM - TOP) * (log10(v) - LOW) / (HIGH - LOW)


def panel(left, title, first, labels):
    X = lambda i: left + 12 + 12.9 * i
    text(left, 18, title, 15, "start")
    line([(left, BOTTOM), (left + 340, BOTTOM)], 1.1)
    line([(left, BOTTOM), (left, TOP - 4)], 1.1)
    for k in range(0, 7):
        line([(left - 5, Y(10 ** k)), (left, Y(10 ** k))])
        text(left - 9, Y(10 ** k), f"{10 ** k:,}".replace(",", " "), 12, "end", rf"$10^{k}$" if k > 1 else str(10 ** k))
    line([(left, Y(1801)), (left + 340, Y(1801))], 1.1, "7 4", 0.45)
    for i, s in labels:
        line([(X(i), BOTTOM), (X(i), BOTTOM + 5)])
        text(X(i), BOTTOM + 17, s, 12)
    text(left + 170, BOTTOM + 38, "step", 12)
    for s, f in ((empty, False), (full, True)):
        data = s[first + 1:first + 1 + SHOWN + 1] if first else s[:SHOWN + 1]
        line([(X(i), Y(v)) for i, v in enumerate(data)], 1.0, "" if f else "2 3")
        for i, v in enumerate(data):
            dot(X(i), Y(v), f)


panel(74, "The first steps", 0, [(1 + 5 * i, str(5 * i)) for i in range(5)])
panel(466, "Much later", LATE, [(5 * i, str(LATE + 5 * i)) for i in range(0, 6, 2)])
text(813, Y(1801), "1801", 12, "start")
dot(486, 40, True)
text(497, 40, "start 2, 100", 12, "start")
dot(616, 40, False)
text(627, 40, "start 1000, 1000", 12, "start")
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
with open(os.path.join(out, "cycles.svg"), "w") as h:
    h.write("\n".join(svg) + "\n")
with open(os.path.join(out, "cycles.tikz"), "w") as h:
    h.write("\n".join(tikz) + "\n")
late = [s[LATE + 1:LATE + 9] for s in (full, empty)]
print("steps 40000 to 40007, start 2, 100:    ", " ".join(f"{v:.6g}" for v in late[0]))
print("steps 40000 to 40007, start 1000, 1000:", " ".join(f"{v:.6g}" for v in late[1]))
print("largest and smallest term in the picture, start 1000, 1000, first steps:", f"{max(empty[:SHOWN + 1]):.6g} {min(empty[:SHOWN + 1]):.6g}")
