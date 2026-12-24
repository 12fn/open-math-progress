"""Draws groups.svg (README: the example k = 4, lambda = 2, and the two shifts for k = 2..32) and thresholds.tikz (paper).
Black, white and grey. The thresholds are read from check/logs/thresholds-*.log."""
import math
import os

here = os.path.dirname(os.path.abspath(__file__))
logs = os.path.join(here, "..", "check", "logs")

k, lam, J = 4, 2.0, 40
h = [1.0]
for j in range(1, J + 1):
    h.append(lam * sum(i * h[j - i] for i in range(1, min(k, j) + 1)) / j)
p = [100 * x * math.exp(-k * lam) for x in h]
if max(range(J + 1), key=lambda j: p[j]) != 18 or not sum(p[:19]) < 50 < sum(p[:20]):
    raise SystemExit("the example is wrong")

W, H = 920, 400
s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" font-size="13" fill="black">',
     '<title>Mode, median and mean of the number of customers</title>', f'<rect width="{W}" height="{H}" fill="white"/>',
     '<defs><pattern id="hatch" width="4" height="4" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><rect width="4" height="4" fill="white"/><path d="M0,0 V4" stroke="black" stroke-width="2.4"/></pattern></defs>']
text = lambda x, y, t, a="middle", z="": s.append(f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{a}"{z}>{t}</text>')

# left: the bars
X = lambda j: 52 + 10.4 * j
Y = lambda v: 340 - 46 * v
text(262, 22, "Groups of 1 to 4 customers, two groups of each size on average", z=' font-weight="bold"')
for v in range(0, 6):
    s.append(f'<path d="M46,{Y(v):.1f} H476" stroke="{"black" if v == 0 else "#ccc"}"/>')
    text(40, Y(v) + 4, f"{v}%", "end")
for j in range(J + 1):
    fill = {18: "black", 19: "url(#hatch)"}.get(j, "#c8c8c8")
    s.append(f'<rect x="{X(j) - 4.2:.1f}" y="{Y(p[j]):.1f}" width="8.4" height="{Y(0) - Y(p[j]):.1f}" fill="{fill}" stroke="black" stroke-width="{1 if j in (18, 19) else 0.4}"/>')
for j in range(0, J + 1, 5):
    text(X(j), 357, j)
text(262, 380, "number of customers")
s.append(f'<path d="M{X(20):.1f},{Y(0)} V62" stroke="black" stroke-width="1.6" stroke-dasharray="6 4"/>')
for x, y, xx, yy, t, a in ((X(18) - 4, Y(p[18]) + 6, X(18) - 40, 82, "18: most likely (mode)", "end"), (X(19), Y(p[19]) - 2, X(18) - 40, 62, "19: the middle (median)", "end")):
    s.append(f'<path d="M{xx + 4:.1f},{yy - 4} L{x:.1f},{y:.1f}" stroke="black" stroke-width="0.9" fill="none"/>')
    text(xx, yy, t, a)
text(X(20) + 6, 66, "20: average (mean)", "start")

# right: the shifts
Kmax = 32
X2 = lambda q: 545 + 11 * q
Y2 = lambda v: 340 - 23 * v
text(720, 22, "How far below the average?", z=' font-weight="bold"')
for v in range(0, 13, 2):
    s.append(f'<path d="M545,{Y2(v)} H904" stroke="{"black" if v == 0 else "#ccc"}"/>')
    text(538, Y2(v) + 4, v, "end")
for q in (2, 8, 16, 24, 32):
    text(X2(q), 357, q)
text(720, 380, "size k of the largest group")
s.append(f'<path d="M{X2(0)},{Y2(0)} L{X2(Kmax)},{Y2(3 * Kmax / 8):.1f}" stroke="#666" stroke-width="1"/><path d="M{X2(0)},{Y2(0)} L{X2(Kmax)},{Y2(Kmax / 8):.1f}" stroke="#666" stroke-width="1"/>')
for q in range(2, Kmax + 1):
    s.append(f'<circle cx="{X2(q)}" cy="{Y2((3 * q + 5) // 8)}" r="3.6" fill="black"/>')
    s.append(f'<circle cx="{X2(q)}" cy="{Y2((q + 4) // 8)}" r="3.6" fill="white" stroke="black" stroke-width="1.5"/>')
text(X2(17) - 14, Y2(8.4), "mean minus mode", "end")
text(X2(17) - 14, Y2(8.4) + 16, "(line: 3k/8)", "end")
text(X2(Kmax), Y2(1.7), "mean minus median", "end")
text(X2(Kmax), Y2(1.7) + 16, "(line: k/8)", "end")
s.append("</svg>")
open(os.path.join(here, "groups.svg"), "w").write("\n".join(s) + "\n")

# paper: thresholds
t = ["% written by figure/figure.py", r"\begin{tikzpicture}[font=\footnotesize]"]
for name, shift, last, lim, frac, top, ticks in (("median", 0.0, 60, 11 / 80, r"\frac{11}{80}", 1.0, (0, 0.5, 1)), ("mode", 7.6, 92, 15 / 16, r"\frac{15}{16}", 2.0, (0, 0.5, 1, 1.5, 2))):
    rows = [line.split() for line in open(os.path.join(logs, f"thresholds-{name}.log"))]
    x, y = (lambda q: 6.2 * q / last), (lambda v: 3.6 * v / top)
    t.append(rf"\begin{{scope}}[xshift={shift}cm]")
    t.append(rf"\draw (0,0) rectangle (6.2,{y(top):.3f}); \node[above] at (3.1,{y(top):.3f}) {{{name}}}; \node[below] at (3.1,-0.35) {{$k$}};")
    for q in range(0, last + 1, 10 if last < 70 else 20):
        t.append(rf"\draw ({x(q):.3f},0)--({x(q):.3f},-0.07) node[below] {{${q}$}};")
    for v in ticks:
        t.append(rf"\draw (0,{y(v):.3f})--(-0.07,{y(v):.3f}) node[left] {{${v}$}};")
    t.append(rf"\draw[densely dashed] (0,{y(lim):.3f})--(6.2,{y(lim):.3f}) node[right,inner sep=1pt] {{${frac}$}};")
    residue = 3 if name == "median" else 6
    for q, n, _ in rows:
        q, n = int(q), int(n)
        style = r"\fill" if q % 8 == residue else r"\draw"
        t.append(rf"{style} ({x(q):.3f},{y(n / (q * (q + 1) / 2)):.3f}) circle(1.3pt);")
    t.append(r"\end{scope}")
t.append(r"\end{tikzpicture}")
open(os.path.join(here, "thresholds.tikz"), "w").write("\n".join(t) + "\n")
print("figures written")
