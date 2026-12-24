"""Draws the two sextics of Theorem 2 with their zeros and turning points: sextics.svg (README) and sextics.tikz (paper). Black, white and grey.
Horizontally both are to scale, except that the middle gap from -1 to 1 is shortened. Every arch is scaled to the same height."""
import os

here = os.path.dirname(os.path.abspath(__file__))
f = lambda u: u**4 - 111 * u**3 + 2777 * u**2 - 7410 * u + 758290
FRACTIONS = ((1, 3), (20, 39), (1, 2), (19, 39), (2, 3))


def root(lo, hi):
    s = f(lo) > 0
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if (f(m) > 0) == s else (lo, m)
    return lo


def sextic(u):
    v = u * u + 73
    b, c = 1 + 234 / v, 1 + (18 * u + 234) / v
    x, y = 1 + 114 / v, 1 + (12 * u + 234) / v
    return [-c, -b, -1.0, 1.0, b, c], [-y, -x, 0.0, x, y]


def arches(r, t):
    "Points of the curve in each gap, scaled to height 1, and the two ends outside"
    p = lambda x: (x * x - r[3] ** 2) * (x * x - r[4] ** 2) * (x * x - r[5] ** 2)
    out = []
    for k in range(5):
        top = abs(p(t[k]))
        xs = [r[k] + (r[k + 1] - r[k]) * j / 40 for j in range(41)]
        out.append([(x, p(x) / top) for x in xs])
    e, top = 0.032, abs(p(t[4]))
    tail = [(r[5] + e * j / 8, p(r[5] + e * j / 8) / top) for j in range(9)]
    return [[(-x, y) for x, y in tail[::-1]]] + out + [tail]


pair = [sextic(root(45, 46)), sextic(root(71, 72))]
names = ("first sextic", "second sextic")


def place(mid, scale):
    "x to the page, relative to the centre"
    return lambda x: mid * x if abs(x) <= 1 else (1 if x > 0 else -1) * (mid + scale * (abs(x) - 1))


W, H, UP = 720, 470, 62
X0 = place(62, 500)
X = lambda x: W / 2 + X0(x)
s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" font-size="14" fill="black">',
     '<title>Two sextics with the same ratio vector</title>', f'<rect width="{W}" height="{H}" fill="white"/>']
for (r, t), name, Y in zip(pair, names, (130, 345)):
    s.append(f'<text x="14" y="{Y - 92}" font-weight="bold">{name}</text>')
    curve = [q for a in arches(r, t) for q in a]
    s.append(f'<path d="M20,{Y} H{W - 20}" stroke="#888"/>')
    s.append('<path d="M' + " L".join(f"{X(x):.1f},{Y - UP * y:.1f}" for x, y in curve) + '" fill="none" stroke="black" stroke-width="1.8" stroke-linejoin="round"/>')
    for k in range(5):
        up = 1 if k % 2 else -1
        a, q = X(t[k]), Y - up * UP
        s.append(f'<path d="M{a:.1f},{Y} V{q:.1f}" stroke="#555" stroke-dasharray="3 3"/><circle cx="{a:.1f}" cy="{q}" r="4" fill="white" stroke="black" stroke-width="1.6"/>')
        s.append(f'<text x="{a:.1f}" y="{q - 10 if up > 0 else q + 21}" text-anchor="middle" font-weight="bold">{FRACTIONS[k][0]}/{FRACTIONS[k][1]}</text>')
    for k in range(6):
        a = X(r[k])
        lab = f"{abs(r[k]):.3f}".rstrip("0").rstrip(".").rjust(1)
        lab = ("−" if r[k] < 0 else "") + lab
        dx, anchor = {0: (-7, "end"), 1: (-6, "end"), 2: (6, "start"), 3: (-6, "end"), 4: (6, "start"), 5: (7, "start")}[k]
        dy = 16 if k in (0, 5) else -6
        s.append(f'<circle cx="{a:.1f}" cy="{Y}" r="4.5" fill="black"/><text x="{a + dx:.1f}" y="{Y + dy}" text-anchor="{anchor}" font-size="12.5">{lab}</text>')
s += [f'<text x="{W / 2}" y="{H - 14}" text-anchor="middle" font-size="13">Black dots: zeros. Open circles: turning points. Fractions: position of the turning point in its gap.</text>', "</svg>"]
open(os.path.join(here, "sextics.svg"), "w").write("\n".join(s) + "\n")

UP = 1.0
X = place(1.15, 11.2)
t_ = ["% written by figure/figure.py", r"\begin{tikzpicture}[font=\small]"]
for (r, t), name, Y in zip(pair, names, (0.0, -3.45)):
    t_.append(rf"\begin{{scope}}[yshift={Y}cm]")
    t_.append(rf"\draw[black!50] (-7.1,0)--(7.1,0); \node[right] at (-7.2,1.45) {{{name}}};")
    t_.append(r"\draw[thick,line join=round] " + "--".join(f"({X(x):.3f},{UP * y:.3f})" for a in arches(r, t) for x, y in a) + ";")
    for k in range(5):
        up = 1 if k % 2 else -1
        a = X(t[k])
        t_.append(rf"\draw[densely dashed,black!65] ({a:.3f},0)--({a:.3f},{up * UP}); \filldraw[fill=white,thick] ({a:.3f},{up * UP}) circle(2pt) node[{'above' if up > 0 else 'below'}=2pt] {{$\frac{{{FRACTIONS[k][0]}}}{{{FRACTIONS[k][1]}}}$}};")
    for k in range(6):
        lab = f"{abs(r[k]):.3f}".rstrip("0").rstrip(".")
        at = {0: "below left", 1: "above left", 2: "above right", 3: "above left", 4: "above right", 5: "below right"}[k]
        t_.append(rf"\fill ({X(r[k]):.3f},0) circle(2.2pt) node[{at}=0pt,font=\footnotesize] {{${'-' if r[k] < 0 else ''}{lab}$}};")
    t_.append(r"\end{scope}")
t_.append(r"\end{tikzpicture}")
open(os.path.join(here, "sextics.tikz"), "w").write("\n".join(t_) + "\n")
print("figures written")
