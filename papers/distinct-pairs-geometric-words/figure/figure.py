"""Figure 1: the variance of X_3 against log10 n for p = 1/2 and p = 9/10. Black and white. Standard library only.
Solid line: exact values (check/pairs.py). Dashed line: the formula of Louchard, Schachinger and Ward without its periodic terms.
Writes variance.svg (README) and variance.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys
from math import log, log1p, log10

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(here), "check"))
from pairs import moments  # noqa: E402

GAMMA = 0.5772156649015329
W, H = 800, 330
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Variance of the number of distinct pairs of different neighbours, for p = 1/2 and p = 9/10</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
tikz = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0195cm,y=-0.0195cm]"]


def path(points, width, dashed=False):
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + f'" fill="none" stroke="black" stroke-width="{width}"' + (' stroke-dasharray="6 4"' if dashed else "") + "/>")
    tikz.append(rf"\draw[line width={width * 0.55:.2f}pt{',dashed' if dashed else ''}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + ";")


def text(x, y, s, tex, anchor="middle"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\small{side}] at ({x:.1f},{y:.1f}) {{{tex}}};")


def smooth(p, n):
    """S_2 - S_1 + T_2 of Theorem 2.1 in the source, without the periodic terms"""
    q = 1 - p
    L, N = -log(q), int(45 / -log(q)) + 3
    t2 = -2 / L * sum(log1p(-p / q * q ** (i + j) / (q ** i + q ** j)) for i in range(1, N) for j in range(1, N))
    return log(2) / L ** 2 * log(n * p * p) + log(2) / (2 * L * L) * (2 * GAMMA + log(2) + 2 * L) - log(2) / (2 * L) + t2


for x0, p, name, top, step, grid in ((60, 0.5, "1/2", 35, 10, 10), (460, 0.9, "9/10", 4, 1, 40)):
    X = lambda t: x0 + (t - 2) * 50
    Y = lambda v: 280 - v * 240 / top
    path([(X(2), 280), (X(8), 280)], 0.8)
    path([(X(2), 280), (X(2), 40)], 0.8)
    for t in range(2, 9):
        path([(X(t), 280), (X(t), 285)], 0.8)
        text(X(t), 297, f'10<tspan font-size="11" dy="-6">{t}</tspan>', rf"$10^{t}$")
    for k in range(0, int(top / step) + 1):
        path([(X(2) - 5, Y(k * step)), (X(2), Y(k * step))], 0.8)
        text(X(2) - 10, Y(k * step), str(k * step), f"${k * step}$", "end")
    text(X(5), 320, "n", "$n$")
    text(X(5), 18, f"p = {name}", rf"$p={name}$")
    exact = [moments(p, round(10 ** (2 + s / grid)))[1] for s in range(6 * grid + 1)]
    path([(X(2 + s / grid), Y(v)) for s, v in enumerate(exact)], 1.8)
    path([(X(t), Y(smooth(p, 10 ** t))) for t in (2, 8)], 1.0, True)
svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, lines in (("variance.svg", svg), ("variance.tikz", tikz)):
    file, new = os.path.join(here, name), "\n".join(lines) + "\n"
    if sys.argv[1:] == ["check"]:
        with open(file, encoding="utf-8") as f:
            if f.read() != new:
                sys.exit(f"figure: {name} differs")
    else:
        with open(file, "w", encoding="utf-8") as f:
            f.write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
