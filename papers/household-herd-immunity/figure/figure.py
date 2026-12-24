"""Draws levels.tikz (paper) and levels.svg (README): the two herd immunity levels against the household size. Standard library only.
  python3 figure.py          writes the two files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from decimal import Decimal as D

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "check"))
from model import exponential, levels, mu_list

COUNT, RSTAR, LAM = 12, D(3), "0.5"
TICKS = (30, 40, 50, 60, 70)
CURVES = (("blue!65!black", "#1f3f8f", True, ("after an epidemic,", "level h̃"), r"after an epidemic, $\tilde h_D$"),
          ("red!70!black", "#a61b1b", False, ("by vaccination,", "level h"), r"by vaccination, $h_C$"))


def points():
    """Both levels in percent for n = 1..COUNT."""
    phi = exponential(LAM)
    mu = mu_list(phi, COUNT)
    both = [levels(phi, n, RSTAR / mu[n]) for n in range(1, COUNT + 1)]
    return [[float(100 * x[i]) for x in both] for i in (0, 1)]


def tikz(data):
    sx, sy = .72, .095
    y = lambda t: (t - TICKS[0]) * sy
    o = [r"\begin{tikzpicture}[font=\small,line cap=round]"]
    for t in TICKS:
        o.append(rf"\draw[black!12] (.5*{sx},{y(t):.2f}) -- ({(COUNT + .4) * sx:.2f},{y(t):.2f});")
        o.append(rf"\node[left] at (.3,{y(t):.2f}) {{${t}\,\%$}};")
    for n in range(1, COUNT + 1):
        o.append(rf"\node[below] at ({n * sx:.2f},-.05) {{${n}$}};")
    o.append(rf"\node[below] at ({(COUNT + 1) * sx / 2:.2f},-.45) {{household size $n$}};")
    for (col, _, fill, _, text), v in zip(CURVES, data):
        o.append(rf"\draw[{col}] " + " -- ".join(f"({(n + 1) * sx:.2f},{y(t):.3f})" for n, t in enumerate(v)) + ";")
        o += [rf"\filldraw[draw={col},fill={col if fill else 'white'}] ({(n + 1) * sx:.2f},{y(t):.3f}) circle (.06);" for n, t in enumerate(v)]
        o.append(rf"\node[right,{col}] at ({(COUNT + .5) * sx:.2f},{y(v[-1]):.2f}) {{{text}}};")
    return "\n".join(o + [r"\end{tikzpicture}", ""])


def svg(data):
    sx, sy, x0, y0 = 44, 6, 40, 290
    y = lambda t: y0 - (t - TICKS[0]) * sy
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 350" font-family="sans-serif" font-size="14">',
         '<rect width="760" height="350" fill="#ffffff"/>',
         '<text x="40" y="24">part of the population that has to be immune</text>']
    for t in TICKS:
        o.append(f'<path d="M{x0 + sx / 2:.0f} {y(t)}H{x0 + (COUNT + .4) * sx:.0f}" stroke="#e2e2e2"/>')
        o.append(f'<text x="{x0 + 14}" y="{y(t) + 5}" text-anchor="end">{t} %</text>')
    for n in range(1, COUNT + 1):
        o.append(f'<text x="{x0 + n * sx}" y="{y0 + 22}" text-anchor="middle">{n}</text>')
    o.append(f'<text x="{x0 + (COUNT + 1) * sx // 2}" y="{y0 + 46}" text-anchor="middle">household size</text>')
    for (_, col, fill, text, _), v in zip(CURVES, data):
        pts = [(x0 + (n + 1) * sx, y(t)) for n, t in enumerate(v)]
        o.append(f'<polyline points="{" ".join(f"{a},{b:.1f}" for a, b in pts)}" fill="none" stroke="{col}" stroke-width="1.5"/>')
        o += [f'<circle cx="{a}" cy="{b:.1f}" r="3.5" fill="{col if fill else "#ffffff"}" stroke="{col}" stroke-width="1.5"/>' for a, b in pts]
        sub = "D" if fill else "C"
        o.append(f'<text x="{x0 + (COUNT + .4) * sx:.0f}" y="{pts[-1][1] - 2:.1f}" fill="{col}">{text[0]}</text>')
        o.append(f'<text x="{x0 + (COUNT + .4) * sx:.0f}" y="{pts[-1][1] + 16:.1f}" fill="{col}">{text[1]}<tspan font-size="10" dy="4">{sub}</tspan></text>')
    return "\n".join(o + ["</svg>", ""])


if __name__ == "__main__":
    data = points()
    bad = 0
    for name, text in (("levels.tikz", tikz(data)), ("levels.svg", svg(data))):
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            same = os.path.exists(path) and open(path, encoding="utf-8").read() == text
            print(("ok   " if same else "DIFFERENT  ") + "figure/" + name)
            bad |= not same
        else:
            open(path, "w", encoding="utf-8").write(text)
    sys.exit(bad)
