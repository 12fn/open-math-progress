"""Draws the figure: the gap between the two sides of the inequality for x = y = z of norm 1, for the functions kappa_s/(2s) and min(t, s).
Standard library only. Writes gap.svg (README) and gap.tikz (paper). With the argument "check" it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
W, H = 780, 390
BLUE, ORANGE, GREY = "#1f5fa8", "#c2571a", "#8a8a8a"
svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
       'font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Left side minus right side of the inequality for x = y = z of norm 1, for two families of functions with parameter s</title>",
       f'<rect width="{W}" height="{H}" fill="white"/>']
NAME = {BLUE: "figblue", ORANGE: "figorange", GREY: "figgrey", "black": "black"}
tikz = ["% written by figure/figure.py"] + [rf"\definecolor{{{n}}}{{HTML}}{{{c[1:].upper()}}}" for c, n in NAME.items() if c != "black"]
tikz.append(r"\begin{tikzpicture}[x=0.0165cm,y=-0.0165cm]")


def line(pts, colour="black", width=1.0, dash=False):
    svg.append('<polyline points="' + " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
               + f'" fill="none" stroke="{colour}" stroke-width="{width}"' + (' stroke-dasharray="5 5"' if dash else "") + "/>")
    tikz.append(rf"\draw[{NAME[colour]},line width={width * 0.55:.2f}pt{',dashed' if dash else ''}] "
                + " -- ".join(f"({x:.2f},{y:.2f})" for x, y in pts) + ";")


def dot(x, y, r, colour):
    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{colour}"/>')
    tikz.append(rf"\fill[{NAME[colour]}] ({x:.2f},{y:.2f}) circle[radius={r * 0.54:.2f}pt];")


def text(x, y, s, tex, anchor="middle", colour="black", size=15):
    svg.append(f'<text x="{x:.2f}" y="{y + 5:.2f}" font-size="{size}" text-anchor="{anchor}" fill="{colour}">{s}</text>')
    where = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[font=\small,text={NAME[colour]},inner sep=0pt{where}] at ({x:.2f},{y:.2f}) {{{tex}}};")


def it(s):
    return f'<tspan font-style="italic">{s}</tspan>'


X0, X1, Y0, Y1, LOW, TOP = 70, 750, 335, 20, -1.2, 1.2


def at(s, r):
    return X0 + s / 4 * (X1 - X0), Y0 + (r - LOW) / (TOP - LOW) * (Y1 - Y0)


def gap(f):
    """The gap for x = y = z of norm 1."""
    return 3 * f(1) + f(3) - 3 * f(2) - f(0)


def kernel(s):
    return gap(lambda t: s * s - max(s - t, 0) ** 2) / (2 * s) if s else 0.0


def cut(s):
    return gap(lambda t: min(t, s))


for r in (-1, -0.5, 0, 0.5, 1):
    x, y = at(0, r)
    line([(x - 5, y), (x, y)])
    v = f"{r:g}"
    text(x - 9, y, v.replace("-", "&#8722;"), f"${v}$", "end", size=13)
for i in range(5):
    x, y = at(i, LOW)
    line([(x, y), (x, y + 5)])
    text(x, y + 17, str(i), f"${i}$", size=13)
line([at(0, 0), at(4, 0)], GREY, 1.0, True)
line([(X0, Y1), (X0, Y0), (X1, Y0)])
line([at(s, cut(s)) for s in (0, 1, 2, 3, 4)], ORANGE, 2.2)
line([at(i / 50, kernel(i / 50)) for i in range(201)], BLUE, 2.2)
x, y = at(2, -1)
dot(x, y, 4.5, ORANGE)
text(x + 14, y, f"{it('f')}({it('t')}) = min({it('t')}, {it('s')}): fails, &#8722;1 at {it('s')} = 2", "$f(t)=\\min(t,s)$: fails, $-1$ at $s=2$", "start", ORANGE)
x, y = at(2, 0.25)
dot(x, y, 4.5, BLUE)
text(x + 14, y - 14, "building blocks of the theorem: never below 0", "building blocks of the theorem: never below $0$", "start", BLUE)
text((X0 + X1) / 2, 377, it("s"), "$s$")

svg.append("</svg>")
tikz.append(r"\end{tikzpicture}")
for name, body in (("gap.svg", svg), ("gap.tikz", tikz)):
    path, body = os.path.join(here, name), "\n".join(body) + "\n"
    if sys.argv[1:] == ["check"]:
        if open(path, encoding="utf-8").read() != body:
            sys.exit(name + " differs")
    else:
        with open(path, "w", encoding="utf-8") as f:
            f.write(body)
