"""Draws the figure of the paper (values.tikz) and of the README (values.svg) from the formulas.
Left: the earth mover's correlation against rho. Right: the pairs (rho, g) for which the conjectured value is right.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import math
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))


def conjectured(r):
    return math.sqrt(1 - math.sqrt(1 - r * r))


def equal(r):
    return 1 - math.sqrt(1 - r)


def boundary(r):
    return r / (1 + math.sqrt(1 - r * r))


# parameters chosen so that the points are dense where the curves are steep (rho near 1)
PAR = [math.sin(math.pi / 2 * i / 60) for i in range(60)] + [1.0]


def tikz():
    o = [r"\begin{tikzpicture}[x=5.1cm,y=5.1cm,line cap=round,line join=round,font=\footnotesize]",
         r"\definecolor{val}{HTML}{C23B22}\definecolor{ok}{HTML}{2F6DA8}"]
    path = lambda f, pts: " -- ".join(f"({r:.4f},{f(r):.4f})" for r in pts)

    def axes(x0, ylab):
        o.append(rf"\begin{{scope}}[xshift={x0}cm]")
        o.append(r"\foreach \v/\l in {0/0,0.25/,0.5/0.5,0.75/,1/1}{\draw[black!55] (\v,0)--(\v,-.015) node[below,black]{$\l$};"
                 r"\draw[black!55] (0,\v)--(-.015,\v) node[left,black]{$\l$};}")
        o.append(rf"\node at (.5,-.14) {{$|\rho|$}}; \node[rotate=90] at (-.2,.5) {{{ylab}}};")
    axes(0, r"$\mathrm{eCor}(X,Y)$")
    o.append(rf"\fill[black!7] {path(conjectured, PAR)} -- {path(equal, PAR[::-1])} -- cycle;")
    o.append(rf"\draw[black!70,dashed,semithick] {path(conjectured, PAR)};")
    o.append(rf"\draw[val,thick] {path(equal, PAR)};")
    o.append(r"\draw[black!55] (0,0) rectangle (1,1);")
    a, b = conjectured(.5), equal(.5)
    o.append(rf"\fill[black!70] (.5,{a:.4f}) circle (.012); \fill[val] (.5,{b:.4f}) circle (.012);")
    o.append(rf"\node[anchor=south east,black!80] at (.49,{a + .01:.4f}) {{{a:.4f}}}; \node[anchor=north west,val] at (.5,{b - .005:.4f}) {{{b:.4f}}};")
    o.append(r"\node[anchor=west,align=left,black!80] at (.05,.86) {dashed: $\sqrt{1-\sqrt{1-\rho^2}}$\\(Conjecture 1)};")
    o.append(r"\node[anchor=south east,align=right,val] at (.985,.03) {equal variances:\\$1-\sqrt{1-|\rho|}$};")
    o.append(r"\end{scope}")
    axes(7.6, r"$g=\sigma_{\min}/\sigma_{\max}$")
    o.append(rf"\fill[ok!18] {path(boundary, PAR)} -- (1,0) -- cycle;")
    o.append(rf"\fill[val!10] {path(boundary, PAR)} -- (0,1) -- cycle;")
    o.append(rf"\draw[black!80,thick] {path(boundary, PAR)};")
    o.append(r"\draw[black!55] (0,0) rectangle (1,1);")
    o.append(r"\node[align=center] at (.36,.7) {smaller than\\conjectured};")
    o.append(r"\node[align=center] at (.76,.2) {Conjecture 1\\holds};")
    o.append(r"\node[anchor=north west] at (.02,.42) {$g=\frac{|\rho|}{1+\sqrt{1-\rho^2}}$}; \draw[black!50] (.31,.28)--(.42,.225);")
    o.append(r"\fill[val] (.5,1) circle (.012); \fill[ok] (.5,.25) circle (.012);")
    o.append(r"\end{scope}\end{tikzpicture}")
    return "\n".join(o) + "\n"


def svg():
    S = 300
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 400" font-family="Helvetica,Arial,sans-serif" font-size="14">',
         '<rect width="800" height="400" fill="#ffffff"/>']

    def panel(x0, xlab, ylab):
        P = lambda r, v: (x0 + S * r, 335 - S * v)
        for v, l in ((0, "0"), (.5, "0.5"), (1, "1")):
            x, y = P(v, 0)
            o.append(f'<text x="{x:.0f}" y="{y + 18:.0f}" text-anchor="middle" fill="#333">{l}</text>')
            x, y = P(0, v)
            o.append(f'<text x="{x - 7:.0f}" y="{y + 5:.0f}" text-anchor="end" fill="#333">{l}</text>')
        o.append(f'<text x="{x0 + S / 2:.0f}" y="376" text-anchor="middle" fill="#333">{xlab}</text>')
        o.append(f'<text x="{x0 - 38}" y="185" text-anchor="middle" fill="#333" transform="rotate(-90 {x0 - 38} 185)">{ylab}</text>')
        return P, (lambda f, pts: " ".join("%.1f,%.1f" % P(r, f(r)) for r in pts))
    frame = lambda x0: o.append(f'<rect x="{x0}" y="35" width="{S}" height="{S}" fill="none" stroke="#888"/>')
    text = lambda x, y, t, c="#333", a="start": o.append(f'<text x="{x:.0f}" y="{y:.0f}" fill="{c}" text-anchor="{a}">{t}</text>')
    dot = lambda p, c: o.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="4.5" fill="{c}"/>')

    P, path = panel(65, "correlation |ρ|", "earth mover's correlation")
    o.append(f'<polygon points="{path(conjectured, PAR)} {path(equal, PAR[::-1])}" fill="#eeeeee"/>')
    o.append(f'<polyline points="{path(conjectured, PAR)}" fill="none" stroke="#555" stroke-width="2" stroke-dasharray="7 5"/>')
    o.append(f'<polyline points="{path(equal, PAR)}" fill="none" stroke="#C23B22" stroke-width="2.5"/>')
    frame(65)
    a, b = P(.5, conjectured(.5)), P(.5, equal(.5))
    dot(a, "#555"), dot(b, "#C23B22")
    text(a[0] - 8, a[1] - 8, f"{conjectured(.5):.4f}", "#444", "end")
    text(b[0] + 8, b[1] + 15, f"{equal(.5):.4f}", "#C23B22")
    text(78, 66, "dashed: conjectured value", "#444")
    text(357, 306, "equal variances:", "#C23B22", "end"), text(357, 324, "1 − √(1 − |ρ|)", "#C23B22", "end")

    P, path = panel(475, "correlation |ρ|", "ratio g of the scales")
    c0, c1 = "%.1f,%.1f" % P(1, 0), "%.1f,%.1f" % P(0, 1)
    o.append(f'<polygon points="{path(boundary, PAR)} {c0}" fill="#d5e2ee"/>')
    o.append(f'<polygon points="{path(boundary, PAR)} {c1}" fill="#f7e6e2"/>')
    o.append(f'<polyline points="{path(boundary, PAR)}" fill="none" stroke="#333" stroke-width="2.5"/>')
    frame(475)
    dot(P(.5, 1), "#C23B22"), dot(P(.5, .25), "#2F6DA8")
    text(585, 118, "smaller than", a="middle"), text(585, 136, "conjectured", a="middle")
    text(705, 268, "conjectured", a="middle"), text(705, 286, "value is right", a="middle")
    o.append("</svg>")
    return "\n".join(o) + "\n"


files = {"values.tikz": tikz(), "values.svg": svg()}
if sys.argv[1:] == ["check"]:
    for name, text in files.items():
        with open(os.path.join(here, name), encoding="utf-8") as fh:
            if fh.read() != text:
                sys.exit(f"figure/{name} differs from the output of figure.py")
    print("figures: the stored files agree with the program")
else:
    for name, text in files.items():
        with open(os.path.join(here, name), "w", encoding="utf-8") as fh:
            fh.write(text)
