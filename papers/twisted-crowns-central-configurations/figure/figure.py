"""Draws the figures, black and white, with the standard library only.
crowns.svg (README) and crowns.tikz (paper): the three crowns for n = 5 and m = 2, to scale, each panel with its own scale.
proof.tikz (paper): the functions N and D of the proof for n = 7."""
import os
from math import cos, sin, pi, sqrt

here = os.path.dirname(os.path.abspath(__file__))


def functions(n):
    z = [cos((2 * j - 1) * pi / n) for j in range(1, n + 1)]
    S = sum(1 / sin(k * pi / n) for k in range(1, n)) / 4

    def N(a):
        return S * a**3 - a * a * sum((a - t) * (1 + a * a - 2 * a * t) ** -1.5 for t in z)

    def D(a):
        return S - a**3 * sum((1 - a * t) * (1 + a * a - 2 * a * t) ** -1.5 for t in z)
    return N, D


def zero(f, lo, hi):
    s = f(lo) > 0
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if (f(m) > 0) == s else (lo, m)
    return lo


def turn(f, lo, hi):
    "the point where f changes from increasing to decreasing or back"
    return zero(lambda a: f(a + 1e-5) - f(a - 1e-5), lo, hi)


N, D = functions(5)
w, z1 = zero(D, 0.1, 1), zero(N, 0.7, 1)
radii = [zero(lambda a: N(a) - 2 * D(a), 0.01, w),
         1 / zero(lambda b: 2 * N(b) - D(b), z1, 1),
         1 / zero(lambda b: 2 * N(b) - D(b), 0.01, w)]
notes = ("heavy ring inside", "almost one circle", "heavy ring outside")


def ring(r, shift):
    return [(r * cos(pi / 2 + shift + 2 * pi * k / 5), r * sin(pi / 2 + shift + 2 * pi * k / 5)) for k in range(5)]


W, H, R, CY, DOT = 840, 372, 112, 176, 7.0
s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" font-size="15" fill="black">',
     "<title>The three twisted crowns of two regular pentagons with masses 1 and 2</title>", f'<rect width="{W}" height="{H}" fill="white"/>']
t = ["% written by figure/figure.py", r"\begin{tikzpicture}[font=\small]"]
for i, (a, note) in enumerate(zip(radii, notes)):
    cx = 140 + 280 * i
    u = 1 / max(1, a)                                      # the outer ring has the same size in every panel
    s.append(f'<text x="{cx}" y="28" text-anchor="middle" font-size="17" font-weight="bold">a = {a:.4f}</text>')
    t.append(rf"\begin{{scope}}[xshift={5.1 * i:.1f}cm]")
    for r, shift, dash in ((u, 0, ""), (a * u, pi / 5, "7 5")):
        pts = ring(r, shift)
        s.append(f'<circle cx="{cx}" cy="{CY}" r="{R * r:.1f}" fill="none" stroke="#aaa" stroke-dasharray="1.5 4"/>')
        path = " L".join(f"{cx + R * x:.1f},{CY - R * y:.1f}" for x, y in pts)
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        s.append(f'<path d="M{path} Z" fill="none" stroke="#555" stroke-width="1.3"{extra}/>')
        t.append(rf"\draw[black!40,densely dotted] (0,0) circle({1.75 * r:.3f});")
        t.append(rf"\draw[black!70{',dashed' if dash else ''}] " + "--".join(f"({1.75 * x:.3f},{1.75 * y:.3f})" for x, y in pts) + "--cycle;")
    s.append(f'<path d="M{cx - 4},{CY} h8 M{cx},{CY - 4} v8" stroke="black"/>')
    t.append(r"\draw (-.06,0)--(.06,0) (0,-.06)--(0,.06);")
    for x, y in ring(u, 0):
        s.append(f'<circle cx="{cx + R * x:.1f}" cy="{CY - R * y:.1f}" r="{DOT}" fill="black"/>')
        t.append(rf"\fill ({1.75 * x:.3f},{1.75 * y:.3f}) circle(2.9pt);")
    for x, y in ring(a * u, pi / 5):
        s.append(f'<circle cx="{cx + R * x:.1f}" cy="{CY - R * y:.1f}" r="{DOT * sqrt(2):.1f}" fill="white" stroke="black" stroke-width="2.4"/>')
        t.append(rf"\filldraw[fill=white,line width=.9pt] ({1.75 * x:.3f},{1.75 * y:.3f}) circle(4.1pt);")
    s.append(f'<text x="{cx}" y="{CY + R + 38}" text-anchor="middle">{note}</text>')
    t.append(rf"\node[anchor=base] at (0,2.15) {{$a={a:.4f}$}}; \node[anchor=base] at (0,-2.4) {{{note}}};")
    t.append(r"\end{scope}")
s.append(f'<circle cx="196" cy="{H - 17}" r="{DOT}" fill="black"/><text x="210" y="{H - 12}">mass 1, radius 1</text>')
s.append(f'<circle cx="466" cy="{H - 17}" r="{DOT * sqrt(2):.1f}" fill="white" stroke="black" stroke-width="2.4"/><text x="484" y="{H - 12}">mass 2, radius a</text>')
s.append("</svg>")
t.append(r"\end{tikzpicture}")
open(os.path.join(here, "crowns.svg"), "w").write("\n".join(s) + "\n")
open(os.path.join(here, "crowns.tikz"), "w").write("\n".join(t) + "\n")

N, D = functions(7)
c = cos(pi / 7)
w, z1 = zero(D, 0.1, 0.8), zero(N, 0.75, 1)
rN, re = turn(N, 0.5, 0.95), turn(D, 0.5, 0.99)
X, Y = 12.4, 0.78
grid = [k / 100 for k in range(1, 101)]
t = ["% written by figure/figure.py", r"\begin{tikzpicture}[font=\small]",
     rf"\draw[->] (0,0)--({X + 0.5},0) node[right] {{$a$}}; \draw[->] (0,{-2.65 * Y:.3f})--(0,{2.75 * Y:.3f});",
     rf"\draw[black!50,densely dotted] ({X},{-2.5 * Y:.3f})--({X},{2.4 * Y:.3f}); \node[above] at ({X},{2.4 * Y:.3f}) {{$1$}};"]
for a, name, f, at in ((w, "w=1/z_2", None, "above right"), (rN, "r_N", N, None), (re, "r_D", D, None), (c, "c", None, None), (z1, "z_1", None, None)):
    if f:
        t.append(rf"\draw[black!60,densely dashed] ({X * a:.3f},0)--({X * a:.3f},{Y * f(a):.3f}); \fill ({X * a:.3f},{Y * f(a):.3f}) circle(1.5pt);")
t.append(r"\draw[thick] " + "--".join(f"({X * a:.3f},{Y * N(a):.3f})" for a in grid) + ";")
t.append(r"\draw[thick,dashed] " + "--".join(f"({X * a:.3f},{Y * D(a):.3f})" for a in grid) + ";")
t.append(rf"\node at ({X * 0.52:.3f},{Y * 0.52:.3f}) {{$N$}}; \node at ({X * 0.32:.3f},{Y * 2.45:.3f}) {{$D$}};")
for a in (w, c, z1):
    t.append(rf"\filldraw[fill=white] ({X * a:.3f},0) circle(1.7pt);")
t.append(rf"\node[below left] at ({X * w:.3f},0) {{$w=1/z_2$}}; \node[below] at ({X * rN:.3f},0) {{$r_N$}}; \node[above] at ({X * re - 0.1:.3f},0) {{$r_D$}};")
t.append(rf"\draw[black!60] ({X * c:.3f},.08)--({X * c + 0.1:.3f},.95) node[above,black] {{$c$}}; \draw[black!60] ({X * z1:.3f},.08)--({X * z1 + 0.35:.3f},.95) node[above,black] {{$z_1$}};")
t.append(r"\end{tikzpicture}")
open(os.path.join(here, "proof.tikz"), "w").write("\n".join(t) + "\n")
print("figures written")
