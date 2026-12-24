"""The figure: two faces of the octahedron, covered by copies of ratio 4/7. facets.svg (README) and facets.tikz (paper, Figure 1).
Black and white, standard library only. With the argument "check" it writes nothing and compares."""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
SCALE = 0.0155
GREY = {None: ("none", ""), "light": ("#e4e4e4", ",fill=black!11"), "dark": ("#bbbbbb", ",fill=black!27"), "darker": ("#8f8f8f", ",fill=black!44")}
svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 360" width="800" height="360" font-family="Helvetica,Arial,sans-serif" fill="black">',
       "<title>Two faces of the octahedron, each a triangle. Three copies cover the corners; the middle triangle is covered by one more copy on the left and by two on the right</title>",
       '<rect width="800" height="360" fill="white"/>']
tikz = ["% written by figure/figure.py", rf"\begin{{tikzpicture}}[x={SCALE}cm,y=-{SCALE}cm]"]


def polygon(points, fill=None, width=0.8):
    svg.append('<path d="M' + " L".join(f"{x:.1f},{y:.1f}" for x, y in points) + f' Z" fill="{GREY[fill][0]}" stroke="black" stroke-width="{width}" stroke-linejoin="round"/>')
    tikz.append(rf"\draw[line width={width * 0.5:.2f}pt,line join=round{GREY[fill][1]}] " + " -- ".join(f"({x:.1f},{y:.1f})" for x, y in points) + " -- cycle;")


def text(x, y, s, tex, anchor="middle"):
    svg.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="15" text-anchor="{anchor}">{s}</text>')
    side = {"middle": "", "start": ",anchor=west", "end": ",anchor=east"}[anchor]
    tikz.append(rf"\node[inner sep=0pt,font=\footnotesize{side}] at ({x:.1f},{y:.1f}) {{{tex}}};")


def panel(left, s, middle):
    """the face with the corners 7e_1 (left), 7s e_2 (right), 7e_3 (top); a point of it is given by t_i = |x_i|"""
    A, B, C = (left, 310), (left + 310, 310), (left + 155, 42)
    at = lambda t: tuple((t[0] * a + t[1] * b + t[2] * c) / 7 for a, b, c in zip(A, B, C))
    polygon([at(t) for t in ((7, 0, 0), (3, 4, 0), (3, 0, 4))], "light")
    polygon([at(t) for t in ((0, 7, 0), (4, 3, 0), (0, 3, 4))], "light")
    polygon([at(t) for t in ((0, 0, 7), (4, 0, 3), (0, 4, 3))], "light")
    for t in ((3, 4, 0), (4, 3, 0), (3, 3, 1)), ((3, 0, 4), (4, 0, 3), (3, 1, 3)), ((0, 3, 4), (0, 4, 3), (1, 3, 3)):
        polygon([at(x) for x in t], "light")
    for fill, *corners in middle:
        polygon([at(t) for t in corners], fill, 1.4)
    polygon([A, B, C], width=2.4)
    minus = "−" if s < 0 else ""
    text(A[0], 328, "(7,0,0)", "$(7,0,0)$")
    text(B[0], 328, f"(0,{minus}7,0)", f"$(0,{'-' if s < 0 else ''}7,0)$")
    text(C[0], 24, "(0,0,7)", "$(0,0,7)$")
    return at


at = panel(40, 1, [("dark", (3, 3, 1), (3, 1, 3), (1, 3, 3))])
text(*at((7 / 3, 7 / 3, 7 / 3)), "(1,2,2)", "$(1,2,2)$")
text(*at((5.1, 0.95, 0.95)), "(3,0,0)", "$(3,0,0)$")
text(*at((0.95, 5.1, 0.95)), "(0,3,0)", "$(0,3,0)$")
text(*at((0.95, 0.95, 5.1)), "(0,0,3)", "$(0,0,3)$")
at = panel(450, -1, [("dark", (3, 3, 1), (3, 1, 3), (2, 2, 3), (2, 3, 2)), ("darker", (2, 2, 3), (2, 3, 2), (1, 3, 3))])
for place, dx, dy, s, tex, anchor in (((2.62, 1.75, 2.63), -92, -58, "(2,−1,0)", "$(2,-1,0)$", "end"), ((1.62, 2.69, 2.69), 88, -62, "(−1,−2,2)", "$(-1,-2,2)$", "start")):
    x, y = at(place)
    svg.append(f'<path d="M{x:.1f},{y:.1f} L{x + dx:.1f},{y + dy:.1f}" stroke="black" stroke-width="0.9"/>')
    tikz.append(rf"\draw[line width=0.45pt] ({x:.1f},{y:.1f}) -- ({x + dx:.1f},{y + dy:.1f});")
    text(x + dx * 1.05, y + dy - 6, s, tex, anchor)
text(*at((5.1, 0.95, 0.95)), "(3,0,0)", "$(3,0,0)$")
text(*at((0.95, 5.1, 0.95)), "(0,−3,0)", "$(0,-3,0)$")
text(*at((0.95, 0.95, 5.1)), "(0,0,3)", "$(0,0,3)$")
for name, new in (("facets.svg", "\n".join(svg + ["</svg>"]) + "\n"), ("facets.tikz", "\n".join(tikz + [r"\end{tikzpicture}"]) + "\n")):
    path = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(path) or open(path, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        open(path, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
