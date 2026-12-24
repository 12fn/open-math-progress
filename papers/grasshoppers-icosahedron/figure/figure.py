"""Draws the figure of the paper, black and white. Standard library only.
Writes icosahedron.svg (README) and the same picture as icosahedron.tikz (paper). With the argument "check" it writes
nothing and compares. The positions at the end come from replaying the jumps of the list."""
import os
import sys
from itertools import combinations

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, ".."))
from replay import jump, read

PHI = (1 + 5 ** 0.5) / 2
start, jumps = read("icosahedron")
end = [list(x) for x in start]
for i, j in jumps:
    end[i] = jump(end[i], end[j])


def real(x):
    return tuple(a + b * PHI for a, b in x)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def unit(u):
    r = dot(u, u) ** 0.5
    return tuple(a / r for a in u)


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


eye = unit((1.0, -0.92, 0.96))                  # direction towards the viewer, not far from the middle of a face
right = unit(cross((0.0, 0.0, 1.0), eye))
up = cross(eye, right)
V = [real(x) for x in start]
edges = [e for e in combinations(range(12), 2) if abs(sum((a - b) ** 2 for a, b in zip(V[e[0]], V[e[1]])) - 4) < 1e-9]
faces = [f for f in combinations(range(12), 3) if all(e in edges for e in combinations(f, 2))]
front = {e for f in faces if dot(eye, [sum(V[i][m] for i in f) for m in range(3)]) > 0 for e in combinations(f, 2)}
assert len(edges) == 30 and len(faces) == 20

svg, tikz = [], []


def line(a, b, width, seen):
    dash = "" if seen else ' stroke-dasharray="2 4"'
    svg.append(f'<path d="M{a[0]:.1f},{a[1]:.1f} L{b[0]:.1f},{b[1]:.1f}" stroke="black" stroke-width="{width}"{dash} fill="none"/>')
    style = "" if seen else ",dash pattern=on 0.9pt off 2pt"
    tikz.append(rf"\draw[line width={width * 0.5:.2f}pt,line cap=round{style}] ({a[0]:.1f},{a[1]:.1f}) -- ({b[0]:.1f},{b[1]:.1f});")


def spot(a, r, full=True):
    svg.append(f'<circle cx="{a[0]:.1f}" cy="{a[1]:.1f}" r="{r}" fill="{"black" if full else "white"}" stroke="black" stroke-width="1.2"/>')
    tikz.append(rf"\filldraw[line width=0.6pt,fill={'black' if full else 'white'}] ({a[0]:.1f},{a[1]:.1f}) circle[radius={r}];")


def label(a, s):
    svg.append(f'<text x="{a[0]:.1f}" y="{a[1] + 5.5:.1f}" font-size="16" text-anchor="middle">{s}</text>')
    tikz.append(rf"\node[font=\small,inner sep=0pt] at ({a[0]:.1f},{a[1]:.1f}) {{{s}}};")


def gap(p, a, b):
    """Distance of the point p from the segment from a to b."""
    d = (b[0] - a[0], b[1] - a[1])
    t = max(0.0, min(1.0, ((p[0] - a[0]) * d[0] + (p[1] - a[1]) * d[1]) / (d[0] ** 2 + d[1] ** 2)))
    return ((p[0] - a[0] - t * d[0]) ** 2 + (p[1] - a[1] - t * d[1]) ** 2) ** 0.5


def solid(points, x0, y0, s, width):
    at = [(x0 + s * dot(p, right), y0 - s * dot(p, up)) for p in points]
    for e in edges:
        if e not in front:
            line(at[e[0]], at[e[1]], 1.0, False)
    for e in edges:
        if e in front:
            line(at[e[0]], at[e[1]], width, True)
    return at


# left: the start, with the numbers of the vertices
at = solid(V, 160, 205, 68, 2.0)
seen = {i for e in front for i in e}
for i, a in enumerate(at):
    spot(a, 4.5, i in seen)
    around = [(a[0] + 18 * x / 5, a[1] + 18 * y / 5) for x, y in ((5, 0), (4, 3), (3, 4), (0, 5), (-3, 4), (-4, 3), (-5, 0), (-4, -3), (-3, -4), (0, -5), (3, -4), (4, -3))]
    label(max(around, key=lambda p: round(min(gap(p, at[e[0]], at[e[1]]) for e in edges), 3)), i)
# right: the start and the end, in one scale
W = [real(x) for x in end]
s = 23.5
c = [sum(p[m] for p in W) / 12 for m in range(3)]
shift = lambda pts: [tuple(a - b for a, b in zip(p, c)) for p in pts]
big = solid(shift(W), 540, 205, s, 1.5)
small = solid(shift(V), 540, 205, s, 3.0)
for a in big:
    spot(a, 4.0)
spot(big[0], 5.5, False)
label((big[0][0] + 6, big[0][1] - 17), 0)

w, h = 740, 395
files = {
    "icosahedron.svg": f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
    'font-family="Helvetica,Arial,sans-serif" fill="black">\n<title>Left: the icosahedron with its vertices numbered. Right: start and end '
    f'of the jumps</title>\n<rect width="{w}" height="{h}" fill="white"/>\n' + "\n".join(svg) + "\n</svg>\n",
    "icosahedron.tikz": "% written by figure/figure.py\n\\begin{tikzpicture}[x=0.0185cm,y=-0.0185cm]\n" + "\n".join(tikz) + "\n\\end{tikzpicture}\n",
}
for name, new in files.items():
    path = os.path.join(here, name)
    if sys.argv[1:] == ["check"]:
        if not os.path.isfile(path) or open(path, encoding="utf-8").read() != new:
            sys.exit(f"figure: {name} is missing or differs")
    else:
        open(path, "w", encoding="utf-8").write(new)
print("figure: same files" if sys.argv[1:] == ["check"] else "figure: written")
