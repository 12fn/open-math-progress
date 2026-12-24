"""Draws the picture of the README (solids.svg) and of the paper (solids.tikz), and prints the angles for gravity. Standard library only.
The two solids are seen along the normal of a mirror plane through the vertex p, so p, the centre and the pull on p lie in the
plane of the picture and the angles are true. The back half of each solid is hidden exactly behind the front half."""
import os
from itertools import permutations, product
from math import acos, cos, degrees, hypot, pi, sin, sqrt

here = os.path.dirname(os.path.abspath(__file__))
phi, r2 = (1 + sqrt(5)) / 2, sqrt(2)


def close(a, b):
    return sum(abs(x - y) for x, y in zip(a, b)) < 1e-9


def orbit(matrices, p):
    out = [tuple(p)]
    for q in out:
        for g in matrices:
            r = tuple(sum(a * b for a, b in zip(row, q)) for row in g)
            if not any(close(r, z) for z in out):
                out.append(r)
    return out


def signed(p, even=False):
    out = set()
    for w in permutations(range(3)):
        if even and w not in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            continue
        out |= {tuple(s[i] * p[w[i]] + 0.0 for i in range(3)) for s in product((1, -1), repeat=3)}
    return list(out)


cycle, half, central = ((0, 1, 0), (0, 0, 1), (1, 0, 0)), ((1, 0, 0), (0, -1, 0), (0, 0, -1)), ((-1, 0, 0), (0, -1, 0), (0, 0, -1))
quarter, swap = ((0, -1, 0), (1, 0, 0), (0, 0, 1)), ((0, 1, 0), (1, 0, 0), (0, 0, 1))
fifth = (((phi - 1) / 2, phi / 2, -1 / 2), (-phi / 2, 1 / 2, (phi - 1) / 2), (1 / 2, (phi - 1) / 2, phi / 2))
Td, O, Oh, I, Ih = [cycle, half, swap], [cycle, quarter], [cycle, quarter, central], [cycle, half, fifth], [cycle, half, fifth, central]
t = 1.8392867552141612
x = 0.9431512592438818
SOLIDS = {
    "truncated tetrahedron": (Td, (3, 1, 1), 12),
    "truncated cube": (Oh, (r2 - 1, 1, 1), 24),
    "truncated octahedron": (Oh, (0, 1, 2), 24),
    "rhombicuboctahedron": (Oh, (1, 1, 1 + r2), 24),
    "truncated cuboctahedron": (Oh, (1, 1 + r2, 1 + 2 * r2), 48),
    "snub cube": (O, (1, 1 / t, t), 24),
    "truncated dodecahedron": (Ih, (phi - 1, 0, 2 + phi), 60),
    "truncated icosahedron (football)": (Ih, (0, 1, 3 * phi), 60),
    "rhombicosidodecahedron": (Ih, (1, 1, phi**3), 60),
    "truncated icosidodecahedron": (Ih, (phi - 1, phi - 1, 3 + phi), 120),
    "snub dodecahedron": (I, (phi**2 * (1 - x), -phi**3 + phi * x + 2 * phi * x * x, x), 60),
    "cuboctahedron": (Oh, (1, 1, 0), 12),
    "icosidodecahedron": (Ih, (0, 0, 2), 30),
}


def pull(V, p):
    F = [0.0] * 3
    for q in V:
        d = [a - b for a, b in zip(q, p)]
        r = sqrt(sum(a * a for a in d))
        if r > 1e-9:
            F = [f + a / r**3 for f, a in zip(F, d)]
    return F


def angle(F, p):
    c = -sum(a * b for a, b in zip(F, p)) / sqrt(sum(a * a for a in F) * sum(a * a for a in p))
    return degrees(acos(min(1.0, c)))


data = {}
for name, (g, p, n) in SOLIDS.items():
    V = orbit(g, p)
    assert len(V) == n
    F = pull(V, V[0])
    data[name] = (V, F, angle(F, V[0]))
angles = sorted(((a, name) for name, (_, _, a) in data.items()), reverse=True)
angles = [(0.0 if a < 1e-5 else a, name) for a, name in angles]
for a, name in angles:
    print(f"{name:34s}{a:6.2f} degrees")


class Svg:
    def __init__(self, w, h):
        self.s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="Helvetica,Arial,sans-serif" fill="black">',
                  "<title>Direction of the pull on one vertex of an Archimedean solid</title>", f'<rect width="{w}" height="{h}" fill="white"/>']

    def line(self, a, b, width=1.0, grey=0, dash=False):
        c = f"#{grey:02x}{grey:02x}{grey:02x}"
        self.s.append(f'<path d="M{a[0]:.1f},{a[1]:.1f} L{b[0]:.1f},{b[1]:.1f}" stroke="{c}" stroke-width="{width}"' + (' stroke-dasharray="5 4"' if dash else "") + ' stroke-linecap="round"/>')

    def head(self, a, b):
        "arrow head at b for a line from a"
        d = hypot(b[0] - a[0], b[1] - a[1])
        u = ((b[0] - a[0]) / d, (b[1] - a[1]) / d)
        P = [b, (b[0] - 12 * u[0] - 4.5 * u[1], b[1] - 12 * u[1] + 4.5 * u[0]), (b[0] - 12 * u[0] + 4.5 * u[1], b[1] - 12 * u[1] - 4.5 * u[0])]
        self.s.append('<path d="M' + " L".join(f"{z[0]:.1f},{z[1]:.1f}" for z in P) + ' Z"/>')

    def dot(self, a, r, hollow=False):
        self.s.append(f'<circle cx="{a[0]:.1f}" cy="{a[1]:.1f}" r="{r}"' + (' fill="white" stroke="black" stroke-width="1.5"' if hollow else "") + "/>")

    def bar(self, a, b, h, black):
        self.s.append(f'<rect x="{a[0]:.1f}" y="{a[1]:.1f}" width="{b:.1f}" height="{h}" fill="{"black" if black else "#aaaaaa"}"/>')

    def text(self, a, s, anchor="middle", size=13, bold=False):
        self.s.append(f'<text x="{a[0]:.1f}" y="{a[1]:.1f}" text-anchor="{anchor}" font-size="{size}"' + (' font-weight="bold"' if bold else "") + f">{s}</text>")

    def done(self):
        return "\n".join(self.s + ["</svg>"]) + "\n"


class Tikz:
    "the same picture, 50 units = 1 cm"

    def __init__(self, w, h):
        self.s = ["% written by figure/figure.py", r"\begin{tikzpicture}[x=0.0198cm,y=-0.0198cm]"]

    def line(self, a, b, width=1.0, grey=0, dash=False):
        o = f"line width={0.55 * width:.2f}pt,black!{round(100 - grey / 2.55)}" + (",densely dashed" if dash else "")
        self.s.append(rf"\draw[{o}] ({a[0]:.1f},{a[1]:.1f})--({b[0]:.1f},{b[1]:.1f});")

    def head(self, a, b):
        d = hypot(b[0] - a[0], b[1] - a[1])
        u = ((b[0] - a[0]) / d, (b[1] - a[1]) / d)
        P = [b, (b[0] - 12 * u[0] - 4.5 * u[1], b[1] - 12 * u[1] + 4.5 * u[0]), (b[0] - 12 * u[0] + 4.5 * u[1], b[1] - 12 * u[1] - 4.5 * u[0])]
        self.s.append(r"\fill " + "--".join(f"({z[0]:.1f},{z[1]:.1f})" for z in P) + "--cycle;")

    def dot(self, a, r, hollow=False):
        self.s.append((r"\filldraw[fill=white,line width=0.8pt]" if hollow else r"\fill") + f" ({a[0]:.1f},{a[1]:.1f}) circle({0.56 * r:.2f}pt);")

    def bar(self, a, b, h, black):
        self.s.append(rf"\fill[{'black' if black else 'black!35'}] ({a[0]:.1f},{a[1]:.1f}) rectangle ({a[0] + b:.1f},{a[1] + h:.1f});")

    def text(self, a, s, anchor="middle", size=13, bold=False):
        where = {"middle": "base", "start": "base west", "end": "base east"}[anchor]
        s = s.replace("°", r"$^\circ$")
        font = r"\footnotesize" if size > 12 else r"\scriptsize"
        self.s.append(rf"\node[anchor={where},inner sep=0pt,font={font}{chr(92) + 'bfseries' if bold else ''}] at ({a[0]:.1f},{a[1]:.1f}) {{{s}}};")

    def done(self):
        return "\n".join(self.s + [r"\end{tikzpicture}"]) + "\n"


def solid(c, name, title, view, centre, radius):
    "view: point in space -> point in the picture plane, y upwards"
    V, F, a = data[name]
    R = sqrt(sum(z * z for z in V[0])) / radius
    put = lambda v: (centre[0] + view(v)[0] / R, centre[1] - view(v)[1] / R)
    dist = lambda v, w: sqrt(sum((b - d)**2 for b, d in zip(v, w)))
    edge = min(dist(V[0], v) for v in V[1:])
    seen = []
    for i, v in enumerate(V):
        for w in V[:i]:
            if dist(v, w) < 1.001 * edge:
                a1, b1 = sorted((put(v), put(w)))
                if hypot(a1[0] - b1[0], a1[1] - b1[1]) > 0.5 and not any(close(a1, z[0]) and close(b1, z[1]) for z in seen):
                    seen.append((a1, b1))
    for a1, b1 in sorted(seen):
        c.line(a1, b1, 1.0, 0x77)
    P, size = put(V[0]), sqrt(sum(f * f for f in F))
    tip = [v + 0.93 * R * radius * f / size for v, f in zip(V[0], F)]
    # the whole pull lies in the plane of the picture
    assert abs(hypot(*[view(F)[i] for i in (0, 1)]) - size) < 1e-9
    c.line(P, centre, 1.6, 0, dash=True)
    c.line(P, [P[i] + 0.93 * (put(tip)[i] - P[i]) for i in (0, 1)], 2.2)
    c.head(P, put(tip))
    c.dot(centre, 4, hollow=True)
    c.dot(P, 5)
    c.text((centre[0], 22), title, bold=True)
    c.text((centre[0], 292), f"{a:.1f}° off the centre")


def draw(c):
    solid(c, "truncated tetrahedron", "truncated tetrahedron", lambda v: ((v[1] + v[2]) / r2, v[0]), (114, 152), 104)
    solid(c, "truncated icosahedron (football)", "football", lambda v: (v[1], v[2]), (338, 152), 104)
    x0, k = 668, 9.0
    c.text((646, 22), "by how much the pull misses the centre", bold=True)
    for i, (a, name) in enumerate(angles):
        y = 36 + 20 * i
        c.text((x0 - 6, y + 11), name, "end", 12)
        if a:
            c.bar((x0, y), k * a, 14, "football" in name)
        c.text((x0 + k * a + 5, y + 11), f"{a:.1f}°", "start", 12)
    c.line((x0, 32), (x0, 296), 1.0)
    return c.done()


for kind, cls in (("svg", Svg), ("tikz", Tikz)):
    with open(os.path.join(here, "solids." + kind), "w") as f:
        f.write(draw(cls(822, 306)))
print("figures written")
