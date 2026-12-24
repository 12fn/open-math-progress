"""Draws the figure, black and white: two different configurations of 12 pairs in space with the same 66 sums, exponent -2.
Writes two-solutions.svg (README) and two-solutions.tikz (paper). With the argument "check" it writes nothing and compares.
The numbers come from check/data/second_solutions.txt. The second configuration is first moved (rotation, reflection,
shift, swaps inside the pairs) so that it lies as close to the first one as possible. Standard library only."""
import itertools
import math
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
TURN, TILT = 35, 25                            # direction of view, in degrees


def read():
    p, q, on = [], [], False
    with open(os.path.join(here, "..", "check", "data", "second_solutions.txt")) as f:
        for line in f:
            w = line.split()
            if w[0] == "exponent":
                on = w[1] == "-2"
            elif on and w[0] != "#":
                v = [float(x) / (1000 if w[0][0] == "p" else 1) for x in w[1:]]
                (p if w[0][0] == "p" else q).append([v[:3], v[3:]])
    return p, q


def dist(a, b):
    return math.sqrt(sum((x - y) ** 2 for x, y in zip(a, b)))


def centred(z):
    c = [sum(a[k] for e in z for a in e) / 24 for k in range(3)]
    return [[[a[k] - c[k] for k in range(3)] for a in e] for e in z]


def apply(M, a):
    return [sum(M[r][k] * a[k] for k in range(3)) for r in range(3)]


def best_rotation(p, q):                        # Horn's method: largest eigenvector of a 4 x 4 matrix, by iteration
    s = [[sum(b[i] * a[j] for e, f in zip(p, q) for a, b in zip(e, f)) for j in range(3)] for i in range(3)]
    (xx, xy, xz), (yx, yy, yz), (zx, zy, zz) = s
    N = [[xx + yy + zz, yz - zy, zx - xz, xy - yx], [yz - zy, xx - yy - zz, xy + yx, zx + xz],
         [zx - xz, xy + yx, yy - xx - zz, yz + zy], [xy - yx, zx + xz, yz + zy, zz - xx - yy]]
    t = 1 + max(sum(abs(x) for x in r) for r in N)
    v = [1.0, 0.1, 0.2, 0.3]
    for _ in range(3000):
        v = [t * v[r] + sum(N[r][k] * v[k] for k in range(4)) for r in range(4)]
        n = math.sqrt(sum(x * x for x in v))
        v = [x / n for x in v]
    a, b, c, d = v
    return [[a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)],
            [2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)],
            [2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]]


def aligned(p, q):
    best = None
    for perm in itertools.permutations(range(3)):               # 48 first guesses
        for signs in itertools.product((1, -1), repeat=3):
            z = [[[signs[k] * a[perm[k]] for k in range(3)] for a in e] for e in q]
            for _ in range(4):
                z = [e if dist(e[0], f[0]) ** 2 + dist(e[1], f[1]) ** 2 <= dist(e[1], f[0]) ** 2 + dist(e[0], f[1]) ** 2
                     else [e[1], e[0]] for e, f in zip(z, p)]
                M = best_rotation(p, z)
                z = [[apply(M, a) for a in e] for e in z]
            cost = sum(dist(a, b) ** 2 for e, f in zip(p, z) for a, b in zip(e, f))
            if best is None or cost < best[0] - 1e-9:
                best = cost, z
    return best[1]


class Picture:
    def __init__(self, name, title, w, h, cm):
        self.name = name
        self.svg = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
                    'font-family="Helvetica,Arial,sans-serif" fill="black">', f"<title>{title}</title>",
                    f'<rect width="{w}" height="{h}" fill="white"/>']
        self.tikz = ["% written by figure/figure.py", rf"\begin{{tikzpicture}}[x={cm}cm,y=-{cm}cm]"]

    def line(self, a, b, width=1.0):
        self.svg.append(f'<path d="M{a[0]:.1f},{a[1]:.1f} L{b[0]:.1f},{b[1]:.1f}" stroke="black" stroke-width="{width}"/>')
        self.tikz.append(rf"\draw[line width={width * 0.55:.2f}pt] ({a[0]:.1f},{a[1]:.1f}) -- ({b[0]:.1f},{b[1]:.1f});")

    def dot(self, a, r=3.6):
        self.svg.append(f'<circle cx="{a[0]:.1f}" cy="{a[1]:.1f}" r="{r}"/>')
        self.tikz.append(rf"\fill ({a[0]:.1f},{a[1]:.1f}) circle[radius={r}];")

    def bar(self, x, y, w, h, full):
        self.svg.append(f'<rect x="{x:.1f}" y="{y - h:.1f}" width="{w}" height="{h:.1f}" fill="{"black" if full else "white"}" stroke="black"/>')
        self.tikz.append(rf"\filldraw[line width=0.5pt,fill={'black' if full else 'white'}] ({x:.1f},{y:.1f}) rectangle ({x + w:.1f},{y - h:.1f});")

    def text(self, x, y, s, size=14, halo=False, anchor="middle"):
        h = ' stroke="white" stroke-width="4" paint-order="stroke"' if halo else ""
        self.svg.append(f'<text x="{x:.1f}" y="{y + size * 0.35:.1f}" font-size="{size}" text-anchor="{anchor}"{h}>{s}</text>')
        o = "fill=white,inner sep=0.7pt" if halo else "inner sep=0pt"
        o += ",anchor=west" if anchor == "start" else ""
        self.tikz.append(rf"\node[font=\{'footnotesize' if size >= 14 else 'scriptsize'},{o}] at ({x:.1f},{y:.1f}) {{{s}}};")

    def files(self):
        yield self.name + ".svg", "\n".join(self.svg + ["</svg>"]) + "\n"
        yield self.name + ".tikz", "\n".join(self.tikz + [r"\end{tikzpicture}"]) + "\n"


def draw():
    p, q = read()
    p, q = centred(p), centred(q)
    q = aligned(p, q)
    pic = Picture("two-solutions", "Two different sets of twelve pairs of points with the same sums, and the distances inside the pairs", 760, 490, 0.0178)
    u, v = math.radians(TURN), math.radians(TILT)
    e1 = [math.cos(u), math.sin(u), 0]
    e2 = [-math.sin(u) * math.sin(v), math.cos(u) * math.sin(v), math.cos(v)]
    flat = lambda a, x0: (x0 + 68 * sum(s * t for s, t in zip(a, e1)), 172 - 68 * sum(s * t for s, t in zip(a, e2)))
    for z, x0, name in ((p, 190, "First configuration"), (q, 570, "Second configuration")):
        pic.text(x0, 16, name)
        for e in z:
            pic.line(flat(e[0], x0), flat(e[1], x0), 1.6)
        for e in z:
            pic.dot(flat(e[0], x0))
            pic.dot(flat(e[1], x0))
        for i, e in enumerate(z):
            a, b = flat(e[0], x0), flat(e[1], x0)
            pic.text((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, str(i + 1), 13, halo=True)
    base, x0, s = 455, 80, 54
    pic.text(380, 327, "Distance between the two points of each pair (black: first, white: second configuration)")
    for i in range(12):
        pic.bar(x0 + s * i, base, 16, 20 * dist(*p[i]), True)
        pic.bar(x0 + s * i + 19, base, 16, 20 * dist(*q[i]), False)
        pic.text(x0 + s * i + 17.5, base + 16, str(i + 1), 13)
    pic.line((x0 - 14, base), (x0 + 12 * s, base), 1.0)
    for t in range(6):
        pic.line((x0 - 19, base - 20 * t), (x0 - 14, base - 20 * t), 1.0)
        if t % 2 == 0:
            pic.text(x0 - 29, base - 20 * t, str(t), 13)
    pic.line((x0 - 14, base), (x0 - 14, base - 105), 1.0)
    return pic


def main():
    ok = True
    for name, text in draw().files():
        path = os.path.join(here, name)
        if sys.argv[1:] == ["check"]:
            with open(path) as f:
                same = f.read() == text
            print(f"figure/{name}:", "same as the stored file" if same else "DIFFERENT")
            ok &= same
        else:
            with open(path, "w") as f:
                f.write(text)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
