"""Prints figure.svg: four real cubics with regular pentagons. Standard library only."""
from math import cos, pi, sin, sqrt, tan

W, H, S = 760, 800, 100          # size of the picture, pixels per unit
INK, CURVE, POLY, PALE = "#111", "#0b5394", "#c2410c", "#eab08a"
out = []


def pentagon(cx, cy, r, turn):
    return [(cx + r * cos(turn + 2 * pi * k / 5), cy + r * sin(turn + 2 * pi * k / 5)) for k in range(5)]


class Panel:
    def __init__(self, left, top, x0, y0, title, note):
        self.ox, self.oy, self.id = left + 170 - S * x0, top + 200 + S * y0, "c%d%d" % (left, top)
        out.append(f'<clipPath id="{self.id}"><rect x="{left}" y="{top + 40}" width="340" height="300"/></clipPath>')
        out.append(f'<text x="{left}" y="{top + 20}" font-weight="bold">{title}</text>')
        out.append(f'<text x="{left}" y="{top + 362}" font-size="14">{note}</text>')

    def pts(self, P):
        return " ".join(f"{self.ox + S * x:.1f},{self.oy - S * y:.1f}" for x, y in P)

    def path(self, P, closed=False):
        tag = "polygon" if closed else "polyline"
        out.append(f'<{tag} points="{self.pts(P)}" fill="none" stroke="{CURVE}" stroke-width="2.5" clip-path="url(#{self.id})"/>')

    def poly(self, P, main=True):
        out.append(f'<polygon points="{self.pts(P)}" fill="none" stroke="{POLY if main else PALE}" '
                   f'stroke-width="{2.2 if main else 1.4}" stroke-linejoin="round"/>')
        if main:
            for p in P:
                x, y = self.pts([p]).split(",")
                out.append(f'<circle cx="{x}" cy="{y}" r="5" fill="{POLY}" stroke="white" stroke-width="1"/>')


# 1. the irreducible cubic 2y^2 = (x - 1)(4x^2 - 3): an oval and a branch that goes to infinity
a = Panel(25, 10, 0.35, 0, "An irreducible cubic", "2y² = (x − 1)(4x² − 3): exactly one regular pentagon")
f = lambda x: sqrt(max(0.0, (x - 1) * (4 * x * x - 3) / 2))
xs = [-sqrt(3) / 2 * cos(pi * k / 120) for k in range(121)]
a.path([(x, f(x)) for x in xs] + [(x, -f(x)) for x in reversed(xs)], closed=True)
ys = [k / 40 for k in range(65)]
br = []
for y in ys:                     # the branch x >= 1, solved for x by bisection
    lo, hi = 1.0, 3.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < y else (lo, mid)
    br.append((lo, y))
a.path([(x, -y) for x, y in reversed(br)] + br)
a.poly(pentagon(0, 0, 1, 0))

# 2. a circle and a line
b = Panel(395, 10, 0, 0, "A circle and a line", "The pentagon turns.")
b.path([(cos(pi * k / 90), sin(pi * k / 90)) for k in range(180)], closed=True)
b.path([(-1.7, 0.75), (1.7, 1.43)])
b.poly(pentagon(0, 0, 1, pi / 2 + 2 * pi / 15), main=False)
b.poly(pentagon(0, 0, 1, pi / 2 + 4 * pi / 15), main=False)
b.poly(pentagon(0, 0, 1, pi / 2))

# 3. three parallel lines
c = Panel(25, 410, 0, 0, "Three special parallel lines", "The pentagon slides.")
for y in (0.8, 0.8 * cos(2 * pi / 5), 0.8 * cos(4 * pi / 5)):
    c.path([(-1.7, y), (1.7, y)])
c.poly(pentagon(-0.55, 0, 0.8, pi / 2), main=False)
c.poly(pentagon(0.55, 0, 0.8, pi / 2), main=False)
c.poly(pentagon(0, 0, 0.8, pi / 2))

# 4. three lines through one point: an axis and two lines at 54 degrees to it
d = Panel(395, 410, 0, 0.45, "Three special lines through one point", "The pentagon grows and shrinks.")
g = (1 + sqrt(5)) / 2
for t in (0, tan(3 * pi / 10), -tan(3 * pi / 10)):
    d.path([(-3 * t, -3), (3 * t, 3)])
for s, main in ((0.17, False), (0.27, False), (0.41, True)):
    d.poly(pentagon(0, s, s * g * g, pi / 2), main)

print(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
      f'font-family="Helvetica,Arial,sans-serif" font-size="17" fill="{INK}">')
print("<title>Regular pentagons on four cubic curves; only the reducible ones carry a family</title>")
print(f'<rect width="{W}" height="{H}" fill="white"/>')
print("\n".join(out))
print("</svg>")
