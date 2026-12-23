"""Writes figure.svg into the current folder. Black, white and grey. Standard library only."""
import math

A, B = 1.0, 2.0                       # half axes; P starts at the end of the long axis (s = 0)
P = complex(0, -B)
U = 60                                # length of one unit in the picture
LINE = 300                            # height of the ground line
X0 = 85                               # place where the rolling starts
PX, PY = 885, LINE - B * U            # centre of the ellipse at rest
out = []


def C(t):
    return complex(A * math.sin(t), -B * math.cos(t))


def C1(t):
    return complex(A * math.cos(t), B * math.sin(t))


def rolled(t, n=2000):
    """Length of the ellipse between the parameters 0 and t (Simpson)."""
    h = t / n
    return sum(abs(C1(k * h)) + 4 * abs(C1((k + 0.5) * h)) + abs(C1((k + 1) * h)) for k in range(n)) * h / 6


def moved(z, t, way):
    """Place of the point z of the ellipse when the contact point is C(t)."""
    return way + (z - C(t)) * abs(C1(t)) / C1(t)


def ground(z):
    return X0 + U * z.real, LINE - U * z.imag


def rest(z):
    return PX + U * z.real, PY - U * z.imag


def path(points, extra):
    d = " ".join("%.1f,%.1f" % (x + 0.0, y + 0.0) for x, y in points)
    out.append(f'<polyline points="{d}" stroke="black" {extra}/>')


def dot(p, r=5):
    out.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="black"/>')


def text(p, words, extra=""):
    out.append(f'<text x="{p[0]:.1f}" y="{p[1]:.1f}" {extra}>{words}</text>')


N = 240
turn = [2 * math.pi * k / N for k in range(N + 1)]
way = [rolled(t) for t in turn]
THIN = 'fill="none" stroke-width="1.3" stroke-dasharray="6 4"'
BOLD = 'fill="none" stroke-width="3.2" stroke-linejoin="round"'

# left: the rolling ellipse and the arch
MID = 82
for k in (0, N):
    path([ground(moved(C(t), turn[k], way[k])) for t in turn], THIN)
path([ground(moved(C(t), turn[MID], way[MID])) for t in turn], 'fill="#e4e4e4" stroke-width="1.8"')
path([(15, LINE), (X0 + U * way[N] + 70, LINE)], 'fill="none" stroke-width="1.3"')
path([ground(moved(P, t, w)) for t, w in zip(turn, way)], BOLD)
here, contact = ground(moved(P, turn[MID], way[MID])), ground(complex(way[MID], 0))
path([contact, here], 'fill="none" stroke-width="1.3"')
for p in (ground(0j), here, ground(complex(way[N], 0))):
    dot(p)
dot(contact, 3.5)
text((X0, LINE + 24), "start", 'text-anchor="middle"')
text((X0 + U * way[N], LINE + 24), "end", 'text-anchor="middle"')
text((contact[0], LINE + 24), "C", 'text-anchor="middle" font-style="italic"')
text((here[0] - 10, here[1] - 10), "P", 'text-anchor="end" font-style="italic"')
text((X0 + U * way[N] / 2, LINE + 58), "The ellipse rolls, P draws the arch", 'text-anchor="middle"')


# right: the ellipse at rest and the curve of the feet F
def foot(t):
    n = 1j * C1(t) / abs(C1(t))
    return P + ((C(t) - P) * n.conjugate()).real * n


t = turn[MID]
path([rest(C(x)) for x in turn], 'fill="#e4e4e4" stroke-width="1.8"')
path([rest(foot(x)) for x in turn], BOLD)
F, d = foot(t), C1(t) / abs(C1(t))
ends = sorted([F, C(t)], key=lambda z: (z * d.conjugate()).real)
path([rest(ends[0] - 0.55 * d), rest(ends[1] + 0.55 * d)], 'fill="none" stroke-width="1.3"')
path([rest(P), rest(F)], THIN)
m = (P - F) / abs(P - F) * 0.17                      # right angle at F
side = d * 0.17 * (1 if ((C(t) - F) * d.conjugate()).real > 0 else -1)
path([rest(F + m), rest(F + m + side), rest(F + side)], 'fill="none" stroke-width="1.1"')
dot(rest(P))
dot(rest(F))
dot(rest(C(t)), 3.5)
x, y = rest(P)
text((x, y + 24), "P", 'text-anchor="middle" font-style="italic"')
x, y = rest(F)
text((x + 12, y + 14), "F", 'font-style="italic"')
x, y = rest(C(t))
text((x + 10, y + 16), "C", 'font-style="italic"')
text((PX, LINE + 58), "The curve of the feet F: the same length", 'text-anchor="middle"')

head = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 380" width="1080" height="380" '
        'font-family="Helvetica,Arial,sans-serif" font-size="17" fill="black">\n'
        '<title>The arch of an elliptic cycloid and the pedal curve of the same length</title>\n'
        '<rect width="1080" height="380" fill="white"/>\n')
with open("figure.svg", "w", encoding="ascii") as f:
    f.write(head + "\n".join(out) + "\n</svg>\n")
