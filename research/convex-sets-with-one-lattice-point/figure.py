"""Writes figure.svg into the current folder. Black, white and grey. Standard library only."""
import math

U = 100                                             # length of one unit in the picture
X = [240, 790]                                      # places of the two origins
Y = 210


def at(k, p):
    return round(X[k] + U * p[0], 1) + 0.0, round(Y - U * p[1], 1) + 0.0


def line(k, a, b, extra=""):
    (x1, y1), (x2, y2) = at(k, a), at(k, b)
    out.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="black" {extra}/>')


def text(k, p, words, extra=""):
    x, y = at(k, p)
    out.append(f'<text x="{x}" y="{y}" {extra}>{words}</text>')


def shape(k, corners):
    pts = " ".join("%.1f,%.1f" % at(k, p) for p in corners)
    out.append(f'<polygon points="{pts}" fill="#e4e4e4" stroke="black" stroke-width="2.2" stroke-linejoin="round"/>')


def lattice(k):
    for i in range(-2, 3):
        for j in range(-2, 3):
            x, y = at(k, (i, j))
            r = 5.5 if (i, j) == (0, 0) else 3.4
            out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="black"/>')


def strip(k, a, b, c, words, reach, shift):
    """The narrowest strip: line through c parallel to the side ab, and the distance."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    n = math.hypot(dx, dy)
    dx, dy = dx / n, dy / n
    t = (c[0] - a[0]) * dx + (c[1] - a[1]) * dy
    foot = (a[0] + t * dx, a[1] + t * dy)
    dash = 'stroke-width="1" stroke-dasharray="6 4"'
    line(k, (c[0] - reach[0] * dx, c[1] - reach[0] * dy), (c[0] + reach[1] * dx, c[1] + reach[1] * dy), dash)
    line(k, (foot[0] - reach[2] * dx, foot[1] - reach[2] * dy), (foot[0] + reach[3] * dx, foot[1] + reach[3] * dy), dash)
    move = (shift * dx, shift * dy)
    one, two = (c[0] + move[0], c[1] + move[1]), (foot[0] + move[0], foot[1] + move[1])
    line(k, one, two, 'stroke-width="1.2" marker-start="url(#tip)" marker-end="url(#tip)"')
    middle = ((one[0] + two[0]) / 2, (one[1] + two[1]) / 2)
    x, y = at(k, middle)
    out.append(f'<rect x="{x - 36}" y="{y - 12}" width="72" height="24" fill="white"/>')
    text(k, (middle[0], middle[1] - 0.05), words, 'text-anchor="middle"')


out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1030 455" width="1030" height="455"'
       ' font-family="Helvetica,Arial,sans-serif" font-size="16" fill="black">',
       "<title>Two convex sets with one interior lattice point</title>",
       '<defs><marker id="tip" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8"'
       ' orient="auto-start-reverse"><path d="M0,1 L10,5 L0,9 z"/></marker></defs>',
       '<rect width="1030" height="455" fill="white"/>']

P, Q, R, S = [(x / 300, y / 300) for x, y in ((-303, -300), (396, -196), (202, 200), (-194, 396))]
shape(0, (P, Q, R, S))
strip(0, S, R, P, "2.2404", (1.15, 0.35, 1.15, 0.0), -0.98)
lattice(0)
text(0, (-1.02, -1.25), "P")
text(0, (1.38, -0.78), "Q")
text(0, (0.70, 0.76), "R")
text(0, (-0.60, 1.40), "S")
text(0, (0.08, 0.10), "O")

m = [(1.0, 7.0)]
c, s = -0.5, math.sqrt(3) / 2
m.append((c * m[0][0] - s * m[0][1], s * m[0][0] + c * m[0][1]))
m.append((-m[0][0] - m[1][0], -m[0][1] - m[1][1]))
k = [u[0] * z[0] + u[1] * z[1] for u, z in zip(m, ((-1, 1), (-1, 0), (0, -1)))]
T = []
for i in range(3):
    u, v, a, b = m[i], m[(i + 1) % 3], k[i], k[(i + 1) % 3]
    d = u[0] * v[1] - u[1] * v[0]
    T.append(((a * v[1] - b * u[1]) / d, (u[0] * b - v[0] * a) / d))
shape(1, T)
strip(1, T[0], T[2], T[1], "2.3940", (0.35, 2.0, 1.4, 1.75), 1.45)
lattice(1)
text(1, (0.08, 0.10), "O")
text(1, (-0.45, 1.16), "x + 7y = 6")

out.append(f'<text x="{X[0]}" y="443" text-anchor="middle">Example 1: O is the centroid</text>')
out.append(f'<text x="{X[1]}" y="443" text-anchor="middle">Example 2: equilateral triangle</text>')
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("figure.svg written")
