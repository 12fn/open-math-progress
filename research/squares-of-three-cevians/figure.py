"""Writes figure.svg into the current folder: the example of README.md. Standard library only."""
INK, GREY, BLUE = "#111", "#8a8a8a", "#1f5fa8"
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 400" width="960" height="400"'
       ' font-family="Helvetica,Arial,sans-serif" font-size="16" fill="%s">' % INK,
       "<title>The triangle with the corners (0, 5), (-6, 0), (6, 0) and three cevians through the point P = (0, 4.9), with the top enlarged</title>",
       '<rect width="960" height="400" fill="white"/>',
       '<clipPath id="z"><circle cx="775" cy="180" r="150"/></clipPath>']
A, B, C, P = (0, 5), (-6, 0), (6, 0), (0, 4.9)
E, G, D = (2 / 33, 490 / 99), (-2 / 33, 490 / 99), (0, 0)            # G is the point F of the text


def left(p):
    return 320 + 44 * p[0], 330 - 44 * p[1]


def right(p):
    return 775 + 1700 * p[0], 180 - 1700 * (p[1] - 4.945)


def line(at, p, q, colour, width, clip=""):
    out.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="%s"%s/>' % (*at(p), *at(q), colour, width, clip))


def dot(at, p, r=4):
    out.append('<circle cx="%.1f" cy="%.1f" r="%s" fill="%s"/>' % (*at(p), r, BLUE))


def label(at, p, text, dx, dy, colour=INK):
    x, y = at(p)
    out.append('<text x="%.1f" y="%.1f" text-anchor="middle" fill="%s">%s</text>' % (x + dx, y + dy, colour, text))


for at, clip in ((left, ""), (right, ' clip-path="url(#z)"')):
    for p, q in ((A, B), (B, C), (C, A)):
        line(at, p, q, INK, 2.2, clip)
    for p, q in ((A, D), (B, E), (C, G)):
        line(at, p, q, BLUE, 1.8, clip)
out.append('<circle cx="775" cy="180" r="150" fill="none" stroke="%s" stroke-width="1.6"/>' % GREY)
x, y = left((0, 4.945))
out.append('<circle cx="%.1f" cy="%.1f" r="11" fill="none" stroke="%s" stroke-width="1.6"/>' % (x, y, GREY))
out.append('<line x1="%.1f" y1="%.1f" x2="628" y2="150" stroke="%s" stroke-width="1.2" stroke-dasharray="5,4"/>' % (x + 11, y, GREY))
for p in (P, E, G):
    dot(right, p, 5)
dot(left, D)
label(left, A, "A = (0, 5)", 0, -16)
label(left, B, "B = (\u22126, 0)", 0, 24)
label(left, C, "C = (6, 0)", 0, 24)
label(left, D, "D", 0, 24)
label(right, A, "A", 0, -10)
label(right, P, "P = (0, 4.9)", 62, 5, BLUE)
label(right, E, "E", 18, 0)
label(right, G, "F", -18, 0)
out.append('<text x="320" y="385" text-anchor="middle">AD\u00b2 = 25, BE\u00b2 = CF\u00b2 = 61.23, area K = 30</text>')
out.append('<text x="775" y="385" text-anchor="middle">The top, enlarged</text>')
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("figure.svg written")
