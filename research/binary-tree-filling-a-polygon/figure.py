"""Draws figure.svg: the tree with the angle 360/7 degrees and all branches of length 1. Standard library only."""
import cmath
import math

Q, SIZE, TOP = 7, 340, 62
THETA = 2 * math.pi / Q


def endpoints(n):
    level = {0: {(1.0, 0.0)}}
    for _ in range(n):
        new = {}
        for s, pts in level.items():
            for r in ((s + 1) % Q, (s - 1) % Q):
                w = cmath.exp(1j * THETA * r)
                new.setdefault(r, set()).update((round(x + w.real, 7) + 0.0, round(y + w.imag, 7) + 0.0) for x, y in pts)
        level = new
    return sorted({z for pts in level.values() for z in pts})


def heads(k, unit):                                 # centre and scale of panel k; the trunk points up
    x0, y0 = k * SIZE + SIZE / 2, TOP + SIZE / 2 - 8
    return lambda z: "%.1f %.1f" % (x0 - unit * z.imag, y0 - unit * z.real)


out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" font-family="Helvetica, Arial, sans-serif">' % (3 * SIZE, SIZE + TOP),
       '<rect width="100%" height="100%" fill="#fff"/>']
for k, (a, b) in enumerate((("the tree after 4 branchings", "trunk and branches have length 1"),
                            ("end points, n = 10", "scaled by 1/10, with the heptagon P"),
                            ("end points, n = 20", "scaled by 1/20, with the heptagon P"))):
    out.append('<text x="%.0f" y="24" font-size="17" font-weight="bold" text-anchor="middle">%s</text>' % (k * SIZE + SIZE / 2, a))
    out.append('<text x="%.0f" y="46" font-size="15" text-anchor="middle">%s</text>' % (k * SIZE + SIZE / 2, b))

put = heads(0, 40)
shift = -1.9
lines, ends, todo = ["M%sL%s" % (put(shift + 0j), put(shift + 1 + 0j))], [], [(1 + 0j, 0, 0)]
while todo:
    z, s, depth = todo.pop()
    if depth == 4:
        ends.append(z)
        continue
    for r in (s + 1, s - 1):
        y = z + cmath.exp(1j * THETA * r)
        lines.append("M%sL%s" % (put(shift + z), put(shift + y)))
        todo.append((y, r, depth + 1))
out.append('<path d="%s" stroke="#000" stroke-width="1.3" fill="none"/>' % "".join(lines))
out.append('<path d="%s" stroke="#000" stroke-width="7" stroke-linecap="round" fill="none"/>' % "".join("M%sh0" % put(shift + z) for z in ends))

for k, n, dot in ((1, 10, 3.2), (2, 20, 1.6)):
    put = heads(k, 165)
    poly = [math.cos(THETA / 2) * cmath.exp(1j * THETA * (j + 0.5)) for j in range(Q)]
    out.append('<path d="M%sZ" stroke="#000" stroke-width="1" fill="none"/>' % "L".join(put(z) for z in poly))
    out.append('<path d="%s" stroke="#000" stroke-width="%s" stroke-linecap="round" fill="none"/>'
               % ("".join("M%sh0" % put(complex(*z) / n) for z in endpoints(n)), dot))
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
