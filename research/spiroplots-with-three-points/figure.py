"""Draws figure.svg: four spiroplots with three points, start (0,0), (0,10), (10,10), two equal angles. Standard library only."""
import cmath
import math

PANELS = (("(a)  90°", "eight ellipses", math.pi / 2, None, 900),
          ("(b)  147.35…°", "circles, not centred (v1 only)", math.acos(-(3 + 8 * math.sqrt(2)) / 17), 0, 700),
          ("(c)  104.47…°", "a three-lobed curve (v1 only)", math.acos(-0.25), 0, 500),
          ("(d)  53.13…°", "no curve, a filled ring (v1 only)", math.acos(0.6), 0, 5000))
SIZE, TOP = 300, 60
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" font-family="Helvetica, Arial, sans-serif">' % (4 * SIZE, SIZE + TOP),
       '<rect width="100%" height="100%" fill="#fff"/>']
for n, (title, text, a, only, rounds) in enumerate(PANELS):
    w = cmath.exp(1j * a)
    z = [0j, 10j, 10 + 10j]
    c = sum(z) / 3
    z = [x - c for x in z]
    dots = []
    for _ in range(rounds):
        for p, q in ((0, 1), (1, 2)):
            m, h = (z[p] + z[q]) / 2, (z[p] - z[q]) / 2
            z[p], z[q] = m + w * h, m - w * h
            dots += [z[k] for k in (p, q) if only is None or (k == only)]
    scale = (SIZE / 2 - 18) / max(abs(x) for x in dots)
    x0, y0 = n * SIZE + SIZE / 2, TOP + SIZE / 2
    path = "".join("M%.1f %.1fh0" % (x0 + scale * x.real, y0 - scale * x.imag) for x in dots)
    out.append('<text x="%.0f" y="24" font-size="17" font-weight="bold" text-anchor="middle">%s</text>' % (x0, title))
    out.append('<text x="%.0f" y="46" font-size="15" text-anchor="middle">%s</text>' % (x0, text))
    out.append('<path d="%s" stroke="#000" stroke-width="%s" stroke-linecap="round" fill="none"/>' % (path, 1.5 if n == 3 else 1.9))
    out.append('<path d="M%.0f %.0fh10m-5 -5v10" stroke="#000" stroke-width="1.6" fill="none"/>' % (x0 - 5, y0))
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
