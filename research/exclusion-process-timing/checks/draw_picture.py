"""Draws picture.svg: occupations of the three sites over one period, for the example of README.md. The numbers come from
three_site_example.py. Without arguments it draws the picture and checks that picture.svg is this drawing.
`draw_picture.py write` writes the file instead."""
import os
import sys
if not __debug__: raise SystemExit("do not run with -O: it switches the checks off")
if sys.argv[1:] not in ([], ["write"]): raise SystemExit("unknown argument")
from three_site_example import MEAN, curve, occupation, periodic

W, H, X0, X1, Y0, Y1, TOP = 760, 430, 62, 610, 92, 370, 1.0
COLOR = ("#2a78d6", "#eb6834", "#1baf7a"); INK, GREY, GRID = "#0b0b0b", "#52514e", "#e1e0d9"

def draw():
    pts, _ = curve(); law, _ = periodic(((MEAN, .4),), 500); flat = occupation(law)
    x = lambda t: X0 + (X1 - X0) * t / .4
    y = lambda v: Y1 - (Y1 - Y0) * v / TOP
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif">' % (W, H, W, H),
         "<title>Occupation of the three sites over one period</title>",
         "<desc>Line chart. In phase 1 the entry is fast and the hop from site 2 to site 3 is slow: sites 1 and 2 fill, site 3 empties. In phase 2 it is the other way round. Dashed lines: the occupations at constant rates.</desc>",
         '<rect width="%d" height="%d" fill="#fcfcfb"/>' % (W, H)]
    def text(px, py, s, size=13, fill=GREY, anchor="start", weight="400"):
        o.append('<text x="%.1f" y="%.1f" font-size="%d" fill="%s" text-anchor="%s" font-weight="%s">%s</text>' % (px, py, size, fill, anchor, weight, s))
    text(X0, 28, "Sites 1 and 2 store particles in phase 1 and release them in phase 2", 16, INK, weight="600")
    text(X0, 48, "Probability that a site is occupied, over one period of the three-site example")
    o.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" fill="#f0efec"/>' % (x(0), Y0, x(.2) - x(0), Y1 - Y0))
    text(x(.1), Y0 - 22, "phase 1", 13, INK, "middle", "600"); text(x(.1), Y0 - 7, "entry: 0.95, hop 2 to 3: 0.05", 12, GREY, "middle")
    text(x(.3), Y0 - 22, "phase 2", 13, INK, "middle", "600"); text(x(.3), Y0 - 7, "entry: 0.05, hop 2 to 3: 0.95", 12, GREY, "middle")
    for v in (0, .2, .4, .6, .8, 1):
        o.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" stroke="%s" stroke-width="1"/>' % (X0, X1, y(v), y(v), GRID if v else "#a8a69c"))
        text(X0 - 8, y(v) + 4, "%.1f" % v, 12, GREY, "end")
    for t in (0, .1, .2, .3, .4): text(x(t), Y1 + 19, "%.1f" % t, 12, GREY, "middle")
    text((X0 + X1) / 2, Y1 + 41, "time within the period", 13, GREY, "middle")
    for i in range(3):
        o.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" stroke="%s" stroke-width="1.2" stroke-dasharray="5 4" opacity="0.75"/>' % (X0, X1, y(flat[i]), y(flat[i]), COLOR[i]))
        o.append('<path d="M%s" fill="none" stroke="%s" stroke-width="2" stroke-linejoin="round"/>' % (" L".join("%.1f %.1f" % (x(t), y(v[i])) for t, v in pts), COLOR[i]))
        o.append('<line x1="%d" x2="%d" y1="%.1f" y2="%.1f" stroke="%s" stroke-width="4"/>' % (X1 + 12, X1 + 26, y(flat[i]), y(flat[i]), COLOR[i]))
        text(X1 + 32, y(flat[i]) + 4, "site %d" % (i + 1), 13, INK)
    text(X1 + 12, y(flat[2]) + 42, "dashed: constant", 12); text(X1 + 12, y(flat[2]) + 57, "average rates", 12)
    o.append("</svg>"); return "\n".join(o) + "\n"

path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "picture.svg"); new = draw()
if len(sys.argv) > 1:
    with open(path, "w", encoding="utf-8", newline="\n") as f: f.write(new)
    print("written")
else:
    with open(path, encoding="utf-8", newline="") as f: assert f.read() == new, "picture.svg is not the drawing"
    print("picture.svg is the drawing"); print("CHECK PASSED")
