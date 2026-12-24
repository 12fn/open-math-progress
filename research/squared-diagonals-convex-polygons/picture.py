"""Draws picture.svg: five convex polygons with their sides and diagonals, and the quotient of the mean squares.
Standard Python only. Run: python3 picture.py > picture.svg
The quotients are those of check.out, section 1."""
from fractions import Fraction as F

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 430" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The mean squared diagonal divided by the mean squared side is at least 2/3</title>
<desc id="d">Top: five convex polygons with sides and dashed diagonals. A flat polygon A, M, M, M, B has the quotient 2/3.
A trapezoid with the corners (-10, 0), (-1, -1), (1, -1), (10, 0) has 61/71 = 0.859. The trapezoid with (-2, 0), (-1, -1), (1, -1), (2, 0)
has 5/3. The square has 2. The regular hexagon has 10/3. Bottom: the five quotients on a line from 0 to 3.5.
The part below 2/3 is marked as impossible for convex polygons with four or more vertices.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.side{stroke:#257de0;stroke-width:3;fill:none;stroke-linejoin:round}
.diag{stroke:#c2570c;stroke-width:1.5;stroke-dasharray:5 4}.pt{fill:#191919}.axis{stroke:#666;stroke-width:1.5}
.no{fill:#666;fill-opacity:.18}.dot{fill:#191919}.lead{fill:none;stroke:#bdbdbd;stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.side{stroke:#4a9bf0}
.diag{stroke:#ea7a2f}.pt{fill:#efefef}.axis{stroke:#a5a5a5}.no{fill:#a5a5a5;fill-opacity:.25}.dot{fill:#efefef}.lead{stroke:#4d4d4d}}
</style>
<rect class="bg" width="900" height="430"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


MID = ' text-anchor="middle"'
BOLD = ' font-weight="600"'


def X(v):
    return 60 + 220 * float(v)


def polygon(cx, cy, scale, P, value, label, name):
    Q = [(cx + scale * x, cy - scale * y) for x, y in P]
    n = len(Q)
    add(f'<path class="lead" d="M{cx} 262V276L{X(value):.1f} 330V346"/>')
    for i in range(n):
        for j in range(i + 2, n):
            if (i, j) != (0, n - 1) and Q[i] != Q[j]:
                add(f'<path class="diag" d="M{Q[i][0]:.1f} {Q[i][1]:.1f}L{Q[j][0]:.1f} {Q[j][1]:.1f}"/>')
    add('<path class="side" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in Q) + 'Z"/>')
    for x, y in Q:
        add(f'<circle class="pt" cx="{x:.1f}" cy="{y:.1f}" r="4"/>')
    text(cx, 228, name, "sub", MID)
    text(cx, 252, label, "ink", MID + BOLD + ' font-size="16"')


text(40, 32, "Mean squared diagonal divided by mean squared side", "ink", ' font-size="16"' + BOLD)
add('<path class="side" d="M40 56H70"/>')
text(78, 61, "sides")
add('<path class="diag" d="M140 56H170"/>')
text(178, 61, "diagonals")
h = 3 ** .5 / 2
hexagon = [(1, 0), (.5, h), (-.5, h), (-1, 0), (-.5, -h), (.5, -h)]
polygon(110, 150, 70, [(-1, 0), (0, 0), (0, 0), (0, 0), (1, 0)], F(2, 3), "2/3", "flat: A, M, M, M, B")
text(40, 133, "A", "ink", MID)
text(110, 133, "M three times", "ink", MID)
text(180, 133, "B", "ink", MID)
polygon(290, 145, 8, [(-10, 0), (-1, -1), (1, -1), (10, 0)], F(61, 71), "61/71 = 0.859", "nearly flat")
polygon(465, 130, 33, [(-2, 0), (-1, -1), (1, -1), (2, 0)], F(5, 3), "5/3", "trapezoid")
polygon(630, 145, 45, [(-1, -1), (1, -1), (1, 1), (-1, 1)], F(2), "2", "square")
polygon(790, 145, 58, hexagon, F(10, 3), "10/3", "regular hexagon")
add(f'<rect class="no" x="{X(0):.1f}" y="334" width="{X(F(2, 3)) - X(0):.1f}" height="24"/>')
add(f'<path class="axis" d="M{X(0):.1f} 346H{X(3.6):.1f}"/>')
for v in range(4):
    add(f'<path class="axis" d="M{X(v):.1f} 346V354"/>')
    text(X(v), 374, v, "sub", MID)
for v in (F(2, 3), F(61, 71), F(5, 3), F(2), F(10, 3)):
    add(f'<circle class="dot" cx="{X(v):.1f}" cy="346" r="6"/>')
text(X(0), 402, "grey: impossible for convex polygons with four or more vertices", "sub")
add("</svg>")
print("\n".join(out))
