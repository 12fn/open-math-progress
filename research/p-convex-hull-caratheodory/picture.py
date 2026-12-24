"""Draws picture.svg: the example in the plane with p = 1/2. Standard Python only. Run: python3 picture.py > picture.svg"""
from math import sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 500" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Four points in the plane, their p-convex hull for p = 1/2, and the way from two points to three</title>
<desc id="d">Left: the points (1,0), (0,1), (-1,0), (0,-1) and their p-convex hull for p = 1/2, a star with four curved sides.
The point x = (3/16, 1/16) lies inside. Right: all ways to write x with these four points. The horizontal axis is the
coefficient s of (-1,0), the vertical axis the coefficient t of (0,-1). At the corner s = t = 0 only two points are used, and the
sum of the square roots is 0.683. It grows along both axes. The curve where it is 1 begins on the horizontal axis at s = 1/16.
There three points are used. A representation with all four points lies on the curve at s = 1/256, t = 9/256.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.axis{stroke:#666;stroke-width:1.5}.hull{fill:#257de0;fill-opacity:.16;stroke:#257de0;stroke-width:2}
.a{fill:#257de0}.x{fill:#c2570c}.curve{fill:none;stroke:#191919;stroke-width:2}.walk{stroke:#c2570c;stroke-width:5}
.ring{fill:#fff;stroke:#c2570c;stroke-width:2.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.axis{stroke:#a5a5a5}
.hull{fill:#4a9bf0;stroke:#4a9bf0}.a{fill:#4a9bf0}.x{fill:#ea7a2f}.curve{stroke:#efefef}.walk{stroke:#ea7a2f}.ring{fill:#191919;stroke:#ea7a2f}}
</style>
<rect class="bg" width="900" height="500"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD, MID = ' font-size="16" font-weight="600"', ' text-anchor="middle"'
text(30, 32, "The hull for p = 1/2", "ink", BOLD)
text(430, 32, "All ways to write x with the four points", "ink", BOLD)

# left: |x|^(1/2) + |y|^(1/2) = 1
cx, cy, u = 205, 265, 150
quarter = [((k / 40) ** 2, (1 - k / 40) ** 2) for k in range(41)]
ring = quarter + [(a, -b) for a, b in reversed(quarter)] + [(-a, -b) for a, b in quarter] + [(-a, b) for a, b in reversed(quarter)]
add('<path class="hull" d="M' + "L".join(f"{cx + u * a:.1f} {cy - u * b:.1f}" for a, b in ring) + 'Z"/>')
for (a, b), s, dx, dy in (((1, 0), "(1, 0)", 4, 26), ((0, 1), "(0, 1)", 0, -14), ((-1, 0), "(\u22121, 0)", -4, 26), ((0, -1), "(0, \u22121)", 0, 26)):
    add(f'<circle class="a" cx="{cx + u * a}" cy="{cy - u * b}" r="6"/>')
    text(cx + u * a + dx, cy - u * b + dy, s, "ink", MID)
add(f'<circle class="x" cx="{cx + u * 3 / 16:.1f}" cy="{cy - u / 16:.1f}" r="5"/>')
text(cx + 62, cy - 62, "x = (3/16, 1/16)", "ink", ' font-weight="600"')
add(f'<path class="axis" d="M{cx + 66} {cy - 56}L{cx + u * 3 / 16 + 6:.1f} {cy - u / 16 - 7:.1f}"/>')

# right: the quadrant s, t >= 0
ox, oy, v = 480, 420, 5000


def total(s, t):
    return sqrt(3 / 16 + s) + sqrt(1 / 16 + t) + sqrt(s) + sqrt(t)


def height(s):
    lo, hi = 0.0, 0.1
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if total(s, m) < 1 else (lo, m)
    return lo


add(f'<path class="axis" d="M{ox} {oy}H860M{ox} {oy}V70"/>')
pts = [((k / 60) ** 2 / 16, height((k / 60) ** 2 / 16)) for k in range(61)]
add('<path class="curve" d="M' + "L".join(f"{ox + v * s:.1f} {oy - v * t:.1f}" for s, t in pts) + '"/>')
add(f'<path class="walk" d="M{ox} {oy}H{ox + v / 16:.1f}"/>')
add(f'<circle class="ring" cx="{ox}" cy="{oy}" r="7"/><circle class="x" cx="{ox + v / 16:.1f}" cy="{oy}" r="7"/>')
add(f'<circle class="ring" cx="{ox + v / 256:.1f}" cy="{oy - v * 9 / 256:.1f}" r="6"/>')
text(ox - 10, oy + 28, "two points,")
text(ox - 10, oy + 46, "sum 0.683")
text(ox + v / 16, oy + 28, "three points, sum 1", "ink", MID + ' font-weight="600"')
text(ox + v / 16, oy + 46, "s = 1/16", "sub", MID)
text(ox + 34, oy - v * 9 / 256 - 8, "four points, sum 1")
text(ox + 34, oy - v * 9 / 256 + 10, "s = 1/256, t = 9/256", "sub")
text(ox + 200, oy - 150, "on the curve the sum of")
text(ox + 200, oy - 132, "the four square roots is 1")
add(f'<path class="axis" d="M{ox + 194} {oy - 137}L{ox + 122} {oy - 82}"/>')
text(ox + 12, 82, "t = coefficient of (0, \u22121)", "sub")
text(868, oy - 28, "s = coefficient of (\u22121, 0)", "sub", ' text-anchor="end"')
add("</svg>")
print("\n".join(out))
