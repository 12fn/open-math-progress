"""Draws picture.svg: two triangles with an inscribed triangle that is smaller than all three corners.
Standard Python only. Run: python3 picture.py > picture.svg
The numbers are those of check.out, sections 1 and 2."""
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two inscribed triangles that are smaller than all three corner triangles</title>
<desc id="d">Top: an equilateral triangle with side 13. Each side is divided 8 to 5. The inscribed triangle has the sides 7, 7, 7,
and each corner triangle has the sides 5, 7, 8. For the longest side plus half the perimeter this gives 17.5 inside and 18 in each corner.
Bottom: the triangle (0,0), (3000,0), (-600,75), drawn six times higher than it is. The inscribed triangle has the corners (1272,36),
(-328,41), (1400,0). Area times perimeter, in units of ABC/5625 times length, is smallest for the inscribed triangle:
4.929 million against 4.964, 4.984 and 4.968 million.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.corner{fill:#dbe9fb;stroke:#257de0;stroke-width:1.5;stroke-linejoin:round}
.inner{fill:#f7c9a8;stroke:#c2570c;stroke-width:2;stroke-linejoin:round}.rule{stroke:#dcdcdc}.sw{stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.corner{fill:#1d3554;stroke:#4a9bf0}
.inner{fill:#6b3413;stroke:#ea7a2f}.rule{stroke:#383838}}
</style>
<rect class="bg" width="900" height="640"/>''')
BOLD = ' font-size="16" font-weight="600"'


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def poly(cls, *ps):
    add(f'<path class="{cls}" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in ps) + 'Z"/>')


def on(P, R, t):
    return P[0] + t * (R[0] - P[0]), P[1] + t * (R[1] - P[1])


def mid(*ps):
    return sum(p[0] for p in ps) / len(ps), sum(p[1] for p in ps) / len(ps)


def label(P, R, away, s, d=15):
    """the length s next to the middle of PR, on the side opposite to the point away"""
    x, y = mid(P, R)
    nx, ny = R[1] - P[1], P[0] - R[0]
    if nx * (away[0] - x) + ny * (away[1] - y) > 0:
        nx, ny = -nx, -ny
    h = (nx * nx + ny * ny)**.5
    text(x + d * nx / h, y + d * ny / h + 5, s, "ink", ' text-anchor="middle" font-weight="600"')


def key(x, y, cls, s, t=""):
    add(f'<rect class="{cls} sw" x="{x}" y="{y - 12}" width="14" height="14"/>')
    text(x + 24, y, s, "ink", ' font-weight="600"')
    if t:
        text(x + 24, y + 22, t, "sub")


# 1. side 13, divided 8 : 5
text(40, 34, "Longest side + half the perimeter: the inner triangle is the smallest", "ink", BOLD)
A, B, C = (80, 320), (80 + 13 * 22, 320), (80 + 6.5 * 22, 320 - 13 * 22 * 3**.5 / 2)
X, Y, Z = on(B, C, 8 / 13), on(C, A, 8 / 13), on(A, B, 8 / 13)
G = mid(A, B, C)
for t in ((A, Z, Y), (B, X, Z), (C, Y, X)):
    poly("corner", *t)
poly("inner", X, Y, Z)
for P, R, s in ((A, Z, 8), (Z, B, 5), (B, X, 8), (X, C, 5), (C, Y, 8), (Y, A, 5)):
    label(P, R, G, s)
for P, R, S in ((X, Y, Z), (Y, Z, X), (Z, X, Y)):
    x, y = on(mid(P, R), S, .2)
    text(x, y + 5, 7, "ink", ' text-anchor="middle" font-weight="600"')
key(480, 140, "inner", "Inner triangle: sides 7, 7, 7", "7 + 21/2 = 17.5")
key(480, 200, "corner", "Each corner: sides 5, 7, 8", "8 + 20/2 = 18")
text(480, 262, "By area or by perimeter alone the corners are smaller.", "sub")
add('<path class="rule" d="M40 356H860"/>')

# 2. area times perimeter; heights six times too large
text(40, 390, "Area \u00d7 perimeter: again the inner triangle is the smallest", "ink", BOLD)
text(40, 412, "Heights are drawn six times too large. The real triangle is very flat.", "sub")


def sc(x, y):
    return 60 + (x + 600) * .216, 552 - y * .216 * 6


A, B, C, X, Y, Z = (sc(*p) for p in ((0, 0), (3000, 0), (-600, 75), (1272, 36), (-328, 41), (1400, 0)))
for t in ((A, Z, Y), (B, X, Z), (C, Y, X)):
    poly("corner", *t)
poly("inner", X, Y, Z)
for P, dx, dy, s in ((A, -6, 20, "A"), (B, 4, 20, "B"), (C, -8, -8, "C"), (X, 8, -8, "X"), (Y, -14, 16, "Y"), (Z, 0, 20, "Z")):
    text(P[0] + dx, P[1] + dy, s, "ink", ' text-anchor="middle" font-weight="600"')
key(60, 612, "inner", "Inner 4.929")
for x, s in ((230, "Corner A 4.964"), (420, "Corner B 4.984"), (610, "Corner C 4.968")):
    key(x, 612, "corner", s)
text(780, 612, "millions", "sub")
add("</svg>")
print("\n".join(out))
