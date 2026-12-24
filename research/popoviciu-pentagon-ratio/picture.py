"""Draws picture.svg: the three best shapes, and the largest ratio as a function of k.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import cos, pi, sin, sqrt

phi = (1 + sqrt(5)) / 2


def M(k):
    a, b, c = 11 * k * k + 5 * k - 3, k**4 + 10 * k**3 + 19 * k * k + 10 * k - 3, k**3 + 8 * k * k + 5 * k - 1
    lo, hi = 1., (k + 1.)**2
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if m**3 + a * m * m - b * m + c < 0 else (lo, m)
    return lo / (k + 1)**2


def R(k):
    return (k + phi)**2 / (phi**2 * (phi**2 * k * (k + 1) + 1))


out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 800" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Which pentagon has the largest inner pentagon? Three shapes, and the largest ratio for k from 1 to 20</title>
<desc id="d">Top left, for k = 3: the pentagon of the paper, a triangle EBC with A and D on two sides. The inner pentagon has 28.4 percent
of the area. This shape is the best up to k = 5.177. Top middle, for k = 5.3: a quadrilateral with A on one side, 20.8 percent.
This shape is the best from 5.177 to 5.494. Top right, for k = 20: the regular pentagon with five lines that form a five-pointed star,
16.2 percent. It is the best from 5.494 on. Bottom: the ratio M(k) of the paper and the ratio of the regular pentagon as functions of k.
The larger one is drawn thick. A narrow band marks the values of k between 5.177 and 5.494. For large k the curves tend to 0.0902 and 0.1459.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.side{fill:none;stroke:#191919;stroke-width:2;stroke-linejoin:round}
.line{stroke:#8a8a8a;stroke-width:1.3}.g{fill:#2f8f4e}.band{fill:#2f8f4e;opacity:.35}.thin{stroke-width:1.5;stroke-dasharray:5 4}.p{fill:#257de0}.q{fill:#c2570c}.pl{fill:none;stroke:#257de0;stroke-width:3}
.ql{fill:none;stroke:#c2570c;stroke-width:3}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.side{stroke:#efefef}
.line{stroke:#8f8f8f}.g{fill:#4cb371}.band{fill:#4cb371;opacity:.45}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.pl{stroke:#4a9bf0}.ql{stroke:#ea7a2f}.rule{stroke:#383838}.axis{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="800"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def meet(P, U, Q, W):
    a, b = (U[0] - P[0], U[1] - P[1]), (W[0] - Q[0], W[1] - Q[1])
    s = ((Q[0] - P[0]) * b[1] - (Q[1] - P[1]) * b[0]) / (a[0] * b[1] - a[1] * b[0])
    return P[0] + s * a[0], P[1] + s * a[1]


def area(P):
    return abs(sum(P[i][0] * P[(i + 1) % 5][1] - P[i][1] * P[(i + 1) % 5][0] for i in range(5))) / 2


def points(P):
    return " ".join(f"{x:.1f},{y:.1f}" for x, y in P)


def draw(P, k, cls, places):
    X = [((P[(i + 1) % 5][0] + k * P[(i + 2) % 5][0]) / (k + 1), (P[(i + 1) % 5][1] + k * P[(i + 2) % 5][1]) / (k + 1))
         for i in range(5)]
    Q = [meet(P[i], X[i], P[(i + 1) % 5], X[(i + 1) % 5]) for i in range(5)]
    add(f'<polygon class="{cls}" points="{points(Q)}"/>')
    for A, B in zip(P, X):
        add(f'<path class="line" d="M{A[0]:.1f} {A[1]:.1f}L{B[0]:.1f} {B[1]:.1f}"/>')
    add(f'<polygon class="side" points="{points(P)}"/>')
    for (x, y), name, (dx, dy) in zip(P, "ABCDE", places):
        text(x + dx, y + dy, name, "ink", ' text-anchor="middle" font-weight="600"')
    return area(Q) / area(P)


BOLD = ' font-size="16" font-weight="600"'
text(40, 32, "Which pentagon has the largest inner pentagon? Three shapes, one for each range of k", "ink", BOLD)
AREA = 26000


def place(P, x, y, area_=AREA):
    """scale to the given area, centre of the bounding box at (x, y)"""
    f = sqrt(area_ / area(P))
    P = [(f * a, -f * b) for a, b in P]
    cx, cy = ((min(c) + max(c)) / 2 for c in zip(*P))
    return [(a - cx + x, b - cy + y) for a, b in P]


def triangle_like(P):
    """the affine image with E, B, C as an equilateral triangle, E on top"""
    return [(-b / 2 * 1. + a / 2, -(a + b) * sqrt(3) / 2) for a, b in P]


k = 3
v = 1.
for _ in range(200):                                     # largest root of the cubic polynomial for v* in the paper
    v = (((k + 1)**2 * v * v + (k + 1) * (k + 5) * v + 2 * k + 3) / (k + 1)**2)**(1 / 3)
u = (k + 1)**2 / k**2 * v + (2 * k + 1) / k**2
paper = [(u / (1 + u), 0), (1, 0), (0, 1), (0, v / (1 + v)), (0, 0)]
one = draw(place(triangle_like(paper), 160, 170), 3, "q", [(14, 0), (13, 14), (-13, 14), (-14, 0), (0, -9)])
third = [(.7153, 0), (1, 0), (0, 1), (-.0812, .7930), (0, 0)]                  # about the best one for k = 5.3
two = draw(place(triangle_like(third), 450, 170), 5.3, "g", [(14, 0), (13, 14), (-13, 14), (-14, 0), (0, -9)])
turn = [(sin(2 * pi * i / 5), -cos(2 * pi * i / 5)) for i in range(5)]
three = draw(place([(-a, -b) for a, b in turn][::-1], 740, 170), 20, "p", [(15, 3), (12, 18), (-12, 18), (-15, 3), (0, -9)])
assert abs(one - M(3)) < 1e-9 and abs(three - R(20)) < 1e-9 and max(M(5.3), R(5.3)) < two < .20815
for x, a, b, c in ((160, "k up to 5.177", "a triangle EBC, A and D on two sides", f"here k = 3: {100 * one:.1f} % of the area"),
                   (450, "k from 5.177 to 5.494", "a quadrilateral, A on one side", f"here k = 5.3: {100 * two:.1f} % of the area"),
                   (740, "k from 5.494 on", "the regular pentagon", f"here k = 20: {100 * three:.1f} % of the area")):
    text(x, 316, a, "ink", ' text-anchor="middle" font-weight="600"')
    text(x, 338, b, "ink", ' text-anchor="middle"')
    text(x, 359, c, "sub", ' text-anchor="middle"')
add('<path class="rule" d="M40 384H860"/>')

text(40, 418, "Area of the inner pentagon divided by the area of the pentagon", "ink", BOLD)


def at(k, y):
    return 90 + 36 * (k - 1), 750 - 540 * y


for y in (0, .1, .2, .3, .4, .5):
    h = at(1, y)[1]
    add(f'<path class="{"axis" if y == 0 else "rule"}" d="M90 {h:.0f}H774"/>')
    text(80, h + 5, f"{y:.1f}" if y else "0", "sub", ' text-anchor="end"')
for n in (1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20):
    text(at(n, 0)[0], 772, n, "sub", ' text-anchor="middle"')
text(790, 772, "k", "sub")
KA, KB = 5.1773, 5.4945                                  # MAXIMUM.md, Theorem 5
xa, xb = at(KA, 0)[0], at(KB, 0)[0]
add(f'<rect class="band" x="{xa:.1f}" y="480" width="{xb - xa:.1f}" height="270"/>')


def curve(f, cls, lo, hi):
    add(f'<polyline class="{cls}" points="' + points(at(lo + (hi - lo) * i / 90, f(lo + (hi - lo) * i / 90)) for i in range(91)) + '"/>')


curve(M, "ql", 1, KA)
curve(M, "ql thin", KA, 20)
curve(R, "pl thin", 1, KB)
curve(R, "pl", KB, 20)
text(xb + 8, 496, "5.177 to 5.494: the quadrilateral is the best,")
text(xb + 8, 516, "ahead of the better one of the other two by less than 0.0004")
text(785, at(20, R(20))[1] + 1, "regular", "p", ' font-weight="600"')
text(785, at(20, R(20))[1] + 17, "\u2192 0.1459", "sub")
text(785, at(20, M(20))[1] + 13, "M(k)", "q", ' font-weight="600"')
text(785, at(20, M(20))[1] + 29, "\u2192 0.0902", "sub")
add("</svg>")
print("\n".join(out))
