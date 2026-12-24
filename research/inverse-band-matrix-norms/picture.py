"""Draws picture.svg: a flat vector with one peak, and the ratio of the two norms against the condition number.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import log10, sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The ratio of the two norms grows like the fourth root of the condition number</title>
<desc id="d">Top: nine bars of heights 1, 1, 1, 1, 4, 1, 1, 1, 1. Their sum is 12, the sum of the squares is 24, and
4 times 12 divided by 24 is 2. Bottom, both axes logarithmic: for tridiagonal matrices with condition numbers from 9 to 17 million
the ratio of the largest row sum to the largest eigenvalue of the inverse goes from 1.2 to 32 and follows the line of half the fourth root.
The upper line, 2.52 times the fourth root, is never crossed. Every horizontal line is crossed by the points.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.p{fill:#257de0}.q{fill:#c2570c}.lq{stroke:#c2570c;stroke-width:1.5;stroke-dasharray:5 4}.lp{stroke:#257de0;stroke-width:2.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.p{fill:#4a9bf0}.q{fill:#ea7a2f}.lq{stroke:#ea7a2f}.lp{stroke:#4a9bf0}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD = ' font-size="16" font-weight="600"'
MID = ' text-anchor="middle"'
text(40, 32, "The reason: one peak on a long flat plain", "ink", BOLD)
for j in range(9):
    h = 4 if j == 4 else 1
    x = 60 + 42 * j
    add(f'<rect class="{"q" if h == 4 else "p"}" x="{x}" y="{190 - 32 * h}" width="30" height="{32 * h}" rx="2"/>')
    text(x + 15, 210, h, "sub", MID)
add('<path class="axis" d="M50 190H436"/>')
text(480, 90, "sum: 4 + 8 \u00d7 1 = 12")
text(480, 116, "sum of squares: 16 + 8 \u00d7 1 = 24")
text(480, 142, "peak \u00d7 sum / sum of squares = 4 \u00d7 12 / 24 = 2", "ink", ' font-weight="600"')
text(480, 168, "10,000 entries with the best peak give 50.5.", "sub")
add('<path class="rule" d="M40 236H860"/>')

text(40, 268, "Largest row sum of A\u207b\u00b9 divided by its largest eigenvalue, for tridiagonal matrices A", "ink", BOLD)
X0, X1, Y0, Y1 = 100, 800, 590, 300


def at(k, r):
    return X0 + (X1 - X0) * log10(k) / 8, Y0 - (Y0 - Y1) * log10(r) / 2.5


for r in (1, 3, 10, 30, 100):
    y = at(1, r)[1]
    add(f'<path class="{"axis" if r == 1 else "rule"}" d="M{X0} {y:.1f}H{X1}"/>')
    text(X0 - 10, y + 5, r, "sub", ' text-anchor="end"')
SUP = "\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078"
for p in range(0, 9, 2):
    text(at(10**p, 1)[0], Y0 + 20, "1" if p == 0 else "10" + SUP[p], "sub", MID)
text((X0 + X1) / 2, Y0 + 40, "condition number of A", "sub", MID)


def line(c, k0, cls):
    (a, b), (u, v) = at(k0, c * k0**.25), at(1e8, c * 1e8**.25)
    add(f'<path class="{cls}" d="M{a:.1f} {b:.1f}L{u:.1f} {v:.1f}"/>')


line(2.52, 1, "lp")
line(.5, 16, "lq")
for i in range(1, 12):
    k = 2**i                      # q = 1 - 1/k, arms of unlimited length: PROOF.md, Section 5
    q = 1 - 1 / k
    e, r = (1 - q)**2 / q, q / (1 - q)
    x, y = at((4 + e) / e, (1 + sqrt(2 * r)) / 2)
    add(f'<circle class="q" cx="{x:.1f}" cy="{y:.1f}" r="5.5"/>')
x, y = at(1e4, 25.2)
text(x - 12, y - 14, "proved: no tridiagonal matrix is above this line", "ink", ' text-anchor="end"')
x, y = at(3e4, 5)
text(x + 20, y + 14, "examples; dashed: half of the fourth root")
add("</svg>")
print("\n".join(out))
