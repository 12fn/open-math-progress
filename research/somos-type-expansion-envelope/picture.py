"""Draws picture.svg: the partial sums S_2, ..., S_12 for m = 2, x = 10 (that is n = 9).
Standard Python only. Run: python3 picture.py > picture.svg"""
import math
from fractions import Fraction as F
from math import comb

X0, LAST = 10, 12
a = {}
for j in range(2, LAST + 1):
    s = sum((-1) ** (j - k) * comb(j - 1, j - k) * a[k] for k in range(2, j))
    a[j] = 2 * (F((-1) ** j, j) + F(1, 2) * s)
S, t = {}, F(0)
for j in a:
    t += a[j] / X0 ** j
    S[j] = float(t) * 1000
R = 1000 * math.fsum(.5 ** i * (1 / (X0 + i) - math.log1p(1 / (X0 + i))) for i in range(70))
assert all((S[j] > R) == (j % 2 == 0) for j in S)

LOW, TOP = 7.0, 10.2
X = lambda j: 90 + (j - 2) / (LAST - 2) * 550
Y = lambda v: 390 - (v - LOW) / (TOP - LOW) * 300
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Partial sums above and below the true value</title>
<desc id="d">Eleven partial sums for m = 2 and x = 10, with 2 to 12 as the last index J. For even J
the sum lies above the true value 0.0080849, for odd J below it. The distance first shrinks, is
smallest near J = 7, and then grows.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#dcdcdc}.ref{stroke:#191919}.link{stroke:#9c9c9c}
.up{fill:#257de0}.down{fill:#c2570c}.dot{stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#383838}.ref{stroke:#efefef}.link{stroke:#6b6b6b}.up{fill:#4a9bf0}.down{fill:#ea7a2f}.dot{stroke:#191919}}
</style>
<rect class="bg" width="740" height="470"/>
<text class="ink" x="90" y="28" font-size="16" font-weight="600">The partial sums jump over the true value at every step</text>
<text class="sub" x="90" y="49">1000 \u00b7 S_J for m = 2 and x = 10. S_J is the sum up to the term with 1/x^J.</text>''')
for j in range(7):
    v = 7 + .5 * j
    add(f'<path class="grid" d="M90 {Y(v):.1f}H640"/>')
    add(f'<text class="sub" x="78" y="{Y(v) + 5:.1f}" text-anchor="end">{v:.1f}</text>')
for j in S:
    add(f'<text class="sub" x="{X(j):.1f}" y="413" text-anchor="middle">{j}</text>')
add('<text class="sub" x="365" y="442" text-anchor="middle">J = last index in the sum</text>')
pts = "L".join(f"{X(j):.1f} {Y(S[j]):.1f}" for j in S)
add(f'<path class="link" fill="none" stroke-width="1" d="M{pts}"/>')
add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="6 4" d="M90 {Y(R):.1f}H648"/>')
add(f'<text class="ink" x="654" y="{Y(R) - 3:.1f}">true value</text>')
add(f'<text class="ink" x="654" y="{Y(R) + 15:.1f}">{R:.4f}</text>')
for j in S:
    x, y = X(j), Y(S[j])
    if j % 2 == 0:
        add(f'<circle class="up dot" stroke-width="2" cx="{x:.1f}" cy="{y:.1f}" r="6"/>')
    else:
        add(f'<rect class="down dot" stroke-width="2" x="{x - 5.5:.1f}" y="{y - 5.5:.1f}" width="11" height="11"/>')
add('<circle class="up" cx="240" cy="98" r="5"/><text class="ink" x="252" y="103">even J: always above</text>')
add('<rect class="down" x="235" y="117" width="10" height="10"/><text class="ink" x="252" y="127">odd J: always below</text>')
add("</svg>")
print("\n".join(out))
