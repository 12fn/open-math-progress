"""Draws picture.svg: the polynomial of degree 18 under the half circle, and the values M_n/n.
Standard Python only. Run: python3 picture.py > picture.svg
The numbers M_n/n are those of check.out, section 4."""
from math import cos, pi, sin

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">A polynomial under the half circle that is steeper than the conjecture allows</title>
<desc id="d">Top: the half circle over the interval from -1 to 1 and the polynomial of degree 18 between 0 and the half circle.
It has nine bumps, touches 0 eight times between them, and the outer two bumps on each side almost reach the half circle. At the two ends its slope is 28.446 in absolute value.
Bottom: the largest slope divided by the degree n, for n from 2 to 40. The values grow from 1.0 to 1.643. They pass the line
pi/2 = 1.5708 between n = 15 and n = 16 and approach the line 1.685.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc;fill:none}.axis{stroke:#666;stroke-width:1.5;fill:none}
.circ{stroke:#8a8a8a;stroke-width:2;fill:none}.p{stroke:#257de0;stroke-width:2.2;fill:none}.pf{fill:#257de0}.pt{fill:#1d62b0}
.q{stroke:#c2570c;stroke-width:1.8;stroke-dasharray:7 5;fill:none}.qt{fill:#b14f0a}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.circ{stroke:#8f8f8f}.p{stroke:#4a9bf0}.pf{fill:#4a9bf0}.pt{fill:#7db7f5}.q{stroke:#ea7a2f}.qt{fill:#f0955a}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD = ' font-size="16" font-weight="600"'
text(40, 32, "A polynomial of degree 18 between 0 and the half circle", "ink", BOLD)
X, Y, R = 330, 336, 270
add(f'<path class="axis" d="M{X - R - 20} {Y}H{X + R + 20}"/>')
for x in (-1, 0, 1):
    text(X + R * x, Y + 20, str(x).replace("-", "\u2212"), "sub", ' text-anchor="middle"')


def q(t):
    return sin(t)**2 * (3 + 7 * cos(2 * t) + 8 * cos(4 * t) + 9 * cos(6 * t) + 16 * cos(8 * t))**2 / 130


ts = [pi * i / 900 for i in range(901)]
add('<path class="circ" d="M' + "L".join(f"{X + R * cos(t):.1f} {Y - R * sin(t):.1f}" for t in ts[::5]) + '"/>')
add('<path class="p" d="M' + "L".join(f"{X + R * cos(t):.1f} {Y - R * q(t):.1f}" for t in ts) + '"/>')
text(640, 100, "grey: the half circle \u221a(1 \u2212 x\u00b2)", "sub")
text(640, 128, "blue: P(x) = (1 \u2212 x\u00b2) p(x)\u00b2 / 130", "pt", ' font-weight="600"')
text(640, 164, "Size of the slope at both ends:")
text(640, 188, "28.446", "pt", ' font-size="20" font-weight="600"')
text(640, 222, "The conjectured constant times 18:")
text(640, 246, "(\u03c0/2) \u00b7 18 = 28.274", "qt", ' font-size="18" font-weight="600"')
add('<path class="rule" d="M40 376H860"/>')

M = {2: 2.0, 3: 3.0792, 4: 5.19615, 5: 6.57494, 6: 8.5143, 7: 9.99758, 8: 11.86057, 9: 13.3957, 10: 15.21725, 11: 16.78317,
     12: 18.57885, 13: 20.16514, 14: 21.94316, 15: 23.54389, 16: 25.30911, 17: 26.92061, 18: 28.67613, 19: 30.29597,
     20: 32.04388, 30: 48.88839, 40: 65.73709}
text(40, 406, "The largest possible slope divided by the degree n", "ink", BOLD)


def at(n, v):
    return 90 + 16.5 * n, 604 - 230 * (v - 1.0)


for v in (1.0, 1.2, 1.4, 1.6):
    y = at(0, v)[1]
    add(f'<path class="{"axis" if v == 1.0 else "rule"}" d="M100 {y:.0f}H770"/>')
    text(90, y + 5, f"{v:.1f}", "sub", ' text-anchor="end"')
y = at(0, pi / 2)[1]
add(f'<path class="q" d="M100 {y:.1f}H770"/>')
text(778, y + 9, "\u03c0/2 = 1.571", "qt", ' font-weight="600"')
y = at(0, 1.6853)[1]
add(f'<path class="circ" d="M100 {y:.1f}H770"/>')
text(778, y + 1, "limit 1.685", "ink", ' font-weight="600"')
for n, m in M.items():
    x, y = at(n, m / n)
    add(f'<circle class="pf" cx="{x:.1f}" cy="{y:.1f}" r="4.5"/>')
for n in (2, 10, 18, 20, 30, 40):
    if n != 20:
        text(at(n, 0)[0], 624, n, "sub", ' text-anchor="middle"')
text(778, 624, "degree n", "sub")
add("</svg>")
print("\n".join(out))
