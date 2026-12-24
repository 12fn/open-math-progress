"""Draws picture.svg: six points that imitate the uniform law on [-1, 1]. Standard Python only.
Run: python3 picture.py > picture.svg"""
from math import sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 400" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Six points that match the second and the fourth moment of the uniform law</title>
<desc id="d">Three rows with six points each on the interval from -1 to 1. Row 1: the centres of six equal parts, at 1/6, 1/2, 5/6 and
their negatives. The mean of the squares is 0.3241 and the mean of the fourth powers 0.1818. Row 2, two points first, then three:
0.1377, 0.4972, 0.8567 and their negatives. Row 3, three points first, then two: 0.1963, 0.4687, 0.8613 and their negatives.
In rows 2 and 3 the means are exactly 1/3 and 1/5.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.axis{stroke:#8a8a8a;stroke-width:2}.guide{stroke:#dcdcdc;stroke-width:1.5}
.g{fill:#8a8a8a}.p{fill:#257de0}.q{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.axis{stroke:#a5a5a5}.guide{stroke:#383838}
.g{fill:#a5a5a5}.p{fill:#4a9bf0}.q{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="400"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def at(v):
    return 450 + 400 * v


r = sqrt(30)
a1, a2 = sqrt((15 + 2 * r) / 105), sqrt((10 - r) / 140)          # p = (2, 3)
b1, b2 = sqrt((10 + r) / 140), sqrt((15 - 2 * r) / 105)          # p = (3, 2)
rows = [
    ("Centres of six equal parts", "g", [(2 * k - 5) / 6 for k in range(6)], "0.3241", "0.1818"),
    ("p = (2, 3): \u00b10.4972, then +0.3595, 0 or \u22120.3595", "p", [s * a1 + t * a2 for s in (-1, 1) for t in (-2, 0, 2)], "1/3", "1/5"),
    ("p = (3, 2): +0.6650, 0 or \u22120.6650, then \u00b10.1963", "q", [s * b1 + t * b2 for s in (-2, 0, 2) for t in (-1, 1)], "1/3", "1/5"),
]
text(50, 32, "Six equally likely points in place of the uniform law on [\u22121, 1]", "ink", ' font-size="16" font-weight="600"')
for k in range(7):
    add(f'<path class="guide" d="M{at(k / 3 - 1):.1f} 52V356"/>')
for i, (name, cls, points, m2, m4) in enumerate(rows):
    y = 122 + 100 * i
    add(f'<rect class="bg" x="50" y="{y - 52}" width="800" height="24"/>')
    text(50, y - 34, name, "ink", ' font-weight="600"')
    text(850, y - 34, f"mean square {m2}, mean fourth power {m4}", "sub", ' text-anchor="end"')
    add(f'<path class="axis" d="M50 {y}H850"/>')
    for v in points:
        add(f'<circle class="{cls}" cx="{at(v):.1f}" cy="{y}" r="8"/>')
for v, s in ((-1, "\u22121"), (0, "0"), (1, "1")):
    text(at(v), 380, s, "sub", ' text-anchor="middle"')
add("</svg>")
print("\n".join(out))
