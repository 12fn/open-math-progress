"""Draws picture.svg: the solid with five facets, one point with its perpendiculars, and the table of the four points.
Standard Python only. Run: python3 picture.py > picture.svg"""
from fractions import Fraction as F
from itertools import combinations
from math import cos, sin, radians

SOLID = [(1, -1, 0, 97), (4, 1, 1, 0), (0, 3, -1, 0), (-4, 1, 1, 0), (-1, -1, 0, 39)]
POINTS = [((0, 20, 20), "(0, 20, 20)"), ((17, 21, 51), "(17, 21, 51)"),
          ((F(69, 4), F(43, 2), F(195, 4)), "(17.25, 21.5, 48.75)"), ((0, 38, 60), "(0, 38, 60)")]
dot = lambda a, b: sum(p * q for p, q in zip(a, b))
value = lambda u, x: dot(u, x) + u[3]
def foot(u, x):
    k = F(value(u, x)) / dot(u[:3], u[:3])
    return tuple(c - k * a for c, a in zip(x, u))
def det(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])

corners = {}                                    # corner: the three facets that meet there
for S in combinations(range(5), 3):
    A = [SOLID[i] for i in S]
    d = det(*[u[:3] for u in A])
    if d:
        p = tuple(F(det(*[[-u[3] if c == k else u[c] for c in range(3)] for u in A]), d) for k in range(3))
        if all(value(u, p) >= 0 for u in SOLID): corners[p] = S

# view: turn about the z axis, then look down a little
TURN, TILT = radians(345), radians(14)
CX = 235
def view(p):
    x, y, z = map(float, p)
    a, b = x * cos(TURN) - y * sin(TURN), x * sin(TURN) + y * cos(TURN)
    return CX + 18 + 1.8 * a, 408 - 1.8 * (z * cos(TILT) - b * sin(TILT))
def visible(u):                                 # is the outer normal turned towards the eye?
    b = u[0] * sin(TURN) + u[1] * cos(TURN)
    return b * cos(TILT) + u[2] * sin(TILT) > 0
seen = [visible(u) for u in SOLID]

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 560" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">A solid with five facets: any three can be reached by perpendiculars, all five cannot</title>
<desc id="d">Left: a solid with five facets, a skew triangular prism, with the point (0, 38, 60) inside and its perpendiculars. The feet on
the facets 1, 2, 3 and 5 lie in these facets. The foot on the plane of facet 4 lies outside the solid. Right: a table of four points.
The point (0, 20, 20) misses only facet 1, the point (17, 21, 51) only facet 2, the point (17.25, 21.5, 48.75) only facet 3 and the
point (0, 38, 60) only facet 4. So any three facets have a common point. No point is good for the facets 1, 2, 3 and 4 together.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.edge{stroke:#444;stroke-width:2;fill:none}.hid{stroke:#a8a8a8;stroke-width:1.5;stroke-dasharray:5 5;fill:none}
.p{fill:#257de0}.pl{stroke:#257de0;stroke-width:2;fill:none}.q{fill:#c2570c}.ql{stroke:#c2570c;stroke-width:2;stroke-dasharray:4 4;fill:none}
.qo{stroke:#c2570c;stroke-width:2.5;fill:none}.rule{stroke:#dcdcdc}.lead{stroke:#8a8a8a}.far{stroke-dasharray:2 3}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.edge{stroke:#c8c8c8}.hid{stroke:#6a6a6a}
.p{fill:#4a9bf0}.pl{stroke:#4a9bf0}.q{fill:#ea7a2f}.ql{stroke:#ea7a2f}.qo{stroke:#ea7a2f}.rule{stroke:#383838}.lead{stroke:#7a7a7a}}
</style>
<rect class="bg" width="960" height="560"/>''')
def text(x, y, s, cls="ink", extra=""): add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')
MID, BOLD = ' text-anchor="middle"', ' font-size="16" font-weight="600"'

text(30, 34, "The solid, and one point with its perpendiculars", "ink", BOLD)
edges = []
for (p, S), (q, T) in combinations(corners.items(), 2):
    both = set(S) & set(T)
    if len(both) == 2:
        (a, b), (c, d) = view(p), view(q)
        edges.append((any(seen[i] for i in both), f'M{a:.1f} {b:.1f}L{c:.1f} {d:.1f}'))
for vis, path in sorted(edges): add(f'<path class="{"edge" if vis else "hid"}" d="{path}"/>')
TAGS = {2: (95, 130, (1, 4, 0, 2)), 0: (-95, 200, (2, 1, 2)), 1: (-95, 380, (2, 2, 2, 3)),
        4: (95, 230, (1, 2, 1, 4)), 3: (95, 440, (3, 2, 1))}
for i, (dx, ty, weights) in TAGS.items():       # facet number outside, line to a point of the facet
    c = [p for p, S in sorted(corners.items(), key=lambda t: t[1]) if i in S]
    a, b = view([sum(w * t for w, t in zip(weights, v)) / F(sum(weights)) for v in zip(*c)])
    tx = CX + dx
    add(f'<path class="{"lead" if seen[i] else "lead far"}" d="M{tx} {ty}L{a:.1f} {b:.1f}"/><circle class="sub" cx="{a:.1f}" cy="{b:.1f}" r="2.5"/>')
    text(tx + (-8 if dx < 0 else 8), ty + 5, f"facet {i + 1}" + ("" if seen[i] else " (behind)"), "ink",
         ' text-anchor="end"' if dx < 0 else "")
P = POINTS[3][0]
x, y = view(P)
for i, u in enumerate(SOLID):
    f = foot(u, P); a, b = view(f); good = all(value(w, f) >= 0 for w in SOLID)
    add(f'<path class="{"pl" if good else "ql"}" d="M{x:.1f} {y:.1f}L{a:.1f} {b:.1f}"/>')
    add(f'<circle class="p" cx="{a:.1f}" cy="{b:.1f}" r="4"/>' if good else
        f'<path class="qo" d="M{a-5:.1f} {b-5:.1f}l10 10m0 -10l-10 10"/>')
add(f'<circle class="ink" cx="{x:.1f}" cy="{y:.1f}" r="5"/>')

X0 = 520
text(X0, 34, "Does the foot lie in the facet?", "ink", BOLD)
text(X0, 72, "point", "sub")
for i in range(5): text(X0 + 200 + 48 * i, 72, i + 1, "ink", MID + ' font-weight="600"')
for r, (p, name) in enumerate(POINTS):
    y = 110 + 44 * r
    add(f'<path class="rule" d="M{X0} {y - 24}H{X0 + 415}"/>')
    text(X0, y + 5, name)
    for i, u in enumerate(SOLID):
        a = X0 + 200 + 48 * i
        if all(value(w, foot(u, p)) >= 0 for w in SOLID): add(f'<circle class="p" cx="{a}" cy="{y}" r="8"/>')
        else: add(f'<path class="qo" d="M{a-6} {y-6}l12 12m0 -12l-12 12"/>')
add(f'<path class="rule" d="M{X0} 262H{X0 + 415}"/>')
for k, line in enumerate(("Any three facets leave out one of 1, 2, 3, 4.", "So one of these points is good for them.")):
    text(X0, 294 + 22 * k, line)
text(X0, 362, "But no point is good for 1, 2, 3, 4 together", "ink", BOLD)
for k, (a, b) in enumerate((("foot on 1, tested at 2:", "5x + 5y + 2z \\u2212 291 \\u2265 0"),
                            ("foot on 2, tested at 3:", "\\u22122x + 13y \\u2212 5z \\u2265 0"),
                            ("foot on 3, tested at 4:", "\\u221210x + y + 3z \\u2265 0"),
                            ("foot on 4, tested at 5:", "\\u22122x \\u2212 7y \\u2212 z + 234 \\u2265 0"))):
    text(X0, 394 + 26 * k, a, "sub")
    text(X0 + 180, 394 + 26 * k, b.encode().decode("unicode_escape"))
    text(X0 + 415, 394 + 26 * k, "\u00d7 " + str((152, 41, 30, 189)[k]), "ink", ' text-anchor="end"')
add(f'<path class="rule" d="M{X0} 486H{X0 + 415}"/>')
text(X0, 512, "sum:", "sub")
text(X0 + 180, 512, "\u22126 \u2265 0, impossible", "q", ' font-weight="600"')
text(30, 520, "Blue: the foot lies in the facet. Orange cross: it does not.", "sub")
text(30, 542, "Dashed grey: hidden edges.", "sub")
add("</svg>")
print("\n".join(out))
