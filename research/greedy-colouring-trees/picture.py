"""Draws picture.svg: two trees with six vertices, and the difference to the path for larger trees.
Standard Python only. Run: python3 picture.py > picture.svg
The numbers are those of check.out, sections 2, 3 and 4."""
from fractions import Fraction as F
from math import factorial

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The path is not the tree with the smallest first two colour classes</title>
<desc id="d">Top: the path with six vertices and the spider with legs 1, 2, 2. Each vertex shows in how many of the 720 orders
it gets the colour 3 or more. Path: 0, 71, 104, 104, 71, 0, together 350. Spider: 174 at the centre, 0 at the leaf next to it,
108 and 0 on each leg of length 2, together 390. Bottom: for 5 to 16 vertices, the expected number of vertices in the first two
classes minus the value of the path. The spider with legs 1, 2, n-4 is below the path for 6 and for 8 to 16 vertices, and above it
for 7 vertices. The best tree is below the path from 6 vertices on.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.edge{stroke:#8a8a8a;stroke-width:2}.zero{fill:#fff;stroke:#8a8a8a;stroke-width:1.5}
.p{fill:#257de0}.q{fill:#c2570c}.on{fill:#fff}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.edge{stroke:#7a7a7a}
.zero{fill:#191919;stroke:#7a7a7a}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.on{fill:#191919}.rule{stroke:#383838}.axis{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def tree(places, edges, counts, cls):
    for a, b in edges:
        (x, y), (u, v) = places[a], places[b]
        add(f'<path class="edge" d="M{x} {y}L{u} {v}"/>')
    for (x, y), k in zip(places, counts):
        add(f'<circle class="{cls if k else "zero"}" cx="{x}" cy="{y}" r="21"/>')
        text(x, y + 5, k, "on" if k else "ink", ' text-anchor="middle" font-weight="600"')


BOLD = ' font-size="16" font-weight="600"'
text(40, 32, "In how many of the 720 orders does a vertex need a third colour?", "ink", BOLD)
tree([(62 + 66 * i, 130) for i in range(6)], [(i, i + 1) for i in range(5)], (0, 71, 104, 104, 71, 0), "p")
text(41, 220, "Path: 350 in all", "ink", ' font-weight="600"')
text(41, 242, "first two colours: 6 \u2212 350/720 = 5.514 vertices", "sub")
tree([(660, 120), (660, 60), (594, 145), (528, 170), (726, 145), (792, 170)],
     [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5)], (174, 0, 108, 0, 108, 0), "q")
text(507, 220, "Spider with legs 1, 2, 2: 390 in all", "ink", ' font-weight="600"')
text(507, 242, "first two colours: 6 \u2212 390/720 = 5.458 vertices", "sub")
add('<path class="rule" d="M40 274H860"/>')

# the spider 1, 2, n - 4: formula of the README; the best tree: from check.py
spider, d = {5: F(0)}, F(0)
for n in range(6, 17):
    d += F((-1)**n * (n**4 + 2 * n**3 - 5 * n**2 - 22 * n + 56 - 2 * (n * n - 5 * n + 8) * 2**n), 8 * factorial(n))
    spider[n] = d
best = {5: 0, 6: -.055556, 7: -.029762, 8: -.051786, 9: -.023876, 10: -.042217, 11: -.032639, 12: -.037642,
        13: -.024773, 14: -.032469, 15: -.031558, 16: -.027571}
text(40, 306, "Expected number of vertices in the first two classes, minus the value of the path", "ink", BOLD)


def at(n, v):
    return 130 + 60 * (n - 5), 388 - 3500 * float(v)


for v in (.02, 0, -.02, -.04, -.06):
    y = at(5, v)[1]
    add(f'<path class="{"axis" if v == 0 else "rule"}" d="M100 {y:.0f}H820"/>')
    text(90, y + 5, "0" if v == 0 else f"{v:+.2f}".replace("-", "\u2212"), "sub", ' text-anchor="end"')
for n in range(5, 17):
    text(at(n, 0)[0], 624, n, "sub", ' text-anchor="middle"')
text(834, 624, "vertices", "sub")
text(834, 393, "path", "ink", ' font-weight="600"')
for n in range(5, 17):
    x, y = at(n, spider[n])
    u, v = at(n, best[n])
    if n > 6:
        add(f'<rect class="ink" x="{u - 5:.1f}" y="{v - 5:.1f}" width="10" height="10"/>')
    add(f'<circle class="q" cx="{x:.1f}" cy="{y:.1f}" r="6"/>')
add('<circle class="q" cx="600" cy="332" r="6"/>')
text(612, 337, "spider with legs 1, 2, n \u2212 4")
add('<rect class="ink" x="396" y="327" width="10" height="10"/>')
text(413, 337, "smallest over all trees")
add("</svg>")
print("\n".join(out))
