"""Draws picture.svg: two laws on the corners of a cube, and their factors.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two laws on the corners of a cube, and their factors</title>
<desc id="d">Each corner of a cube is one value of three quantities, each 0 or 1. The area of a disc is the probability.
Top row: P has 3/4 at 000 and 1/4 at 111. The factor Q1 has 3/8 at 000, 2/8 at 111 and 1/8 at 100, 010, 001.
The factors Q2 = Q3 have 4/8 at 000, 1/8 at 111 and 1/8 at 011, 101, 110.
Bottom row: P has 9/25 at 000 and 16/25 at 110. If the third quantity can only be 0, there is only a square and no factors exist.
If it could also be 1, there are factors: Q1 has 5/19 at 000, 10/19 at 110, 2/19 at 101 and 011;
Q2 = Q3 have 3/19 at 000, 8/19 at 110 and 2/19 at 100, 010, 001, 111.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.edge{stroke:#b9b9b9;stroke-width:1.5}.back{stroke-dasharray:4 4}
.zero{fill:#b9b9b9}.p{fill:#257de0}.q{fill:#c2570c}.rule{stroke:#dcdcdc}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}
.edge{stroke:#5c5c5c}.zero{fill:#5c5c5c}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.rule{stroke:#383838}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def cube(x0, y0, law, total, cls, layers=(0, 1)):
    """x0, y0: place of the corner 000. First coordinate to the right, second to the back, third up."""
    def at(p):
        return x0 + 118 * p[0] + 52 * p[1], y0 - 34 * p[1] - 118 * p[2]
    corners = [(i, j, k) for k in layers for j in (0, 1) for i in (0, 1)]
    for p in corners:
        for v in range(3):
            r = p[:v] + (1,) + p[v + 1:]
            if p[v] == 0 and r in corners:
                (a, b), (c, d) = at(p), at(r)
                hidden = len(layers) == 2 and (0, 1, 0) in (p, r)       # the corner behind the cube
                add(f'<path class="edge{" back" if hidden else ""}" d="M{a} {b}L{c} {d}"/>')
    for p in corners:
        a, b = at(p)
        w = law.get(p, 0)
        r = 34 * sqrt(w / total) if w else 3
        add(f'<circle class="{cls if w else "zero"}" cx="{a}" cy="{b}" r="{r:.1f}"/>')
        if w:
            text(a + r + 4, b + (18 if p[1] == 0 else -6), f"{w}/{total}", "ink", ' font-weight="600"')


one, two, odd = ((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((0, 1, 1), (1, 0, 1), (1, 1, 0)), ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))
LEFT = (70, 364, 658)
text(40, 32, "Factors that agree on every pair", "ink", ' font-size="16" font-weight="600"')
text(40, 54, "Corner = values of three quantities (right, back, up). Area of a disc = probability.", "sub")
for x, s in zip(LEFT, ("The law P", "Factor Q\u2081", "Factors Q\u2082 = Q\u2083")):
    text(x - 30, 92, s, "ink", ' font-weight="600"')
cube(LEFT[0], 292, {(0, 0, 0): 3, (1, 1, 1): 1}, 4, "p")
cube(LEFT[1], 292, {(0, 0, 0): 3, (1, 1, 1): 2, **dict.fromkeys(one, 1)}, 8, "q")
cube(LEFT[2], 292, {(0, 0, 0): 4, (1, 1, 1): 1, **dict.fromkeys(two, 1)}, 8, "q")
add('<path class="rule" d="M40 340H860"/>')
text(40, 370, "The same law, with and without an impossible value", "ink", ' font-size="16" font-weight="600"')
text(LEFT[0] - 30, 402, "Third quantity can only be 0", "ink", ' font-weight="600"')
text(LEFT[0] - 30, 422, "P has no such factors", "sub")
text(LEFT[1] - 30, 402, "It may also be 1, with probability 0 in P: factors exist", "ink", ' font-weight="600"')
text(LEFT[1] - 30, 422, "Q\u2081", "sub")
text(LEFT[2] - 30, 422, "Q\u2082 = Q\u2083", "sub")
cube(LEFT[0], 600, {(0, 0, 0): 9, (1, 1, 0): 16}, 25, "p", (0,))
cube(LEFT[1], 600, {(0, 0, 0): 5, (1, 1, 0): 10, (1, 0, 1): 2, (0, 1, 1): 2}, 19, "q")
cube(LEFT[2], 600, {(0, 0, 0): 3, (1, 1, 0): 8, **dict.fromkeys(odd, 2)}, 19, "q")
add("</svg>")
print("\n".join(out))
