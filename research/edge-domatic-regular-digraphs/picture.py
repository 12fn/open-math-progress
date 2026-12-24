"""Draws picture.svg: the examples with 3 vertices (k = 1) and with 10 vertices (k = 2).
Standard Python only. Run: python3 picture.py > picture.svg
The streets come from the construction in check.py, section 1 (bracket rule)."""
from math import cos, hypot, pi, sin

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 660" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="15">
<title id="t">One-way streets with 3 colours on 3 crossings, and with 5 colours on 10 crossings</title>
<desc id="d">Left: a directed triangle with the colours 1, 2, 3. Right: ten crossings, named by the pairs of the colours 1 to 5.
The pairs 12, 23, 34, 45, 15 form an outer ring and the pairs 13, 24, 35, 14, 25 an inner star. Two streets leave each
crossing, with the two colours of its name, and two other colours enter. The whole list is in the README.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#5f5f5f}.node{fill:#fff;stroke:#191919;stroke-width:2}
.c1{stroke:#1f6fd0;fill:#1f6fd0}.c2{stroke:#c2570c;fill:#c2570c}.c3{stroke:#0f7d5a;fill:#0f7d5a}
.c4{stroke:#8a3fb5;fill:#8a3fb5}.c5{stroke:#8a6d00;fill:#8a6d00}.on{fill:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.node{fill:#191919;stroke:#efefef}
.c1{stroke:#6fb1ff;fill:#6fb1ff}.c2{stroke:#ff9a57;fill:#ff9a57}.c3{stroke:#4fcfa0;fill:#4fcfa0}
.c4{stroke:#cf96f2;fill:#cf96f2}.c5{stroke:#e0c040;fill:#e0c040}.on{fill:#191919}}
</style>
<rect class="bg" width="960" height="660"/>''')
R = 23


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def bracket(a, n):
    waiting = 0
    for r in range(2):
        for c in range(1, n + 1):
            if c in a:
                waiting += 1
            elif waiting:
                waiting -= 1
            elif r == 1:
                return c


def street(p, q, c, where):
    (x, y), (u, v) = p, q
    d = hypot(u - x, v - y)
    ex, ey = (u - x) / d, (v - y) / d
    x, y, u, v = x + R * ex, y + R * ey, u - (R + 3) * ex, v - (R + 3) * ey
    bx, by = u - 14 * ex, v - 14 * ey
    add(f'<path class="c{c}" stroke-width="3" d="M{x:.1f} {y:.1f}L{bx:.1f} {by:.1f}"/>')
    add(f'<path class="c{c}" stroke="none" d="M{u:.1f} {v:.1f}L{bx - 7 * ey:.1f} {by + 7 * ex:.1f}'
        f'L{bx + 7 * ey:.1f} {by - 7 * ex:.1f}Z"/>')
    return x + where * (u - x), y + where * (v - y), c


def draw(k, places):
    n, tags = 2 * k + 1, []
    for a in places:
        for c in sorted(a):
            b = (a | {bracket(a, n)}) - {c}
            where = 0.27 if a in outer and b not in outer else 0.73 if b in outer and a not in outer else 0.5
            tags.append(street(places[a], places[b], c, where))
    for x, y, c in tags:
        add(f'<circle class="c{c}" cx="{x:.1f}" cy="{y:.1f}" r="10"/>')
        text(x, y + 5, c, "on", ' text-anchor="middle" font-size="13" font-weight="700"')
    for a, (x, y) in places.items():
        add(f'<circle class="node" cx="{x:.1f}" cy="{y:.1f}" r="{R}"/>')
        text(x, y + 6, "".join(map(str, sorted(a))), "ink", ' text-anchor="middle" font-size="17" font-weight="600"')


def ring(cx, cy, r, sets):
    n = len(sets)
    return {frozenset(s): (cx + r * sin(2 * pi * i / n), cy - r * cos(2 * pi * i / n)) for i, s in enumerate(sets)}


BOLD = ' font-size="17" font-weight="600"'
text(30, 36, "k = 1: three colours", "ink", BOLD)
text(330, 36, "k = 2: five colours, ten crossings", "ink", BOLD)
outer = set()
draw(1, ring(145, 230, 95, [{1}, {2}, {3}]))
big = ring(640, 350, 272, [{i, i % 5 + 1} for i in range(1, 6)])
outer = set(big)
big.update(ring(640, 350, 140, [{i, (i + 1) % 5 + 1} for i in range(1, 6)]))
draw(2, big)
for i, s in enumerate(["The name of a crossing", "tells which colours leave it.", "",
                       "Take the street from 12 to 25.", "It has colour 1.", "Colours 3 and 4 enter 12.",
                       "Colours 2 and 5 leave 25.", "So all other colours are", "next to it, once each."]):
    text(30, 400 + 23 * i, s, "ink" if i < 2 else "sub")
add("</svg>")
print("\n".join(out))
