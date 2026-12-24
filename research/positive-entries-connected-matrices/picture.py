"""Draws picture.svg: five people in a network, and who can hold a message after 1, 2 and 3 steps.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import cos, pi, sin

M = 5
row = {1: {2, 3, 4, 5}, 2: {1, 2}, 3: {1}, 4: {1}, 5: {1}}
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 390" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Five people: 9 pairs after one step, 19 after two steps, 16 after three steps</title>
<desc id="d">Left: person 1 in the middle, joined to the persons 2, 3, 4 and 5. Person 2 also has a loop.
Right: three squares of 5 by 5 fields. A filled field in row i and column j means that a message can go from i to j in exactly 1, 2 or 3 steps.
9, 19 and 16 fields are filled. From two to three steps, nine fields are lost and six are gained.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.edge{stroke:#666;stroke-width:2;fill:none}.node{fill:#fff;stroke:#191919;stroke-width:2}
.on{fill:#257de0}.off{fill:#ececec}.lost{fill:#fff;stroke:#c2570c;stroke-width:2}.lt{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.edge{stroke:#a5a5a5}.node{fill:#191919;stroke:#efefef}
.on{fill:#4a9bf0}.off{fill:#333}.lost{fill:#191919;stroke:#ea7a2f}.lt{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="390"/>''')


def text(x, y, s, cls="ink", size=14, weight=400, anchor="middle"):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>')


# the network
cx, cy, rad = 125, 195, 75
pos = {1: (cx, cy)}
for i, angle in zip((2, 3, 4, 5), (-90, 0, 90, 180)):
    pos[i] = (cx + rad * cos(angle * pi / 180), cy + rad * sin(angle * pi / 180))
for i in (2, 3, 4, 5):
    add(f'<path class="edge" d="M{cx} {cy}L{pos[i][0]:.0f} {pos[i][1]:.0f}"/>')
x, y = pos[2]
add(f'<path class="edge" d="M{x - 10:.0f} {y - 10:.0f}C{x - 42:.0f} {y - 52:.0f} {x + 42:.0f} {y - 52:.0f} {x + 10:.0f} {y - 10:.0f}"/>')
for i, (x, y) in pos.items():
    add(f'<circle class="node" cx="{x:.0f}" cy="{y:.0f}" r="16"/>')
    text(x, y + 5, i, weight=600)
text(cx, 34, "Who can write to whom", size=16, weight=600)
text(cx, 318, "2, 3, 4 and 5 know only 1.", "sub")
text(cx, 338, "Only 2 can keep a message.", "sub")

# the three squares
cell, gap = 30, 4
reach = {i: {i} for i in row}
before = None
for n in (1, 2, 3):
    reach = {i: set().union(*(row[j] for j in reach[i])) for i in row}
    x0, y0 = 285 + 210 * (n - 1), 105
    total = sum(map(len, reach.values()))
    text(x0 + 2.5 * cell + 2 * gap, 34, ("after 1 step", "after 2 steps", "after 3 steps")[n - 1], size=16, weight=600)
    text(x0 + 2.5 * cell + 2 * gap, 60, f"{total} pairs", "ink", 16)
    for a in range(1, M + 1):
        text(x0 + (a - 1) * (cell + gap) + cell / 2, y0 - 10, a, "sub")
        text(x0 - 14, y0 + (a - 1) * (cell + gap) + 20, a, "sub")
        for b in range(1, M + 1):
            cls = "on" if b in reach[a] else "lost" if before and b in before[a] else "off"
            add(f'<rect class="{cls}" x="{x0 + (b - 1) * (cell + gap)}" y="{y0 + (a - 1) * (cell + gap)}" width="{cell}" height="{cell}" rx="3"/>')
    before = {i: set(s) for i, s in reach.items()}
text(285, 318, "Row: who starts. Column: who has the message now.", "sub", anchor="start")
add('<rect class="on" x="285" y="336" width="14" height="14" rx="2"/>')
text(306, 348, "possible", anchor="start")
add('<rect class="off" x="385" y="336" width="14" height="14" rx="2"/>')
text(406, 348, "not possible", anchor="start")
add('<rect class="lost" x="511" y="337" width="13" height="13" rx="2"/>')
text(531, 348, "possible one step earlier, but not now", "lt", anchor="start")
add("</svg>")
print("\n".join(out))
