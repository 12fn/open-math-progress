"""Draws picture.svg: a ruler with two scales, and where the mean of 0 and d lies.
Standard Python only. Run: python3 picture.py > picture.svg"""

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 610" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">A balanced mean from a ruler with two scales</title>
<desc id="d">Top: a ruler. Up to the number 0 its marks are 1 apart, after it they are 1/2 apart. Half marks lie in the middle
of two neighbouring marks. The mean of -1/2 and 1/4 is 0, because these numbers are half marks and the mark between them is at 0.
The same three points divide again: the quarter marks -1/4 and 1/8 are the means with 0, and their mean is 0 again.
Bottom: the mean of 0 and d divided by d, for d from 1/2 to 16. It swings between 1/2 and 2/3. It is 1/2 at the powers of two and
2/3 at 3/4, 3/2, 3, 6 and 12. The ordinary mean would be the constant 1/2.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.m1{stroke:#191919;stroke-width:2.5}.m2{stroke:#666;stroke-width:1.8}.m3{stroke:#8a8a8a;stroke-width:1.2}
.p{fill:#257de0}.q{fill:#c2570c}.lp{stroke:#257de0;stroke-width:2.5;fill:none}.arc{stroke:#c2570c;stroke-width:2;fill:none}
.dash{stroke:#666;stroke-width:1.5;stroke-dasharray:5 5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.m1{stroke:#efefef}.m2{stroke:#a5a5a5}.m3{stroke:#7a7a7a}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.lp{stroke:#4a9bf0}.arc{stroke:#ea7a2f}
.dash{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="610"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.1f}" y="{y:.1f}"{extra}>{s}</text>')


BOLD = ' font-size="16" font-weight="600"'
MID = ' text-anchor="middle"'
text(40, 34, "A ruler with two scales: marks 1 apart up to 0, and 1/2 apart after 0", "ink", BOLD)
X = lambda v: 430 + 190 * v                      # number -> place in the picture
mark = lambda s: s if s <= 0 else s / 2          # mark s of the ruler lies at this number
Y = 190
add(f'<path class="axis" d="M{X(-2.05):.1f} {Y}H{X(2.05):.1f}"/>')
for i in range(-8, 17):
    s = i / 4
    cls, h = ("m1", 26) if i % 4 == 0 else ("m2", 17) if i % 2 == 0 else ("m3", 9)
    add(f'<path class="{cls}" d="M{X(mark(s)):.1f} {Y}v-{h}"/>')
for v, t in ((-2, "\u22122"), (-1, "\u22121"), (0, "0"), (.5, "1/2"), (1, "1"), (1.5, "3/2"), (2, "2")):
    text(X(v), Y + 22, t, "sub", MID)


def arc(a, b, h):
    add(f'<path class="arc" d="M{X(a):.1f} {Y - 32}Q{X((a + b) / 2):.1f} {Y - 32 - 2 * h} {X(b):.1f} {Y - 32}"/>')


arc(-.5, 0, 22)
arc(0, .25, 22)
for v, cls in ((-.5, "p"), (.25, "p"), (0, "q")):
    add(f'<circle class="{cls}" cx="{X(v):.1f}" cy="{Y}" r="6"/>')
text(X(-.5), 118, "x = \u22121/2", "p", MID + ' font-weight="600"')
text(X(.25) + 16, 118, "y = 1/4", "p", MID + ' font-weight="600"')
text(X(0), 104, "mean 0", "q", MID + ' font-weight="600"')
text(40, 246, "The mean of two marks one step apart is the mark halfway between them. A step may be 1, 1/2, 1/4, \u2026", "sub")
text(40, 267, "Here x and y are one step apart. The mark halfway between them is 0, although x is twice as far from 0 as y.", "sub")
add('<path class="rule" d="M40 296H860"/>')

text(40, 330, "Where the mean of 0 and d lies, as a part of d", "ink", BOLD)
U = lambda k: 100 + 148 * (k + 1)                # d = 2^k
V = lambda r: 540 - (r - .45) * 720
for r, t in ((.5, "1/2"), (2 / 3, "2/3")):
    add(f'<path class="rule" d="M100 {V(r):.1f}H840"/>')
    text(88, V(r) + 5, t, "sub", ' text-anchor="end"')
add(f'<path class="axis" d="M100 {V(.45):.1f}H840"/>')
from math import log2
for k, t in zip(range(-1, 5), ("1/2", "1", "2", "4", "8", "16")):
    add(f'<path class="axis" d="M{U(k):.1f} {V(.45):.1f}v6"/>')
    text(U(k), V(.45) + 24, t, "sub", MID)
text(470, V(.45) + 48, "distance d (each step to the right doubles it)", "sub", MID)
pts = []
for i in range(0, 5 * 64 + 1):
    d = 2 ** (-1 + i / 64)
    p = 2.0 ** min(3, (i // 64) - 1)
    pts.append((U(log2(d)), V(min(p, d - p / 2) / d)))
for k in range(-1, 4):                            # the exact corners
    pts.append((U(k + log2(1.5)), V(2 / 3)))
pts.sort()
add('<path class="lp" d="M' + "L".join(f"{a:.1f} {b:.1f}" for a, b in pts) + '"/>')
add(f'<path class="dash" d="M100 {V(.5):.1f}H840"/>')
text(U(log2(3)), V(2 / 3) - 12, "d = 3: the mean is 2", "p", MID + ' font-weight="600"')
text(840, V(.5) + 20, "the ordinary mean (x + y)/2", "sub", ' text-anchor="end"')
add("</svg>")
print("\n".join(out))
