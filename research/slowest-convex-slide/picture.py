"""Draws picture.svg: four slides with the same start and end, and how much slower than the fastest slide the chord and
the corner are. Standard Python only. Run: python3 picture.py > picture.svg"""
from math import sqrt, sin, cos, pi


def angle(b):
    lo, hi = 1e-9, pi
    for _ in range(200):
        a = (lo + hi) / 2
        lo, hi = (a, hi) if (a - sin(a)) < b * (1 - cos(a)) else (lo, a)
    return lo


def fastest(b):
    return b + pi / 2 if b >= pi / 2 else angle(b) / sin(angle(b) / 2)


out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The slowest convex slide is the straight one or the corner</title>
<desc id="d">Left: four slides from the height 2 m to a point 2 m away. The corner, straight down and then level, takes 0.958 seconds,
the straight slide 0.903 seconds, half a metre straight down and then straight to the end 0.851 seconds, and the cycloid 0.824
seconds. Right: how much slower than the fastest slide the straight slide and the corner are, in percent, for a base of 0 to 3 times
the height. The two curves cross at 4/3, near 15 percent. Before that the corner is slower, after that the straight slide.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.p{stroke:#257de0}.q{stroke:#c2570c}.k{stroke:#191919}.g{stroke:#8a8a8a}.l{fill:none;stroke-width:3;stroke-linejoin:round}
.pt{fill:#1c66ba}.qt{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.p{stroke:#4a9bf0}.q{stroke:#ea7a2f}.k{stroke:#efefef}.g{stroke:#7a7a7a}.pt{fill:#4a9bf0}.qt{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="470"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def line(points, cls, extra=""):
    add(f'<path class="l {cls}" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in points) + f'"{extra}/>')


BOLD = ' font-size="16" font-weight="600"'
MID, END = ' text-anchor="middle"', ' text-anchor="end"'
text(30, 32, "Four slides, 2 m high and 2 m long", "ink", BOLD)


def at(x, h):
    return 60 + 300 * x, 70 + 300 * h


a = angle(1)
add('<path class="axis" d="M40 370H380"/>')
line([at(0, 0), at(0, 1), at(1, 1)], "q")
line([at(0, 0), at(1, 1)], "p")
line([at(0, 0), at(0, .25), at(1, 1)], "g", ' stroke-dasharray="7 5"')
line([at((v - sin(v)) / (1 - cos(a)), (1 - cos(v)) / (1 - cos(a))) for v in (a * i / 60 for i in range(61))], "k")
rows = (("q", "corner", 3), ("p", "straight", 2 * sqrt(2)), ("g", "\u00bd m drop, then straight", 8 / 3), ("k", "cycloid", fastest(1)))
for i, (cls, name, t) in enumerate(rows):
    y = 72 + 24 * i
    add(f'<path class="l {cls}" d="M210 {y}H238"' + (' stroke-dasharray="7 5"' if cls == "g" else "") + "/>")
    text(246, y + 5, f"{t * sqrt(2 / 19.62):.3f} s  {name}")
text(210, 394, "g = 9.81 m/s\u00b2, no friction", "sub", MID)

text(480, 32, "How much slower than the fastest slide?", "ink", BOLD)


def pos(b, v):
    return 530 + 110 * b, 370 - 7.5 * v


for v in (0, 10, 20, 30, 40):
    y = pos(0, v)[1]
    add(f'<path class="{"rule" if v else "axis"}" d="M530 {y:.0f}H860"/>')
    text(522, y + 5, f"{v} %", "sub", END)
for b, s in ((0, "0"), (1, "1"), (4 / 3, "4/3"), (2, "2"), (3, "3")):
    text(pos(b, 0)[0], 390, s, "sub", MID)
text(695, 412, "base divided by height", "sub", MID)
grid = [i / 50 for i in range(1, 151)]
x, y = pos(4 / 3, 100 * ((10 / 3) / fastest(4 / 3) - 1))
add(f'<path class="rule" stroke-dasharray="4 4" d="M{x:.1f} 370V{y:.1f}"/>')
line([pos(0, 0)] + [pos(b, 100 * ((2 + b) / fastest(b) - 1)) for b in grid], "q")
line([pos(0, 0)] + [pos(b, 100 * (2 * sqrt(1 + b * b) / fastest(b) - 1)) for b in grid], "p")
text(850, 272, "corner", "qt", END + ' font-weight="600"')
text(770, 130, "straight", "pt", END + ' font-weight="600"')
text(30, 446, "The corner is the slowest for a short base, the straight slide for a long one. They are equal at 4/3.")
add("</svg>")
print("\n".join(out))
