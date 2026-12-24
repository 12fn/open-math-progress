"""Draws picture.svg: one coin, one digit with three values, and the product of many coins.
Standard Python only. Run: python3 picture.py > picture.svg
The end points are those of check.out, part 2 (N = 10 and N = 50), up to the third decimal place."""
from math import cos, pi, sin

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 392" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Why coins make a sign that no rotation removes</title>
<desc id="d">Three unit circles. Left: a coin gives the point 1 or the point at one tenth of a turn. The mean is at one twentieth of
a turn, between the two. Middle: a digit 0, 1 or 2 gives three points. The mean is in the direction of the middle point. Right: the
means of 10 and of 50 coins are multiplied. Both paths go from 1 through half a turn and end on the negative axis, at -0.605 for
10 coins and at -0.906 for 50 coins, each with steps of one half of 1/10 or 1/50 of a turn.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.circ{fill:none;stroke:#bdbdbd;stroke-width:1.5}.axis{stroke:#dcdcdc}
.ray{stroke:#8a8a8a;stroke-dasharray:4 4}.p{fill:#257de0}.q{fill:#c2570c}.lp{stroke:#257de0;stroke-width:1.5;fill:none}
.lq{stroke:#c2570c;stroke-width:1.5;fill:none}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.circ{stroke:#5a5a5a}.axis{stroke:#383838}
.ray{stroke:#7a7a7a}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.lp{stroke:#4a9bf0}.lq{stroke:#ea7a2f}}
</style>
<rect class="bg" width="900" height="392"/>''')
R, Y = 115, 200


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def at(cx, r, turn):
    return cx + R * r * cos(2 * pi * turn), Y - R * r * sin(2 * pi * turn)


def dot(cx, r, turn, cls, size):
    x, y = at(cx, r, turn)
    add(f'<circle class="{cls}" cx="{x:.1f}" cy="{y:.1f}" r="{size}"/>')


def frame(cx, title, line1, line2):
    text(cx, 40, title, "ink", ' text-anchor="middle" font-size="16" font-weight="600"')
    add(f'<path class="axis" d="M{cx - R - 12} {Y}H{cx + R + 12}M{cx} {Y - R - 12}V{Y + R + 12}"/>')
    add(f'<circle class="circ" cx="{cx}" cy="{Y}" r="{R}"/>')
    text(cx, 350, line1, "ink", ' text-anchor="middle"')
    text(cx, 372, line2, "sub", ' text-anchor="middle"')


def label(cx, r, turn, s, cls="ink", dx=8, dy=5):
    x, y = at(cx, r, turn)
    text(x + dx, y + dy, s, cls)


L = 0.1
frame(155, "Digit 0 or 1", "The mean points between the values.", "No value has this direction.")
frame(450, "Digit 0, 1 or 2", "The mean points to the middle value.", "The value 1 has this direction.")
frame(745, "Many coins multiplied", "Small steps of half the angle: half a turn.", "More coins: closer to \u22121.")
for cx, values in ((155, 2), (450, 3)):
    mean = cos(pi * L) if values == 2 else (1 + 2 * cos(2 * pi * L)) / 3
    x, y = at(cx, 1.0, L * (values - 1) / 2)
    add(f'<path class="ray" d="M{cx} {Y}L{x:.1f} {y:.1f}"/>')
    for i in range(values):
        dot(cx, 1, i * L, "p", 6)
        label(cx, 1, i * L, str(i), "ink", 10, 0 if i else -6)
    dot(cx, mean, L * (values - 1) / 2, "q", 6)
    label(cx, mean, L * (values - 1) / 2, "mean", "ink", -50, 3 if values == 2 else 12)
for N, dcls, lcls, size in ((10, "q", "lq", 4), (50, "p", "lp", 2.5)):
    pts = [at(745, cos(pi / N)**j, j / (2 * N)) for j in range(N + 1)]
    add(f'<path class="{lcls}" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + '"/>')
    for j in range(N + 1):
        dot(745, cos(pi / N)**j, j / (2 * N), dcls, size if j < N else 6)
label(745, cos(pi / 10)**10, .5, "10 coins: \u22120.605", "ink", -20, 24)
label(745, cos(pi / 50)**50, .5, "50 coins: \u22120.906", "ink", 14, 48)
label(745, 1, 0, "start 1", "ink", -52, 20)
add("</svg>")
print("\n".join(out))
