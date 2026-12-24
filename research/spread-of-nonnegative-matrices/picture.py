"""Draws picture.svg: a system with four states, and the bounds for k_n.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 480" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">One fast exit in a slow system, and the bounds for k_n</title>
<desc id="d">Left: a system with four states. State 1 is left at rate 6 to state 2, the other states are left
at rate 2. All deviations from equilibrium die out at rate 4. Right: bounds for k_n for n from 2 to 20.
The lower bound of this page meets the known example n/(2(n-1)) for n = 2 to 5. From n = 7 on, exact
certificates for n = 7, 8 and 11 lie below the known example. The lower bound of 2021 is much lower.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#dcdcdc}.box{fill:#f1f1f1;stroke:#7a7a7a}
.main{stroke:#257de0;fill:#257de0}.mainf{fill:#257de0}.up{stroke:#c2570c;fill:#c2570c}.upf{fill:#c2570c}
.lo{stroke:#7a7a7a;fill:#7a7a7a}.arr{stroke:#7a7a7a;fill:none}.fast{stroke:#c2570c;fill:none}.ring{fill:#fff;stroke:#c2570c}
.greyh{fill:#7a7a7a}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#383838}.box{fill:#2a2a2a;stroke:#9c9c9c}.main{stroke:#4a9bf0;fill:#4a9bf0}.mainf{fill:#4a9bf0}
.up{stroke:#ea7a2f;fill:#ea7a2f}.upf{fill:#ea7a2f}.lo{stroke:#9c9c9c;fill:#9c9c9c}.arr{stroke:#9c9c9c}
.fast{stroke:#ea7a2f}.ring{fill:#191919;stroke:#ea7a2f}.greyh{fill:#9c9c9c}}
</style>
<defs><marker id="g" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="11" markerHeight="11"
 markerUnits="userSpaceOnUse" orient="auto"><path class="greyh" d="M0 1L10 5L0 9z"/></marker>
<marker id="f" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="17" markerHeight="17"
 markerUnits="userSpaceOnUse" orient="auto"><path class="upf" d="M0 1L10 5L0 9z"/></marker></defs>
<rect class="bg" width="860" height="480"/>
<text class="ink" x="40" y="28" font-size="16" font-weight="600">How fast can one state be left in a system that calms down slowly?</text>
<text class="sub" x="40" y="49">Left: the extreme case for four states. Right: what is known for n states.</text>''')

# left panel: the chain with rates 1->2: 6, 2->3: 2, 3->1: 1, 3->4: 1, 4->2: 2
add('<text class="ink" x="40" y="92" font-weight="600">Four states</text>')
P = {1: (95, 165), 2: (275, 165), 3: (185, 285), 4: (330, 330)}
R = 25


def arrow(i, j, rate, dx, dy, fast=False):
    (a, b), (c, d) = P[i], P[j]
    n = sqrt((c - a) ** 2 + (d - b) ** 2)
    u, v = (c - a) / n, (d - b) / n
    s, m, w = ("fast", "f", 5) if fast else ("arr", "g", 2)
    add(f'<path class="{s}" stroke-width="{w}" marker-end="url(#{m})" '
        f'd="M{a + R * u:.1f} {b + R * v:.1f}L{c - (R + 3) * u:.1f} {d - (R + 3) * v:.1f}"/>')
    add(f'<text class="{"upf" if fast else "sub"}" x="{(a + c) / 2 + dx:.1f}" y="{(b + d) / 2 + dy:.1f}"'
        f' text-anchor="middle"{" font-weight=" + chr(34) + "600" + chr(34) if fast else ""}>{rate}</text>')


arrow(1, 2, "rate 6", 0, -12, True)
arrow(2, 3, "2", -12, -2)
arrow(3, 1, "1", -14, 4)
arrow(3, 4, "1", -4, 20)
arrow(4, 2, "2", 14, 2)
for i, (x, y) in P.items():
    add(f'<circle class="box" cx="{x}" cy="{y}" r="{R}" stroke-width="1.5"/>')
    add(f'<text class="ink" x="{x}" y="{y + 6}" text-anchor="middle" font-size="17">{i}</text>')
for k, s in enumerate(("State 1 is left at rate 6, the others at rate 2.",
                       "All deviations die out at rate 4.",
                       "With four states, 6/4 is the largest possible ratio.")):
    add(f'<text class="{"ink" if k == 2 else "sub"}" x="40" y="{395 + 21 * k}">{s}</text>')

# right panel
X = lambda n: 475 + (n - 2) * 19.5
Y = lambda y: 420 - (y - 0.2) / 0.85 * 320
add('<text class="ink" x="440" y="92" font-weight="600">Bounds for kₙ, the smallest spread / spectral radius</text>')
for t in (.2, .4, .6, .8, 1):
    add(f'<path class="grid" d="M455 {Y(t):.1f}h385"/>')
    add(f'<text class="sub" x="447" y="{Y(t) + 5:.1f}" text-anchor="end">{t:.1f}</text>')
for n in range(2, 21, 2):
    add(f'<text class="sub" x="{X(n):.1f}" y="441" text-anchor="middle">{n}</text>')
add(f'<text class="sub" x="{X(11):.1f}" y="464" text-anchor="middle">number of states n</text>')
N = range(2, 21)
old = [2 / (2 + sqrt(2 * n)) for n in N]
low = [min(n / (m + sqrt(m * (n - 1) * (n - m))) for m in range(1, n)) for n in N]
known = [n / 2 / (n - 1) for n in N]
assert all(abs(a - b) < 1e-12 for a, b in list(zip(low, known))[:4]) and all(a < b for a, b in list(zip(low, known))[4:])


def curve(ys, style, r, w=1.5, dash=""):
    pts = "L".join(f"{X(n):.1f} {Y(y):.1f}" for n, y in zip(N, ys))
    add(f'<path class="{style}" style="fill:none" stroke-width="{w}"{dash} d="M{pts}"/>')
    for n, y in zip(N, ys):
        add(f'<circle class="{style}" cx="{X(n):.1f}" cy="{Y(y):.1f}" r="{r}"/>')


curve(old, "lo", 2.2)
curve(known, "up", 2.2, 1.5, ' stroke-dasharray="5 4"')
curve(low, "main", 3.4, 2)
for n, y in ((7, .5715), (8, .5455), (11, .4987)):
    add(f'<path class="up" d="M{X(n):.1f} {Y(y) - 6:.1f}l6 6l-6 6l-6 -6z"/>')
for x, y, s, t in ((10.2, .625, "upf", "known example n/(2(n − 1))"),
                   (11.6, .478, "upf", "certificates, n = 7, 8, 11"),
                   (13.8, .325, "mainf", "lower bound here"),
                   (4.2, .245, "sub", "general bound of 2021"),
                   (4.4, .70, "ink", "exact for n ≤ 5")):
    add(f'<text class="{s}" x="{X(x):.1f}" y="{Y(y):.1f}">{t}</text>')
add("</svg>")
print("\n".join(out))
