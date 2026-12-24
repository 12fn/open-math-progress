"""Draws picture.svg: two solutions for p = 0.96, and the thresholds for even delays.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import acos, sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 480" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Even delays: the equilibrium is stable only for small delays or small p</title>
<desc id="d">Left: two solutions for p = 0.96 after 3000 steps. With delay m = 6 the solution stays at the
equilibrium 1.6. With delay m = 8 it oscillates between 1.14 and 2.80. Right: for the even delays 2 to 20
the interval 3/4 to 1 for p is split into a stable and an unstable part. For m = 2 and 4 all of it is stable.
For m = 6 it is unstable only above 0.996, for m = 8 above 0.898, for m = 20 above 0.779.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#dcdcdc}
.main{stroke:#257de0}.mainf{fill:#257de0}.up{stroke:#c2570c}.upf{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#383838}.main{stroke:#4a9bf0}.mainf{fill:#4a9bf0}.up{stroke:#ea7a2f}.upf{fill:#ea7a2f}}
</style>
<rect class="bg" width="860" height="480"/>
<text class="ink" x="50" y="28" font-size="16" font-weight="600">With an even delay the equilibrium can lose its stability, from m = 6 on</text>
<text class="sub" x="50" y="49">The recursion x(n+1) = 1 + p x(n\u2212m) / x(n)\u00b2 for p between 3/4 and 1.</text>''')

# left: simulation
P, START, SHOW = 0.96, 3000, 60


def simulate(m):
    x = [1.6 + 0.05 * (-1) ** i for i in range(m + 1)]
    while len(x) < START + SHOW + 1:
        x.append(1 + P * x[-1 - m] / x[-1] ** 2)
    return x[START:]


six, eight = simulate(6), simulate(8)
assert max(abs(y - 1.6) for y in six) < 1e-3 and min(eight) < 1.2 and max(eight) > 2.7
X = lambda i: 50 + 350 * i / SHOW
Y = lambda y: 420 - (y - 1) / 2 * 320
add('<text class="ink" x="50" y="92" font-weight="600">Two solutions for p = 0.96</text>')
for t in (1, 1.5, 2, 2.5, 3):
    add(f'<path class="grid" d="M50 {Y(t):.1f}h350"/>')
    add(f'<text class="sub" x="43" y="{Y(t) + 5:.1f}" text-anchor="end">{t:.1f}</text>')
for i in range(0, SHOW + 1, 20):
    add(f'<text class="sub" x="{X(i):.1f}" y="441" text-anchor="middle">{START + i}</text>')
add(f'<text class="sub" x="{X(30):.1f}" y="464" text-anchor="middle">step n</text>')
for ys, s, w in ((eight, "up", 1.5), (six, "main", 2.5)):
    pts = "L".join(f"{X(i):.1f} {Y(y):.1f}" for i, y in enumerate(ys))
    add(f'<path class="{s}" fill="none" stroke-width="{w}" stroke-linejoin="round" d="M{pts}"/>')
add(f'<text class="upf" x="{X(30):.1f}" y="{Y(2.88):.1f}" text-anchor="middle">delay m = 8: oscillates</text>')
add(f'<text class="mainf" x="{X(30):.1f}" y="{Y(1.04):.1f}" text-anchor="middle">delay m = 6: stays at 1.6</text>')


# right: thresholds
def ratio(p):
    r = sqrt(1 + 4 * p)
    b = (r - 1) / (r + 1)
    return acos((5 * b * b - 1) / (4 * b * b)) / acos((1 + 3 * b * b) / (4 * b))


def p_m(m):
    lo, hi = 0.7500001, 1.0
    if ratio(hi) > m:
        return 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ratio(mid) > m else (lo, mid)
    return lo


Y = lambda p: 420 - (p - 0.75) / 0.25 * 280
add('<text class="ink" x="490" y="92" font-weight="600">Even delays: where is the equilibrium stable?</text>')
add('<rect class="mainf" x="490" y="106" width="12" height="12"/><text class="ink" x="508" y="117">stable</text>')
add('<rect class="upf" x="570" y="106" width="12" height="12"/><text class="ink" x="588" y="117">unstable</text>')
for t in (.75, .8, .85, .9, .95, 1):
    add(f'<path class="grid" d="M490 {Y(t):.1f}h350"/>')
    add(f'<text class="sub" x="483" y="{Y(t) + 5:.1f}" text-anchor="end">{t:.2f}</text>')
for k, m in enumerate(range(2, 21, 2)):
    x, q = 495 + 34.5 * k, p_m(m)
    add(f'<rect class="mainf" x="{x:.1f}" y="{Y(q):.1f}" width="27" height="{Y(.75) - Y(q):.1f}"/>')
    if q < 1:
        gap = 2 if q < .99 else 1
        add(f'<rect class="upf" x="{x:.1f}" y="{Y(1):.1f}" width="27" height="{Y(q) - Y(1) - gap:.1f}"/>')
    add(f'<text class="sub" x="{x + 13.5:.1f}" y="441" text-anchor="middle">{m}</text>')
add('<text class="sub" x="665" y="464" text-anchor="middle">even delay m</text>')
add('<text class="sub" x="446" y="285" text-anchor="middle" transform="rotate(-90 446 285)">p</text>')
add("</svg>")
print("\n".join(out))
