"""Draws picture.svg: the bounds for L(10,1) as functions of the weight v.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import log, sqrt

a, b = 10.0, 1.0


def L(p, q):
    return p if p == q else (p - q) / log(p / q)


def Lw(v):
    if v in (0, 1):
        return b if v else a
    g = a ** (1 - v) * b ** v
    return ((1 - v) / v * (a - g) + v / (1 - v) * (g - b)) / log(a / b)


VS = [i / 200 for i in range(201)]
base = L(a, b)
nest = [L(Lw(v), Lw(1 - v)) for v in VS]
nest[100] = base                                                        # v = 1/2, both means are equal
arith = [(Lw(v) + Lw(1 - v)) / 2 for v in VS]
weigh = [L((1 - v) * a + v * b, v * a + (1 - v) * b) for v in VS]
geom = [sqrt(Lw(v) * Lw(1 - v)) for v in VS]
assert all(n > base for v, n in zip(VS, nest) if v not in (0, .5, 1))

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 480" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The nested logarithmic mean lies just above the logarithmic mean</title>
<desc id="d">Two panels for a = 10 and b = 1, with the weight v from 0 to 1. Left: the arithmetic mean
of the two weighted means and the logarithmic mean of the weighted arithmetic means lie far above
L(10,1) = 3.909 for most v, the geometric mean lies below, and the nested logarithmic mean can hardly be
told from L(10,1). Right: the difference between the nested mean and L(10,1), enlarged. It is
positive except at v = 0, 1/2 and 1, and has two humps of height about 0.025.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#dcdcdc}.ref{stroke:#191919}
.main{stroke:#257de0}.mainf{fill:#257de0}.up{stroke:#c2570c}.upf{fill:#c2570c}.lo{stroke:#7a7a7a}.lof{fill:#666}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#383838}.ref{stroke:#efefef}.main{stroke:#4a9bf0}.mainf{fill:#4a9bf0}
.up{stroke:#ea7a2f}.upf{fill:#ea7a2f}.lo{stroke:#9c9c9c}.lof{fill:#9c9c9c}}
</style>
<rect class="bg" width="860" height="480"/>
<text class="ink" x="60" y="28" font-size="16" font-weight="600">The nested mean never falls below the logarithmic mean</text>
<text class="sub" x="60" y="49">a = 10, b = 1. Weighted means with weight v and 1 \u2212 v are put into a second mean. Dotted: L(a,b) = 3.909.</text>''')


def panel(x0, low, high, ticks, form, title):
    X = lambda v: x0 + 330 * v
    Y = lambda y: 420 - (y - low) / (high - low) * 320
    add(f'<text class="ink" x="{x0}" y="92" font-weight="600">{title}</text>')
    for t in ticks:
        add(f'<path class="grid" d="M{x0} {Y(t):.1f}h330"/>')
        add(f'<text class="sub" x="{x0 - 8}" y="{Y(t) + 5:.1f}" text-anchor="end">{t:{form}}</text>')
    for v, s in ((0, "0"), (.25, "1/4"), (.5, "1/2"), (.75, "3/4"), (1, "1")):
        add(f'<text class="sub" x="{X(v):.1f}" y="441" text-anchor="middle">{s}</text>')
    add(f'<text class="sub" x="{X(.5):.1f}" y="464" text-anchor="middle">weight v</text>')

    def curve(ys, style, extra=""):
        pts = "L".join(f"{X(v):.1f} {Y(y):.1f}" for v, y in zip(VS, ys))
        add(f'<path class="{style}" fill="none" stroke-width="2"{extra} d="M{pts}"/>')
    return X, Y, curve


X, Y, curve = panel(60, 3, 6, (3, 3.5, 4, 4.5, 5, 5.5), ".1f", "All bounds")
curve(arith, "up")
curve(weigh, "up", ' stroke-dasharray="7 4"')
curve(geom, "lo")
curve(nest, "main", ' stroke-width="3"')
add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="2 4" d="M60 {Y(base):.1f}h330"/>')
for v0, y, style, s in ((.5, 5.02, "upf", "A(L_v, L_1\u2212v) solid"), (.5, 4.82, "upf", "L(A_v, A_1\u2212v) dashed"),
                        (.5, 4.27, "mainf", "L(L_v, L_1\u2212v)"),
                        (.5, 3.40, "lof", "G(L_v, L_1\u2212v)")):
    add(f'<text class="{style}" x="{X(v0):.1f}" y="{Y(y):.1f}" text-anchor="middle">{s}</text>')
X, Y, curve = panel(500, 0, .03, (0, .005, .01, .015, .02, .025), ".3f", "Enlarged: L(L_v, L_1\u2212v) \u2212 L(a,b)")
add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="2 4" d="M500 {Y(0):.1f}h330"/>')
curve([n - base for n in nest], "main", ' stroke-width="3"')
g = nest[50] - base
add(f'<circle class="mainf" cx="{X(.25):.1f}" cy="{Y(g):.1f}" r="5"/>')
add(f'<text class="ink" x="{X(.25) + 12:.1f}" y="{Y(g) + 2:.1f}">0.01733 at v = 1/4</text>')
for v in (0, .5, 1):
    add(f'<circle class="mainf" cx="{X(v):.1f}" cy="{Y(0):.1f}" r="4"/>')
add(f'<text class="sub" x="{X(.5):.1f}" y="{Y(.004):.1f}" text-anchor="middle">equal</text>')
add("</svg>")
print("\n".join(out).replace(' stroke-width="2" stroke-width="3"', ' stroke-width="3"'))
