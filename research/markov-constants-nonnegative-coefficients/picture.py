"""Draws picture.svg: the quotient |P'|^2/|P|^2 for P = x^m, once with s = 3/2 and once with s = 1/2.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import exp, lgamma

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 372" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Which power of x has the largest quotient?</title>
<desc id="d">Two charts of the value for x to the power m, for m from 1 to 10, as a share of the largest value. Left, s = 3/2 and
alpha = -0.6: the values fall and then rise, so the largest one is at an end, here at m = 1. Right, s = 1/2 and alpha = 4: the
values rise from m = 1 to m = 2 and then fall, so the largest one is at m = 2, which is not an end when n is at least 3.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.axis{stroke:#bdbdbd}.p{fill:#257de0}.q{fill:#c2570c}
.lp{stroke:#257de0;stroke-width:2}.lq{stroke:#c2570c;stroke-width:2}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.axis{stroke:#5a5a5a}
.p{fill:#4a9bf0}.q{fill:#ea7a2f}.lp{stroke:#4a9bf0}.lq{stroke:#ea7a2f}}
</style>
<rect class="bg" width="900" height="372"/>''')
BASE, TOP = 290, 100


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}" text-anchor="middle"{extra}>{s}</text>')


def panel(cx, s, al, title, line1, line2):
    v = [m * m * exp(lgamma((al + 2 * m - 1) / s) - lgamma((al + 2 * m + 1) / s)) for m in range(1, 11)]
    big = max(v)
    text(cx, 32, title, "ink", ' font-size="16" font-weight="600"')
    text(cx, 54, line1, "sub")
    add(f'<path class="axis" d="M{cx - 190} {BASE}H{cx + 190}"/>')
    for i, w in enumerate(v):
        x, y = cx - 171 + 38 * i, BASE - (BASE - TOP) * w / big
        k = "q" if w == big else "p"
        add(f'<path class="l{k}" d="M{x} {BASE}V{y:.1f}"/><circle class="{k}" cx="{x}" cy="{y:.1f}" r="5"/>')
        text(x, BASE + 20, i + 1, "sub")
        if w == big:
            text(x, y - 13, "largest")
    text(cx, BASE + 42, "power m in P = x\u1d50", "sub")
    text(cx, BASE + 68, line2)


panel(235, 1.5, -0.6, "s = 3/2, \u03b1 = \u22120.6", "value of \u2016P\u2032\u2016\u00b2 / \u2016P\u2016\u00b2, scaled to the largest",
      "s \u2265 1: down, then up. An end is the largest.")
panel(665, 0.5, 4, "s = 1/2, \u03b1 = 4", "value of \u2016P\u2032\u2016\u00b2 / \u2016P\u2016\u00b2, scaled to the largest",
      "s &lt; 1: a hump is possible. Here x\u00b2 is the best.")
add("</svg>")
print("\n".join(out))
