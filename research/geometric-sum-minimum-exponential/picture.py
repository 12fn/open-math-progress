"""Draws picture.svg: a wobble near 0, without and with the random sum. Standard Python only.
Run: python3 picture.py > picture.svg   (needs check.py in the same folder)"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

EPS = .1
solution = check.wobble(EPS)
left = check.survival_min_only


def right(y):
    return 1 - check.value(solution, y)


out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">A wobble in the law is possible without the random sum and impossible with it</title>
<desc id="d">Two panels show the probability that a part lives longer than x, for x from 0 to 5. The thin line is the exponential law.
Left: X has the law of 2 min(X1, X2). A wobbling curve around the exponential one falls everywhere and is a true law.
Right: half of a geometric sum has the law of 2 min(X1, X2). The curve that starts with the same size of wobble rises between about 1.7 and 2.3
and is negative from about 3.6 to the right edge. So it is not a probability.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.e{fill:none;stroke:#8a8a8a;stroke-width:2}.p{fill:none;stroke:#257de0;stroke-width:3}.q{fill:none;stroke:#c2570c;stroke-width:3}
.pt{fill:#257de0}.qt{fill:#c2570c}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.e{stroke:#8a8a8a}.p{stroke:#4a9bf0}.q{stroke:#ea7a2f}.pt{fill:#4a9bf0}.qt{fill:#ea7a2f}}
</style>
<rect class="bg" width="900" height="470"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


def panel(x0, f, cls):
    def at(x, v):
        return x0 + 72 * x, 380 - 270 * v
    for v in (0, .25, .5, .75, 1):
        y = at(0, v)[1]
        add(f'<path class="{"axis" if v == 0 else "rule"}" d="M{x0} {y:.1f}H{x0 + 360}"/>')
        text(x0 - 8, y + 5, f"{v:g}", "sub", ' text-anchor="end"')
    for x in range(6):
        text(at(x, 0)[0], 430, x, "sub", ' text-anchor="middle"')
    for g, c in ((lambda x: math.exp(-x), "e"), (f, cls)):
        points = [at(i / 50, g(i / 50)) for i in range(251)]
        add(f'<path class="{c}" d="M' + "L".join(f"{x:.1f} {y:.1f}" for x, y in points) + '"/>')
    return at


BOLD = ' font-size="16" font-weight="600"'
text(50, 32, "Without the sum: a wobble is allowed", "ink", BOLD)
text(50, 54, "X has the law of 2 \u00b7 min(X\u2081, X\u2082)", "sub")
text(500, 32, "With the random sum: it is not", "ink", BOLD)
text(500, 54, "\u00bd \u00b7 (random sum) has the law of 2 \u00b7 min(X\u2081, X\u2082)", "sub")
at = panel(50, left, "p")
text(at(1.75, .27)[0], at(1.75, .27)[1], "falls everywhere: a true law", "pt", ' font-weight="600"')
text(at(.72, .62)[0], at(.72, .62)[1], "exponential law (thin line)", "sub")
at = panel(500, right, "q")
text(at(2.05, .24)[0], at(2.05, .24)[1], "rises: impossible", "qt", ' font-weight="600"')
text(at(2.65, -.105)[0], at(2.65, -.105)[1], "below 0: impossible", "qt", ' font-weight="600"')
text(at(.72, .62)[0], at(.72, .62)[1], "exponential law (thin line)", "sub")
text(450, 458, "x, with P(X &gt; x) upwards; both wobbles have the size 0.1 near 0", "sub", ' text-anchor="middle"')
add("</svg>")
print("\n".join(out))
