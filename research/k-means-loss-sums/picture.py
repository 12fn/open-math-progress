"""Draws picture.svg: the example with three values, and the ratio for the family p, 1-2p, p.
Standard Python only. Run: python3 picture.py > picture.svg"""

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two points serve the sum better than the conjecture allows</title>
<desc id="d">Top left: the law of X has the chances 1/6, 4/6, 1/6 at -1, 0, 1. The best two points are -0.2 and 1, and the loss is 2/15.
Top right: the law of X+Y has the chances 1/36, 8/36, 18/36, 8/36, 1/36 at -2 to 2. The best two points are -10/27 and 10/9, and the loss is
62/243 = 0.2551, less than 4/15 = 0.2667. Bottom: the ratio D(X+Y)/(D(X)+D(Y)) when both variables take -1, 0, 1 with chances p, 1-2p, p.
The ratio starts at 1, has its smallest value 0.953 near p = 0.138, and is above 1 for p larger than about 0.227.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.p{fill:#257de0}.q{fill:#c2570c}.lp{stroke:#257de0}.c{fill:none;stroke-width:2.5}
.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}.cut{stroke:#666;stroke-dasharray:4 4}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.lp{stroke:#4a9bf0}
.rule{stroke:#383838}.axis{stroke:#a5a5a5}.cut{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD, MID, END = ' font-size="16" font-weight="600"', ' text-anchor="middle"', ' text-anchor="end"'


def law(x0, points, total, centres, cut, head, sub):
    """bars for a law; the triangles are the best two points"""
    X = lambda t: x0 + 62 * t
    text(x0 - 170, 32, head, "ink", BOLD)
    text(x0 - 170, 54, sub, "sub")
    for t, w in points.items():
        g = 200 * w / total
        add(f'<rect class="p" x="{X(t) - 17}" y="{235 - g:.1f}" width="34" height="{g:.1f}"/>')
        text(X(t), 228 - g, f"{w}/{total}", "ink", MID)
        text(X(t), 280, str(t).replace("-", "\u2212"), "sub", MID)
    add(f'<path class="axis" d="M{X(-2.7):.0f} 235H{X(2.7):.0f}"/>')
    add(f'<path class="cut" d="M{X(cut):.0f} 90V262"/>')
    for c in centres:
        add(f'<path class="q" d="M{X(c):.1f} 238l-8 16h16z"/>')


law(210, {-1: 1, 0: 4, 1: 1}, 6, (-.2, 1), .5, "X (and Y): loss 2/15", "the sum of the two losses is 4/15 = 0.2667")
law(660, {-2: 1, -1: 8, 0: 18, 1: 8, 2: 1}, 36, (-10 / 27, 10 / 9), .5, "X + Y: loss 62/243", "62/243 = 0.2551 is less than 0.2667")
text(40, 306, "Triangles: the best two points. Dashed line: every value is served by the point on its side.", "sub")
add('<path class="rule" d="M40 326H860"/>')
text(40, 356, "D(X+Y) divided by D(X) + D(Y), when \u22121, 0, 1 have the chances p, 1 \u2212 2p, p", "ink", BOLD)


def D2(w):
    """2-variance of the weights w at 0, 1, 2, ... with sum 1"""
    def loss(i, j):
        s = sum(w[i:j])
        m = sum(t * w[t] for t in range(i, j))
        return sum(t * t * w[t] for t in range(i, j)) - m * m / s
    return min(loss(0, i) + loss(i, len(w)) for i in range(1, len(w)))


def ratio(p):
    q = 1 - 2 * p
    return D2([p * p, 2 * p * q, q * q + 2 * p * p, 2 * p * q, p * p]) / (2 * D2([p, q, p]))


X = lambda p: 110 + 2000 * p
Y = lambda r: 395 - 1100 * (r - 1)
for r in (.95, 1, 1.05):
    add(f'<path class="{"axis" if r == 1 else "rule"}" d="M110 {Y(r) + 60:.0f}H810"/>')
    text(100, Y(r) + 65, f"{r:.2f}", "sub", END)
pts = [(i / 1000, ratio(i / 1000)) for i in range(1, 301)]
pts = [(p, r) for p, r in pts if r <= 1.06]
add('<path class="c lp" d="M' + "L".join(f"{X(p):.1f} {Y(r) + 60:.1f}" for p, r in pts) + '"/>')
for i in range(8):
    text(X(i / 20), 570, f"{i / 20:.2f}", "sub", MID)
text(836, 570, "p", "sub")
add(f'<circle class="q" cx="{X(1 / 6):.1f}" cy="{Y(ratio(1 / 6)) + 60:.1f}" r="6"/>')
text(X(1 / 6) + 6, Y(ratio(1 / 6)) + 60 + 30, "p = 1/6, the example above", "ink", MID)
text(820, 452, "conjecture:", "ink")
text(820, 470, "not below", "ink")
text(40, 612, "The curve is below 1 for p up to about 0.226, so the conjecture fails there.", "sub")
add("</svg>")
print("\n".join(out))
