"""Draws picture.svg: the conjectured constants, the examples and the upper bound for n = 1, ..., 40.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import sqrt

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The conjectured constants stay below 3, and the true ones grow like the square root of n</title>
<desc id="d">Top: the numbers 1/2, 3/8, 15/32 and 69/128 as four bars in a row with the total 1.8828. The conjecture allows only 1.8546.
Bottom: n from 1 to 40. The conjectured constants rise from 1.25 to 2.78 and stay below 3. The values reached by examples are above them
for every n from 3 on. They rise in steps from 1.88 at n = 3 to 4.47 at n = 39. The upper bound is the square root of n + 1.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc;fill:none}.axis{stroke:#666;stroke-width:1.5;fill:none}
.up{stroke:#8a8a8a;stroke-width:2;fill:none}.p{stroke:#257de0;stroke-width:2.4;fill:none}.pf{fill:#257de0}.pt{fill:#1d62b0}
.b1{fill:#257de0}.b2{fill:#6ba8ec}.on{fill:#fff}.q{stroke:#c2570c;stroke-width:2.2;fill:none}.qf{fill:#c2570c}.qt{fill:#b14f0a}.band{fill:#257de0;opacity:.09}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.up{stroke:#8f8f8f}.p{stroke:#4a9bf0}.pf{fill:#4a9bf0}.pt{fill:#7db7f5}.b1{fill:#2f7fd6}.b2{fill:#1f5a9c}.q{stroke:#ea7a2f}.qf{fill:#ea7a2f}.qt{fill:#f0955a}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD = ' font-size="16" font-weight="600"'
MID = ' text-anchor="middle"'
text(40, 34, "n = 3: the sizes of the first four coefficients of \u03c6 = (2 \u2212 3z + 4z\u00b2)/(4 \u2212 3z + 2z\u00b2)", "ink", BOLD)
x0, W = 40, 360
x = x0
for i, (name, v) in enumerate([("1/2", 1 / 2), ("3/8", 3 / 8), ("15/32", 15 / 32), ("69/128", 69 / 128)]):
    add(f'<rect class="b{1 + i % 2}" x="{x:.1f}" y="66" width="{W * v:.1f}" height="38"/>')
    x += W * v
    text(x - W * v / 2, 91, name, "on" if i % 2 == 0 else "ink", MID)
add(f'<path class="q" d="M{x0 + W * 1.85460:.1f} 56V114"/>')
text(x0 + W * 1.85460 - 8, 132, "conjectured limit 1.8546", "qt", ' text-anchor="end" font-weight="600"')
text(x + 10, 91, "241/128 = 1.8828", "pt", ' font-weight="600"')
add('<path class="rule" d="M40 156H860"/>')
text(40, 186, "The best constant U_n lies in the shaded region, for every n \u2265 3".replace("U_n", "U\u2099"), "ink", BOLD)


def u(n, t):
    return 1 + 2 * t - t**n - t**(n + 1)


def cn(n):
    a, b = 0.0, 1.0
    for _ in range(60):
        m = (a + b) / 2
        a, b = (m, b) if 2 - n * m**(n - 1) - (n + 1) * m**n > 0 else (a, m)
    return u(n, a)


phi = []
for k in range(41):
    phi.append(((2, -3, 4)[k] if k < 3 else 0) / 4 + (3 * phi[k - 1] / 4 if k else 0) - (phi[k - 2] / 2 if k > 1 else 0))


def low(n):
    """n = 1, 2: the proved values of the paper; n >= 3: the best of the examples of the page"""
    if n < 3:
        return cn(n)
    return max([sum(abs(c) for c in phi[:n + 1])] + [sqrt(L / 2) for L in (16, 20, 26, 32, 40) if L <= n + 1])


def at(n, v):
    return 80 + 16 * n, 590 - 72 * (v - 1)


for v in range(1, 7):
    X, Y = at(0, v)
    add(f'<path class="{"axis" if v == 1 else "rule"}" d="M{X} {Y}H{at(40.5, 1)[0]:.0f}"/>')
    text(X - 10, Y + 5, str(v), "sub", ' text-anchor="end"')
for n in (1, 3, 10, 20, 30, 40):
    text(at(n, 1)[0], 610, str(n), "sub", MID)
text(at(20, 1)[0], 630, "n", "sub", MID)
N = range(1, 41)
P = lambda f, r: "L".join(f"{at(n, f(n))[0]:.0f} {at(n, f(n))[1]:.1f}" for n in r)
top = lambda n: sqrt(n + 1)
add(f'<path class="band" d="M{P(low, range(3, 41))}L{P(top, range(40, 2, -1))}Z"/>')
add(f'<path class="up" d="M{P(top, N)}"/><path class="p" d="M{P(low, N)}"/><path class="q" d="M{P(cn, N)}"/>')
for n in N:
    add('<circle class="pf" cx="%.0f" cy="%.1f" r="2.8"/><circle class="qf" cx="%.0f" cy="%.1f" r="2.8"/>' % (*at(n, low(n)), *at(n, cn(n))))
X = at(40.7, 1)[0]
text(X, at(40, top(40))[1] + 4, "\u221a(n + 1)", "sub")
text(X, at(40, low(40))[1] + 4, "examples", "pt", ' font-weight="600"')
text(X, at(40, cn(40))[1] + 4, "conjecture", "qt", ' font-weight="600"')
add("</svg>")
print("\n".join(out))
