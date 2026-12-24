"""Draws picture.svg: the matrix for n = 6, and where its Perron root lies between the two bounds.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import log, sqrt


def loss(x, n):
    """(1 + a - root) / (s^2/a) with a = (n-1)c: the harmonic bound has the value 1"""
    c, s = (x + 1 / x) / 2, (x - 1 / x) / 2
    lo, hi = (n - 1) * c, n * c                     # solve m (n c - m) = c s T(s/m) for m = root - 1 + c
    for _ in range(100):
        m = (lo + hi) / 2
        a, b = (1 + s / m) ** n, (1 - s / m) ** n
        if m * (n * c - m) > c * s * (a - b) / (a + b):
            lo = m
        else:
            hi = m
    return (n * c - lo) * (n - 1) * c / s ** 2


def geometric(x, n):
    c, s = (x + 1 / x) / 2, (x - 1 / x) / 2
    a = (n - 1) * c
    return a / (a + sqrt(a * a - s * s))


XS = [1.05 * (100 / 1.05) ** (i / 120) for i in range(121)]
assert all(geometric(x, n) < loss(x, n) < 1 for n in (4, 6, 12) for x in XS)
assert abs(loss(2, 4) - (4.75 - 4.644739240) / .15) < 1e-6

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 480" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The layer-cake matrix of order 6, and its Perron root between the two bounds</title>
<desc id="d">Left: a table with six rows and six columns. The diagonal has ones. Above it diagonals with x
and with 1/x alternate, below it the reciprocals. Right: the distance of the Perron root from the ceiling
1 + (n-1)c, as a share of the distance of the harmonic bound, for x from 1 to 100 and n = 4, 6, 12.
The harmonic bound is the line 1, the geometric bounds lie at about one half. All three curves stay between them:
n = 4 falls from 0.75 to 0.63, n = 6 from 0.83 to 0.66, n = 12 from 0.92 to 0.70.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#dcdcdc}.ref{stroke:#191919}
.cx{fill:#257de0}.cy{fill:#f3d9c6}.cd{fill:#ececec}.tx{fill:#fff}.ty{fill:#191919}
.l4{stroke:#257de0}.t4{fill:#257de0}.l6{stroke:#c2570c}.t6{fill:#b04e0a}.l12{stroke:#23875a}.t12{fill:#1f7a51}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}
.grid{stroke:#383838}.ref{stroke:#efefef}.cx{fill:#2f7fd6}.cy{fill:#5a4030}.cd{fill:#333}.ty{fill:#efefef}
.l4{stroke:#4a9bf0}.t4{fill:#4a9bf0}.l6{stroke:#ea7a2f}.t6{fill:#ea7a2f}.l12{stroke:#46b883}.t12{fill:#46b883}}
</style>
<rect class="bg" width="900" height="480"/>
<text class="ink" x="40" y="30" font-size="16" font-weight="600">The layer-cake matrix, and its Perron root between the two bounds</text>
<text class="ink" x="40" y="72" font-weight="600">The matrix for n = 6</text>
<text class="ink" x="452" y="72" font-weight="600">Gap below the ceiling 1 + (n \u2212 1)c</text>
<text class="sub" x="452" y="91">gap of the harmonic bound = 1</text>''')
for i in range(6):
    for j in range(6):
        kind = "d" if i == j else "x" if ((j - i) % 2 == 1) == (j > i) else "y"
        x, y = 40 + 53 * j, 100 + 53 * i
        add(f'<rect class="c{kind}" x="{x}" y="{y}" width="50" height="50" rx="4"/>')
        add(f'<text class="{"tx" if kind == "x" else "ty"}" x="{x + 25}" y="{y + 31}" text-anchor="middle" font-size="17">'
            f'{dict(d="1", x="x", y="1/x")[kind]}</text>')
add('<text class="sub" x="40" y="441">Row i, column j: how many times better is i than j?</text>')

X0, W, TOP, BOT = 452, 370, 110, 420
X = lambda x: X0 + W * log(x) / log(100)
Y = lambda y: BOT - (y - .4) / .7 * (BOT - TOP)
for t in (.4, .5, .6, .7, .8, .9, 1):
    add(f'<path class="grid" d="M{X0} {Y(t):.1f}h{W}"/>')
    add(f'<text class="sub" x="{X0 - 8}" y="{Y(t) + 5:.1f}" text-anchor="end">{t:.1f}</text>')
for t in (1, 2, 5, 10, 20, 50, 100):
    add(f'<text class="sub" x="{X(t):.1f}" y="{BOT + 20}" text-anchor="middle">{t}</text>')
add(f'<text class="sub" x="{X0 + W / 2}" y="{BOT + 42}" text-anchor="middle">largest entry x (logarithmic scale)</text>')
add(f'<path class="ref" stroke-width="2" d="M{X0} {Y(1):.1f}h{W}"/>')
add(f'<text class="ink" x="{X0 + W}" y="{Y(1) - 8:.1f}" text-anchor="end">harmonic bound (root is larger)</text>')
for n in (4, 6, 12):
    for f, extra in ((geometric, ' stroke-width="1.5" stroke-dasharray="4 4"'), (loss, ' stroke-width="3"')):
        pts = "L".join(f"{X(x):.1f} {Y(f(x, n)):.1f}" for x in XS)
        add(f'<path class="l{n}" fill="none"{extra} d="M{pts}"/>')
    add(f'<text class="t{n}" x="{X0 + W + 8}" y="{Y(loss(100, n)) + (9 if n == 4 else 5 if n == 6 else 0):.1f}">n = {n}</text>')
add(f'<text class="ink" x="{X0 + W}" y="{Y(.5) + 20:.1f}" text-anchor="end">geometric bounds, dashed (root is smaller)</text>')
add("</svg>")
print("\n".join(out))
