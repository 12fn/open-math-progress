"""Draws picture.svg: kappa^2 (x/z - 1) at the smallest positive node, for n = 2 to 14.
Standard Python only. Run: python3 picture.py > picture.svg"""
import math

C = math.pi ** 2 / 12
LOW, TOP, N = 0.80, 0.98, 14


def value(n):
    """kappa^2 (x/z - 1) for the smallest positive node x of n nodes."""
    def leg(x):
        a, b = 1.0, x
        for k in range(2, n + 1):
            a, b = b, ((2 * k - 1) * x * b - (k - 1) * a) / k
        return b, n * (x * b - a) / (x * x - 1)
    i = n // 2
    x = math.cos(math.pi * (i - .25) / (n + .5))
    for _ in range(6):
        p, d = leg(x)
        x -= p / d
    w = 2 / ((1 - x * x) * leg(x)[1] ** 2)
    z = w / 2 if n % 2 == 0 else (2 / leg(0.0)[1] ** 2 + w) / 2
    return (n + .5) ** 2 * (x / z - 1)


X = lambda n: 80 + (n - 1) / (N - 1) * 600
Y = lambda r: 390 - (r - LOW) / (TOP - LOW) * 300
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The conjectured bound and the true values, for 2 to 14 nodes</title>
<desc id="d">The conjecture says that all points lie below the dashed line at 0.8225. All points lie
above it. For two nodes the value is 0.9669, and the values fall towards the line.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#c2c2c2}.ref{stroke:#666}
.s1{stroke:#257de0}.f1{fill:#257de0}.dot{stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#474747}.ref{stroke:#9c9c9c}.s1{stroke:#338ced}.f1{fill:#338ced}.dot{stroke:#191919}}
</style>
<rect class="bg" width="740" height="470"/>
<text class="ink" x="80" y="28" font-size="16" font-weight="600">Every point should lie below the dashed line. None does.</text>
<text class="sub" x="80" y="49">Relative distance x/z \u2212 1 at the smallest positive node, times (n + 1/2)\u00b2</text>''')
for j in range(5):
    r = 0.80 + 0.04 * j
    add(f'<path class="grid" d="M80 {Y(r):.1f}H680"/>')
    add(f'<text class="sub" x="70" y="{Y(r) + 5:.1f}" text-anchor="end">{r:.2f}</text>')
for n in range(2, N + 1):
    add(f'<text class="sub" x="{X(n):.1f}" y="411" text-anchor="middle">{n}</text>')
add('<text class="sub" x="380" y="440" text-anchor="middle">n = number of nodes</text>')
add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="6 4" d="M80 {Y(C):.1f}H680"/>')
add(f'<text class="ink" x="88" y="{Y(C) + 20:.1f}">conjectured upper bound: \u03c0\u00b2/12 = 0.8225</text>')
for n in range(2, N + 1):
    add(f'<circle class="f1 dot" stroke-width="2" cx="{X(n):.1f}" cy="{Y(value(n)):.1f}" r="4.5"/>')
for n in (2, 3, 4):
    add(f'<text class="ink" x="{X(n) + 11:.1f}" y="{Y(value(n)) + 5:.1f}">n = {n}: {value(n):.4f}</text>')
add("</svg>")
print("\n".join(out))
