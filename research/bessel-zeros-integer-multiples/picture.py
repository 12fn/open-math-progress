"""Draws picture.svg: twice the first zero and the third zero of J_nu, as functions of nu.
Standard Python only. Run: python3 picture.py > picture.svg"""


def f(nu, z):
    """J_nu(z) without a positive factor, by its power series."""
    s = t = 1.0
    for k in range(1, 90):
        t *= -z * z / 4 / (k * (nu + k))
        s += t
    return s


def zero(nu, k):
    """The k-th positive zero. Zeros are at least pi apart, and the first is above nu."""
    z, s = nu, 1
    while k:
        z += 1
        t = 1 if f(nu, z) > 0 else -1
        k -= s != t
        s = t
    a, b = z - 1, z
    for _ in range(45):
        m = (a + b) / 2
        a, b = (a, m) if (f(nu, m) > 0) == (s > 0) else (m, b)
    return a


X = lambda n: 80 + (n - 1) / 4 * 560
Y = lambda r: 390 - (r - 6) / 12 * 300
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 770 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Twice the first zero and the third zero of the Bessel function</title>
<desc id="d">At order 1 twice the first zero is 7.66, below the third zero 10.17. At order 5 it is
17.54, above the third zero 15.70. The two curves cross at order 3.23837 and height 13.34.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#c2c2c2}.ref{stroke:#666}
.s1{stroke:#257de0}.s2{stroke:#f47230}.dot{fill:#191919;stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#474747}.ref{stroke:#9c9c9c}.s1{stroke:#338ced}.s2{stroke:#e76624}.dot{fill:#efefef;stroke:#191919}}
</style>
<rect class="bg" width="770" height="470"/>
<text class="ink" x="80" y="28" font-size="16" font-weight="600">Twice the first zero overtakes the third zero</text>
<text class="sub" x="80" y="49">Zeros of the Bessel function of order \u03bd. At the crossing, \u03b8 and 2\u03b8 are both zeros.</text>''')
for r in range(6, 19, 2):
    add(f'<path class="grid" d="M80 {Y(r):.1f}H640"/>')
    add(f'<text class="sub" x="70" y="{Y(r) + 5:.1f}" text-anchor="end">{r}</text>')
for n in range(1, 6):
    add(f'<text class="sub" x="{X(n):.1f}" y="411" text-anchor="middle">{n}</text>')
add('<text class="sub" x="360" y="440" text-anchor="middle">order \u03bd</text>')
NU, TH = 3.23836928, 6.67091543
add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="6 4" d="M{X(NU):.1f} {Y(2 * TH):.1f}V390"/>')
grid = [1 + j / 20 for j in range(81)]
for cls, h in (("s2", lambda n: zero(n, 3)), ("s1", lambda n: 2 * zero(n, 1))):
    pts = [f"{X(n):.1f} {Y(h(n)):.1f}" for n in grid]
    add(f'<path class="{cls}" fill="none" stroke-width="2" stroke-linejoin="round" d="M{"L".join(pts)}"/>')
add(f'<text class="ink" x="648" y="{Y(2 * zero(5, 1)) + 5:.1f}">2 \u00d7 first zero</text>')
add(f'<text class="ink" x="648" y="{Y(zero(5, 3)) + 5:.1f}">third zero</text>')
add(f'<circle class="dot" stroke-width="2" cx="{X(NU):.1f}" cy="{Y(2 * TH):.1f}" r="5.5"/>')
add(f'<text class="ink" x="{X(NU) + 12:.1f}" y="{Y(2 * TH) + 52:.1f}">\u03bd = 3.23837, \u03b8 = 6.67092, 2\u03b8 = 13.34183</text>')
add("</svg>")
print("\n".join(out))
