"""Draws picture.svg: the roots of P_b - P_a in the complex plane for f = x^12, a = 1, b = 10.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import comb

A, B, N = 1, 10, 12


def value(z, r):
    return sum(comb(N, k) * (B ** (N - k) * (z - B) ** k - A ** (N - k) * (z - A) ** k)
               for k in range(r + 1)) / (comb(N, r) * (B ** (N - r) - A ** (N - r)))


def roots(r):
    """Durand-Kerner"""
    z = [8 + 4 * (0.6 + 0.8j) ** (k + 0.3) for k in range(r)]
    for _ in range(500):
        for i in range(r):
            q = value(z[i], r)
            for j in range(r):
                if j != i:
                    q /= z[i] - z[j]
            z[i] -= q
    assert all(abs(value(w, r)) < 1e-6 for w in z)
    return z


X = lambda x: 70 + 40 * x
Y = lambda y: 365 - 40 * y
seven, four = roots(7), roots(4)
assert sum(w.real > B for w in seven) == 2 and all(A < w.real < B for w in four)
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 690" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Where the two Taylor polynomials of x^12 at 1 and at 10 meet in the complex plane</title>
<desc id="d">A vertical strip between real part 1 and real part 10. For order 4 all four roots are in
the strip. For order 7 five roots are in the strip, and the pair 10.197 plus or minus 5.880 i is just to
the right of it.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#c2c2c2}.ref{stroke:#666}
.strip{fill:#257de0;fill-opacity:.09}.f1{fill:#257de0}.f2{fill:#d1481f}.ring{fill:none;stroke:#191919}
.dot{stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#474747}.ref{stroke:#9c9c9c}.strip{fill-opacity:.17}.f1{fill:#338ced}.f2{fill:#f0703f}
.ring{stroke:#efefef}.dot{stroke:#191919}}
</style>
<rect class="bg" width="740" height="690"/>
<text class="ink" x="70" y="28" font-size="16" font-weight="600">One pair leaves the strip</text>
<text class="sub" x="70" y="49">Complex points where the Taylor polynomials of x¹² at a = 1 and at b = 10 are equal</text>''')
add(f'<rect class="strip" x="{X(A)}" y="70" width="{X(B) - X(A)}" height="560"/>')
add(f'<path class="grid" d="M70 {Y(0)}H{X(12)}"/>')
for x, name in ((A, "a = 1"), (B, "b = 10")):
    add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="6 4" d="M{X(x)} 70V630"/>')
    add(f'<text class="ink" x="{X(x)}" y="650" text-anchor="middle">{name}</text>')
add('<text class="sub" x="310" y="674" text-anchor="middle">real part</text>')
for y in (-6, -4, -2, 0, 2, 4, 6):
    name = "0" if y == 0 else f"{abs(y)}i" if y > 0 else f"−{abs(y)}i"
    add(f'<text class="sub" x="60" y="{Y(y) + 5}" text-anchor="end">{name}</text>')
for w in four:
    add(f'<circle class="ring" stroke-width="2" cx="{X(w.real):.1f}" cy="{Y(w.imag):.1f}" r="5"/>')
for w in seven:
    f, r = ("f2", 7) if w.real > B else ("f1", 6)
    add(f'<circle class="{f} dot" stroke-width="2" cx="{X(w.real):.1f}" cy="{Y(w.imag):.1f}" r="{r}"/>')
top = max(seven, key=lambda w: w.imag)
for s in (1, -1):
    sign = "+" if s > 0 else "−"
    add(f'<text class="ink" x="{X(top.real) + 16:.1f}" y="{Y(s * top.imag) + 5:.1f}">'
        f'{top.real:.3f} {sign} {top.imag:.3f}i</text>')
add(f'<circle class="ring" stroke-width="2" cx="580" cy="{Y(0) - 40}" r="5"/>')
add(f'<text class="ink" x="594" y="{Y(0) - 35}">order 4: all inside</text>')
add(f'<circle class="f1" cx="580" cy="{Y(0) - 14}" r="6"/>')
add(f'<text class="ink" x="594" y="{Y(0) - 9}">order 7, inside</text>')
add(f'<circle class="f2" cx="580" cy="{Y(0) + 12}" r="7"/>')
add(f'<text class="ink" x="594" y="{Y(0) + 17}">order 7, outside</text>')
add("</svg>")
print("\n".join(out))
