"""Draws picture.svg: the zeros of S_12 and L_12 for f = exp(p z^11 + q z^12), sigma = 1, w = 1.7, d = 0.001 (Section 1 of check.py).
Standard Python only. Run: python3 picture.py > picture.svg"""
import cmath
import math
from fractions import Fraction as F
from math import factorial

n, w, d = 12, F(17, 10), F(1, 1000)
u, v = -1 / w**(n - 1), -1 / (w + d)**(n - 1)
q = (v - u) / d
p = u - q * w
a = [F(0)] * 65
for s in range(6):
    for t in range(s + 1):
        a[s * (n - 1) + t] += p**(s - t) * q**t / (factorial(s - t) * factorial(t)) if s * (n - 1) + t < 65 else 0
S = a[:13]
L = [sum(a[j + 13 * k] for k in range(5)) for j in range(13)]


def ev(c, z):
    r = 0
    for x in reversed(c):
        r = r * z + x
    return r


def zeros(c):
    """all zeros, method of Aberth"""
    c = [float(x) for x in c]
    dc = [j * x for j, x in enumerate(c)][1:]
    z = [cmath.rect(1.4, 2 * math.pi * (k + 0.3) / 12) for k in range(12)]
    for _ in range(300):
        for i in range(12):
            f, h = ev(c, z[i]), ev(dc, z[i])
            if f:
                z[i] -= 1 / (h / f - sum(1 / (z[i] - z[j]) for j in range(12) if j != i))
    return z


zs = [z for z in zeros(S) if abs(z - 1.7) > .05] + [1.7 + 0j, 1.701 + 0j]      # the two close zeros are known exactly
zl = zeros(L)
pair = [z for z in zl if abs(z - 1.7) < .05]
assert len(zs) == 12 and len(pair) == 2 and all(abs(ev([float(x) for x in L], z)) < 1e-12 for z in zl)
out = []
add = out.append
add(f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 480" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two close zeros of the Taylor section, and what the interpolant does there</title>
<desc id="d">Left: the twelve zeros of the Taylor section S and of the interpolant L in the disc of radius 2. Ten of them agree at this
scale. Right: a strip of width 0.014 round 1.7. S has the zeros 1.7 and 1.701. The two zeros of L are at
{pair[0].real:.4f} plus and minus {abs(pair[0].imag):.4f} i, far outside the small circles of radius 0.0005 round the zeros of S.</desc>
<style>
.bg{{fill:#fff}}.ink{{fill:#191919}}.sub{{fill:#666}}.rule{{stroke:#dcdcdc;fill:none}}.axis{{stroke:#8a8a8a;stroke-width:1.5;fill:none}}
.p{{fill:#257de0}}.q{{fill:none;stroke:#c2570c;stroke-width:2.5}}.c{{fill:none;stroke:#257de0;stroke-width:1.5}}
@media (prefers-color-scheme:dark){{.bg{{fill:#191919}}.ink{{fill:#efefef}}.sub{{fill:#a5a5a5}}.rule{{stroke:#383838}}.axis{{stroke:#7a7a7a}}
.p{{fill:#4a9bf0}}.q{{stroke:#ea7a2f}}.c{{stroke:#4a9bf0}}}}
</style>
<rect class="bg" width="900" height="480"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.1f}" y="{y:.1f}"{extra}>{s}</text>')


BOLD, MID = ' font-size="16" font-weight="600"', ' text-anchor="middle"'
text(40, 32, "All zeros in the disc |z| &lt; 2", "ink", BOLD)
text(500, 32, "Enlarged 400 times, round z = 1.7", "ink", BOLD)
X, Y, U = 215, 235, 80                                                       # left: centre and unit
add(f'<circle class="axis" cx="{X}" cy="{Y}" r="{2 * U}"/><path class="rule" d="M{X - 175} {Y}H{X + 175}M{X} {Y - 175}V{Y + 175}"/>')
add(f'<circle class="axis" cx="{X}" cy="{Y}" r="{U}" stroke-dasharray="4 4"/>')
text(X, Y + U - 32, "nodes on", "sub", MID)
text(X, Y + U - 14, "|z| = 1", "sub", MID)
text(X, Y + 192, "|z| = 2", "sub", MID)
for z in zs:
    add(f'<circle class="p" cx="{X + U * z.real:.1f}" cy="{Y - U * z.imag:.1f}" r="4"/>')
for z in zl:
    add(f'<circle class="q" cx="{X + U * z.real:.1f}" cy="{Y - U * z.imag:.1f}" r="8"/>')
A, B, V = 660, 235, 32000                                                    # right: z = 1.7005 at (A, B)
add(f'<rect class="axis" x="500" y="50" width="320" height="370"/><path class="rule" d="M500 {B}H820"/>')
for t in (1.696, 1.698, 1.700, 1.702, 1.704):
    x = A + V * (t - 1.7005)
    add(f'<path class="axis" d="M{x:.1f} 420v6"/>')
    text(x, 442, f"{t:.3f}", "sub", MID)
for z in zs[-2:]:
    x = A + V * (z.real - 1.7005)
    add(f'<circle class="c" cx="{x:.1f}" cy="{B}" r="{V * .0005:.1f}"/><circle class="p" cx="{x:.1f}" cy="{B}" r="4.5"/>')
for z in pair:
    x, y = A + V * (z.real - 1.7005), B - V * z.imag
    add(f'<circle class="q" cx="{x:.1f}" cy="{y:.1f}" r="8"/>')
    text(x + 18, y + 5, f"{z.real:.4f} {'+' if z.imag > 0 else chr(8722)} {abs(z.imag):.4f} i", "sub")
text(A, B + 42, "zeros 1.700 and 1.701,", "sub", MID)
text(A, B + 62, "circles of radius 0.0005", "sub", MID)
add('<circle class="p" cx="50" cy="461" r="4.5"/><circle class="q" cx="290" cy="461" r="8"/>')
text(64, 466, "zeros of the Taylor section S")
text(306, 466, "zeros of the interpolant L")
add('</svg>')
print("\n".join(out))
