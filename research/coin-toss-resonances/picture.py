"""Draws picture.svg: the rotation number W(e) for the coin with moments of inertia 2, 3, 5.
Standard Python only. Run: python3 picture.py > picture.svg"""
import math

a, b, c = 1 / 2, 1 / 3, 1 / 5
TOP, N = 7.0, 6000


def mean(f):
    return math.fsum(f(2 * math.pi * k / N) for k in range(N)) / N


def W(e):
    if e < b:
        q = lambda t: a * math.cos(t) ** 2 + b * math.sin(t) ** 2
        return mean(lambda t: q(t) / math.sqrt((q(t) - c) * (q(t) - e)))
    p = lambda t: b * math.cos(t) ** 2 + c * math.sin(t) ** 2
    return 1 + mean(lambda t: p(t) / math.sqrt((a - p(t)) * (e - p(t))))


def solve(level, lo, hi):
    """The one energy with W = level; W(lo) < level < W(hi)."""
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if W(mid) < level else (lo, mid)
    return lo


X = lambda e: 70 + (e - c) / (a - c) * 600
Y = lambda w: 390 - w / TOP * 320
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The rotation number W as a function of the energy e</title>
<desc id="d">For the coin with moments of inertia 2, 3, 5. If the tilt never crosses 90 degrees, W increases
from 2 to infinity. If the coin tumbles, W decreases from infinity to 2.24. The levels 5/2, 3 and 4
are met once by each branch.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#c2c2c2}.ref{stroke:#666}
.s1{stroke:#257de0}.s2{stroke:#f47230}.f1{fill:#257de0}.f2{fill:#f47230}.dot{stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#474747}.ref{stroke:#9c9c9c}.s1{stroke:#338ced}.s2{stroke:#e76624}.f1{fill:#338ced}
.f2{fill:#e76624}.dot{stroke:#191919}}
</style>
<rect class="bg" width="740" height="470"/>
<text class="ink" x="70" y="28" font-size="16" font-weight="600">Every value of W belongs to at most one energy on each side of b</text>
<text class="sub" x="70" y="49">Turns of the normal round the fixed axis per period, W(e), for the coin with moments 2, 3, 5</text>''')
add(f'<path class="grid" fill="none" d="M70 {Y(TOP):.1f}V390H670"/>')
add(f'<path class="grid" d="M{X(b):.1f} {Y(TOP):.1f}V390"/>')
for w in range(0, 8):
    add(f'<text class="sub" x="60" y="{Y(w) + 5:.1f}" text-anchor="end">{w}</text>')
for e, name, sub in ((c, "c = 1/5", "spin about the normal"), (b, "b = 1/3", "borderline"),
                     (a, "a = 1/2", "spin about a diameter")):
    anchor = "start" if e == c else "end" if e == a else "middle"
    add(f'<text class="ink" x="{X(e):.1f}" y="411" text-anchor="{anchor}">{name}</text>')
    add(f'<text class="sub" x="{X(e):.1f}" y="429" text-anchor="{anchor}">{sub}</text>')
add('<text class="sub" x="370" y="457" text-anchor="middle">energy e</text>')
for w in (2.5, 3, 4):
    add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="6 4" d="M70 {Y(w):.1f}H670"/>')
    add(f'<text class="sub" x="678" y="{Y(w) + 5:.1f}">{"5/2" if w == 2.5 else w}</text>')
for cls, end, far in (("s1", c, c), ("s2", a, a)):
    top = solve(TOP, far, b + (far - b) * 1e-5)
    pts = []
    for k in range(81):
        e = top + (end - top) * (k / 80) ** 2
        pts.append(f"{X(e):.1f} {Y(W(e)):.1f}")
    add(f'<path class="{cls}" fill="none" stroke-width="2" stroke-linejoin="round" '
        f'stroke-linecap="round" d="M{"L".join(pts)}"/>')
for w in (2.5, 3, 4):
    for cls, far in (("f1", c), ("f2", a)):
        e = solve(w, far, b + (far - b) * 1e-5)
        add(f'<circle class="{cls} dot" stroke-width="2" cx="{X(e):.1f}" cy="{Y(w):.1f}" r="5.5"/>')
for cls, x, t1, t2 in (("s1", 100, "the tilt never crosses 90°", "W increases, from 2"),
                       ("s2", 420, "the coin tumbles: it crosses 90°", "W decreases, to 2.24")):
    add(f'<path class="{cls}" stroke-width="2" d="M{x} 105h24"/>')
    add(f'<text class="ink" x="{x + 32}" y="110">{t1}</text>')
    add(f'<text class="sub" x="{x + 32}" y="129">{t2}</text>')
add("</svg>")
print("\n".join(out))
