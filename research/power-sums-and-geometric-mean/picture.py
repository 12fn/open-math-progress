"""Draws picture.svg: H_p divided by the geometric mean, as a function of p, for three triples.
Standard Python only. Run: python3 picture.py > picture.svg"""
import math

TRIPLES = (((1, 1, 60), "s1", "(1, 1, 60)"), ((1, 2, 4), "s2", "(1, 2, 4)"), ((1, 60, 60), "s3", "(1, 60, 60)"))
LEFT, RIGHT, LOW, TOP = -2.0, 4.0, 0.05, 6.0


def ratio(t, p):
    if min(abs(p), abs(p - 1)) < 1e-6:                     # the limits at 0 and 1 are finite
        return (ratio(t, p - 1e-4) + ratio(t, p + 1e-4)) / 2
    q = (sum(t) ** p - sum(x ** p for x in t)) / (3 ** p - 3)
    return q ** (1 / p) / math.prod(t) ** (1 / 3)


def crossing(t):
    lo, hi = 0.01, 1.5
    assert ratio(t, lo) < 1 < ratio(t, hi)
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ratio(t, mid) < 1 else (lo, mid)
    return lo


X = lambda p: 80 + (p - LEFT) / (RIGHT - LEFT) * 540
Y = lambda r: 80 + math.log(TOP / r) / math.log(TOP / LOW) * 330
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 500" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">H_p divided by the geometric mean G for three triples of numbers</title>
<desc id="d">All three curves rise with p. For p below 0 they are all below 1, for p from 3/2 on they
are all above 1. In between each curve crosses the level 1 at a different place.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#c2c2c2}.ref{stroke:#666}
.zone{fill:#666;fill-opacity:.10}.s1{stroke:#257de0}.s2{stroke:#191919}.s3{stroke:#d1481f}
.f1{fill:#257de0}.f2{fill:#191919}.f3{fill:#d1481f}.dot{stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#474747}.ref{stroke:#9c9c9c}.zone{fill:#9c9c9c;fill-opacity:.16}.s1{stroke:#338ced}
.s2{stroke:#efefef}.s3{stroke:#f0703f}.f1{fill:#338ced}.f2{fill:#efefef}.f3{fill:#f0703f}.dot{stroke:#191919}}
</style>
<rect class="bg" width="740" height="500"/>
<text class="ink" x="80" y="28" font-size="16" font-weight="600">Between 0 and 3/2 the answer depends on the numbers</text>
<text class="sub" x="80" y="49">Hₚ divided by the geometric mean G, for three triples (n = 3); logarithmic scale</text>''')
add(f'<rect class="zone" x="{X(0):.1f}" y="80" width="{X(1.5) - X(0):.1f}" height="330"/>')
for r in (0.05, 0.1, 0.2, 0.5, 1, 2, 5):
    add(f'<path class="{"ref" if r == 1 else "grid"}" d="M80 {Y(r):.1f}H620"/>')
    add(f'<text class="sub" x="70" y="{Y(r) + 5:.1f}" text-anchor="end">{r:g}</text>')
for p, name in ((-2, "−2"), (-1, "−1"), (0, "0"), (1.5, "3/2"), (3, "3"), (4, "4")):
    add(f'<text class="{"ink" if p in (0, 1.5) else "sub"}" x="{X(p):.1f}" y="430" text-anchor="middle">{name}</text>')
add('<text class="sub" x="350" y="456" text-anchor="middle">exponent p</text>')
add(f'<text class="ink" x="{X(-1):.1f}" y="{Y(3.4):.1f}" text-anchor="middle">Hₚ below G</text>')
add(f'<text class="ink" x="{X(0.75):.1f}" y="{Y(3.4):.1f}" text-anchor="middle">both occur</text>')
add(f'<text class="ink" x="{X(2.75):.1f}" y="{Y(3.4):.1f}" text-anchor="middle">Hₚ above G</text>')
for t, s, name in TRIPLES:
    pts = [f"{X(p):.1f} {Y(ratio(t, p)):.1f}" for p in (LEFT + k * (RIGHT - LEFT) / 240 for k in range(241))]
    add(f'<path class="{s}" fill="none" stroke-width="2" stroke-linejoin="round" d="M{"L".join(pts)}"/>')
    add(f'<text class="ink" x="630" y="{Y(ratio(t, RIGHT)) + {"s1": -2, "s2": 5, "s3": 13}[s]:.1f}">{name}</text>')
for t, s, name in TRIPLES:
    c = crossing(t)
    add(f'<circle class="f{s[1]} dot" stroke-width="2" cx="{X(c):.1f}" cy="{Y(1):.1f}" r="6"/>')
add("</svg>")
print("\n".join(out))
