"""Draws picture.svg: the smallest possible ratio for very many events, as a function of S.
Standard Python only. Run: python3 picture.py > picture.svg"""
import math

TOP, LOW, RIGHT = 1.0, 0.70, 5.0


def ratio(s):
    k = max(1, math.ceil(s))
    return s * (2 * k - s) / (k * (k + 1)) / -math.expm1(-s)


X = lambda s: 80 + s / RIGHT * 600
Y = lambda r: 390 - (r - LOW) / (TOP - LOW) * 300
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 470" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The smallest possible ratio as a function of the expected number of events</title>
<desc id="d">The ratio starts at 1 for S = 0. It has local minima at S = 1 with 0.7910, at S = 2 with
0.7710, at S = 3 with 0.7893 and at S = 4 with 0.8149. The lowest point is at S = 2.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#c2c2c2}.ref{stroke:#666}
.s1{stroke:#257de0}.f1{fill:#257de0}.dot{stroke:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#474747}.ref{stroke:#9c9c9c}.s1{stroke:#338ced}.f1{fill:#338ced}.dot{stroke:#191919}}
</style>
<rect class="bg" width="740" height="470"/>
<text class="ink" x="80" y="28" font-size="16" font-weight="600">The worst case: on average two events, and they come in threes</text>
<text class="sub" x="80" y="49">Smallest chance of at least one event, divided by the chance under full independence;</text>
<text class="sub" x="80" y="67">pairwise independent events, very many of them, equal small probabilities</text>''')
for r in (0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 1.00):
    add(f'<path class="grid" d="M80 {Y(r):.1f}H680"/>')
    add(f'<text class="sub" x="70" y="{Y(r) + 5:.1f}" text-anchor="end">{r:.2f}</text>')
for s in range(6):
    add(f'<text class="sub" x="{X(s):.1f}" y="411" text-anchor="middle">{s}</text>')
add('<text class="sub" x="380" y="440" text-anchor="middle">S = expected number of events that happen</text>')
low = ratio(2)
add(f'<path class="ref" stroke-width="1.5" stroke-dasharray="6 4" d="M80 {Y(low):.1f}H680"/>')
add(f'<text class="ink" x="688" y="{Y(low) + 5:.1f}">c</text>')
pts = [f"{X(s):.1f} {Y(ratio(s)):.1f}" for s in [1e-6] + [j / 40 for j in range(1, 201)]]
add('<path class="s1" fill="none" stroke-width="2" stroke-linejoin="round" stroke-linecap="round" '
    f'd="M{"L".join(pts)}"/>')
for s, name in ((1, "twos"), (2, "threes"), (3, "fours"), (4, "fives")):
    x, y = X(s), Y(ratio(s))
    add(f'<circle class="f1 dot" stroke-width="2" cx="{x:.1f}" cy="{y:.1f}" r="5.5"/>')
    add(f'<path class="grid" d="M{x:.1f} {y + 9:.1f}V{Y(0.732) - 15:.1f}"/>')
    add(f'<text class="ink" x="{x:.1f}" y="{Y(0.732):.1f}" text-anchor="middle">{name}</text>')
    add(f'<text class="sub" x="{x:.1f}" y="{Y(0.732) + 18:.1f}" text-anchor="middle">{ratio(s):.4f}</text>')
add("</svg>")
print("\n".join(out))
