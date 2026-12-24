"""Draws picture.svg: the two orders of turns with 72 items, and the difference of the advantages for
40 to 100 items. Standard Python only. Run: python3 picture.py > picture.svg"""
from fractions import Fraction as F


def adv(w):
    a = b = F(0)
    for p, c in enumerate(reversed(w), 1):
        a, b = (p + a, F(p + 1, p) * b) if c == "L" else (F(p + 1, p) * a, p + b)
    return a - b


def words(n):
    a = "L" * (n - 3) + "R" * (n - 8)
    return a + "RLLLR" + "R" * 6, a + "LRLRL" + "R" * 6


D = {2 * n: adv(words(n)[0]) - adv(words(n)[1]) for n in range(20, 51)}
assert D[72] == F(-1, 2640) and all((d > 0) == (N <= 70) for N, d in D.items())

out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 560" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two orders of turns, and the sign that changes at 72 items</title>
<desc id="d">Above: two orders of 72 turns, which differ in four turns only. S1 has the block RLLLR where
S2 has LRLRL. Below: the advantage of Luis in S1 minus the one in S2, for 40 to 100 items. It is
positive up to 70 items, -1/2640 at 72 items, and negative from there on.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.grid{stroke:#dcdcdc}.ref{stroke:#191919}
.l{fill:#257de0}.r{fill:#c2570c}.dot{stroke:#fff}.box{stroke:#191919;fill:none}.w{fill:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#9c9c9c}
.grid{stroke:#383838}.ref{stroke:#efefef}.l{fill:#4a9bf0}.r{fill:#ea7a2f}.dot{stroke:#191919}
.box{stroke:#efefef}.w{fill:#191919}}
</style>
<rect class="bg" width="760" height="560"/>
<text class="ink" x="40" y="28" font-size="16" font-weight="600">Two orders of 72 turns that differ in four turns only</text>
<text class="sub" x="40" y="49">L = Luis chooses, R = Rita chooses. The first turn is on the left.</text>''')
STEP, X0 = 9, 72
for name, w, y in zip(("S\u2081", "S\u2082"), words(36), (72, 112)):
    add(f'<text class="ink" x="40" y="{y + 19}" font-size="16">{name}</text>')
    for i, c in enumerate(w):
        add(f'<rect class="{c.lower()}" x="{X0 + STEP * i}" y="{y}" width="{STEP - 1}" height="26"/>')
        if 61 <= i < 66:
            add(f'<text class="w" x="{X0 + STEP * i + 4}" y="{y + 17}" font-size="10" font-weight="700" text-anchor="middle">{c}</text>')
add(f'<rect class="box" stroke-width="1.5" x="{X0 + STEP * 61 - 3}" y="66" width="{STEP * 5 + 5}" height="78" rx="3"/>')
for a, b, t in ((0, 33, "33 times L"), (33, 61, "28 times R"), (66, 72, "6 times R")):
    add(f'<text class="sub" x="{X0 + STEP * (a + b) / 2:.1f}" y="160" text-anchor="middle">{t}</text>')

LOW, TOP = -.15, .15
X = lambda N: 90 + (N - 40) / 60 * 620
Y = lambda v: 500 - (float(v) - LOW) / (TOP - LOW) * 240
add('<text class="ink" x="40" y="208" font-size="16" font-weight="600">Luis\u2019s advantage in S\u2081 minus the one in S\u2082</text>')
add('<text class="sub" x="40" y="229">The same pattern for other numbers of items. The conjecture says: always above 0.</text>')
for j in range(-3, 4):
    v = j * .05
    add(f'<path class="{"ref" if j == 0 else "grid"}" d="M90 {Y(v):.1f}H710"/>')
    s = "0" if j == 0 else f"{v:.2f}".replace("-", "\u2212")
    add(f'<text class="sub" x="80" y="{Y(v) + 5:.1f}" text-anchor="end">{s}</text>')
for N in range(40, 101, 10):
    add(f'<text class="sub" x="{X(N):.1f}" y="522" text-anchor="middle">{N}</text>')
add('<text class="sub" x="400" y="546" text-anchor="middle">number of items</text>')
for N, d in D.items():
    if d > 0:
        add(f'<circle class="sub dot" stroke-width="1.5" cx="{X(N):.1f}" cy="{Y(d):.1f}" r="5"/>')
    else:
        add(f'<rect class="ink dot" stroke-width="1.5" x="{X(N) - 5:.1f}" y="{Y(d) - 5:.1f}" width="10" height="10"/>')
add(f'<path class="ref" stroke-width="1" d="M{X(72):.1f} {Y(0) - 9:.1f}V{Y(.07):.1f}"/>')
add(f'<text class="ink" x="{X(72) + 2:.1f}" y="{Y(.075):.1f}">72 items: \u22121/2640</text>')
add("</svg>")
print("\n".join(out))
