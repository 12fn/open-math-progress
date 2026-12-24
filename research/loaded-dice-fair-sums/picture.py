"""Draws picture.svg: two loaded dice with twelve sides, their sum, and the numbers of sides that work.
Standard Python only. Run: python3 picture.py > picture.svg"""
A = [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1]
B = [1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1]
S = [sum(A[i] * B[t - i] for i in range(12) if 0 <= t - i < 12) for t in range(23)]
assert S == [min(t, 22 - t) + 1 for t in range(23)]
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 690" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Two loaded dice whose sum behaves like the sum of two fair dice</title>
<desc id="d">Top left: a twelve-sided die that shows 1, 3, 4, 6, 7, 9, 10, 12 with probability 1/8 each and never 2, 5, 8, 11.
Top right: a twelve-sided die with probabilities 1/18 for 1, 4, 5, 8, 9, 12 and 2/18 for 2, 3, 6, 7, 10, 11.
Middle: the sum has the probabilities 1/144, 2/144, up to 12/144 for the sum 13, and back to 1/144, as for two fair dice.
Bottom: for an even number of loaded dice, 10 sides and all numbers from 12 on work; for an odd number, all numbers from 12 on.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
.p{fill:#257de0}.q{fill:#c2570c}.s{fill:#6b7280}.no{fill:none;stroke:#b5b5b5;stroke-width:1.5}.fair{stroke:#191919;stroke-width:1.5;stroke-dasharray:5 4}
.on{fill:#fff}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.rule{stroke:#383838}.axis{stroke:#a5a5a5}
.p{fill:#4a9bf0}.q{fill:#ea7a2f}.s{fill:#8b93a1}.no{stroke:#5a5a5a}.fair{stroke:#efefef}.on{fill:#191919}}
</style>
<rect class="bg" width="900" height="690"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


MID, BOLD = ' text-anchor="middle"', ' font-size="16" font-weight="600"'


def die(x0, weights, total, cls, title):
    text(x0, 32, title, "ink", BOLD)
    base, unit = 190, 1000                                        # height = unit * probability
    y = base - unit / 12
    for i, w in enumerate(weights):
        x, h = x0 + 32 * i, unit * w / total
        if w:
            add(f'<rect class="{cls}" x="{x}" y="{base - h:.1f}" width="26" height="{h:.1f}" rx="2"/>')
        text(x + 13, base - h - 6, f"{w}/{total}" if w else "0", "sub", MID + ' font-size="12"')
        text(x + 13, base + 18, i + 1, "ink", MID)
    add(f'<path class="axis" d="M{x0 - 6} {base}H{x0 + 384}"/>')
    add(f'<path class="fair" d="M{x0 - 6} {y:.1f}H{x0 + 384}"/>')


die(40, A, 8, "p", "First die: never shows 2, 5, 8, 11")
die(476, B, 18, "q", "Second die: every side is possible")
text(40, 236, "Dashed line: a fair die, 1/12 for every side.", "sub")

text(40, 282, "The sum of the two dice, in 144ths: the same as for two fair dice", "ink", BOLD)
for t, w in enumerate(S):
    x, h = 48 + 35 * t, 11 * w
    add(f'<rect class="s" x="{x}" y="{446 - h}" width="28" height="{h}" rx="2"/>')
    text(x + 14, 440 - h, w, "sub", MID + ' font-size="12"')
    text(x + 14, 464, t + 2, "ink", MID)
add('<path class="axis" d="M40 446H856"/>')

text(40, 516, "For which numbers of sides can all the dice be loaded, with the sum of fair dice?", "ink", BOLD)
for row, (name, ok) in enumerate((("2, 4, 6, \u2026 dice", lambda k: k == 10 or k >= 12), ("3, 5, 7, \u2026 dice", lambda k: k >= 12))):
    y = 566 + 50 * row
    text(40, y + 5, name, "ink")
    for k in range(2, 21):
        x = 186 + 35 * (k - 2)
        add(f'<circle class="{"p" if ok(k) else "no"}" cx="{x}" cy="{y}" r="14"/>')
        text(x, y + 5, k, "on" if ok(k) else "sub", MID + (' font-weight="600"' if ok(k) else ""))
    text(846, y + 5, "\u2026", "ink")
add('<circle class="p" cx="46" cy="662" r="7"/>')
text(60, 667, "possible, also for more than 20 sides", "sub")
add('<circle class="no" cx="400" cy="662" r="7"/>')
text(414, 667, "not possible", "sub")
add("</svg>")
print("\n".join(out))
