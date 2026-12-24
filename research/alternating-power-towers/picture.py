"""Draws picture.svg: the pairs (a, b) for which the order of the two towers is never reversed.
Standard Python only. Run: python3 picture.py > picture.svg
The curves are drawn from floating-point numbers; some of their points are checked in check.py."""
from math import exp, log, e

W, H = 900, 600
X0, X1, Y0, Y1 = 90, 640, 540, 50             # the plot
A0, A1, B0, B1 = 1.0, 1.7, 1.0, 6.0
out = []
add = out.append


def px(a): return X0 + (a - A0) / (A1 - A0) * (X1 - X0)
def py(b): return Y0 + (b - B0) / (B1 - B0) * (Y1 - Y0)
def path(p): return "M" + "L".join(f"{px(a):.1f} {py(b):.1f}" for a, b in p)


def smaller(a, b, n):
    """True if a_n < b_n (n even). A reversal at a smaller even height stays."""
    x, y, la, lb = a, b, log(a), log(b)
    for k in range(2, n + 1):
        if k % 2 == 0 and x * lb <= y * la:
            return False
        if max(x * lb, y * la) > 600:
            return False
        x, y = exp(y * la), exp(x * lb)
    return True


def threshold(a, n):
    lo, hi = a, 80.0
    for _ in range(50):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if smaller(a, m, n) else (lo, m)
    return lo


def clip(p):
    """Cut a curve that falls from above at the upper edge of the plot."""
    q = [i for i, (a, b) in enumerate(p) if b <= B1]
    if q[0] == 0:
        return p
    (a, b), (c, d) = p[q[0] - 1], p[q[0]]
    return [(a + (c - a) * (b - B1) / (b - d), B1)] + p[q[0]:]


limit = clip([(exp(u * exp(-1 / u)), exp(exp(-u) / u)) for u in (0.3 + 0.7 * i / 140 for i in range(141))])
add(f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Where the order of the two power towers is never reversed</title>
<desc id="d">The horizontal axis is a from 1 to 1.7, the vertical axis is b from 1 to 6. Between the line b = a and a falling curve
beta(a) the tower that starts with a is smaller for every height. The curve starts high at the left and meets the line at
a = b = 1.4447. Above the curve and above the line the order is reversed for all large even heights. Four thin curves show where
the order changes for the heights 4, 6, 10 and 20. They come down towards beta(a), and right of 1.4447 towards the line b = a.
The pair a = 1.1, b = 2 lies in the first region.</desc>
<style>
.bg{{fill:#fff}}.ink{{fill:#191919}}.sub{{fill:#666}}.axis{{stroke:#666;stroke-width:1.5;fill:none}}.rule{{stroke:#dcdcdc}}
.keep{{fill:#257de0;fill-opacity:.2}}.turn{{fill:#c2570c;fill-opacity:.13}}.lim{{stroke:#257de0;stroke-width:3.5;fill:none}}
.thin{{stroke:#c2570c;stroke-width:1.5;fill:none}}.kt{{fill:#1c5fae}}.tt{{fill:#a84a08}}
.dot{{fill:#191919;stroke:#fff;stroke-width:2}}.halo{{stroke:#f8ebe1;stroke-width:10;paint-order:stroke;stroke-linejoin:round}}
@media (prefers-color-scheme:dark){{.bg{{fill:#191919}}.ink{{fill:#efefef}}.sub{{fill:#a5a5a5}}.axis{{stroke:#a5a5a5}}.rule{{stroke:#383838}}
.lim{{stroke:#4a9bf0}}.thin{{stroke:#ea7a2f}}.keep{{fill:#4a9bf0}}.turn{{fill:#ea7a2f}}.kt{{fill:#7db7f5}}.tt{{fill:#f09a5e}}
.dot{{fill:#efefef;stroke:#191919}}.halo{{stroke:#34251c}}}}
</style>
<rect class="bg" width="{W}" height="{H}"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD, MID, END = ' font-weight="600"', ' text-anchor="middle"', ' text-anchor="end"'
for b in range(2, 7):
    add(f'<path class="rule" d="M{X0} {py(b):.1f}H{X1}"/>')
corner = exp(1 / e)
add(f'<path class="keep" d="{path([(1, 1), (1, B1)] + limit)}Z"/>')
add(f'<path class="turn" d="{path(limit + [(A1, A1), (A1, B1)])}Z"/>')
for n in (4, 6, 10, 20):
    p = clip([(a, threshold(a, n)) for a in (1.02 + 0.68 * i / 170 for i in range(171))])
    add(f'<path class="thin" d="{path(p)}"/>')
    if n == 20:
        text(px(p[0][0]) + 4, py(B1) - 8, "n = 20", "tt", END)
    else:
        text(px(1.3), py(threshold(1.3, n)) + 5, f"n = {n}", "tt halo", MID)
add(f'<path class="lim" d="{path(limit)}"/>')
add(f'<path class="axis" d="{path([(1, 1), (A1, A1)])}"/>')
add(f'<path class="axis" d="M{X0} {Y1}V{Y0}H{X1}"/>')
for b in range(1, 7):
    text(X0 - 10, py(b) + 5, b, "sub", END)
for a in (1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7):
    text(px(a), Y0 + 22, a, "sub", MID)
text((X0 + X1) / 2, Y0 + 46, "a", "ink", MID + BOLD)
text(X0 - 40, (Y0 + Y1) / 2, "b", "ink", MID + BOLD)
add(f'<circle class="dot" cx="{px(1.1):.1f}" cy="{py(2):.1f}" r="6"/>')
text(px(1.1), py(2) + 24, "a = 1.1, b = 2", "ink", MID)
text(px(1.62), py(1.62) + 26, "b = a", "sub", MID)
add(f'<circle class="dot" cx="{px(corner):.1f}" cy="{py(corner):.1f}" r="5"/>')

S = 664
text(S, 78, "Blue: never reversed", "kt", BOLD + ' font-size="16"')
text(S, 100, "The tower that starts with a")
text(S, 119, "is smaller at every height n.")
text(S, 160, "Orange: reversed", "tt", BOLD + ' font-size="16"')
text(S, 182, "It is larger at all large")
text(S, 201, "even heights n.")
text(S, 242, "Thick curve: \u03b2(a)", "ink", BOLD)
text(S, 264, "It meets the line b = a at")
text(S, 283, "e^(1/e) = 1.4447 (dot).")
text(S, 324, "Thin curves", "ink", BOLD)
text(S, 346, "Here the order changes at")
text(S, 365, "height n = 4, 6, 10, 20.")
text(S, 406, "The conjecture", "ink", BOLD)
text(S, 428, "The thin curves come down")
text(S, 447, "to the line b = a. This is")
text(S, 466, "true only from 1.4447 on.")
add("</svg>")
print("\n".join(out))
