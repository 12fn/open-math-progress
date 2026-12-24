"""Draws picture.svg: the numbers c_k with their Poisson average, and the curves h for three variance estimates.
Standard Python only. Run: python3 picture.py > picture.svg"""
from math import exp, lgamma, log


def coeff(l, nu, al, K):
    """the numbers c_0, ..., c_K of PROOF.md; nu = None: variance known"""
    s, top = l / 2, K + 400
    if nu:
        b, y = nu / 2, l * al / (l * al + nu)
        d = [exp((s + i) * log(y) + b * log(1 - y) + lgamma(s + i + b) - lgamma(s + i + 1) - lgamma(b)) for i in range(top)]
    else:
        x = l * al / 2
        d = [exp((s + i) * log(x) - x - lgamma(s + i + 1)) for i in range(top)]
    a, t = [0.0] * top, 0.0
    for i in range(top - 1, -1, -1):
        t += d[i]
        a[i] = t
    return [4 * k * a[k] - (l + 2 * k) * a[k + 1] for k in range(K + 1)]


def h(lam, c, l):
    t = lam * lam / 2
    return sum(q * (exp(k * log(t) - t - lgamma(k + 1)) if t else float(k == 0)) for k, q in enumerate(c)) / l


out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 400" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">The risk term h has one peak because the numbers c(k) rise and then fall</title>
<desc id="d">Left: bars for the numbers c(0) to c(9) with l = 2, a = 2 and known variance: -1.19, 1.08, 1.73, 1.29, 0.68, 0.28 and then
nearly zero. They rise up to k = 2 and then fall. Right: h as a function of lambda from 0 to 7 for l = 2, a = 2, with nu = 1, nu = 5 and
known variance. Each curve starts below zero, rises to one peak near lambda = 2.2 to 3 and falls to zero.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.p{fill:#257de0}.q{fill:#c2570c}.g{fill:#1c7f5c}
.lp{stroke:#257de0}.lq{stroke:#c2570c}.lg{stroke:#1c7f5c}.c{fill:none;stroke-width:2.5}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.p{fill:#4a9bf0}.q{fill:#ea7a2f}.g{fill:#3fb58a}
.lp{stroke:#4a9bf0}.lq{stroke:#ea7a2f}.lg{stroke:#3fb58a}.rule{stroke:#383838}.axis{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="400"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.0f}" y="{y:.0f}"{extra}>{s}</text>')


BOLD, MID, END = ' font-size="16" font-weight="600"', ' text-anchor="middle"', ' text-anchor="end"'
text(40, 32, "The numbers c(k): up, then down", "ink", BOLD)
text(40, 54, "l = 2, a = 2, variance known", "sub")
text(470, 32, "The curve h(\u03bb): one peak", "ink", BOLD)
text(470, 54, "l = 2, a = 2, three kinds of variance estimate", "sub")
Y = lambda v: 230 - 90 * v
for v in (-1, 1):
    add(f'<path class="rule" d="M70 {Y(v)}H420"/>')
    text(62, Y(v) + 5, f"{v}".replace("-", "\u2212"), "sub", END)
c = coeff(2, None, 2.0, 60)
for k in range(10):
    x, v = 80 + 34 * k, c[k]
    add(f'<rect class="p" x="{x}" y="{min(Y(v), Y(0)):.1f}" width="22" height="{max(abs(90 * v), 1):.1f}"/>')
    text(x + 11, 372, k, "sub", MID)
    if k < 6:
        text(x + 11, Y(v) + (18 if v < 0 else -7), f"{v:.2f}".replace("-", "\u2212"), "ink", MID + ' font-size="12"')
add('<path class="axis" d="M70 230H420"/>')
text(62, 235, "0", "sub", END)
text(426, 372, "k", "sub")
Z = lambda v: 230 - 130 * v
X = lambda t: 510 + 48 * t
for v in (-.5, .5, 1):
    add(f'<path class="rule" d="M510 {Z(v):.0f}H846"/>')
    text(502, Z(v) + 5, f"{v}".replace("-", "\u2212"), "sub", END)
add('<path class="axis" d="M510 230H846"/>')
text(502, 235, "0", "sub", END)
for t in range(8):
    text(X(t), 372, t, "sub", MID)
text(860, 372, "\u03bb", "sub")
for nu, cls, name, ly in ((None, "p", "variance known", 78), (5, "g", "\u03bd = 5", 100), (1, "q", "\u03bd = 1", 122)):
    c = coeff(2, nu, 2.0, 160)
    pts = [(i / 20, h(i / 20, c, 2)) for i in range(141)]
    add(f'<path class="c l{cls}" d="M' + "L".join(f"{X(t):.1f} {Z(v):.1f}" for t, v in pts) + '"/>')
    t, v = max(pts, key=lambda q: q[1])
    add(f'<circle class="{cls}" cx="{X(t):.1f}" cy="{Z(v):.1f}" r="5"/>')
    add(f'<path class="c l{cls}" d="M690 {ly}h26"/>')
    text(724, ly + 5, name, "ink")
add("</svg>")
print("\n".join(out))
