"""Draws picture.svg: zeros of f and of f' for three polynomials of degree 4, and the gap while one zero travels through infinity.
Standard Python only. Run: python3 picture.py > picture.svg"""
out = []
add = out.append
add('''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 640" role="img" aria-labelledby="t d"
 font-family="system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif" font-size="14">
<title id="t">Equal spacing gives the smallest gap between the zeros of the derivative</title>
<desc id="d">Top: the zeros of three polynomials of degree 4 and the zeros of their derivatives. For the zeros 0, 1, 2, 3 the smallest gap
of the derivative is 1.118, for 0, 1, 2, 4 it is 1.138, for 0, 1, 2.5, 3.5 it is 1.346. Bottom: three zeros 0, 1, 2 are fixed and a fourth
one travels from 3 to the right through infinity and comes back from the left to -1. The gap around the zero 1 rises to one maximum and
falls again, for k = 0 and for k = 1. So the smallest value is at an end, where the four zeros are equally spaced.</desc>
<style>
.bg{fill:#fff}.ink{fill:#191919}.sub{fill:#666}.line{stroke:#8a8a8a;stroke-width:1.5}.p{fill:#257de0}.q{fill:#c2570c}
.pl{stroke:#257de0;stroke-width:2.5;fill:none}.ql{stroke:#c2570c;stroke-width:2.5;fill:none}.rule{stroke:#dcdcdc}.axis{stroke:#666;stroke-width:1.5}
@media (prefers-color-scheme:dark){.bg{fill:#191919}.ink{fill:#efefef}.sub{fill:#a5a5a5}.line{stroke:#7a7a7a}.p{fill:#4a9bf0}.q{fill:#ea7a2f}
.pl{stroke:#4a9bf0}.ql{stroke:#ea7a2f}.rule{stroke:#383838}.axis{stroke:#a5a5a5}}
</style>
<rect class="bg" width="900" height="640"/>''')


def text(x, y, s, cls="ink", extra=""):
    add(f'<text class="{cls}" x="{x:.1f}" y="{y:.1f}"{extra}>{s}</text>')


def zeros(a, k):                  # solutions of sum 1/(x-a_i) = k, by bisection
    a = sorted(a)
    ends = list(zip(a, a[1:]))
    if k > 0:
        ends.append((a[-1], a[-1] + len(a)/k + 1))
    res = []
    for lo, hi in ends:
        for _ in range(60):
            m = (lo + hi)/2
            if m <= lo or m >= hi:
                break
            if sum(1/(m - t) for t in a) > k:
                lo = m
            else:
                hi = m
        res.append((lo + hi)/2)
    return res


text(40, 34, "Zeros of f, and zeros of the derivative f′", "ink", ' font-size="17" font-weight="600"')
add('<circle class="p" cx="47" cy="55" r="6"/>')
text(60, 60, "zero of f", "sub")
add('<rect class="q" x="152" y="49" width="11" height="11"/>')
text(170, 60, "zero of f′", "sub")
for row, a in enumerate(([0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2.5, 3.5])):
    y = 105 + 68*row
    X = lambda t: 60 + 130*t
    add(f'<line class="line" x1="{X(-.2):.1f}" y1="{y}" x2="{X(4.2):.1f}" y2="{y}"/>')
    z = zeros(a, 0)
    j = min(range(len(z) - 1), key=lambda i: round(z[i+1] - z[i], 9))
    for t in a:
        add(f'<circle class="p" cx="{X(t):.1f}" cy="{y}" r="6"/>')
        text(X(t), y + 24, f"{t:g}", "sub", ' text-anchor="middle"')
    for t in z:
        add(f'<rect class="q" x="{X(t) - 5.5:.1f}" y="{y - 5.5}" width="11" height="11"/>')
    l, r = X(z[j]), X(z[j+1])
    add(f'<path class="ql" stroke-width="1.5" d="M{l:.1f} {y - 11}v-6H{r:.1f}v6"/>')
    text(630, y + 5, f"smallest gap for f′: {z[j+1] - z[j]:.3f}", "ink", ' font-weight="600"' if row == 0 else "")

text(40, 330, "The gap around the zero 1, while a fourth zero travels", "ink", ' font-size="17" font-weight="600"')
text(40, 352, "The zeros 0, 1, 2 stay. The fourth starts at 3, goes to the right through infinity, and returns from the left to −1.", "sub")
L, R, T, B = 90, 720, 380, 580
lo, hi = 1.09, 1.16
Y = lambda v: B - (v - lo)/(hi - lo)*(B - T)
W = lambda w: L + (0.5 - w)*(R - L)          # w = 1/(position - 1) from 1/2 to -1/2
for v in (1.10, 1.12, 1.14, 1.16):
    add(f'<line class="rule" x1="{L}" y1="{Y(v):.1f}" x2="{R}" y2="{Y(v):.1f}"/>')
    text(L - 10, Y(v) + 5, f"{v:.2f}", "sub", ' text-anchor="end"')
add(f'<line class="axis" x1="{L}" y1="{B}" x2="{R}" y2="{B}"/>')
for a in (3, 4, 6, 11, None, -9, -4, -2, -1):
    w = 0 if a is None else 1/(a - 1)
    add(f'<line class="axis" x1="{W(w):.1f}" y1="{B}" x2="{W(w):.1f}" y2="{B + 5}"/>')
    text(W(w), B + 21, "∞" if a is None else f"{a}".replace("-", "−"), "sub", ' text-anchor="middle"')
text((L + R)/2, B + 44, "position of the fourth zero", "sub", ' text-anchor="middle"')
for k, cls in ((0, "p"), (1, "q")):
    pts = []
    for i in range(101):
        w = 0.5 - i/100
        a = [0, 1, 2] + ([1 + 1/w] if abs(w) > 1e-9 else [])
        z = zeros(a, k)
        g = min(t for t in z if t > 1) - max(t for t in z if t < 1)
        pts.append(f"{W(w):.1f} {Y(g):.1f}")
        if i in (0, 100):
            add(f'<circle class="{cls}" cx="{W(w):.1f}" cy="{Y(g):.1f}" r="5"/>')
    add(f'<path class="{cls}l" d="M{"L".join(pts)}"/>')
    text(W(0.3), Y(1.144) - 12 if k == 0 else Y(1.111), f"k = {k}", cls, ' font-weight="600"')
add("</svg>")
print("\n".join(out))
