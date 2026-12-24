"""Draws figure/covariance.svg (README) and figure/covariance.tikz (paper), in black and grey, and writes the numbers to figure/data.txt.
f_n and g_n are computed from the recursion of check/exact.py with 60 decimal digits. Only the standard library."""
import os
from decimal import Decimal as D, getcontext
from math import comb

getcontext().prec = 60
here = os.path.dirname(os.path.abspath(__file__))


def relative(N, p):
    """(g_n - f_n^2)/g_n for n = 3..N"""
    p = D(str(p))
    y, z = 1 - p / 2, 1 - p
    Y, Z = [D(1)], [D(1)]
    for _ in range(N * N):
        Y.append(Y[-1] * y)
        Z.append(Z[-1] * z)
    T, S, out = {}, {}, {}
    for i in range(1, N + 1):
        for j in range(N + 1 - i):
            T[i, j] = Y[i * j] - sum(comb(j, l) * T[i, l] * Z[i * (j - l)] * Y[l * (j - l)] for l in range(j))
    for n in range(1, N + 1):
        s, g, f = D(1), D(0), D(0)
        for i in range(1, n):
            for j in range(n - i + 1):
                for k in range(n - i - j + 1):
                    r = n - i - j - k
                    c = S[i] * T[i, j] * T[i, k] * Y[j * k + r * (j + k)] * Z[r * i] * comb(n - 1, i - 1) * comb(n - i, j) * comb(n - i - j, k)
                    s -= c
                    if n > 2:              # chances that a, b, two of the n-1 other vertices, are not in I or K, and not in I or J
                        g += c * (j * k + j * r + r * k + r * (r - 1)) / ((n - 1) * (n - 2))
                        f += c * (j + r) / (n - 1)
        S[n] = s
        if n > 2:
            out[n] = float((g - f * f) / g)
    return out


NMAX, CURVES, STEPS = 36, (3, 5, 8, 12, 30), 50
half = relative(NMAX, 0.5)
known = {3: -0.020665, 5: -0.006721, 6: 0.009950, 16: 0.105697}                   # from check/logs/example.log
if any(abs(half[n] - v) > 1e-6 for n, v in known.items()):
    raise SystemExit("the recursion disagrees with the exact values")
curves = {n: [] for n in CURVES}
for i in range(1, STEPS + 1):
    p = i / STEPS
    for a in {8 if n <= 8 else n for n in CURVES}:
        res = relative(a, p)
        for n in CURVES:
            if (8 if n <= 8 else n) == a:
                curves[n].append((p, res[n]))
for n in CURVES:
    curves[n].insert(0, (0.0, 0.0))
    if any((v > (2 * p - 1) / 3) != (n >= 8 or p < 0.48) for p, v in curves[n] if n >= 8 or not 0.47 < p < 0.5):
        raise SystemExit("a curve is on the wrong side of the line")
with open(os.path.join(here, "data.txt"), "w") as h:
    h.write("# relative covariance at p = 1/2\n" + "".join("%d %.6f\n" % z for z in half.items()))
    h.write("# relative covariance against p; columns p, (2p-1)/3, n = " + ", ".join(map(str, CURVES)) + "\n")
    for i in range(STEPS + 1):
        p = i / STEPS
        h.write("%.2f %.6f " % (p, (2 * p - 1) / 3) + " ".join("%.6f" % curves[n][i][1] for n in CURVES) + "\n")

# ---- drawing: the same list of marks for both formats, in pixels
WIDTH, HEIGHT = 920, 400
svg, tikz = [], []
S = 0.0172                                 # cm per pixel
at = lambda x, y: "(%.3f,%.3f)" % (x * S, (HEIGHT - y) * S)
GREY = {"black": "black", "#ccc": "black!20", "#777": "black!55"}


def line(pts, width=1.0, color="black", dash=None):
    svg.append('<path d="M%s" fill="none" stroke="%s" stroke-width="%g"%s/>' % (" L".join("%.1f,%.1f" % z for z in pts), color, width, ' stroke-dasharray="%s"' % " ".join(map(str, dash)) if dash else ""))
    pattern = ",dash pattern=" + " ".join("%s %.2fpt" % (("on", "off")[i % 2], 0.5 * z) for i, z in enumerate(dash)) if dash else ""
    tikz.append("\\draw[%s,line width=%.2fpt%s] %s;" % (GREY[color], 0.45 * width, pattern, " -- ".join(at(*z) for z in pts)))


def dot(x, y, full):
    svg.append('<circle cx="%.1f" cy="%.1f" r="4" fill="%s" stroke="black" stroke-width="1.5"/>' % (x, y, "black" if full else "white"))
    tikz.append("\\draw[line width=.7pt,fill=%s] %s circle[radius=1.7pt];" % ("black" if full else "white", at(x, y)))


def text(x, y, s, tex=None, anchor="middle", bold=False):
    svg.append('<text x="%.1f" y="%.1f" text-anchor="%s"%s>%s</text>' % (x, y, anchor, ' font-weight="bold"' if bold else "", s))
    if not bold:
        tikz.append("\\node[anchor=%s,inner sep=0pt,font=\\footnotesize] at %s {%s};" % ({"middle": "base", "start": "base west", "end": "base east"}[anchor], at(x, y), tex or s))


minus = lambda s: (s.replace("-", "\u2212"), "$" + s + "$")
# left: against n
X, Y = lambda n: 62 + 10.6 * n, lambda v: 296 - 1180 * v
text(250, 24, "Relative covariance for p = 1/2, against n", bold=True)
for v in (-0.05, 0, 0.05, 0.1, 0.15, 0.2):
    line([(X(1), Y(v)), (X(37), Y(v))], 1, "black" if v == 0 else "#ccc")
    text(X(1) - 7, Y(v) + 4, *minus("%.2f" % v if v else "0"), anchor="end")
for n, v in half.items():
    dot(X(n), Y(v), v > 0)
for n in (3, 6, 10, 20, 30):
    text(X(n), 374, n)
text(X(19), 393, "n", "$n$")
text(X(7) + 2, Y(-0.0265), "n = 3, 4, 5: negative", "$n=3,4,5$: negative", "start")
text(X(19), Y(0.12), "n \u2265 6: positive,", "$n\\ge6$: positive,", "start")
text(X(19), Y(0.12) + 17, "with limit 0", "with limit $0$", "start")
# right: against p
X, Y = lambda p: 540 + 330 * p, lambda v: 222 - 400 * v
text(705, 24, "Relative covariance against p", bold=True)
for v in (-0.3, -0.2, -0.1, 0, 0.1, 0.2, 0.3, 0.4):
    line([(X(0), Y(v)), (X(1), Y(v))], 1, "black" if v == 0 else "#ccc")
    text(X(0) - 7, Y(v) + 4, *minus("%.1f" % v if v else "0"), anchor="end")
for p in (0, 0.25, 0.5, 0.75, 1):
    text(X(p), 374, "%g" % p)
text(X(0.5), 393, "p", "$p$")
line([(X(0), Y(-1 / 3)), (X(1), Y(1 / 3))], 1.4, "black", (7, 5))
STYLE = {3: ("#777", 2.4, None), 5: ("#777", 2.4, (2, 3)), 8: ("black", 1.2, None), 12: ("black", 1.8, (10, 3, 2, 3)), 30: ("black", 2.6, None)}
for n in CURVES:
    c, w, dash = STYLE[n]
    line([(X(p), Y(v)) for p, v in curves[n]], w, c, dash)
for n, p, dx, dy, anchor in ((3, 1, 4, 4, "start"), (5, 1, 4, 4, "start"), (8, 1, 4, 4, "start"), (12, 0.46, -10, -4, "end"), (30, 0.16, 0, -12, "middle")):
    v = dict(curves[n])[p]
    text(X(p) + dx, Y(v) + dy, "n = %d" % n, "$n=%d$" % n, anchor)
text(X(0.19), Y((2 * 0.19 - 1) / 3) + 18, "limit (2p \u2212 1)/3", "limit $(2p-1)/3$", "start")

title = "Relative covariance of the two route events, against n for p = 1/2 and against p for n = 3, 5, 8, 12, 30"
head = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" font-family="Helvetica,Arial,sans-serif" font-size="13" fill="black">\n<title>%s</title>\n<rect width="%d" height="%d" fill="white"/>\n'
with open(os.path.join(here, "covariance.svg"), "w") as h:
    h.write(head % (WIDTH, HEIGHT, WIDTH, HEIGHT, title, WIDTH, HEIGHT) + "\n".join(svg) + "\n</svg>\n")
with open(os.path.join(here, "covariance.tikz"), "w") as h:
    h.write("% written by figure.py\n\\begin{tikzpicture}\n" + "\n".join(tikz) + "\n\\end{tikzpicture}\n")
