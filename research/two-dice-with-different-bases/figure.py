"""Prints figure.svg. Left: distribution functions of a coin and of a three-sided die.
Right: how much the two have in common on 2^n equal intervals. Standard library only, floating point."""
W, H = 800, 440
INK, GREY, BLUE, RED, GREEN = "#111", "#555", "#0b5394", "#c2410c", "#2e7d32"
COIN, THREE, FOUR = [.2, .8], [.1, .2, .7], [.04, .16, .16, .64]
S, TOP = 300, 60                 # side of a panel, upper edge
out = []


def cdf(p, k, D):
    if k == D:
        return 1.0
    F, w, q = 0.0, 1.0, len(p)
    c = [sum(p[:j]) for j in range(q)]
    while w > 1e-13 and k:
        k *= q
        d = k // D
        k -= d * D
        F += w * c[d]
        w *= p[d]
    return F


def overlap(p, t, n):
    D, tot, a, b = 2 ** n, 0.0, 0.0, 0.0
    for k in range(1, D + 1):
        x, y = cdf(p, k, D), cdf(t, k, D)
        tot += min(x - a, y - b)
        a, b = x, y
    return tot


def text(x, y, s, fill=INK, more=""):
    out.append(f'<text x="{x}" y="{y}" fill="{fill}" {more}>{s}</text>')


def curve(P, col):
    out.append('<polyline points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in P)
               + f'" fill="none" stroke="{col}" stroke-width="2.3" stroke-linejoin="round"/>')


def frame(left, xs, title, sub):
    text(left, 24, title, more='font-weight="bold"')
    text(left, 44, sub, GREY, 'font-size="13"')
    for v in (0, .25, .5, .75, 1):
        y = TOP + S * (1 - v)
        out.append(f'<line x1="{left}" y1="{y:.1f}" x2="{left + S}" y2="{y:.1f}" stroke="#ddd"/>')
        text(left - 8, f"{y + 4:.1f}", f"{v:g}", GREY, 'font-size="13" text-anchor="end"')
    for x, s in xs:
        text(f"{left + x * S:.1f}", TOP + S + 20, s, GREY, 'font-size="13" text-anchor="middle"')


frame(45, [(0, "0"), (.25, "0.25"), (.5, "0.5"), (.75, "0.75"), (1, "1")],
      "Chance that the number is at most x", "distribution functions")
for p, col in ((COIN, BLUE), (THREE, RED)):
    D = 600
    curve([(45 + S * k / D, TOP + S * (1 - cdf(p, k, D))) for k in range(D + 1)], col)
text(45 + S / 2, TOP + S + 42, "x", GREY, 'text-anchor="middle"')
text(75, 98, "two sides, chances 0.2, 0.8", BLUE)
text(75, 121, "three sides, chances 0.1, 0.2, 0.7", RED)

N = range(0, 19)
frame(455, [(n / 18, str(n)) for n in range(0, 19, 3)],
      "What two dice have in common", "sum of the smaller chances over 2ⁿ equal intervals")
for t, col in ((FOUR, GREEN), (THREE, RED)):
    P = [(455 + S * n / 18, TOP + S * (1 - overlap(COIN, t, n))) for n in N]
    curve(P, col)
    out.extend(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.5" fill="{col}"/>' for x, y in P)
text(455 + S / 2, TOP + S + 42, "n", GREY, 'text-anchor="middle"')
text(500, 86, "coin and its four-sided die: always 1", GREEN)
text(612, 162, "coin and three-sided", RED)
text(612, 182, "die: falls to 0", RED)

print(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
      f'font-family="Helvetica,Arial,sans-serif" font-size="16">')
print("<title>A coin and a three-sided die: their distribution functions, and their overlap on finer and finer intervals</title>")
print(f'<rect width="{W}" height="{H}" fill="white"/>')
print("\n".join(out))
print("</svg>")
