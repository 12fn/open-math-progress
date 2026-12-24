"""Draws where the conjecture is false, open and true, for k = 2..10: figure/regions.svg."""
import os
from math import comb

here = os.path.dirname(os.path.abspath(__file__))
KS, N0, N1 = range(2, 11), 5, 90
TRUE_FROM = {2: 6, 3: 8, 4: 18, 5: 23}                  # Theorem 3 and the remark on k = 5; otherwise 8k


def fails(n, k):
    return any(sum(comb(2 * j, i) * comb(n - 2 * j, k - i) for i in range(j, min(k, 2 * j) + 1))
               - 2 * comb(n - 2 * j, k - j) - comb(n - 1, k - 1) >= 0 for j in (2, 3, 4) if j <= k)


rows = []
for k in KS:
    bad = [n for n in range(2 * k + 2, 8 * k) if fails(n, k)]
    a, b = 2 * k + 2, 2 * k + 2 + len(bad)
    assert bad == list(range(a, b))
    c = TRUE_FROM.get(k, 8 * k)
    rows.append((k, a, b, c))
    print(f"k={k}: false {bad or '-'}, open {f'{b}..{c - 1}' if c > b else '-'}, true from {c}")

DASH = "\u2013"


def span(a, b):
    return str(a) if a == b else f"{a}{DASH}{b}"


W, H, X, Y = 8, 22, 62, 52
x = lambda n: X + W * (n - N0)
out = []
text = lambda px, py, s, anchor="middle", extra="": out.append(
    f'<text x="{px}" y="{py}" text-anchor="{anchor}"{extra}>{s}</text>')
box = lambda a, b, y, fill: out.append(
    f'<rect x="{x(a)}" y="{y}" width="{W * (b - a)}" height="{H}" fill="{fill}" stroke="#000" stroke-width="1"/>')
px = X
for fill, label, step in (("#000", "false", 90), ("#fff", "open", 90), ("#c4c4c4", "true", 0)):
    out.append(f'<rect x="{px}" y="14" width="26" height="16" fill="{fill}" stroke="#000"/>')
    text(px + 33, 27, label, "start")
    px += step
for r, (k, a, b, c) in enumerate(rows):
    y = Y + r * (H + 8)
    text(X - 14, y + 16, f"k = {k}", "end")
    if b > a:
        box(a, b, y, "#000")
        text(x(a) - 5, y + 16, span(a, b - 1), "end")
    if c > b:
        box(b, c, y, "#fff")
        text((x(b) + x(c)) / 2, y + 16, span(b, c - 1))
    box(c, N1 + 1, y, "#c4c4c4")
    text(x(c) + 8, y + 16, f"from {c}", "start")
y = Y + len(rows) * (H + 8) + 4
out.append(f'<line x1="{x(N0)}" y1="{y}" x2="{x(N1 + 1)}" y2="{y}" stroke="#000"/>')
for n in range(10, N1 + 1, 10):
    mid = x(n) + W / 2
    out.append(f'<line x1="{mid}" y1="{y}" x2="{mid}" y2="{y + 6}" stroke="#000"/>')
    text(mid, y + 21, n)
text(X - 14, y + 21, "n", "end")
width, height = x(N1 + 1) + 14, y + 32
with open(os.path.join(here, "regions.svg"), "w") as f:
    f.write(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
            'font-family="Helvetica, Arial, sans-serif" font-size="14">\n<rect width="100%" height="100%" fill="#fff"/>\n'
            + "\n".join(out) + "\n</svg>\n")
