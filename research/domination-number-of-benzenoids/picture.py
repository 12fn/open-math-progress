"""Writes example.svg (22 hexagons, 26 chosen corners) and labels.svg (the four labels) into the current folder.
Black, white and grey. Standard library only. Hexagons and corners have the same names as in check.py."""
import math
import sys

STEPS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
# half of the 26 chosen corners; the other half arises by a half turn of the picture
HALF = [(-1, -1, 1), (-1, 2, 0), (0, 0, 0), (0, 1, 1), (0, 3, 0), (1, -1, 1), (1, 2, 1), (1, 4, 1), (2, -2, 0), (2, 0, 0),
        (2, 1, 0), (2, 3, 0), (3, -1, 1)]


def need(ok, message):
    if not ok:
        print("PICTURE FAILED:", message)
        sys.exit(1)


def corners(h):
    q, r = h
    return [(q, r, 0), (q - 1, r, 1), (q - 1, r, 0), (q - 1, r - 1, 1), (q, r - 1, 0), (q, r - 1, 1)]


def comb(s):
    p, spine, hung = (0, 0), [(0, 0)], []
    for i in range(s + 1):
        a, b = STEPS[i % 2]
        p = (p[0] + a, p[1] + b)
        spine.append(p)
        if i < s:
            a, b = STEPS[5] if i % 2 == 0 else STEPS[2]
            hung.append((p[0] + a, p[1] + b))
    return spine, hung


def point(q, r, scale, angle):
    x, y = q + r / 2, r * math.sqrt(3) / 2
    c, s = math.cos(angle), math.sin(angle)
    return scale * (c * x + s * y), -scale * (c * y - s * x)


def place(v, scale, angle):
    q, r, t = v
    x, y = point(q + (1 + t) / 3, r + (1 + t) / 3, scale, angle)
    return round(x, 1) + 0.0, round(y, 1) + 0.0        # + 0.0 turns -0.0 into 0.0


def svg(name, title, items, spots, margin):
    x0, x1 = min(p[0] for p in spots) - margin, max(p[0] for p in spots) + margin
    y0, y1 = min(p[1] for p in spots) - margin, max(p[1] for p in spots) + margin
    w, h = x1 - x0, y1 - y0
    head = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{x0:.1f} {y0:.1f} {w:.1f} {h:.1f}" width="{w:.0f}" height="{h:.0f}"'
            ' font-family="Helvetica,Arial,sans-serif" fill="black">', f"<title>{title}</title>",
            f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{w:.1f}" height="{h:.1f}" fill="white"/>']
    with open(name, "w", encoding="utf-8") as f:
        f.write("\n".join(head + items + ["</svg>"]) + "\n")
    print(name, "written")


def polygon(cell, scale, angle, fill):
    pts = " ".join("%.1f,%.1f" % place(v, scale, angle) for v in corners(cell))
    return f'<polygon points="{pts}" fill="{fill}" stroke="black" stroke-width="2" stroke-linejoin="round"/>'


# ---------- the example ----------
spine, hung = comb(10)
cells = spine + hung
ends = hung + [spine[0], spine[-1]]
all_corners = {v for c in cells for v in corners(c)}
qs, rs = [c[0] for c in cells], [c[1] for c in cells]
Q, R = min(qs) + max(qs), min(rs) + max(rs)
chosen = set(HALF) | {(Q - q - 1, R - r - 1, 1 - t) for q, r, t in HALF}
edges = {frozenset((corners(c)[i], corners(c)[(i + 1) % 6])) for c in cells for i in range(6)}
need(len(set(cells)) == 22 and len(all_corners) == 90 and len(edges) == 111, "the counts are not 22, 90, 111")
need(len(chosen) == 26 and chosen <= all_corners, "there are not 26 chosen corners")
need(all_corners == chosen | {v for e in edges if e & chosen for v in e}, "the chosen corners do not dominate")
tilt = math.pi / 6
items = [polygon(c, 82, tilt, "#dcdcdc" if c in ends else "white") for c in cells]
items += ['<circle cx="%.1f" cy="%.1f" r="8.5"/>' % place(v, 82, tilt) for v in sorted(chosen)]
svg("example.svg", "22 hexagons with 90 corners, 26 of them chosen", items, [place(v, 82, tilt) for v in all_corners], 16)

# ---------- the labels ----------
cells = [(q, r) for r in range(3) for q in range(-(r // 2) - r % 2, 5 - (r // 2) - r % 2)]
all_corners = {v for c in cells for v in corners(c)}
items = [polygon(c, 92, 0, "white") for c in cells]
for v in sorted(all_corners):
    x, y = place(v, 92, 0)
    k = (v[0] + 2 * v[1] + 3 * v[2]) % 4
    items.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="12" fill="{"black" if k == 0 else "white"}" stroke="black" stroke-width="1.5"/>')
    items.append(f'<text x="{x:.1f}" y="{y + 5.5:.1f}" font-size="16" text-anchor="middle" fill="{"white" if k == 0 else "black"}">{k}</text>')
svg("labels.svg", "The corners of the honeycomb with the labels 0, 1, 2, 3", items, [place(v, 92, 0) for v in all_corners], 20)
