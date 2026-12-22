"""Illustration from predictor polynomials. Not used for verification."""

import json
from pathlib import Path

A = json.loads(Path("cert.json").read_text())[0]


def m(d):
    t = 100 * d * d
    i = min(144, int(t * 50))
    return sum(a * (50 * t - i - 0.5) ** k for k, a in enumerate(A[i][8])) / 1e22


def point(x, y):
    return f"{90 + (x - 3.04) * 8000:.3f},{469 - 2000 * y:.3f}"


def line(x, y, u, v, color, width=1, dash=""):
    svg.append(
        f'<path d="M{point(x, y)} L{point(u, v)}" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash or "none"}"/>'
    )


def label(x, y, t, size=15, anchor="middle"):
    svg.append(
        f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}">{t}</text>'
    )


def mark(x, y):
    a, b = point(x, y).split(",")
    svg.append(
        f'<circle cx="{a}" cy="{b}" r="5" stroke="#192938" fill="white" stroke-width="2.5"/>'
    )


def curve(a, b, dash):
    data = " ".join(point(m(d), d) for d in (a + (b - a) * j / 400 for j in range(401)))
    svg.append(
        f'<polyline fill="none" stroke="#00796b" stroke-width="4" stroke-dasharray="{dash}" points="{data}"/>'
    )


f = 1.373062036**0.5 / 10
l, r = m(f), m(0)
e = 3.07355325
svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="1020" height="570" viewBox="0 0 1020 570" font-family="sans-serif" fill="#192938">',
    '<rect width="1020" height="570" fill="white"/>',
    f'<rect x="{90 + (l - 3.04) * 8000}" y="92" width="{(r - l) * 8000}" height="390" fill="#edf6f5"/>',
]
label(90, 37, "Eight vortices on the sphere", 25, "start")
label(90, 68, "Radial imbalance  d", 16, "start")
label(
    969,
    37,
    "Solid curves are stable. Dashed curves and open circles are unstable.",
    14,
    "end",
)
label(969, 68, "Shading marks coexistence of two stable patterns.", 14, "end")
for j in range(5):
    line(3.04, j * 0.04, 3.15, j * 0.04, "#d8e0e5")
    label(61, 474 - j * 80, f"{j * 0.04:.2f}")
for j in range(12):
    x = 3.04 + j / 100
    line(x, -0.006, x, 0.188, "#d8e0e5")
    label(90 + 80 * j, 507, f"{x:.2f}")
line(e, 0, e, 0.187, "#98681b", 1.6, "3 4")
label(376, 113, "Equal energies", 14, "start")
line(3.04, 0, r, 0, "#384caa", 4)
line(r, 0, 3.15, 0, "#384caa", 4, "8 6")
curve(0, f, "8 6")
curve(f, 2.9**0.5 / 10, "none")
mark(l, f)
mark(r, 0)
label(170, 223, "Fold", 15, "end")
label(793, 452, "Pitchfork", 15, "start")
label(650, 122, "Asymmetric", 16)
label(230, 452, "Twofold", 16)
label(530, 548, "Vertical momentum  μ", 17)
Path("diagram.svg").write_text("\n".join(svg + ["</svg>"]))
