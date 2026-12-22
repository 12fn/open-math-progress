"""Draws the two stable patterns at momentum 3.12 from above. Illustration only, not used for verification."""

import json
from pathlib import Path

A, B = json.loads(Path("cert.json").read_text())


def shape(data, t, asym):
    i = min(len(data) - 1, int(t * 50))
    s, a, y, h, b, c, e = [
        sum(q * (50 * t - i - 0.5) ** k for k, q in enumerate(r)) / 1e22
        for r in data[i][:7]
    ]
    d = (t / 100) ** 0.5 if asym else 0
    p = [(s - d, 0), (-s - d, 0), (d * e, h), (d * e, -h)]
    for j in (1, -1):
        p += [(a + d * b, j * (y + d * c)), (-a + d * b, j * (y - d * c))]
    out = []
    for u, v in p:
        q = 1 / (1 + u * u + v * v)
        out.append((2 * q * u, 2 * q * v, 2 * q - 1))
    return out


R = 170
svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="940" height="520" viewBox="0 0 940 520" font-family="sans-serif" fill="#192938">',
    '<rect width="940" height="520" fill="white"/>',
    '<text x="470" y="34" font-size="22" text-anchor="middle">Two stable patterns with the same momentum, 3.12, seen from above</text>',
]
for cx, name, note, color, p in [
    (245, "Twofold", "a half-turn leaves it unchanged", "#384caa", shape(B, 0.8, False)),
    (695, "Asymmetric", "only a mirror line is left", "#00796b", shape(A, 2.787236854, True)),
]:
    cy = 270
    assert abs(sum(z for _, _, z in p) - 3.12) < 1e-6
    svg.append(f'<text x="{cx}" y="72" font-size="17" text-anchor="middle">{name}: {note}</text>')
    svg.append(f'<circle cx="{cx}" cy="{cy}" r="{R}" fill="#f3f6f8" stroke="#8fa1ad" stroke-width="1.5"/>')
    svg.append(f'<path d="M{cx - R} {cy} H{cx + R}" stroke="#8fa1ad" stroke-dasharray="5 5"/>')
    svg.append(f'<path d="M{cx - 5} {cy - 5} l10 10 m0 -10 l-10 10" stroke="#8fa1ad" stroke-width="1.5"/>')
    for x, y, z in p:
        X, Y = cx + R * x, cy - R * y
        svg.append(f'<circle cx="{X:.1f}" cy="{Y:.1f}" r="8" fill="{color}"/>')
        svg.append(f'<text x="{X:.1f}" y="{Y - 13:.1f}" font-size="13" text-anchor="middle">{z:.2f}</text>'.replace("-0.00", "0.00"))
svg.append('<text x="470" y="480" font-size="14" text-anchor="middle">Each number is the height of a vortex: 1 at the north pole, 0 on the equator (the outer circle).</text>')
svg.append('<text x="470" y="502" font-size="14" text-anchor="middle">The cross is the axis the pattern turns about. The dashed line is a mirror line of each pattern.</text>')
Path("patterns.svg").write_text("\n".join(svg + ["</svg>"]) + "\n")
