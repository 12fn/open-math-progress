"""Draws figure.svg: the regular nonagon with its centre and the six colour classes."""
from math import cos, radians, sin

from example import table

INK = {"A": "#1f5fa8", "B": "#b3470f", "C": "#1b7a4b", "D": "#8a2f7c", "E": "#8c6a00", "F": "#b01e3c"}
NAMES = "0 1 2 3 4 5 6 7 8 9".split()


def panel(out, cx, cy, r, segments, colour, title, labels=True, thick=2.2, faint=True):
    P = [(cx + r * cos(radians(90 + 40 * i)), cy - r * sin(radians(90 + 40 * i))) for i in range(9)] + [(cx, cy)]
    if faint:
        ring = " ".join(f"{x:.1f},{y:.1f}" for x, y in P[:9])
        out.append(f'<polygon points="{ring}" fill="none" stroke="#d5d5d5" stroke-width="1"/>')
    for i, j in segments:
        (a, b), (c, d) = P[i], P[j]
        out.append(f'<line x1="{a:.1f}" y1="{b:.1f}" x2="{c:.1f}" y2="{d:.1f}" stroke="{colour}" stroke-width="{thick}"/>')
    for i, (x, y) in enumerate(P):
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="#222"/>')
        if labels:
            k = (r + 15) / r
            lx, ly = (cx + (x - cx) * k, cy + (y - cy) * k + 5) if i < 9 else (cx + 13, cy + 17)
            out.append(f'<text x="{lx:.1f}" y="{ly:.1f}" text-anchor="middle" font-size="14" fill="#222"'
                       f' stroke="#fff" stroke-width="3" paint-order="stroke">{NAMES[i]}</text>')
    out.append(f'<text x="{cx:.1f}" y="{cy + r + 42:.1f}" text-anchor="middle" font-size="16" fill="{colour}"'
               f' font-weight="bold">{title}</text>')


def main():
    w, h, r = 900, 640, 105
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}"'
           ' font-family="Helvetica, Arial, sans-serif" role="img"'
           ' aria-label="Regular nonagon with its centre; six panels show the segments of the six colours">',
           f'<rect width="{w}" height="{h}" fill="#fff"/>']
    for q, (k, (_, c)) in enumerate(table().items()):
        panel(out, 150 + 300 * (q % 3), 150 + 310 * (q // 3), r, c, INK[k], f"{k}: {len(c)} segments")
    out.append("</svg>")
    print("\n".join(out))


if __name__ == "__main__":
    main()
