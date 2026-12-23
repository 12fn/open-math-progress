"""Draws figure.svg: the graph H of graph.txt, an 8-cycle with u inside and w outside. No two lines cross."""
from math import cos, radians, sin

R, CX, CY = 130, 300, 235
ANGLE = {f"x{i}": 112.5 - 45 * (i - 1) for i in range(1, 9)}     # x1, x2 at the top, then clockwise
POS = {v: (CX + R * cos(radians(a)), CY - R * sin(radians(a))) for v, a in ANGLE.items()}
POS["u"] = (CX, CY)
POS["w"] = (CX + 245, CY)
CYCLE, BLUE, RED = "#444", "#1f5fa8", "#b3470f"


def edges():
    out = []
    for line in open("graph.txt"):
        if line.startswith("edges"):
            out += [tuple(e.split("-")) for e in line.split()[1:]]
    return out


def main():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="140 15 440 440" width="440" height="440"'
           ' font-family="Helvetica, Arial, sans-serif" role="img"'
           ' aria-label="A cycle of eight vertices x1 to x8. The vertex u in the middle is joined to x1, x2, x5, x6.'
           ' The vertex w outside is joined to x3, x4, x7, x8.">',
           '<rect x="140" y="15" width="440" height="440" fill="#fff"/>']
    for a, b in edges():
        (x1, y1), (x2, y2) = POS[a], POS[b]
        if a == "w" and b in ("x7", "x8"):          # lines from w around the cycle
            s = 1 if b == "x7" else -1              # x7 below, x8 above
            d = (f"M {x1:.1f} {y1:.1f} C {CX + 215} {CY + s * 250}, {CX - 215} {CY + s * 270}, {x2:.1f} {y2:.1f}")
            out.append(f'<path d="{d}" fill="none" stroke="{RED}" stroke-width="2.4"/>')
        else:
            colour = {"u": BLUE, "w": RED}.get(a, CYCLE)
            out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{colour}" stroke-width="2.4"/>')
    for v, (x, y) in POS.items():
        fill = {"u": BLUE, "w": RED}.get(v, "#222")
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="15" fill="{fill}"/>')
        out.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" text-anchor="middle" font-size="14" font-weight="bold" fill="#fff">{v}</text>')
    out.append("</svg>")
    print("\n".join(out))


if __name__ == "__main__":
    main()
