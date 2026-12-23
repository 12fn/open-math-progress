"""Draws figure.svg: the region with four circular light orbits in the plane (2 M1/d, 2 M2/d), from the closed formula."""
from math import sqrt

LOW, HIGH, LEFT, TOP, SIZE = 1.4, 2.8, 62, 18, 460
INK, SOFT, GRID, BLUE = "#222", "#666", "#e3e3e3", "#2a78d6"


def boundary(s):
    z = sqrt(max(0.0, (s - 3) * (6 - s) / (9 * s - 22)))
    return (1 + z) * (s - 2 * z) ** 1.5 / (2 * (s - 2)), (1 - z) * (s + 2 * z) ** 1.5 / (2 * (s - 2))


def at(x, y):
    unit = SIZE / (HIGH - LOW)
    return LEFT + (x - LOW) * unit, TOP + SIZE - (y - LOW) * unit


def text(x, y, t, size=14, anchor="start", colour=INK, more=""):
    return f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" text-anchor="{anchor}" fill="{colour}"{more}>{t}</text>'


def line(p, q, colour, width, more=""):
    return (f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{colour}"'
            f' stroke-width="{width}"{more}/>')


def main():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 560 545" width="560" height="545"'
           ' font-family="Helvetica, Arial, sans-serif" role="img"'
           ' aria-label="A narrow curved triangle along the diagonal of the plane of the two masses.'
           ' It has three cusps, at (2.598, 2.598), (2, 1.540) and (1.540, 2), and it is smooth where it crosses the diagonal at (1.837, 1.837).'
           ' Inside there are four circular light orbits, outside two.">',
           '<rect width="560" height="545" fill="#fff"/>']
    for k in range(14, 29, 2):
        v = k / 10
        out.append(line(at(v, LOW), at(v, HIGH), GRID, 1))
        out.append(line(at(LOW, v), at(HIGH, v), GRID, 1))
        x, y = at(v, LOW)
        out.append(text(x, y + 19, f"{v:.1f}", 13, "middle", SOFT))
        x, y = at(LOW, v)
        out.append(text(x - 8, y + 5, f"{v:.1f}", 13, "end", SOFT))
    dash = ' stroke-dasharray="5 5"'
    out.append(line(at(LOW, LOW), at(HIGH, HIGH), SOFT, 1, dash))
    half = [boundary(3 + 3 * k / 600) for k in range(601)]
    curve = half + [(y, x) for x, y in reversed(half)]
    points = " ".join(f"{a:.1f},{b:.1f}" for a, b in (at(*p) for p in curve))
    out.append(f'<polygon points="{points}" fill="{BLUE}" fill-opacity="0.22" stroke="{BLUE}" stroke-width="2" stroke-linejoin="round"/>')
    top, right, low = (1.5 * sqrt(3),) * 2, (2.0, 8 / (3 * sqrt(3))), (0.75 * sqrt(6),) * 2
    for p in (top, right, right[::-1]):
        x, y = at(*p)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4" fill="{INK}"/>')
    x, y = at(*top)
    out.append(text(x - 12, y - 4, "cusp (2.598, 2.598)", 14, "end"))
    x, y = at(*right)
    out.append(text(x + 10, y + 12, "cusp (2, 1.540)"))
    out.append(text(x + 10, y + 30, "critical mass ratio 0.770", 13, "start", SOFT))
    x, y = at(*right[::-1])
    out.append(text(LEFT + 6, y - 20, "cusp (1.540, 2)"))
    x, y = at(1.965, 1.965)
    out.append(text(x, y + 6, "4 orbits", 16, "middle", INK, ' font-weight="bold"'))
    x, y = at(2.45, 1.95)
    out.append(text(x, y, "2 orbits", 16, "middle", INK, ' font-weight="bold"'))
    x, y = at(1.62, 1.62)
    out.append(text(x + 8, y + 14, "equal masses", 13, "start", SOFT))
    out.append(text(LEFT + SIZE / 2, 534, "2 M₁ / d", 15, "middle"))
    out.append(text(16, TOP + SIZE / 2, "2 M₂ / d", 15, "middle", INK, f' transform="rotate(-90 16 {TOP + SIZE / 2})"'))
    out.append("</svg>")
    print("\n".join(out))


if __name__ == "__main__":
    main()
