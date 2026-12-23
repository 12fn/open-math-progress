"""Draws figure.svg: sum and product of two small trees, and a sum X + Y^2 = Z^2. The roots are at the top."""
import sys

BLUE, ORANGE, GREEN, PURPLE = "#1f5fa8", "#c8641a", "#2c7a4b", "#7a3b8f"
DX, DY, R = 21, 34, 6.5


def tree(colour, *branches):                     # colour of the root, then the branches
    return (colour, branches)


def paint(t, colour):
    return (colour, tuple(paint(b, colour) for b in t[1]))


def plus(a, b):
    return (a[0], a[1] + b[1])


def times(a, b):                                 # vertices of a keep their colour
    return (a[0], tuple(times(c, b) for c in a[1]) + b[1])


def shape(t):
    return tuple(sorted(shape(b) for b in t[1]))


def layout(t, x0, y, dots, lines):               # returns (x of the root, width)
    if not t[1]:
        dots.append((x0, y, t[0]))
        return x0, DX
    xs, w = [], 0
    for b in t[1]:
        x, step = layout(b, x0 + w, y + DY, dots, lines)
        xs.append((x, b[0]))
        w += step
    root = (xs[0][0] + xs[-1][0]) / 2
    for x, c in xs:
        lines.append((root, y, x, y + DY, c))
    dots.append((root, y, t[0]))
    return root, w


def draw(t, x0, y, label, out, root_colour="#222"):
    dots, lines = [], []
    root, _ = layout(t, x0, y, dots, lines)
    for x1, y1, x2, y2, c in lines:
        out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{c}" stroke-width="2.4"/>')
    for x, yy, c in dots:
        out.append(f'<circle cx="{x:.1f}" cy="{yy:.1f}" r="{R}" fill="{c}"/>')
    out.append(f'<circle cx="{root:.1f}" cy="{y:.1f}" r="{R + 1.5}" fill="{root_colour}"/>')
    out.append(f'<text x="{root:.1f}" y="{y - 17}" text-anchor="middle" font-size="17" font-weight="bold" fill="#222">{label}</text>')


def sign(text, x, y, out):
    out.append(f'<text x="{x}" y="{y}" text-anchor="middle" font-size="22" fill="#222">{text}</text>')


def main():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 700 440" width="700" height="440"'
           ' font-family="Helvetica, Arial, sans-serif" role="img"'
           ' aria-label="Upper row: a tree A with three vertices in a path, a tree B with a root and two leaves,'
           ' their sum with five vertices and their product with nine vertices.'
           ' Lower row: a tree X with 13 vertices plus the square of the tree with two vertices is the square of a tree Z with four vertices.">',
           '<rect width="700" height="440" fill="#fff"/>']
    leaf = tree(BLUE)
    a = tree(BLUE, tree(BLUE, leaf))
    b = paint(tree(BLUE, leaf, leaf), ORANGE)
    draw(a, 50, 55, "A", out)
    draw(b, 130, 55, "B", out)
    draw(plus(a, b), 265, 55, "A + B", out)
    draw(times(a, b), 455, 55, "A · B", out)

    y = tree(GREEN, tree(GREEN))
    z = tree(GREEN, tree(GREEN), y)
    y2 = times(y, y)
    x = paint(tree(PURPLE, z, times(y, z)), PURPLE)
    if shape(plus(x, y2)) != shape(times(z, z)):
        sys.exit("the lower row is wrong")
    out.append('<line x1="30" y1="205" x2="670" y2="205" stroke="#bbb" stroke-width="1"/>')
    draw(x, 40, 255, "X", out)
    sign("+", 228, 262, out)
    draw(y2, 262, 255, "Y²", out)
    sign("=", 352, 262, out)
    draw(plus(y2, x), 390, 255, "Z²", out)
    draw(z, 625, 255, "Z", out)
    out.append("</svg>")
    print("\n".join(out))


if __name__ == "__main__":
    main()
