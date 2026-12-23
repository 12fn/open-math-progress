"""Draws figure.svg: the solid for n = 3 from the side and from below, and its two kinds of faces."""
from math import cos, dist, pi, sin, sqrt

U = (3 - sqrt(5)) / 2
P = [(cos(2 * pi * k / 3), sin(2 * pi * k / 3), 0) for k in range(3)]
Q = [(U * cos((2 * k + 1) * pi / 3), U * sin((2 * k + 1) * pi / 3), sqrt(U)) for k in range(3)]
A, B = (0, 0, 3 - U), (0, 0, 2 * U)
DARTS = [(A, P[k], Q[k], P[(k + 1) % 3]) for k in range(3)]
KITES = [(B, Q[k], P[k], Q[k - 1]) for k in range(3)]
LIGHT = (0.35, 0.2, 0.9)


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def cross(p, q):
    return (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])


def dot(p, q):
    return sum(a * b for a, b in zip(p, q))


def shade(base, f):
    return "#" + "".join(f"{round(min(255, int(base[i:i + 2], 16) * f)):02x}" for i in (1, 3, 5))


def view(azimuth, height, cx, cy, scale, out):
    """Parallel projection. Faces that look away are left out, the others are painted from far to near."""
    az, h = azimuth * pi / 180, height * pi / 180
    eye = (cos(h) * cos(az), cos(h) * sin(az), sin(h))
    right = (-sin(az), cos(az), 0)
    up = cross(eye, right)
    light = tuple(LIGHT[0] * r + LIGHT[1] * w + LIGHT[2] * e for r, w, e in zip(right, up, eye))
    size = sqrt(dot(light, light))
    todo = []
    for faces, colour, sign in ((DARTS, "#6fa3d8", 1), (KITES, "#f0a35e", -1)):
        for f in faces:
            a, b, c = (f[0], f[1], f[3])
            n = cross(sub(b, a), sub(c, a))
            n = n if sign * n[2] > 0 else tuple(-x for x in n)      # outward: darts look up, kites look down
            if dot(n, eye) > 1e-9:
                far = sum(dot(p, eye) for p in f) / 4
                todo.append((far, f, shade(colour, 0.55 + 0.5 * max(0, dot(n, light)) / sqrt(dot(n, n)) / size)))
    for _, f, colour in sorted(todo):
        pts = " ".join(f"{cx + scale * dot(p, right):.1f},{cy - scale * dot(p, up):.1f}" for p in f)
        out.append(f'<polygon points="{pts}" fill="{colour}" stroke="#222" stroke-width="1.8" stroke-linejoin="round"/>')


def flat(face, cx, y, scale, colour, name, out):
    """The face p, q, r, s with its axis from p to r, drawn in its true shape with p at the top."""
    p, q, r, _ = face
    axis = dist(p, r)
    down = dot(sub(q, p), sub(r, p)) / axis
    side = sqrt(dist(p, q) ** 2 - down ** 2)
    pts = [(cx, y), (cx + scale * side, y + scale * down), (cx, y + scale * axis), (cx - scale * side, y + scale * down)]
    out.append('<polygon points="' + " ".join(f"{a:.1f},{b:.1f}" for a, b in pts)
               + f'" fill="{colour}" stroke="#222" stroke-width="1.8" stroke-linejoin="round"/>')
    for i, j, k in ((0, 1, 1), (1, 2, 1)):
        x, yy = (pts[i][0] + pts[j][0]) / 2, (pts[i][1] + pts[j][1]) / 2
        inside = -1 if (name == "dart" and i == 1) else 1
        out.append(f'<text x="{x + 9 * inside:.1f}" y="{yy + (22 if inside < 0 else 0):.1f}" font-size="14" fill="#222"'
                   f' text-anchor="{"start" if inside > 0 else "middle"}">{dist(face[i], face[j]):.2f}</text>')


def main():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 720 350" width="720" height="350"'
           ' font-family="Helvetica, Arial, sans-serif" role="img"'
           ' aria-label="The solid for n = 3 seen from the side, a pointed body on three feet, and seen from below,'
           ' where three kites form a hollow. On the right a dart with sides 2.80 and 1.07 and a kite with sides 1.07 and 0.41.">',
           '<rect width="720" height="350" fill="#fff"/>']
    view(12, 9, 115, 285, 90, out)
    view(-30, -74, 335, 160, 112, out)
    flat(DARTS[0], 540, 35, 88, "#6fa3d8", "dart", out)
    flat(KITES[0], 660, 170, 88, "#f0a35e", "kite", out)
    for x, y, t in ((115, 340, "from the side"), (340, 340, "from below"), (540, 340, "dart"), (660, 340, "kite")):
        out.append(f'<text x="{x}" y="{y}" text-anchor="middle" font-size="15" fill="#222">{t}</text>')
    out.append("</svg>")
    print("\n".join(out))


if __name__ == "__main__":
    main()
