"""Draws antiprism.svg (README) and antiprism.tikz (paper), black and white, with the standard library only.
Left: the configuration for n = 5 in true perspective, computed here. Right: radius of the middle ring and height against n."""
import os
from math import cos, sin, pi, sqrt, log10, radians

here = os.path.dirname(os.path.abspath(__file__))


def solve(n):
    "the solution (radius of the middle ring, height), by two nested bisections"
    st = [(cos((2 * j - 1) * pi / n), sin((2 * j - 1) * pi / (2 * n)) ** 2) for j in range(1, n + 1)]
    un = [sin(pi * j / n) ** 2 for j in range(n)]
    lam = sum(1 / sqrt(s) for s in un[1:]) / (4 * n)

    def G(a, b):
        C = sum(c * ((1 - a) ** 2 + b * b + 4 * a * h) ** -1.5 for c, h in st) / n
        return a * C + sum((1 - s) * (s + b * b) ** -1.5 for s in un) / (4 * n)

    def F(a, b):
        t = sum((2 * a * a * c - a ** 3) * ((1 - a) ** 2 + b * b + 4 * a * h) ** -1.5 for c, h in st) / n
        return t + a ** 3 * sum((s + b * b) ** -1.5 for s in un) / (4 * n)

    def height(a):
        lo, hi = 0.05, 1.2
        for _ in range(34):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if G(a, m) > lam else (lo, m)
        return (lo + hi) / 2
    lo, hi = 1.0, 2.44
    for _ in range(28):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if F(m, height(m)) < lam else (lo, m)
    return (lo + hi) / 2, height((lo + hi) / 2)


# ---- left panel -------------------------------------------------------------------------------------------------
n = 5
a, b = solve(n)
turn, tilt, eye = radians(-82), radians(22), 8.0


def view(p):
    "picture coordinates (right, up) and depth (larger = nearer) for a camera at the distance eye"
    x, y, z = p
    x, y = x * cos(turn) - y * sin(turn), x * sin(turn) + y * cos(turn)     # the camera looks along +y
    up, near = z * cos(tilt) + y * sin(tilt), -y * cos(tilt) + z * sin(tilt)
    k = eye / (eye - near)
    return x * k, up * k, near


pts = {}
for k in range(n):
    t = 2 * pi * k / n
    pts["m", k] = (a * cos(t), a * sin(t), 0.0)
    for name, z in (("u", b), ("l", -b)):
        pts[name, k] = (cos(t + pi / n), sin(t + pi / n), z)
faces = [[("u", k) for k in range(n)], [("l", k) for k in range(n)]]
for e in ("u", "l"):
    for k in range(n):
        faces.append([(e, k), (e, (k - 1) % n), ("m", k)])                  # an edge of an outer ring and a middle body
        faces.append([("m", k), ("m", (k + 1) % n), (e, k)])


def seen(face):
    p, q, r = (pts[v] for v in face[:3])
    u, w = [q[i] - p[i] for i in range(3)], [r[i] - p[i] for i in range(3)]
    no = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]]
    if sum(no[i] * p[i] for i in range(3)) < 0:
        no = [-c for c in no]
    if any(sum(no[i] * (q[i] - p[i]) for i in range(3)) > 1e-9 for q in pts.values()):
        raise SystemExit("the solid is not convex")
    # the camera in the coordinates of the bodies
    cx, cy, cz = 0.0, -eye * cos(tilt), eye * sin(tilt)
    cam = (cx * cos(turn) + cy * sin(turn), -cx * sin(turn) + cy * cos(turn), cz)
    return sum(no[i] * (cam[i] - p[i]) for i in range(3)) > 0


edges = {}
for f in faces:
    s = seen(f)
    for i in range(len(f)):
        e = frozenset((f[i], f[(i + 1) % len(f)]))
        edges[e] = edges.get(e, False) or s
front = {v for e, s in edges.items() if s for v in e}

# ---- right panel ------------------------------------------------------------------------------------------------
marks = [2, 3, 4, 5, 6, 7, 8, 10, 13, 17, 22, 30, 42, 60, 100, 170, 300, 550, 1000]
data = [(m, *solve(m)) for m in marks]
X = lambda m: (log10(m) - log10(2)) / (3 - log10(2))
lowest, highest = 0.5, 1.5
Y = lambda v: (v - lowest) / (highest - lowest)

# ---- svg --------------------------------------------------------------------------------------------------------
W, H = 860, 400
s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" font-family="Helvetica,Arial,sans-serif" font-size="15" fill="black">',
     "<title>The double antiprism central configuration of 15 equal masses, and its two measures for 2 to 1000 masses per ring</title>",
     f'<rect width="{W}" height="{H}" fill="white"/>']
ox, oy, sc = 200, 190, 108
P = {v: view(p) for v, p in pts.items()}


def line(e, extra):
    (x, y, _), (u, v, _) = (P[t] for t in sorted(e))
    return f'<line x1="{ox + sc * x:.1f}" y1="{oy - sc * y:.1f}" x2="{ox + sc * u:.1f}" y2="{oy - sc * v:.1f}" {extra}/>'


order = sorted(edges.items(), key=lambda t: (t[1], sorted(t[0])))
for e, vis in order:
    ring = len({v[0] for v in e}) == 1                                      # an edge of one of the three rings is drawn thick
    s.append(line(e, f'stroke="{"black" if vis else "#666"}" stroke-width="{(3 if ring else 1) if vis else (2 if ring else 0.8)}"' + ("" if vis else ' stroke-dasharray="5 4"')))
for v in sorted(P, key=lambda v: P[v][2]):
    x, y, near = P[v]
    r = 8.5 * eye / (eye - near)
    fill = "white" if v[0] == "m" else "black"
    s.append(f'<circle cx="{ox + sc * x:.1f}" cy="{oy - sc * y:.1f}" r="{r:.1f}" fill="{fill}" stroke="black" stroke-width="2.2"/>')
s.append(f'<circle cx="62" cy="{H - 22}" r="7" fill="black"/><text x="76" y="{H - 17}">outer rings</text>'
         f'<circle cx="192" cy="{H - 22}" r="7" fill="white" stroke="black" stroke-width="2.2"/><text x="206" y="{H - 17}">middle ring, turned by 36°</text>')
gx, gy, gw, gh = 478, 340, 350, 290
sx, sy = (lambda m: gx + gw * X(m)), (lambda v: gy - gh * Y(v))
s.append(f'<path d="M{gx},{gy - gh} V{gy} H{gx + gw}" fill="none" stroke="black"/>')
for v in (0.6, 0.8, 1.0, 1.2, 1.4):
    s.append(f'<line x1="{gx}" y1="{sy(v):.1f}" x2="{gx + gw}" y2="{sy(v):.1f}" stroke="{"#777" if v == 1 else "#ccc"}" {"" if v != 1 else "stroke-dasharray=" + chr(34) + "5 4" + chr(34)}/>'
             f'<text x="{gx - 8}" y="{sy(v) + 5:.1f}" text-anchor="end">{v:.1f}</text>')
for m in (2, 5, 10, 30, 100, 300, 1000):
    s.append(f'<line x1="{sx(m):.1f}" y1="{gy}" x2="{sx(m):.1f}" y2="{gy + 5}" stroke="black"/><text x="{sx(m):.1f}" y="{gy + 21}" text-anchor="middle">{m}</text>')
s.append(f'<text x="{gx + gw / 2}" y="{H - 17}" text-anchor="middle">n, the number of masses in each ring</text>')
for i, (dash, fill) in enumerate((("", "white"), (' stroke-dasharray="6 3"', "black"))):
    s.append(f'<path d="M{" L".join(f"{sx(t[0]):.1f},{sy(t[i + 1]):.1f}" for t in data)}" fill="none" stroke="black" stroke-width="1.5"{dash}/>')
    for t in data:
        s.append(f'<circle cx="{sx(t[0]):.1f}" cy="{sy(t[i + 1]):.1f}" r="3.8" fill="{fill}" stroke="black" stroke-width="1.5"/>')
s.append(f'<text x="{sx(28)}" y="{sy(1.255):.1f}">radius of the middle ring</text><text x="{sx(28)}" y="{sy(0.83):.1f}">height above the middle</text>')
s.append("</svg>")
open(os.path.join(here, "antiprism.svg"), "w").write("\n".join(s) + "\n")

# ---- tikz -------------------------------------------------------------------------------------------------------
t = ["% written by figure/figure.py", r"\begin{tikzpicture}[font=\small]"]
q = 1.5
for e, vis in order:
    (x, y, _), (u, v, _) = (P[w] for w in sorted(e))
    ring = len({z[0] for z in e}) == 1
    style = "" if vis else ",densely dashed,black!60"
    t.append(rf"\draw[{'line width=1.1pt' if ring and vis else 'line width=.8pt' if ring else 'line width=.4pt'}{style}] ({q * x:.3f},{q * y:.3f})--({q * u:.3f},{q * v:.3f});")
for v in sorted(P, key=lambda v: P[v][2]):
    x, y, near = P[v]
    r = 3.0 * eye / (eye - near)
    t.append(rf"\filldraw[fill={'white' if v[0] == 'm' else 'black'},line width=.8pt] ({q * x:.3f},{q * y:.3f}) circle({r:.2f}pt);")
w, h = 6.2, 3.9
t.append(r"\begin{scope}[xshift=3.75cm,yshift=-1.95cm]")
t.append(rf"\draw (0,{h})--(0,0)--({w},0);")
for v in (0.6, 0.8, 1.0, 1.2, 1.4):
    style = "black!60,densely dashed" if v == 1 else "black!20"
    t.append(rf"\draw[{style}] (0,{h * Y(v):.3f})--({w},{h * Y(v):.3f}); \node[left] at (0,{h * Y(v):.3f}) {{${v:.1f}$}};")
for m in (2, 5, 10, 30, 100, 300, 1000):
    t.append(rf"\draw ({w * X(m):.3f},0)--({w * X(m):.3f},-.08) node[below] {{${m}$}};")
t.append(rf"\node[right] at ({w + 0.12:.2f},0) {{$n$}};")
for i, (dash, fill) in enumerate((("", "white"), (",dashed", "black"))):
    t.append(rf"\draw[semithick{dash}] " + "--".join(f"({w * X(d[0]):.3f},{h * Y(d[i + 1]):.3f})" for d in data) + ";")
    for d in data:
        t.append(rf"\filldraw[fill={fill}] ({w * X(d[0]):.3f},{h * Y(d[i + 1]):.3f}) circle(1.5pt);")
t.append(rf"\node[right] at ({w * X(26):.3f},{h * Y(1.29):.3f}) {{$\alpha$, middle radius}}; \node[right] at ({w * X(26):.3f},{h * Y(0.845):.3f}) {{$\beta$, height}};")
t.append(r"\end{scope}")
t.append(r"\end{tikzpicture}")
open(os.path.join(here, "antiprism.tikz"), "w").write("\n".join(t) + "\n")
print(f"figures written; n = 5: middle radius {a:.4f}, height {b:.4f}")
