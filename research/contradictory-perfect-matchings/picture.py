"""Draws picture.svg: the graph with 12 vertices and its ten perfect matchings. Run: python3 picture.py > picture.svg"""
from math import cos, pi, sin

BLUE, ORANGE, GREY, BLACK, FAINT = '#1f5fa8', '#c65a11', '#6b7280', '#111827', '#dfe3e8'
out = []


def place(cx, cy, r):
    P = {}
    for i in range(5):
        a = -pi / 2 + 2 * pi * i / 5
        P['u', i] = (cx + r * cos(a), cy + r * sin(a))
        P['v', i] = (cx + .68 * r * cos(a), cy + .68 * r * sin(a))
    P['w', 1] = (cx - .2 * r, cy + .03 * r)
    P['w', 2] = (cx + .2 * r, cy + .03 * r)
    return P


def line(P, a, b, colour, width):
    (x, y), (z, t) = P[a], P[b]
    out.append(f'<line x1="{x:.1f}" y1="{y:.1f}" x2="{z:.1f}" y2="{t:.1f}" stroke="{colour}" stroke-width="{width}" stroke-linecap="round"/>')


def text(x, y, s, size, colour=BLACK, weight='normal', anchor='middle'):
    out.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{colour}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>')


def colour(a, b):
    return {('w', 1): BLUE, ('w', 2): ORANGE}.get(a, BLACK if b[0] == 'u' else GREY)


EDGES = [(('w', 1), ('v', i)) for i in range(5)] + [(('w', 2), ('v', i)) for i in range(5)]
EDGES += [(('u', i), ('v', i)) for i in range(5)] + [(('u', i), ('u', (i + 1) % 5)) for i in range(5)]
out.append('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1040 470" font-family="Helvetica, Arial, sans-serif">')
out.append('<rect width="1040" height="470" fill="#ffffff"/>')
text(205, 30, 'the graph: 12 vertices, 20 edges', 17, weight='bold')
P = place(205, 250, 175)
for a, b in EDGES:
    line(P, a, b, colour(a, b), 2.6)
for (k, i), (x, y) in P.items():
    fill = {('w', 1): BLUE, ('w', 2): ORANGE}.get((k, i), BLACK if k == 'u' else GREY)
    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="15" fill="{fill}" stroke="#ffffff" stroke-width="2"/>')
    name = i if k == 'w' else i + 1
    out.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" font-size="14" fill="#ffffff" text-anchor="middle">{k}<tspan font-size="10" dy="3">{name}</tspan></text>')
text(725, 30, 'its ten perfect matchings, with their signs', 17, weight='bold')
for row in range(2):
    for i in range(5):
        cx, cy = 480 + 123 * i, 125 + 205 * row
        Q = place(cx, cy, 54)
        for a, b in EDGES:
            line(Q, a, b, FAINT, 1)
        j = (i + 1) % 5
        a, b = (i, j) if row == 0 else (j, i)
        chosen = [(('w', 1), ('v', a)), (('w', 2), ('v', b)), (('u', i), ('u', j))]
        chosen += [(('u', k), ('v', k)) for k in range(5) if k not in (i, j)]
        for e in chosen:
            line(Q, *e, colour(*e), 4)
        for (k, _), (x, y) in Q.items():
            out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.8" fill="{BLACK}"/>')
        prime = '' if row == 0 else '<tspan dy="-4">′</tspan>'
        out.append(f'<text x="{cx}" y="{cy + 78}" font-size="16" fill="{BLACK}" text-anchor="middle">M<tspan font-size="11" dy="4">{i + 1}</tspan>{prime}'
                   f'<tspan dx="6" dy="{0 if prime else -4}" font-weight="bold">{"+" if row == 0 else "−"}</tspan></text>')
text(725, 450, 'Every edge is in 2 or 6 of the ten. Five signs are minus, an odd number.', 15)
out.append('</svg>')
print('\n'.join(out))
