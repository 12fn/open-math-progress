"""Writes figure.svg into the current folder. Black, white and grey. Standard library only."""
f = [-1, 6, -7, 11, 8, 10, -10, -8, 0, -12, 12, 1, -11, 7, -6, 0]
corners = [(-12, 0), (-11, -6), (-10, -8), (-7, -10), (-1, -12), (6, -12), (8, -11), (11, -8), (12, -6), (12, 1), (10, 7),
           (8, 10), (6, 11), (0, 12), (-7, 12), (-12, 7)]
points = sorted({(f[x], f[y]) for x in range(16) for y in range(16) if x != y and x & y == x})
U, X, Y = 21, 345, 320                                  # unit length and place of the origin


def at(p):
    return X + U * p[0], Y - U * p[1]


out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 690 630" width="690" height="630"'
       ' font-family="Helvetica,Arial,sans-serif" font-size="15" fill="black">',
       "<title>Fear and greed values of one player in a game with five players: a polygon with 16 corners</title>",
       '<rect width="690" height="630" fill="white"/>']
out.append('<polygon points="%s" fill="#ececec" stroke="black" stroke-width="2" stroke-linejoin="round"/>'
           % " ".join("%d,%d" % at(p) for p in corners))
for a, b in (((-13, 0), (13.3, 0)), ((0, -13), (0, 13.3))):
    (x1, y1), (x2, y2) = at(a), at(b)
    out.append(f'<line x1="{x1:.0f}" y1="{y1:.0f}" x2="{x2:.0f}" y2="{y2:.0f}" stroke="#777" stroke-width="1"/>')
for t in (-10, -5, 5, 10):
    x, y = at((t, 0))
    out.append(f'<line x1="{x}" y1="{y - 4}" x2="{x}" y2="{y + 4}" stroke="#777"/>')
    out.append(f'<text x="{x}" y="{y + 19}" text-anchor="middle" font-size="13" fill="#555">{str(t).replace("-", "−")}</text>')
    x, y = at((0, t))
    out.append(f'<line x1="{x - 4}" y1="{y}" x2="{x + 4}" y2="{y}" stroke="#777"/>')
    out.append(f'<text x="{x + 9}" y="{y + 5}" font-size="13" fill="#555">{str(t).replace("-", "−")}</text>')
for p in points:
    x, y = at(p)
    if p not in corners:
        out.append(f'<circle cx="{x}" cy="{y}" r="3" fill="white" stroke="black" stroke-width="1.2"/>')
for p in corners:
    x, y = at(p)
    out.append(f'<circle cx="{x}" cy="{y}" r="4.6" fill="black"/>')
    a, b = p
    if abs(b) >= abs(a):                                # label above or below
        dx, dy, anchor = (6 if a > 0 else -6 if a < 0 else 0), (-11 if b > 0 else 23), "start" if a > 0 else "end"
        if p in ((0, 12), (-1, -12)):
            dx, anchor = (8, "start") if b > 0 else (0, "middle")
        if p == (-7, 12):
            dx, anchor = 0, "middle"
    else:
        dx, dy, anchor = (11 if a > 0 else -11), (5 if b > -1 else 9), "start" if a > 0 else "end"
        if b == 0:
            dy = -9
    out.append(f'<text x="{x + dx}" y="{y + dy}" text-anchor="{anchor}">({str(a).replace("-", "−")}, {str(b).replace("-", "−")})</text>')
x, y = at((13.3, 0))
out.append(f'<text x="{x + 5:.0f}" y="{y + 5:.0f}">fear</text>')
x, y = at((0, 13.3))
out.append(f'<text x="{x}" y="{y - 7:.0f}" text-anchor="middle">greed</text>')
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as g:
    g.write("\n".join(out) + "\n")
print("figure.svg written")
