"""Writes hexagons.svg and triangle.svg into the current folder. Black, white and grey. Standard library only."""
R3 = 3 ** 0.5


class Picture:
    def __init__(self, w, h, title, unit):
        self.unit, self.x0, self.y0 = unit, 0.0, 0.0
        self.out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}"'
                    ' font-family="Helvetica,Arial,sans-serif" font-size="16" fill="black">',
                    f"<title>{title}</title>", f'<rect width="{w}" height="{h}" fill="white"/>']

    def at(self, p):
        return self.x0 + self.unit * p[0], self.y0 - self.unit * p[1]

    def polygon(self, P, width=2.0, dash="", fill="none"):
        pts = " ".join("%.2f,%.2f" % self.at(p) for p in P)
        self.out.append(f'<polygon points="{pts}" fill="{fill}" stroke="black" stroke-width="{width}" stroke-linejoin="round"'
                        + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")

    def line(self, p, q, width=1.2, dash=""):
        (x1, y1), (x2, y2) = self.at(p), self.at(q)
        self.out.append(f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" stroke="black" stroke-width="{width}"'
                        + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")

    def disk(self, p, fill="white"):
        x, y = self.at(p)
        self.out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{self.unit:.2f}" fill="{fill}" stroke="black" stroke-width="1.4"/>')
        self.out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="2.2" fill="black"/>')

    def text(self, p, t, dx=0, dy=0, anchor="middle"):
        x, y = self.at(p)
        self.out.append(f'<text x="{x + dx:.2f}" y="{y + dy:.2f}" text-anchor="{anchor}">{t}</text>')

    def save(self, name):
        with open(name, "w", encoding="utf-8") as g:
            g.write("\n".join(self.out + ["</svg>"]) + "\n")
        print(name, "written")


# ---------- seven disks and six disks ----------
s = 2 + 2 / R3                                          # side of the regular hexagon
h = s * R3 / 2                                          # half of its height


def hexagon(low, high):
    """The part of the strip low <= y <= high between the four slanted sides of the regular hexagon."""
    def half_width(y):
        return s - abs(y) / R3
    return [(-half_width(low), low), (half_width(low), low), (s, 0), (half_width(high), high), (-half_width(high), high), (-s, 0)]


a = Picture(880, 440, "Seven disks in the regular hexagon, and six disks in a smaller hexagon", 50)
grey = "#cfcfcf"
a.x0, a.y0 = 220, 250
a.polygon(hexagon(-h, h))
for j in (-1, 0, 1):
    for x in range(-(2 - abs(j)), 3 - abs(j), 2):
        a.disk((x, j * R3), grey if j == -1 else "white")
a.text((0, -h), "7 disks, area 12 + 8√3 ≈ 25.86", 0, 34)
a.x0 = 660
a.polygon(hexagon(-h + R3, h + R3))
for j in (0, 1):
    for x in range(-(2 - abs(j)), 3 - abs(j), 2):
        a.disk((x, j * R3))
a.disk((0, 2 * R3), grey)
a.polygon(hexagon(-h, h), 1.2, "6,5")
a.text((0, -h), "6 disks, area 12 + 6√3 ≈ 22.39", 0, 34)
a.save("hexagons.svg")

# ---------- ten disks in a triangle ----------
b = Picture(560, 440, "Ten disks in an equilateral triangle, with the triangle of their centres", 46)
b.x0, b.y0 = 280 - 3 * 46, 340
side = 6 + 2 * R3
b.polygon([(-R3, -1), (6 + R3, -1), (3, -1 + side * R3 / 2)])
for j in range(4):
    for i in range(4 - j):
        b.disk((2 * i + j, j * R3))
b.polygon([(0, 0), (6, 0), (3, 3 * R3)], 1.6, "7,5")
b.text((3, -1), "10 disks, side 6 + 2√3 ≈ 9.46, area 18 + 12√3 ≈ 38.78", 0, 34)
b.save("triangle.svg")
