"""Writes figure.svg into the current folder. Standard library only."""
import cmath
import math

INK, GREY, BLUE, RED = "#111", "#8a8a8a", "#1f5fa8", "#b8470f"
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 530" width="1000" height="530"'
       ' font-family="Helvetica,Arial,sans-serif" font-size="16" fill="%s">' % INK,
       "<title>Left: a focus P of the Steiner circumellipse gives six points on a circle. Right: the same for the vertices of three hyperbolas</title>",
       '<rect width="1000" height="530" fill="white"/>']


class Part:
    def __init__(self, x, y, unit):
        self.x, self.y, self.unit = x, y, unit

    def at(self, z):
        return self.x + self.unit * z.real, self.y - self.unit * z.imag

    def poly(self, pts, colour, width=2.0, dash="", closed=True, fill="none"):
        t = " ".join("%.1f,%.1f" % self.at(z) for z in pts)
        out.append('<%s points="%s" fill="%s" stroke="%s" stroke-width="%s" stroke-linejoin="round"%s/>' % (
            "polygon" if closed else "polyline", t, fill, colour, width, ' stroke-dasharray="%s"' % dash if dash else ""))

    def circle(self, z, r, colour, width=2.0, dash=""):
        out.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="none" stroke="%s" stroke-width="%s"%s/>' % (
            *self.at(z), r * self.unit, colour, width, ' stroke-dasharray="%s"' % dash if dash else ""))

    def ellipse(self, centre, m, n, turn, colour, width=1.8, dash=""):
        x, y = self.at(centre)
        out.append('<ellipse cx="%.1f" cy="%.1f" rx="%.1f" ry="%.1f" transform="rotate(%.2f %.1f %.1f)" fill="none" stroke="%s" stroke-width="%s"%s/>' % (
            x, y, m * self.unit, n * self.unit, -math.degrees(turn), x, y, colour, width, ' stroke-dasharray="%s"' % dash if dash else ""))

    def dot(self, z, colour=INK, r=4.0, fill=None):
        out.append('<circle cx="%.1f" cy="%.1f" r="%s" fill="%s" stroke="%s" stroke-width="1.6"/>' % (*self.at(z), r, fill or colour, colour))

    def label(self, z, text, dx, dy, colour=INK, anchor="middle"):
        x, y = self.at(z)
        out.append('<text x="%.1f" y="%.1f" text-anchor="%s" fill="%s">%s</text>' % (x + dx, y + dy, anchor, colour, text))


def steiner(T):
    """Centre, half axes, direction and foci of the Steiner circumellipse."""
    G = sum(T) / 3
    q = sum((z - G) ** 2 for z in T) * 2 / 3                         # c^2 e^(2 i turn)
    s = sum(abs(z - G) ** 2 for z in T) * 2 / 3                      # m^2 + n^2
    f = cmath.sqrt(q)
    return G, math.sqrt((s + abs(q)) / 2), math.sqrt((s - abs(q)) / 2), cmath.phase(f), G + f, G - f


# left: the example of the text
L = Part(275, 250, 26)
T = [5 + 0j, complex(-2.5, 1.5 * math.sqrt(3)), complex(-2.5, -1.5 * math.sqrt(3))]
G, m, n, turn, P, Q = steiner(T)
if abs(P - 4) > 1:
    P, Q = Q, P
d = [abs(P - X) for X in T]
u = [(P - X) / abs(P - X) for X in T]
six = [(X, X + d[i] * u[j]) for i, X in enumerate(T) for j in range(3) if j != i]
O = G - (P - G) / 2
L.circle(O, max(abs(z - O) for _, z in six), RED, 2.2)
L.ellipse(G, m, n, turn, BLUE)
for X, z in six:
    L.poly([X, z], GREY, 1.4, "5,4", False)
for X in T:
    L.poly([P, X], INK, 1.1, "", False)
L.poly(T, INK)
for _, z in six:
    L.dot(z, RED, 4.5, "white")
for z in (P, Q):
    L.dot(z, BLUE)
L.dot(O, RED, 3)
L.label(P, "P", -13, 6, BLUE)
L.label(Q, "Q", -13, 6, BLUE)
L.label(T[0], "A", 1, 24)
L.label(T[1], "B", -8, -10)
L.label(T[2], "C", -8, 20)
L.label((P + T[1]) / 2, "7", 5, -7)
L.label((P + T[2]) / 2, "7", 5, 18)
L.label((P + T[0]) / 2, "1", 0, -12)
out.append('<text x="240" y="512" text-anchor="middle">PA = 1, PB = PC = 7: the six points lie on a circle.</text>')

# right: a triangle, its point X55, the reflections, the six vertices
R = Part(560, 335, 46)
S = [complex(1.9, 5.2), 0j, 8.6 + 0j]
a, b, c = abs(S[1] - S[2]), abs(S[2] - S[0]), abs(S[0] - S[1])
s = (a + b + c) / 2
w = [a * a * (s - a), b * b * (s - b), c * c * (s - c)]
P = sum(x * z for x, z in zip(w, S)) / sum(w)
g = [1 / (s - a), 1 / (s - b), 1 / (s - c)]
X7 = sum(x * z for x, z in zip(g, S)) / sum(g)


def reflect(P, U, V):
    return U + ((P - U) / (V - U)).conjugate() * (V - U)


T = [reflect(P, S[1], S[2]), reflect(P, S[2], S[0]), reflect(P, S[0], S[1])]
G, m, n, turn, f1, f2 = steiner(T)
six = []
for i in range(3):
    Y, Z = T[(i + 1) % 3], T[(i + 2) % 3]
    h = (abs(P - Y) - abs(P - Z)) / 2 / abs(Y - Z) * (Z - Y)
    six += [(Y + Z) / 2 + h, (Y + Z) / 2 - h]
    # the hyperbola with foci Y, Z through P, both branches
    k, e = abs(h), abs(Y - Z) / 2
    for sign in (1, -1):
        v = [(Y + Z) / 2 + (Z - Y) / abs(Z - Y) * complex(sign * k * math.cosh(t / 20), math.sqrt(e * e - k * k) * math.sinh(t / 20)) for t in range(-60, 61)]
        v = [z for z in v if abs(z - X7) < 4.3]
        if len(v) > 1:
            R.poly(v, GREY, 1.3, "", False)
R.ellipse(G, m, n, turn, BLUE)
R.circle(X7, abs(six[0] - X7), RED, 2.2)
R.poly(S, GREY, 1.6, "7,5")
R.poly(T, INK)
for z in six:
    R.dot(z, RED, 4.5, "white")
R.dot(X7, RED, 3)
R.dot(f1, BLUE)
R.dot(f2, BLUE)
other = f2 if abs(f1 - P) < abs(f2 - P) else f1
R.label(P, "P", 12, -9, BLUE)
R.label(other, "Q", 12, 18, BLUE)
R.label(T[0], "A\u2032", 2, 21)
R.label(T[1], "B\u2032", 14, -2)
R.label(T[2], "C\u2032", -14, -2)
R.label(S[0], "A", 0, -8, GREY)
R.label(S[1], "B", -12, 8, GREY)
R.label(S[2], "C", 13, 8, GREY)
out.append('<text x="745" y="512" text-anchor="middle">P = X55 of the dashed triangle ABC, reflected in its sides.</text>')
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("figure.svg written")
