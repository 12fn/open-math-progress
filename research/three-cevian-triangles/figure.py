"""Writes figure.svg into the current folder: the example of README.md. Black, white and grey. Standard library only."""
from fractions import Fraction as F

U = 430                                                 # length of BC
ORIGIN = [(40, 455), (520, 455)]                        # place of B in the two parts of the picture
A, B, C = (F(2, 5), F(19, 20)), (F(0), F(0)), (F(1), F(0))


def cut(P, Q, t):
    return tuple((x + t * y) / (1 + t) for x, y in zip(P, Q))


def meet(P, Q, R, S):
    a, b, c, d = Q[0] - P[0], Q[1] - P[1], S[0] - R[0], S[1] - R[1]
    t = ((R[0] - P[0]) * d - (R[1] - P[1]) * c) / (a * d - b * c)
    return (P[0] + t * a, P[1] + t * b)


D, E, G = cut(B, C, 2), cut(C, A, 2), cut(A, B, 3)      # G is the point F of the text
K, L, M = cut(B, C, 1), cut(C, A, 1), cut(A, B, 1)
N, Q, P = meet(A, K, E, G), meet(B, L, D, G), meet(C, M, D, E)
R, S, T = meet(D, N, E, Q), meet(G, P, E, Q), meet(G, P, D, N)
G1, G2, G3 = meet(B, E, C, G), meet(A, D, C, G), meet(A, D, B, E)
V1, V2, V3 = meet(G2, T, G3, R), meet(G1, S, G3, R), meet(G1, S, G2, T)

out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 990 530" width="990" height="530"'
       ' font-family="Helvetica,Arial,sans-serif" font-size="16" fill="black">',
       "<title>Three triangles made from cevians: the lines G1S, G2T and G3R meet on the lines AK, BL and CM</title>",
       '<rect width="990" height="530" fill="white"/>']


def at(p, part):
    return round(ORIGIN[part][0] + U * float(p[0]), 1), round(ORIGIN[part][1] - U * float(p[1]), 1)


def line(part, p, q, colour="black", width=1.2, dash="", longer=0.0):
    e = (longer * float(q[0] - p[0]), longer * float(q[1] - p[1]))
    (x1, y1), (x2, y2) = at((float(p[0]) - e[0], float(p[1]) - e[1]), part), at((float(q[0]) + e[0], float(q[1]) + e[1]), part)
    out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{colour}" stroke-width="{width}"'
               + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")


def dot(part, p, r=3.4, white=False):
    x, y = at(p, part)
    out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{"white" if white else "black"}" stroke="black" stroke-width="1.3"/>')


def label(part, p, text, dx, dy, anchor="middle"):
    x, y = at(p, part)
    out.append(f'<text x="{x + dx:.1f}" y="{y + dy:.1f}" text-anchor="{anchor}">{text}</text>')


def corners(part):
    pts = " ".join("%.1f,%.1f" % at(p, part) for p in (A, B, C))
    out.append(f'<polygon points="{pts}" fill="none" stroke="black" stroke-width="2" stroke-linejoin="round"/>')
    label(part, A, "A", 0, -8)
    label(part, B, "B", -12, 8)
    label(part, C, "C", 12, 8)


# left: the given lines
for p, q in ((A, D), (B, E), (C, G)):
    line(0, p, q, "#888", 1.4)
for p, q in ((D, E), (E, G), (G, D)):
    line(0, p, q, "black", 1.2, "7,4")
for p, q in ((A, K), (B, L), (C, M)):
    line(0, p, q)
corners(0)
for p, t, dx, dy in ((D, "D", 0, 20), (K, "K", 0, 20), (E, "E", 13, 0), (L, "L", 13, 0), (G, "F", -13, 2), (M, "M", -14, 2)):
    dot(0, p)
    label(0, p, t, dx, dy)
for p, t, dx, dy in ((N, "N", -12, -5), (Q, "Q", -2, 20), (P, "P", 14, 4)):
    dot(0, p, 4, True)
    label(0, p, t, dx, dy)
label(0, (F(1, 2), F(0)), "The lines AK, BL, CM meet in one point.", 0, 58)

# right: the new triangle
out.append('<polygon points="%s" fill="#dcdcdc" stroke="none"/>' % " ".join("%.1f,%.1f" % at(p, 1) for p in (V1, V2, V3)))
for p, q in ((A, D), (B, E), (C, G)):
    line(1, p, q, "#888", 1.4)
for p, q in ((D, N), (E, Q), (G, P)):
    line(1, p, q, "black", 1.2, "2,4")
for p, q in ((A, K), (B, L), (C, M)):
    line(1, p, q)
line(1, G1, V3, "black", 2.8, "", 0.12)
line(1, G2, V1, "black", 2.8, "", 0.10)
line(1, G3, V2, "black", 2.8, "", 0.12)
corners(1)
for p, t, dx, dy in ((D, "D", 0, 20), (K, "K", 0, 20), (E, "E", 13, 0), (L, "L", 13, 0), (G, "F", -13, 2), (M, "M", -14, 2)):
    label(1, p, t, dx, dy)
for p, t, dx, dy in ((G1, "G1", -8, -10), (G2, "G2", 21, 3), (G3, "G3", 20, 2)):
    dot(1, p, 3.4)
    label(1, p, t, dx, dy)
for p, t, dx, dy in ((R, "R", 15, 9), (S, "S", -2, -9), (T, "T", 13, 17)):
    dot(1, p, 3.4)
    label(1, p, t, dx, dy)
for p in (V1, V2, V3):
    dot(1, p, 5.2, True)
label(1, (F(1, 2), F(0)), "Bold: G1S, G2T, G3R. Circles: where they meet.", 0, 58)
out.append("</svg>")
with open("figure.svg", "w", encoding="utf-8") as g:
    g.write("\n".join(out) + "\n")
print("figure.svg written")
