"""Draws unfolding.tikz and testpoint.tikz (paper) and strip.svg (README) from computed coordinates.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import cmath
import math
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "check"))
import tetra as te

S3 = math.sqrt(3)
HEAD = [r"\definecolor{hot}{HTML}{C23B22}\definecolor{cool}{HTML}{1F5F8B}"]


def pt(z):
    return f"({z.real:.4f},{z.imag:.4f})"


def poly(style, *zs, close=True):
    return rf"\draw[{style}] " + " -- ".join(map(pt, zs)) + (" -- cycle;" if close else ";")


def dot(z, label, where, style="black"):
    return rf"\fill[{style}] {pt(z)} circle[radius=1.4pt] node[{where},{style}] {{${label}$}};"


def arc(centre, radius, start, end, style, label, shift=.05, at=.5):
    s, e = math.degrees(start), math.degrees(end)
    m = centre + cmath.rect(radius + shift, start + at * (end - start))
    return (rf"\draw[{style}] {pt(centre + cmath.rect(radius, start))} arc[start angle={s:.3f},end angle={e:.3f},radius={radius}];"
            rf"\node[{style.split(',')[0]},font=\footnotesize] at {pt(m)} {{${label}$}};")


def unfolding():
    """The tetrahedron a, b = (-1/2, 0, 0), (1/2, 0, 0), c = (0.02, 0.72, 0.44), d = (-0.05, 0.70, -0.40) and a point y of bcd."""
    L = te.edges_from_points([(-.5, 0, 0), (.5, 0, 0), (.02, .72, .44), (-.05, .70, -.40)])
    assert max(map(max, L)) == L[0][1] == 1
    y = (0.0, .10, .60, .30)
    pos = te.face_layout(L, 0)
    b, c, d = pos[1], pos[2], pos[3]
    a = te.other_side(c, d, L[2][0], L[3][0], b)
    Y = y[1] * b + y[2] * c + y[3] * d
    turn = abs(b - a) / (b - a)
    b, c, d, Y = [(z - a) * turn for z in (b, c, d, Y)]
    if c.imag < 0:
        b, c, d, Y = [z.conjugate() for z in (b, c, d, Y)]
    a = 0j
    assert abs(te.rho(L, te.vertex(0), y) - abs(Y)) < 1e-12        # the shortest path from a to y crosses cd
    b1 = te.other_side(a, c, L[0][1], L[2][1], d)
    b2 = te.other_side(a, d, L[0][1], L[3][1], c)
    t = te.cross(c, d - c) / te.cross(Y, d - c)
    z, l, C = t * Y, b.real, b.real / 2
    assert 0 < t < 1 and Y.imag > 0 and abs(abs(b1) - 1) < 1e-12 and abs(abs(b2) - 1) < 1e-12
    phi = cmath.phase(b1)
    o = [r"\begin{tikzpicture}[x=3.5cm,y=3.5cm,line join=round,font=\small]"] + HEAD
    o += [poly("draw=none,fill=black!7", a, c, d), poly("draw=none,fill=black!14", b, c, d)]
    o += [poly("black!55,dashed", a, c, b1), poly("black!55,dashed", a, d, b2)]
    o += [poly("black!80", a, c, b, d), poly("black!80", c, d, close=False), poly("black!40,dotted", a, b, close=False)]
    o += [poly("hot,very thick", a, Y, close=False), poly("cool,thick", Y, b, close=False)]
    o += [arc(a, .30, 0, phi, "hot,->", r"\varphi", at=.72), arc(a, .22, cmath.phase(Y), cmath.phase(b2), "black!70,->", r"\varphi_2", .085)]
    o += [dot(a, "a'", "left"), dot(b, "b", "right"), dot(c, "c", "above right"), dot(d, "d", "below right"), dot(b1, "b_1", "left"),
          dot(b2, "b_2", "left"), dot(z, "z", "below right=-1pt and 0pt"), dot(Y, "y", "above right=-1pt and -1pt", "hot")]
    face = lambda s, *q: rf"\node[black!60,font=\footnotesize] at {pt(sum(q) / 3)} {{${s}$}};"
    o += [face("abc", a, c, b1), face("abd", a, d, b2)]
    o += [rf"\node[black!60,font=\footnotesize] at {pt(.12 * a + .22 * c + .66 * d)} {{$acd$}};",
          rf"\node[black!60,font=\footnotesize] at {pt(.32 * b + .1 * c + .58 * d)} {{$bcd$}};",
          rf"\node[cool] at {pt((Y + b) / 2 + .045j)} {{$s$}};", rf"\node[hot] at {pt(.62 * Y + .05j)} {{$r$}};"]
    return "\n".join(o + [r"\end{tikzpicture}"]) + "\n"


def testpoint():
    """The borderline case ca = cb = 1 (so omega = S = 60 + A) with A = 34 degrees, y at height 1/5 below c."""
    A, v = math.radians(34), .2
    C = math.cos(A)
    S = A + math.pi / 3
    c, b, b1, Y = complex(C, math.sin(A)), complex(2 * C), cmath.rect(1, S), complex(C, v)
    o1 = b1 / 2
    F = abs(Y - o1) ** 2
    K = math.sqrt(4 * F / 3)
    X = complex(2 * C - math.sqrt(K * K - v * v), v)
    spiral = c + (Y - c) * 2 / S3 * cmath.rect(1, -math.pi / 6)
    assert abs(X - spiral) < 1e-12 and abs(b1 - c - (o1 - c) * 2 / S3 * cmath.rect(1, -math.pi / 6)) < 1e-12
    assert abs(abs(X - b1) - K) < 1e-12 and K > 1
    o = [r"\begin{tikzpicture}[x=3.5cm,y=3.5cm,line join=round,font=\small]"] + HEAD
    o += [poly("draw=black!50,fill=black!8", 0j, c, b1), poly("black!80", 0j, c, b, close=False), poly("black!40,dotted", 0j, b, close=False)]
    lo, hi = math.pi - .42, math.pi + .16
    o += [rf"\draw[cool,dashed] {pt(b + cmath.rect(K, lo))} arc[start angle={math.degrees(lo):.3f},end angle={math.degrees(hi):.3f},radius={K:.4f}];"]
    o += [poly("black!45,thin", c, o1, close=False), poly("black!45,thin", c, Y, close=False), poly("black!45,thin", c, X, close=False)]
    o += [poly("hot,very thick", o1, Y, close=False), poly("cool,very thick", b1, X, close=False), poly("cool,very thick", X, b, close=False)]
    o += [rf"\node[hot] at {pt(o1 + .24 * (Y - o1) - .085j)} {{$\sqrt F$}};", rf"\node[cool] at {pt(b1 + .22 * (X - b1) + .085)} {{$K$}};",
          rf"\node[cool] at {pt((X + b) / 2 + .07j)} {{$K$}};"]
    o += [arc(0j, .16, 0, S, "black!70,->", r"\omega", .055, .72)]
    o += [dot(0j, "a'", "left"), dot(b, "b", "right"), dot(c, "c", "above right"), dot(b1, "b_1", "left"), dot(o1, r"o_1", "left", "hot"),
          dot(Y, "y", "right=1pt", "hot"), dot(X, "X_b", "below left=-1pt and 1pt", "cool")]
    return "\n".join(o + [r"\end{tikzpicture}"]) + "\n"


def strip():
    """The regular tetrahedron with edge 1, unfolded: four triangles in a row."""
    u, h, x0, y0 = 170, 170 * S3 / 2, 70, 60
    P = lambda i, j: (x0 + u * (i + j / 2), y0 + h * (1 - j))       # lattice point i + j w, j = 0 below, 1 above
    low, top = ["a", "b", "a"], ["d", "c", "d"]
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {x0 + 3 * u + 60} {y0 + h + 95:.0f}" font-family="Georgia, serif" font-size="19">',
         '<rect width="100%" height="100%" fill="#ffffff"/>']
    line = lambda p, q, col, wd, extra="": f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{col}" stroke-width="{wd}"{extra}/>'
    ball = lambda p, col: f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="5.5" fill="{col}"/>'
    text = lambda x, y, t, col="#333333", a="middle": f'<text x="{x:.1f}" y="{y:.1f}" fill="{col}" text-anchor="{a}">{t}</text>'
    outline = [P(0, 0), P(2, 0), P(2, 1), P(0, 1)]
    s.append('<polygon points="' + " ".join(f"{x:.1f},{y:.1f}" for x, y in outline) + '" fill="#f1efe9" stroke="#444444" stroke-width="2"/>')
    s += [line(P(1, 0), P(0, 1), "#999999", 1.5), line(P(1, 0), P(1, 1), "#999999", 1.5), line(P(2, 0), P(1, 1), "#999999", 1.5)]
    mid = lambda p, q: ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
    m1, m2 = mid(P(0, 0), P(1, 0)), mid(P(0, 1), P(1, 1))
    centre = ((P(1, 0)[0] + P(2, 0)[0] + P(1, 1)[0]) / 3, (2 * P(0, 0)[1] + P(0, 1)[1]) / 3)
    far = P(2, 1)
    s += [line(m1, m2, "#1f5f8b", 3.5), line(far, centre, "#c23b22", 3.5), ball(m1, "#1f5f8b"), ball(m2, "#1f5f8b"), ball(far, "#c23b22"), ball(centre, "#c23b22")]
    s += [text(P(i, 0)[0], P(i, 0)[1] + 26, low[i]) for i in range(3)] + [text(P(i, 1)[0], P(i, 1)[1] - 12, top[i]) for i in range(3)]
    a = mid(m1, m2)
    s += [text(a[0] - 10, a[1] - 4, "1", "#1f5f8b", "end"), text(P(2, .5)[0] + 14, P(2, .5)[1] + 22, "2/√3 ≈ 1.155", "#c23b22", "start")]
    s += [text(x0 + 1.5 * u, y0 + h + 70, "Four triangles in a row: the regular tetrahedron, cut open and laid flat")]
    return "\n".join(s + ["</svg>"]) + "\n"


def main():
    ok = True
    for name, make in (("unfolding.tikz", unfolding), ("testpoint.tikz", testpoint), ("strip.svg", strip)):
        path, new = os.path.join(here, name), make()
        if sys.argv[1:] == ["check"]:
            with open(path, encoding="utf-8") as f:
                ok &= f.read() == new
        else:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
    print("figures: " + ("ok" if ok else "DIFFERENT"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
