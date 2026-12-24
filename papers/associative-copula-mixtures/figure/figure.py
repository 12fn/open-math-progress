"""Draws the two pictures: blocks (mass of an ordinal sum of W, and the shift of a square) and loop (the four segments
of the copula of Section 5 and the six-step loop), as .tikz for the paper and .svg for the README. Numbers are exact fractions.
  python3 figure.py          writes the files
  python3 figure.py check    compares them with the stored files and writes nothing"""
import os
import sys
from fractions import Fraction as F

here = os.path.dirname(os.path.abspath(__file__))
RED, BLUE, GREY, DARK = "C23B22", "1F5FA8", "A8A8A8", "404040"


class Pic:
    """Collects lines, dots and labels in the units of the panel; writes them as TikZ and as SVG."""
    def __init__(self, width, height, scale_cm, scale_px):
        self.w, self.h, self.cm, self.px, self.tikz, self.svg = width, height, scale_cm, scale_px, [], []
        self.ox = self.oy = F(0)
        self.f = F(1)

    def panel(self, ox, oy, factor):
        self.ox, self.oy, self.f = F(ox), F(oy), F(factor)

    def at(self, x, y):
        return self.ox + self.f * F(x), self.oy + self.f * F(y)

    def t(self, p):
        return "({:.3f},{:.3f})".format(float(p[0]) * self.cm, float(p[1]) * self.cm)

    def s(self, p):
        return "{:.1f}".format(30 + float(p[0]) * self.px), "{:.1f}".format(20 + float(self.h - p[1]) * self.px)

    def line(self, a, b, colour=DARK, width=0.5, dash=False, arrow=False):
        a, b = self.at(*a), self.at(*b)
        opt = "draw={},line width={}pt".format("c" + colour, width) + (",dashed" if dash else "") + (",->,>=stealth" if arrow else "")
        self.tikz.append(r"\draw[{}] {} -- {};".format(opt, self.t(a), self.t(b)))
        (x1, y1), (x2, y2) = self.s(a), self.s(b)
        extra = (' stroke-dasharray="4 3"' if dash else "") + (' marker-end="url(#a)"' if arrow else "")
        self.svg.append('<line x1="{}" y1="{}" x2="{}" y2="{}" stroke="#{}" stroke-width="{}"{}/>'.format(x1, y1, x2, y2, colour, width * 1.5, extra))

    def box(self, a, b, colour, fill=False):
        a, b = self.at(*a), self.at(*b)
        self.tikz.append(r"\draw[draw={0},line width=.6pt{1}] {2} rectangle {3};".format("c" + colour, ",fill=c" + colour + "!18" if fill else "", self.t(a), self.t(b)))
        (x1, y1), (x2, y2) = self.s(a), self.s(b)
        self.svg.append('<rect x="{}" y="{}" width="{:.1f}" height="{:.1f}" fill="#{}" fill-opacity="{}" stroke="#{}"/>'.format(
            x1, y2, float(x2) - float(x1), float(y1) - float(y2), colour, 0.18 if fill else 0, colour))

    def dot(self, p, colour, text=None):
        p = self.at(*p)
        self.tikz.append(r"\node[circle,inner sep=0pt,minimum size=.36cm,draw={0},fill={1},text={2},font=\footnotesize] at {3} {{{4}}};".format(
            "c" + colour, "c" + colour, "white", self.t(p), "$" + text + "$"))
        x, y = self.s(p)
        self.svg.append('<circle cx="{}" cy="{}" r="9" fill="#{}"/><text x="{}" y="{:.1f}" fill="white" font-size="15" text-anchor="middle">{}</text>'.format(
            x, y, colour, x, float(y) + 5, text.replace("-", "\u2212")))

    def label(self, p, tex, plain, anchor="center", dx=0, dy=0):
        x, y = self.at(*p)
        self.tikz.append(r"\node[anchor={},inner sep=2pt,font=\footnotesize] at {} {{{}}};".format(anchor, self.t((x, y)), tex))
        sx, sy = self.s((x, y))
        side = {"west": "start", "east": "end"}.get(anchor.split()[-1], "middle")
        down = {"north": 14, "south": -5}.get(anchor.split()[0], 5)
        shift = {"west": 4, "east": -4}.get(anchor.split()[-1], 0)
        self.svg.append('<text x="{:.1f}" y="{:.1f}" font-size="13" text-anchor="{}">{}</text>'.format(float(sx) + shift + dx, float(sy) + down + dy, side, plain))

    def out(self):
        colours = "".join(r"\definecolor{c%s}{HTML}{%s}" % (c, c) for c in (RED, BLUE, GREY, DARK))
        tikz = "\\begin{tikzpicture}\n" + colours + "\n" + "\n".join(self.tikz) + "\n\\end{tikzpicture}\n"
        w, h = 60 + float(self.w) * self.px, 50 + float(self.h) * self.px
        svg = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {0:.0f} {1:.0f}" width="{0:.0f}" height="{1:.0f}" font-family="sans-serif">\n'
               '<defs><marker id="a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0 0L10 5L0 10z" fill="#{2}"/></marker></defs>\n'
               '<rect width="100%" height="100%" fill="white"/>\n').format(w, h, DARK) + "\n".join(self.svg) + "\n</svg>\n"
        return tikz, svg


def blocks():
    p = Pic(F(1), F(1), 5.2, 340)
    ends = [F(0), F(1, 5), F(9, 10), F(1)]
    h, q = F(1, 10), (F(3, 10), F(7, 10))
    p.line((0, 0), (1, 1), GREY, 0.4, dash=True)
    for a, b in zip(ends, ends[1:]):
        p.box((a, a), (b, b), GREY)
    p.box(q, (q[0] + h, q[1] + h), BLUE, True)
    p.box((q[0] + h, q[1] - h), (q[0] + 2 * h, q[1]), RED, True)
    for a, b in zip(ends, ends[1:]):
        p.line((a, b), (b, a), DARK, 1.4)
    p.box((0, 0), (1, 1), DARK)
    p.label((q[0], q[1] + h / 3), "$Q$", "Q", "east")
    p.label((q[0] + 2 * h, q[1]), "$Q+(h,-h)$", "Q + (h, \u2212h)", "south west")
    for e, tex, plain in ((F(1, 5), r"\frac15", "1/5"), (F(9, 10), r"\frac9{10}", "9/10")):
        p.label((e, 0), "$" + tex + "$", plain, "north")
    p.label((0, 0), "$0$", "0", "north")
    p.label((1, 0), "$1$", "1", "north west")
    p.label((F(1, 2), 0), "$u$", "u", "north")
    p.label((0, F(1, 2)), "$v$", "v", "east")
    return p


def loop():
    p = Pic(F(23, 10), F(1), 5.2, 300)
    radii = [F(1, 5), F(1, 4), F(3, 10), F(1)]
    p.line((0, 0), (F(105, 100), 0), DARK, 0.5), p.line((0, 0), (0, F(105, 100)), DARK, 0.5)
    for r in radii:
        p.line((0, r), (r, 0), DARK, 1.2)
    p.box((0, 0), (F(7, 20), F(7, 20)), BLUE)
    p.label((F(1, 2), F(1, 2)), "$s+t=1$", "s + t = 1", "south west")
    p.label((1, 0), "$s=\\varphi(u)$", "s = \u03c6(u)", "north")
    p.label((0, 1), "$t=\\varphi(v)$", "t = \u03c6(v)", "south west")
    p.panel(F(13, 10), 0, F(20, 7))
    p.box((0, 0), (F(7, 20), F(7, 20)), BLUE)
    for r in radii[:3]:
        p.line((0, r), (r, 0), GREY, 1.4)
    for r, tex, plain in ((radii[0], r"\frac15", "1/5"), (radii[1], r"\frac14", "1/4"), (radii[2], r"\frac3{10}", "3/10")):
        p.label((r, 0), "$" + tex + "$", plain, "north")
    x1 = F(12, 100)
    r1, r2, r3 = radii[:3]
    y1, y2 = r1 - x1, r2 - x1
    x2 = r3 - y2
    y3 = r1 - x2
    x3 = r2 - y3
    assert x3 + y1 == r3
    pts = [(x1, y1), (x1, y2), (x2, y2), (x2, y3), (x3, y3), (x3, y1)]
    for a, b in zip(pts, pts[1:] + pts[:1]):
        p.line(a, b, DARK, 0.7, dash=True)
    for k, z in enumerate(pts):
        p.dot(z, RED if k % 2 == 0 else BLUE, "+" if k % 2 == 0 else "-")
    return p


if __name__ == "__main__":
    bad = False
    for name, pic in (("blocks", blocks()), ("loop", loop())):
        for ext, text in zip(("tikz", "svg"), pic.out()):
            path = os.path.join(here, name + "." + ext)
            if sys.argv[1:] == ["check"]:
                with open(path, encoding="utf-8") as f:
                    if f.read() != text:
                        bad = True
                        print("different:", name + "." + ext)
            else:
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
    if bad:
        sys.exit(1)
    if sys.argv[1:] == ["check"]:
        print("figures agree with figure.py")
