"""Draws the two figures, as TikZ for the paper and as SVG for the README. Usage: figure.py [check]."""
import math, sys
from pathlib import Path
import numpy as np
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'check'))
from model import pair, comb, spider, line, nonspatial

BLUE, ORANGE, AQUA, VIOLET, INK, GREY = '257de0', 'f47230', '00b894', '6a4ce2', '222222', '9c9c9c'
LIGHT, DARK = '84b9f3', '0e3d7e'  # with BLUE: an ordered ramp for the three values of p
COL = dict(blue=BLUE, orange=ORANGE, aqua=AQUA, violet=VIOLET, ink=INK, grey=GREY, light=LIGHT, dark=DARK)


class Picture:
    """Units: points, y upwards."""
    def __init__(self, w, h):
        self.w, self.h, self.svg, self.tikz = w, h, [], []

    def line(self, pts, col, width=.8, arrow=0, dash=False):
        s = ' '.join('%.1f,%.1f' % (x, self.h-y) for x, y in pts)
        mark = ' marker-end="url(#a)"' if arrow else ''
        if arrow == 2: mark += ' marker-start="url(#b)"'
        self.svg.append('<polyline points="%s" fill="none" stroke="#%s" stroke-width="%.1f" stroke-linejoin="round"%s%s/>'
                        % (s, COL[col], width, mark, ' stroke-dasharray="4 3"' if dash else ''))
        opt = {0: '', 1: '->,', 2: '<->,'}[arrow] + ('dashed,' if dash else '')
        self.tikz.append('\\draw[%s%s,line width=%.1fpt,line join=round] %s;' % (opt, 'bn'+col, width, ' -- '.join('(%.1f,%.1f)' % p for p in pts)))

    def node(self, x, y, col='ink', rad=3.2):
        self.svg.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="#%s"/>' % (x, self.h-y, rad, COL[col]))
        self.tikz.append('\\fill[bn%s] (%.1f,%.1f) circle (%.1fpt);' % (col, x, y, rad))

    def text(self, x, y, plain, tex=None, at='middle', size=9):
        self.svg.append('<text x="%.1f" y="%.1f" font-size="%.1f" text-anchor="%s" fill="#222222">%s</text>' % (x, self.h-y+3, size, at, plain))
        self.tikz.append('\\node[%sinner sep=0pt,text height=5pt,text depth=1pt,font=\\footnotesize] at (%.1f,%.1f) {%s};' % ({'middle': '', 'start': 'anchor=west,', 'end': 'anchor=east,'}[at], x, y, tex or plain))

    def out(self, title):
        head = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" font-family="Helvetica, Arial, sans-serif" role="img" aria-label="%s">\n'
                '<defs><marker id="a" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path d="M1 1L7 4L1 7" fill="none" stroke="#222222"/></marker>'
                '<marker id="b" viewBox="0 0 8 8" refX="1" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path d="M7 1L1 4L7 7" fill="none" stroke="#222222"/></marker></defs>\n'
                '<rect width="100%%" height="100%%" fill="#ffffff"/>\n') % (self.w, self.h, 2*self.w, title)
        cols = ''.join('\\definecolor{bn%s}{HTML}{%s}' % (k, v.upper()) for k, v in COL.items())
        return head + '\n'.join(self.svg) + '\n</svg>\n', cols + '\n\\begin{tikzpicture}[x=1pt,y=1pt]\n' + '\n'.join(self.tikz) + '\n\\end{tikzpicture}\n'


def networks():
    P = Picture(400, 104); g = 5

    def link(a, b, arrow=0):
        (x, y), (u, v) = a, b; d = math.hypot(u-x, v-y); dx, dy = (u-x)/d*g, (v-y)/d*g
        P.line([(x+dx, y+dy), (u-dx, v-dy)], 'ink', .8, arrow)
    # pairs
    for i in range(3):
        a, b = (14+20*i, 40), (14+20*i, 72); link(a, b); P.node(*a); P.node(*b)
    P.text(34, 8, 'pairs')
    # one-sided line
    pts = [(92+22*i, 56) for i in range(5)]
    for a, b in zip(pts, pts[1:]): link(a, b, 1)
    link((74, 56), pts[0], 1); link(pts[-1], (198, 56), 1)
    for a in pts: P.node(*a)
    P.text(136, 8, 'one-sided line')
    # comb
    pts = [(222+20*i, 40) for i in range(4)]
    for a, b in zip(pts, pts[1:]): link(a, b)
    link((208, 40), pts[0]); link(pts[-1], (296, 40))
    for x, y in pts: link((x, y), (x, 72)); P.node(x, y); P.node(x, 72)
    P.text(252, 8, 'comb')
    # spider
    c = (350, 58); P.node(*c)
    for i in range(7):
        t = 2*math.pi*i/7 + math.pi/2; m = (c[0]+20*math.cos(t), c[1]+20*math.sin(t)); e = (c[0]+39*math.cos(t), c[1]+39*math.sin(t))
        link(c, m); link(m, e); P.node(*m); P.node(*e)
    P.text(350, 8, 'spider')
    return P.out('Four networks: pairs, one-sided line, comb, spider')


def curves():
    P = Picture(432, 176); q = 1.
    # left panel: levels
    X, Y, W, H, T = 28, 30, 132, 120, 20.
    for v in (0, 25, 50, 75, 100):
        y = Y+H*v/100; P.line([(X, y), (X+W, y)], 'grey', .3); P.text(X-4, y, '%d%%' % v, '%d\\%%' % v, 'end', 8)
    for t in (0, 5, 10, 15, 20): P.text(X+W*t/T, Y-9, str(t), size=8)
    P.text(X+W/2, 8, 'time t', 'time $t$'); P.text(X+W/2, 166, 'adoption level, r = 1/2', 'adoption level, $r=1/2$')
    ts = np.linspace(0, T, 61); p, r = .02, .5
    for f, c in ((pair(p, q, r, ts), 'aqua'), (line(p, q, r, ts), 'ink'), (nonspatial(p, q, r, ts), 'violet')):
        P.line([(X+W*t/T, Y+H*v) for t, v in zip(ts, f)], c, 1.3)
    v = comb(p, q, r, ts); P.line([(X+W*t/T, Y+H*y) for t, y in zip(ts, v)], 'orange', 1.3, dash=True)
    for v, lab in ((.883, 'nonspatial'), (.600, 'comb, line'), (.473, 'pair')): P.text(X+W+4, Y+H*v, lab, at='start', size=8)
    # right panel: (comb - line)/p for r = 2
    X, W, T, lo, hi = 254, 132, 20., -.16, .06; r = 2.
    yy = lambda v: Y + H*(v-lo)/(hi-lo)
    for v in (-.15, -.10, -.05, 0, .05):
        P.line([(X, yy(v)), (X+W, yy(v))], 'ink' if v == 0 else 'grey', .6 if v == 0 else .3)
        P.text(X-4, yy(v), ('%.2f' % v).replace('-', '−') if v else '0', '$%.2f$' % v if v else '$0$', 'end', 8)
    for t in (0, 5, 10, 15, 20): P.text(X+W*t/T, Y-9, str(t), size=8)
    P.text(X+W/2, 8, 'time t', 'time $t$'); P.text(X+W/2, 166, '(comb − line)/p, r = 2', '$(\\textrm{comb}-\\textrm{line})/p$, $r=2$')
    ts = np.linspace(0, T, 81)
    for p, c, lab, tex in ((.02, 'light', 'p = 0.02', '$p=0.02$'), (.005, 'blue', 'p = 0.005', '$p=0.005$'), (1e-6, 'dark', 'p → 0', '$p\\to0$')):
        v = (comb(p, q, r, ts, 40) - line(p, q, r, ts, 40))/p
        P.line([(X+W*t/T, yy(y)) for t, y in zip(ts, v) if lo <= y <= hi], c, 1.3)
        P.text(X+W+4, yy(v[-1]), lab, tex, 'start', 8)
    return P.out('Left: adoption levels over time. Right: comb minus one-sided line, divided by p')


bad = False
for name, fun in (('networks', networks), ('curves', curves)):
    for ext, s in zip(('svg', 'tikz'), fun()):
        f = here/(name + '.' + ext)
        if sys.argv[1:] == ['check']: bad |= f.read_text() != s
        else: f.write_text(s)
if bad: sys.exit('figure files differ')
