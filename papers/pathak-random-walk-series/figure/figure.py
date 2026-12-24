"""Draws the two pictures: plateau.tikz (a sketch for Lemma 3), sums.tikz (simulated sums), and both for the README as SVG.
python3 figure.py writes the files; python3 figure.py check compares them. The sketch is drawn by hand, not computed."""
import math, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'check'))
import walk

INK, GREY, BLUE, PALE, GRID = '222222', 'B4B4B0', '2A78D6', 'DCE9F9', 'E4E4E0'

class Pic:
    """Lines, boxes and texts, written as TikZ (cm) and as SVG (1 cm = 60 px)."""
    def __init__(s, w, h, title): s.w, s.h, s.title, s.items = w, h, title, []
    def line(s, pts, col=INK, width=0.5, dash=False): s.items.append(('l', pts, col, width, dash))
    def box(s, x, y, X, Y, col): s.items.append(('b', x, y, X, Y, col))
    def text(s, x, y, tex, plain, anchor='c'): s.items.append(('t', x, y, tex, plain, anchor))
    def tikz(s):
        o = ['% written by figure.py', r'\begin{tikzpicture}[line join=round]']
        o += [r'\definecolor{c%s}{HTML}{%s}' % (c, c) for c in (INK, GREY, BLUE, PALE, GRID)]
        for i in s.items:
            if i[0] == 'l': o.append(r'\draw[c%s,line width=%gpt%s] %s;' % (i[2], i[3], ',densely dashed' if i[4] else '', ' -- '.join('(%.3f,%.3f)' % p for p in i[1])))
            if i[0] == 'b': o.append(r'\fill[c%s] (%.3f,%.3f) rectangle (%.3f,%.3f);' % (i[5], *i[1:5]))
            if i[0] == 't': o.append(r'\node[font=\scriptsize,inner sep=1.5pt%s] at (%.3f,%.3f) {%s};' % ({'c': '', 'l': ',anchor=west', 'r': ',anchor=east'}[i[5]], i[1], i[2], i[3]))
        return '\n'.join(o + [r'\end{tikzpicture}', ''])
    def svg(s, dx=0):
        X = lambda x: '%.1f' % (60 * (x + 0.9) + dx); Y = lambda y: '%.1f' % (60 * (s.h - y)); o = []
        for i in s.items:
            if i[0] == 'l': o.append('<polyline fill="none" stroke="#%s" stroke-width="%.1f"%s points="%s"/>' % (i[2], 2 * i[3], ' stroke-dasharray="5 4"' if i[4] else '', ' '.join(X(x) + ',' + Y(y) for x, y in i[1])))
            if i[0] == 'b': o.append('<rect fill="#%s" x="%s" y="%s" width="%.1f" height="%.1f"/>' % (i[5], X(i[1]), Y(i[4]), 60 * (i[3] - i[1]), 60 * (i[4] - i[2])))
            if i[0] == 't': o.append('<text x="%s" y="%.1f" text-anchor="%s">%s</text>' % (X(i[1]), 60 * (s.h - i[2]) + 5, {'c': 'middle', 'l': 'start', 'r': 'end'}[i[5]], i[4]))
        return o

def plateau():
    p = Pic(6.6, 4.4, 'plateau'); x = lambda t: 2 * t; y = lambda v: 1.35 + 0.62 * v      # time in n, height in d
    T = 1.55
    p.box(x(T), y(0), x(T + 1), y(2), PALE)
    p.line([(0, y(0)), (6.3, y(0))], INK, 0.4); p.line([(0, y(-1.9)), (0, y(4.6))], INK, 0.4)
    p.line([(0, y(-1)), (x(1), y(-1))], INK, 0.5, True); p.line([(x(T), y(2)), (x(T + 1), y(2))], BLUE, 0.9, True)
    before = [0, .25, .05, -.2, -.05, -.35, -.5, -.3, -.6, -.75, -.55, -.7, -.6]
    middle = [-.6, -.8, -.95, -1.15, -1.0, -1.3, -1.45]
    after = [3.75, 3.6, 3.75, 3.45, 3.3, 3.45, 3.15, 3.0, 3.1, 2.85, 2.95, 3.05, 2.8]
    pts = [(x(i / 12), y(v)) for i, v in enumerate(before)] + [(x(1 + (T - 1) * i / 6), y(v)) for i, v in enumerate(middle)][1:]
    p.line(pts + [(x(T + i / 12), y(v)) for i, v in enumerate(after)], INK, 0.9)
    for t, a, b in ((1, '$n$', 'n'), (T, '$T$', 'T'), (2, '$2n$', '2n'), (T + 1, '$T+n$', 'T+n'), (3, '$3n$', '3n')):
        p.line([(x(t), y(0) - .05), (x(t), y(0) + .05)], INK, 0.4)
        p.text(x(t) + (.17 if t == T else 0), y(0) - .2, a, b)
    for v, a, b in ((-1, '$-d$', '\u2212d'), (0, '$0$', '0'), (2, '$2d$', '2d')):
        p.line([(-.05, y(v)), (.05, y(v))], INK, 0.4); p.text(-.1, y(v), a, b, 'r')
    p.text(x(T) - .1, y(2.2), r'up by $\ge4d$', 'up by at least 4d', 'r')
    p.text(x(T + .5), y(1), r'at least $n\cdot2d$', 'at least n \u00b7 2d')
    return p

def sums(curves, top=10):
    p = Pic(7.2, 4.4, 'sums'); W, H, y0 = 6.3, 3.6, .45
    P = walk.points(walk.LOG); X = [W * i / (walk.LOG * walk.PER) for i in [round(walk.PER * math.log2(n), 6) for n in P]]
    y = lambda v: y0 + H * v / top
    for v in range(0, top + 1, 2):
        p.line([(0, y(v)), (W, y(v))], GRID if v else INK, 0.4); p.text(-.1, y(v), str(v), str(v), 'r')
    for k in range(0, walk.LOG + 1, 3): p.text(W * k / walk.LOG, y0 - .2, '$2^{%d}$' % k, '2<tspan dy="-6" font-size="11">%d</tspan>' % k)
    def draw(c, col, width):
        q = []
        for i, v in enumerate(c):
            if v > top:
                f = (top - c[i - 1]) / (v - c[i - 1]); q.append((X[i - 1] + f * (X[i] - X[i - 1]), y(top))); break
            q.append((X[i], y(v)))
        p.line(q, col, width)
    for c in curves: draw(c, GREY, 0.4)
    draw([walk.median([c[i] for c in curves]) for i in range(len(P))], BLUE, 1.4)
    p.text(W + .08, y(walk.median([c[-1] for c in curves])), 'median', 'median', 'l')
    return p

def main():
    curves, share = walk.simulate(); P = walk.points(walk.LOG)
    print(f'Simulated: {walk.PATHS} paths with 2^{walk.LOG} steps, seed {walk.SEED}. Sums of S_n^+/n^(3/2) up to 2^j:')
    for j in range(3, walk.LOG + 1, 3):
        v = [c[P.index(2 ** j)] for c in curves]
        print(f'  j = {j:2}: median {walk.median(v):.2f}, largest {max(v):.2f}, still 0 for {sum(x == 0 for x in v)} paths')
    last = [c[-1] - c[P.index(2 ** 15)] for c in curves]
    print(f'  no change after 2^15: {sum(x == 0 for x in last)} paths; above 10 at the end: {sum(c[-1] > 10 for c in curves)}; share of n in (2^20, 2^21] with S_n > 0: {sum(share) / len(share):.4f}')
    a, b = plateau(), sums(curves)
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 300" font-family="Helvetica, Arial, sans-serif" font-size="14" fill="#222222">', '<rect width="960" height="300" fill="#ffffff"/>']
    svg += a.svg() + b.svg(445) + ['</svg>', '']
    files = {'plateau.tikz': a.tikz(), 'sums.tikz': b.tikz(), 'pictures.svg': '\n'.join(svg)}
    for f, s in files.items():
        f = os.path.join(here, f)
        if sys.argv[1:] == ['check']:
            if open(f, encoding='utf-8').read() != s: print('differs:', os.path.basename(f)); return 1
        else: open(f, 'w', encoding='utf-8').write(s)
    print('figure files:', 'as stored' if sys.argv[1:] == ['check'] else 'written')
    return 0

if __name__ == '__main__': sys.exit(main())
