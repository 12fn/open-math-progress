"""Draws picture.svg: the same five workers in two orders, position against time, for 12 items. Exact paths from line_paths.py.
   python3 draw_picture.py         compares the drawing with the file ../picture.svg
   python3 draw_picture.py write   writes the file"""
import sys, os
if not __debug__: sys.exit('run without -O')
from line_paths import F, at, paths, item, balance, stable, distance
ITEMS = 12; START = tuple(F(a, 135) for a in (0, 8, 21, 37, 75))
GOOD, TRAP = (1, 4, 8, 9, 10), (4, 1, 9, 8, 10)
X0, X1, HEIGHT = 60, 840, 190
COLOUR = {1: 'a', 4: 'b', 8: 'c', 9: 'd', 10: 'e'}            # one colour per person, the same in both panels

def run(v):
    x, t, seen = START, F(0), []
    for _ in range(ITEMS):
        end, p, blocked = paths(v, x); seen.append((t, end, p, blocked)); t += end; x = item(v, x)[1]
    return seen, t, x

def panel(v, top, scale, seen):
    X = lambda t: '%.1f' % (X0 + float(t) * scale); Y = lambda p: '%.1f' % (top + HEIGHT * (1 - float(p))); out = []
    out.append('<rect class="line" x="%d" y="%d" width="%d" height="%d"/>' % (X0, top, X1 - X0, HEIGHT))
    for p in balance(v)[1:]: out.append('<path class="bal" d="M%d %sH%d"/>' % (X0, Y(p), X1))
    marks = 0
    for t0, end, p, blocked in seen:
        out.append('<path class="reset" d="M%s %dv%d"/>' % (X(t0 + end), top, HEIGHT))
        for i, path in enumerate(p):
            pts = ' '.join(X(t0 + t) + ',' + Y(q) for t, q in path)
            if i + 1 in blocked:                              # from the moment when this worker catches the next one
                stretch = [(t, q) for t, q in path if q == at(p[i + 1], t)]; assert len(stretch) > 1 and stretch[0][0] > 0 and stretch[-1] == path[-1]
                out.append('<polyline class="blocked" points="%s"/>' % ' '.join(X(t0 + t) + ',' + Y(q) for t, q in stretch)); marks += 1
            out.append('<polyline class="%s" points="%s"/>' % (COLOUR[v[i]], pts))
    return out, marks

def picture():
    g, tg, xg = run(GOOD); b, tb, xb = run(TRAP)
    assert stable(GOOD) and stable(TRAP) and sorted(GOOD) == sorted(TRAP)
    assert not any(s[3] for s in g) and distance(xg, balance(GOOD)) < F(1, 700)         # nobody blocked, nearly balanced
    assert xb == START and [s[3] for s in b] == [[1], [1], []] * 4 and tb == 4 * F(13, 135)
    scale = (X1 - X0) / float(max(tg, tb))
    A, ma = panel(GOOD, 62, scale, g); B, mb = panel(TRAP, 342, scale, b); assert (ma, mb) == (0, 8)
    style = """<style>
text{font:14px sans-serif;fill:#1f2328}.h{font-weight:bold;font-size:15px}.s{font-size:12.5px;fill:#57606a}
.bg{fill:#fff}.line{fill:none;stroke:#8c959f}.reset{stroke:#d0d7de;fill:none}.bal{stroke:#8c959f;stroke-dasharray:2 4;fill:none}
polyline{fill:none;stroke-width:2.2}.blocked{stroke:#ff8182;stroke-width:9;stroke-opacity:.55}
.a{stroke:#cf222e}.b{stroke:#0969da}.c{stroke:#1a7f37}.d{stroke:#8250df}.e{stroke:#9a6700}
@media (prefers-color-scheme:dark){text{fill:#e6edf3}.s{fill:#9198a1}.bg{fill:#0d1117}.line,.bal{stroke:#656c76}.reset{stroke:#30363d}
.blocked{stroke:#da3633}.a{stroke:#ff7b72}.b{stroke:#58a6ff}.c{stroke:#3fb950}.d{stroke:#bc8cff}.e{stroke:#d29922}}
</style>"""
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 600" role="img" aria-labelledby="t d">',
           '<title id="t">The same five workers in two orders</title>',
           '<desc id="d">Positions against time for 12 items, from the same start. Top: speeds 1, 4, 8, 9, 10 from the start of the line. '
           'The hand-over points settle on fixed places. Bottom: speeds 4, 1, 9, 8, 10. The pattern repeats every three items, and the first worker is stuck behind the second on two of the three.</desc>',
           style, '<rect class="bg" width="860" height="600"/>',
           '<text class="h" x="60" y="24">Order 1, 4, 8, 9, 10: the line balances itself</text>',
           '<text class="s" x="60" y="46">Each colour is one worker. At a vertical line an item is finished and everybody walks back.</text>']
    out += A + ['<text class="h" x="60" y="304">Order 4, 1, 9, 8, 10: trapped in a pattern of three items</text>',
                '<text class="s" x="60" y="326">Pink: the worker of speed 4 is stuck behind the worker of speed 1.</text>'] + B
    for top in (62, 342):
        out += ['<text class="s" x="52" y="%d" text-anchor="end">end</text>' % (top + 10), '<text class="s" x="52" y="%d" text-anchor="end">start</text>' % (top + HEIGHT)]
    out.append('<text class="s" x="60" y="560">Speed of the worker:</text>'); x = 200
    for s in sorted(GOOD): out += ['<polyline class="%s" points="%d,556 %d,556"/>' % (COLOUR[s], x, x + 34), '<text class="s" x="%d" y="560">%d</text>' % (x + 40, s)]; x += 80
    out += ['<text class="s" x="840" y="560" text-anchor="end">time runs to the right</text>', '<text class="s" x="60" y="584">Dotted: where each worker takes over when the line is balanced.</text>', '</svg>', '']
    return '\n'.join(out)

if __name__ == '__main__':
    f = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'picture.svg'); new = picture()
    if sys.argv[1:] == ['write']: open(f, 'w').write(new); print('written')
    else:
        assert sys.argv[1:] == [], 'unknown argument'
        assert open(f).read() == new, 'picture.svg is not the drawing of this program'; print('picture.svg is exactly what this program draws')
