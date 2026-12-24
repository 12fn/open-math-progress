"""Prints figure.svg: the example with the tree A, the tree B and its three full refinements."""
from trees import *

A, B = ((('a', 'b'), 'c'), 'd'), (('a', 'c'), 'b', 'd')
R = [((('a', 'c'), 'b'), 'd'), ((('a', 'c'), 'd'), 'b'), (('a', 'c'), ('b', 'd'))]
assert {triplets(t, 'abcd') for t in R} == {triplets(t, 'abcd') for t in full_refinements(B)}
W, step, out = 900, 34, []

def text(x, y, s, size=17, extra=''):
    out.append(f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="middle"{extra}>{s}</text>')

def draw(t, x0, title, note):
    pos = {v: x0 + step * i for i, v in enumerate(leaves(t))}
    def walk(s):                                       # returns x and y of the root of s
        if type(s) is not tuple:
            text(pos[s], 172, s)
            return pos[s], 150
        kids = [walk(c) for c in s]
        l, r = pos[leaves(s)[0]], pos[leaves(s)[-1]]
        x, y = (l + r) / 2, 150 - (r - l) * 0.75
        for a, b in kids:
            out.append(f'<line x1="{x:g}" y1="{y:g}" x2="{a:g}" y2="{b:g}"/>')
        if len(kids) > 2:
            out.append(f'<circle cx="{x:g}" cy="{y:g}" r="5"/>')
        return x, y
    walk(t)
    text(x0 + 1.5 * step, 42, title, 19, ' font-weight="bold"')
    text(x0 + 1.5 * step, 205, note, 15)

draw(A, 40, 'A', 'binary')
draw(B, 215, 'B', 'one unresolved node')
for i, t in enumerate(R):
    draw(t, 425 + 165 * i, f'R{i + 1}', f'distance {distance(A, t)} from A')
print(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} 225" width="{W}" height="225" font-family="sans-serif" fill="#222">')
print('<rect width="100%" height="100%" fill="#fff"/>')
print('<g stroke="#222" stroke-width="2.2" stroke-linecap="round">')
print('\n'.join(s for s in out if s.startswith(('<line', '<circle'))))
print('<line x1="371" y1="25" x2="371" y2="205" stroke="#aaa" stroke-width="1"/>\n</g>')
print('\n'.join(s for s in out if s.startswith('<text')) + '\n</svg>')
