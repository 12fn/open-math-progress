"""Counts the angles of the regular icosahedron exactly and draws it (standard library only).
Usage: python3 checks/draw_icosahedron.py > icosahedron.svg      the counts go to stderr.
Coordinates lie in Z[phi], phi^2 = phi + 1, stored as pairs (a, b) = a + b*phi."""
import sys
from collections import Counter
from itertools import combinations, product
from math import log2, sqrt, cos, sin, radians
add = lambda x, y: (x[0]+y[0], x[1]+y[1])
mul = lambda x, y: (x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
V = []
for s, t in product((1, -1), repeat=2):                  # (0, +-1, +-phi) and cyclic shifts
    p = [(0, 0), (s, 0), (0, t)]
    V += [tuple(p[(i+r) % 3] for i in range(3)) for r in range(3)]
dot = lambda u, v: add(add(mul(u[0], v[0]), mul(u[1], v[1])), mul(u[2], v[2]))
assert len(set(V)) == 12 and all(dot(v, v) == (2, 1) for v in V)      # squared length 2 + phi
# cosine 1/sqrt5 <-> phi, -1/sqrt5 <-> -phi, -1 <-> -(2 + phi)
NAME = {(0, 1): '63.4', (0, -1): '116.6', (-2, -1): '180'}
kind = {(i, j): NAME[dot(V[i], V[j])] for i, j in combinations(range(12), 2)}
n = Counter(kind.values())
assert n == {'63.4': 30, '116.6': 30, '180': 6}
for i in range(12):                                      # each point: 5 near, 5 far, 1 opposite
    assert Counter(k for e, k in kind.items() if i in e) == {'63.4': 5, '116.6': 5, '180': 1}
print('66 pairs:', dict(n), ' E = %.4f' % (sum(x*log2(x) for x in n.values())/66), file=sys.stderr)
phi = (1+sqrt(5))/2
P = [[a+b*phi for a, b in v] for v in V]
def turn(v, a, b):
    x, y, z = v
    x, z = x*cos(a)+z*sin(a), z*cos(a)-x*sin(a)
    y, z = y*cos(b)-z*sin(b), y*sin(b)+z*cos(b)
    return x, y, z
Q = [turn(v, radians(18), radians(14)) for v in P]
xy = lambda q: (200+88*q[0], 186-88*q[1])
pt = lambda q: '%.1f %.1f' % xy(q)
hull_front = lambda i, j: Q[i][2]+Q[j][2] > 0
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 440" width="400" height="440" role="img" '
     'aria-label="A central atom with twelve bonds to the vertices of a regular icosahedron. The 30 pairs at 63.4 degrees are drawn as blue lines, one of these angles is shaded.">',
     '<rect width="400" height="440" fill="#ffffff"/>']
# the shaded angle: the pair that is highest in the picture
A = max((e for e, k in kind.items() if k == '63.4'), key=lambda e: Q[e[0]][1]+Q[e[1]][1])
def line(e, col, w, extra=''):
    return '<path d="M%s L%s" stroke="%s" stroke-width="%s" fill="none" stroke-linecap="round"%s/>' % (pt(Q[e[0]]), pt(Q[e[1]]), col, w, extra)
blue = [e for e, k in kind.items() if k == '63.4']
o += [line(e, '#9dc3e6', 2, ' stroke-dasharray="5 5"') for e in blue if not hull_front(*e)]
o += ['<path d="M200 186 L%s L%s Z" fill="#f6c26b" fill-opacity="0.75"/>' % (pt(Q[A[0]]), pt(Q[A[1]]))]
for i in sorted(range(12), key=lambda i: Q[i][2]):
    o.append('<path d="M200 186 L%s" stroke="%s" stroke-width="%s" fill="none"/>' % (pt(Q[i]), '#c4c4c4' if Q[i][2] < 0 else '#777777', 2 if Q[i][2] < 0 else 3))
o += [line(e, '#1f5fa8', 4) for e in blue if hull_front(*e)]
for i in sorted(range(12), key=lambda i: Q[i][2]):
    x, y = xy(Q[i])
    o.append('<circle cx="%.1f" cy="%.1f" r="%s" fill="%s" stroke="#222222" stroke-width="1.5"/>' % (x, y, 7 if Q[i][2] < 0 else 9, '#d9d9d9' if Q[i][2] < 0 else '#ffffff'))
o += ['<circle cx="200" cy="186" r="11" fill="#222222"/>',
      '<text x="200" y="398" font-family="sans-serif" font-size="17" text-anchor="middle" fill="#1f5fa8">blue: the 30 pairs of bonds at 63.4°</text>',
      '<text x="200" y="423" font-family="sans-serif" font-size="17" text-anchor="middle" fill="#8a5a00">shaded: one of these angles</text>', '</svg>']
sys.stdout.reconfigure(encoding='utf-8')
print('\n'.join(o))
