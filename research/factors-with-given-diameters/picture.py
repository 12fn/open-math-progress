"""Draws picture.svg: K_7 split into three copies of one graph (a 4-cycle with a tail of three edges), diameter 5 each."""
from math import cos, sin, pi
COL = ['#1f5fa8', '#c2571a', '#2f7d4f']
F = [([0, 1, 2, 3], [3, 4, 5, 6]), ([3, 5, 2, 6], [6, 0, 4, 1]), ([6, 4, 2, 0], [0, 3, 1, 5])]      # tail (ends on the cycle), cycle
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 780 420" font-family="sans-serif" font-size="14">', '<rect width="780" height="420" fill="#ffffff"/>']
def edge(p, q, c, w=3): o.append(f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{c}" stroke-width="{w}"/>')
def dot(p, t, c='#ffffff', f='#222222'): o.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="12" fill="{c}" stroke="#222222" stroke-width="1.5"/><text x="{p[0]:.1f}" y="{p[1]+5:.1f}" text-anchor="middle" fill="{f}">{t}</text>')
seen = set()
for i, (tail, cyc) in enumerate(F):
    E = list(zip(tail, tail[1:])) + list(zip(cyc, cyc[1:] + cyc[:1])); seen |= {frozenset(e) for e in E}; assert len(E) == 7
    X = 130 + 260 * i; P = [(X + 88 * sin(2 * pi * k / 7), 145 - 88 * cos(2 * pi * k / 7)) for k in range(7)]
    o.append(f'<text x="{X}" y="26" text-anchor="middle" font-size="16" fill="#222222">Factor {i + 1}</text>')
    for a in range(7):
        for b in range(a): edge(P[a], P[b], '#e4e4e4', 1)
    for a, b in E: edge(P[a], P[b], COL[i])
    for k in range(7): dot(P[k], k)
    y = 335; Q = dict(zip(tail, [(X - 105 + 46 * k, y) for k in range(4)])); x = Q[cyc[0]][0]
    Q.update(zip(cyc[1:], [(x + 36, y - 36), (x + 72, y), (x + 36, y + 36)]))
    for a, b in E: edge(Q[a], Q[b], COL[i])
    for k in range(7): dot(Q[k], k, COL[i] if k in (tail[0], cyc[2]) else '#ffffff', '#ffffff' if k in (tail[0], cyc[2]) else '#222222')
assert len(seen) == 21
o.append('<text x="390" y="408" text-anchor="middle" fill="#222222">The same three factors, straightened. The two filled vertices have distance 5.</text></svg>')
print('\n'.join(o))
