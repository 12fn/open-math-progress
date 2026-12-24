"""Extra test: whole graphs. The labelings are put together as in the paper, with the matching routine of strides.py,
and then every edge is tested from the definition of the graph."""
import json
from math import prod
from graphs import petersen, cylinder, coprime
from strides import nested

def label(d, n, s):
    """The labeling of GP(n,s) for n >= 250."""
    r = 40+(n-40) % 210
    m, C = (n-r)//210, 2*r+s*(r % 2)
    ring = [d['open'][r-40][x::2]+[0]*(210*m) for x in (0, 1)]
    first = lambda x: C+1+(x-C-1) % 420                     # the first number above C congruent to x
    for i in range(210*m):
        ring[i % 2][r+i] = first(d['even'][i % 210])+420*(i//210)
    for i, o in enumerate(d['odd']):
        R, S, step = (ring[0], ring[1], 1) if i % 2 else (ring[1], ring[0], s)
        places = range(r+i, n, 210)
        a = [first(o)+420*j for j in range(m)]
        for t, l in zip(places, nested(a, [prod((R[t-step], S[t], R[(t+step) % n])) for t in places])): R[t] = a[l]
    return ring[0]+ring[1]

for s in (1, 3, 5, 7):
    d = json.load(open(f'stride{s}.json'))
    todo = list(range(250, 501))+[670, 999, 2026, 107560, 107731]
    for n in todo: assert coprime(label(d, n, s), petersen(n, s), 2*n+s*(n % 2)), (n, s)
    print(f's={s}: whole graphs for n = 250 to 500 and n =', todo[-5:], 'ok')

for w, L, name in ((7, 1155, 'seven'), (9, 231, 'nine'), (11, 715, 'eleven')):
    rows = [list(map(int, line.split())) for line in open(name+'.txt')]
    def layers(h):
        out, turn = [], 0
        for t in range(h):
            r, *a = rows[-1 if w == 9 and t == h-1 and t % L == 114 else t % L]
            turn += r
            layer = [0]*w
            for j in range(w): layer[(j+turn) % w] = (w+1)*t+a[j]
            out += layer
        return out
    heights = list(range(1, 131))+[L-1, L, L+1, L+114, L+115, L+116, 2*L+1]
    for h in heights: assert coprime(layers(h), cylinder(w, h), (w+1)*h-1), (w, h)
    print(f'w={w}: whole graphs for heights 1 to 130 and', heights[130:], 'ok')
