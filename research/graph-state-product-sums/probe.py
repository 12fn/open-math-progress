"""Small labelled graphs, represented by bit sets of neighbours."""
from itertools import combinations

def init(n, edges):
    g = [0] * n
    for e in edges.split():
        i, j = map(int, e)
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b

def pairs(g):
    return ((i,j) for i,a in enumerate(g) for j in bits(a) if j > i)

def lc(g,i):
    return tuple(a ^ ((g[i] ^ (1 << j)) if a >> i & 1 else 0)
                 for j,a in enumerate(g))

def orbit(g):
    queue = [(g,())]
    seen = {g}
    for h,p in queue:
        yield h,p
        for i,a in enumerate(h):
            if a:
                f = lc(h,i)
                if f not in seen:
                    seen.add(f)
                    queue.append((f,p+(i,)))
