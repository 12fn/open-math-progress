"""Exact free counts. Enumerate the three choices on each horizontal link."""
from itertools import product

def row(w):
    g = [0] * (1 << w)
    for edges in product((0, 1, 2), repeat=w-1):
        bits = 0
        for i, pick in enumerate(edges):
            bits |= pick << i
        g[bits] += 1
    return g

def transfer(x):
    y = x.copy()
    d = 1
    while d < len(x):
        for i in range(len(x)):
            if not i & d:
                a,b = y[i],y[i+d]
                y[i],y[i+d] = 3*a+2*b,2*a+b
        d *= 2
    return y

def counts(n):
    g = row(n+1)
    v = g
    for _ in range(9):
        v = [a*b for a,b in zip(g,transfer(v))]
        yield sum(v)

if __name__ == '__main__':
    with open('cert/free.txt','w') as f:
        for n in range(1,10):
            print(*counts(n), file=f)
