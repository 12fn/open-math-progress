"""Floating-point search for the lower-bound table used by verify30.py. Not trusted."""
import json
from math import exp, floor

g, r, a1, a2, w = .29, .05, .9, .001, .02
UNIT = 10**7          # states are stored as integers in units of 10^-7

def low(n, dosed):
    c1, c0 = (1-exp(-2*g))/2, (1-exp(-2*g*(1-w)))/2
    h = 1.
    if dosed:
        n = (n[0]*exp(-g*w-6*a1), n[1]*exp(-g*w-6*a2))
        h = 1-w
    else:
        c0 = c1
    q = exp(r*h)/(1+(exp(r*h)-1)*sum(n))
    return q*((1-c1)*n[0]+c0*n[1]), q*((1-c1)*n[1]+c0*n[0])

def table(N, m, grid=400):
    from math import log
    rows = [{0: [[UNIT//2, UNIT//2]]}]
    for d in range(N):
        new = {}
        for k, states in rows[-1].items():
            for s in (0, 1):
                if k+s <= m:
                    for n in states:
                        a, b = low((n[0]/UNIT, n[1]/UNIT), s)
                        # round down, in a relative grid and then to integers, with a small safety margin
                        i, j = floor(log(a)*grid), floor(log(b)*grid)
                        cell = new.setdefault(k+s, {})
                        cell[i] = min(j, cell.get(i, j))
        row = {}
        for k, cell in new.items():
            row[k], best = [], None
            for i in sorted(cell):
                if best is None or cell[i] < best:
                    best = cell[i]
                    row[k].append([floor(UNIT*exp(i/grid))-1, floor(UNIT*exp(best/grid))-1])
        rows.append(row)
    return [{str(k): v for k, v in sorted(row.items())} for row in rows]

if __name__ == '__main__':
    with open('certificate30.json', 'w') as f:
        json.dump({'N2': table(2, 1), 'N30': table(30, 20)}, f, indent=None, separators=(',', ':'))
        f.write('\n')
