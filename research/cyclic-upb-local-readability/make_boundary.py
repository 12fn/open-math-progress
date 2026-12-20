"""A noncyclic example for the limit of the proof method, see proof.md §7."""
from pathlib import Path
import json


def angle(power, turn):
    # Angle power*arctan(1/16) + turn*pi/2, only the ray matters.
    a,b = 1,0
    for _ in range(abs(power)):
        k = 1 if power > 0 else -1
        a,b = 16*a-k*b, k*a+16*b
    return [-b,a] if turn else [a,b]


def entry(row, site):
    x,y,w = [row >> shift & 1 for shift in range(3)]
    if site == 1:
        return angle(2*w+y, x)
    if site == 2:
        return angle((1-2*x)*(1+w), y)
    if site == 3:
        return angle(2*w+(x^y), y)
    return angle((row ^ (site if w else 0)) % 4, w)


rows = [[entry(r,i) for i in range(1,8)] for r in range(8)]
Path('certificates/boundary.json').write_text(json.dumps(rows).replace(']], ',']],\n')+'\n')
