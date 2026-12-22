"""Standalone verification of the printed (8) counterexample. No nonstandard imports."""
import json
from pathlib import Path
import sys


def check(w):
    # Fixed unit masses at zero. S(1)=S(2)=1, all strict tails here vanish.
    if (type(w) is not dict or set(w) != {'X', 'Y', 'n', 'matrix', 'D'}
            or any(type(w[k]) is not list or len(w[k]) != 1 or
                   type(w[k][0]) is not int or w[k][0] != 1 for k in ('X', 'Y'))
            or type(w['n']) is not int or w['n'] != 0):
        raise ValueError('wrong law or index')
    # Adding the base row back must give the two other unit rows and
    # the vector making the four rows sum to zero.
    try:
        rows = [[int(x) for x in row] for row in w['matrix']]
    except (ValueError, TypeError) as exc:
        raise ValueError('invalid entries') from exc
    if w['matrix'] != [[str(t) for t in r] for r in rows] or list(map(len, rows)) != [3]*3:
        raise ValueError('invalid matrix format')
    v = [[1, 0, 0]] + [[r[0]+1, r[1], r[2]] for r in rows]
    if v[1:3] != [[0, 1, 0], [0, 0, 1]] or any(map(sum, zip(*v))):
        raise ValueError('coefficient table or difference mismatch')
    (a,b,c),(d,e,f),(g,h,i) = rows
    value = a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h
    if w['D'] != str(value) or value != -4 or value >= 1:
        raise ValueError('wrong determinant or no violation')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]/'certificates/witness.json'
    check(json.loads(path.read_text()))
    print('Verified (8) at zero claims, n=0, determinant -4.')
