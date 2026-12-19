#!/usr/bin/env python3
"""Replay the one-variable polynomial calculations in proof.md, using integers.

Each list represents a dense polynomial, constant term first. The two identities
are checked coefficient by coefficient modulo 5 only at the end.
"""
import csv
import sys
from itertools import zip_longest
from pathlib import Path


def plus(a, b):
    return [u + v for u, v in zip_longest(a, b, fillvalue=0)]


def scale(n, a):
    return [n * c for c in a]


def times(*polys):
    result = [1]
    for p in polys:
        out = [0] * (len(result) + len(p) - 1)
        for i, c in enumerate(result):
            for j, d in enumerate(p):
                out[i+j] += c * d
        result = out
    return result


def power(p, e):
    return times(*([p] * e))


P = [1, -1, 1]


def step(m, b, h):
    # 2(z-1) [ m z(1-2z) h + P(bh + 8z h') ]
    inside = plus(times([0, m, -2*m], h),
                  times(P, [(b + 8*i)*c for i, c in enumerate(h)]))
    return times([-2, 2], inside)


def equal(i, name, a, b, bound):
    if any(a[bound+1:]) or any(b[bound+1:]):
        raise ValueError(f"row {i} {name} degree bound")
    for j, (x, y) in enumerate(zip_longest(a, b, fillvalue=0)):
        if (x - y) % 5:
            raise ValueError(f"row {i} {name} fails at degree {j}")


def verify(path):
    with path.open(encoding="ascii", newline="") as stream:
        raw = list(csv.reader(stream, strict=True))
    groups = [(10, 15, 1, [(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)]),
              (20, 5, -1, [(5,3,2),(4,5,5),(1,3,2),(4,1,9)])]
    targets = [(*p,x,y,c) for x,y,c,ps in groups for p in ps]
    if len(raw) != 10 or raw[0] != "r s k offset reflected c m b j l t d alpha beta".split():
        raise ValueError("table shape")
    for i, (fields, target) in enumerate(zip(raw[1:], targets), 1):
        r,s,k,x,y,c,m,b,j,l,t,d,alpha,beta = map(int, fields)
        if (r,s,k) != target[:3] or (x,y) != target[3:5]:
            raise ValueError(f"row {i} statement")
        if not (0 <= m < 25 and 0 <= b < 25 and min(j,l) >= 0 and
                m-25*j == -r*k and b-25*l == (s-r)*k):
            raise ValueError(f"row {i} shift")
        v, r1 = divmod(m + 48 - 5*t, 8)
        w, r2 = divmod(5*d - b, 8)
        if (r1 or r2 or min(v,w,t,d,alpha,beta) < 0 or max(t,d) > 24 or
                max(alpha,beta) >= 5):
            raise ValueError(f"row {i} witness format")
        g = [alpha, beta]
        h = [1]
        for n in range(4):
            h = step(m+12*n,b,h)
        equal(i, "extraction", plus(power(P,6),scale(-1,h)),
              [0]*w + times(power(P,v),power(g,5)), 12)
        g1 = step(t,d,g)
        g3 = step(t+24,d,step(t+12,d,g1))
        equal(i, "support", g3,scale(c,times(power(P,3),g1)), 10)
        if c != target[5] or any(e % 5 or ((e//5)**3-c*(e//5)) % 5 == 0 for e in (x,y)):
            raise ValueError(f"row {i} classes")
        print(f"row {i}   v={v}  w={w}   both identities verified")
    print("PASS all nine tuples")


if __name__ == "__main__":
    try:
        if len(sys.argv) > 2:
            raise ValueError("expected one optional filename")
        verify(Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).parent/"certificates/rows.csv")
    except (OSError, ValueError, csv.Error) as exc:
        sys.exit("REJECT " + str(exc))
