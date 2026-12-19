#!/usr/bin/env python3
"""Check the entire proof table in F_5[a,u] modulo a^8(1-u^8+u^16)-1.

No imports from search code, no q-expansions and no assertions that -O disables.
Polynomials are dictionaries (exponent of a, exponent of u) -> residue.
"""
from pathlib import Path
import sys


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def insert(p, i, j, v):
    val = (p.get((i, j), 0) + v) % 5
    if val:
        p[i, j] = val
    else:
        p.pop((i, j), None)


def deriv(poly):
    # Leibniz rule. The two multipliers are Da/a and Du/u.
    out = {}
    for (i, j), val in poly.items():
        for shift, c in ((8, 1), (0, -1)):  # u^8 - 1
            for extra, e in ((8, 1), (16, -2)):  # u^8 (1 - 2u^8)
                insert(out, i+12, j+shift+extra, val*i*2*c*e)
            for extra, e in ((0, 1), (8, -1), (16, 1)):  # P
                insert(out, i+12, j+shift+extra, val*j*2*c*e)
    return out


def zero_mod_relation(*summands):
    work = {}
    for scalar, poly in summands:
        for (i, j), v in poly.items():
            insert(work, i, j, scalar*v)
    # Replace a^8 u^16 by 1 - a^8 + a^8 u^8. Each term strictly decreases.
    while work:
        i, j = max(work)
        v = work.pop((i, j))
        if i < 8 or j < 16:
            return False
        insert(work, i-8, j-16, v)
        insert(work, i, j-16, -v)
        insert(work, i, j-8, v)
    return True


def check(path):
    lines = path.read_text(encoding="ascii").splitlines()
    expected = [(5,2,2), (4,4,5), (1,2,2), (3,1,6), (4,1,5),
                (5,3,2), (4,5,5), (1,3,2), (4,1,9)]
    need(len(lines) == 1+len(expected), "wrong number of rows")
    need(lines[0] == "r,s,k,offset,reflected,c,m,b,j,l,t,d,alpha,beta", "wrong header")
    for idx, (line, triple) in enumerate(zip(lines[1:], expected), 1):
        vals = list(map(int, line.split(",")))
        need(len(vals) == 14 and line == ",".join(map(str, vals)), "invalid encoding")
        r,s,k,off,other,c,m,b,j,l,t,d,alpha,beta = vals
        where = f"row {idx} "
        need((r,s,k) == triple, where+"tuple")
        need(0 <= m < 25 and 0 <= b < 25 and j >= 0 and l >= 0, where+"exponents")
        need(m+r*k == 25*j and b+r*k == s*k+25*l, where+"shift")
        need(0 <= t <= 24 and 0 <= d <= 24 and 0 <= alpha < 5 and 0 <= beta < 5,
             where+"witness format")
        F = {(m,b): 1}
        G = {(t,d): alpha, (t,d+8): beta}
        G5 = {(5*i,5*h): v for (i,h), v in G.items()}
        need(zero_mod_relation((1,F), (-1,deriv(deriv(deriv(deriv(F))))), (-1,G5)),
             where+"extraction")
        DG = deriv(G)
        need(zero_mod_relation((1,deriv(deriv(DG))), (-c,DG)), where+"support")
        need((off,other,c) == ((10,15,1) if idx <= 5 else (20,5,-1)), where+"classes")
        for e in (off, other):
            h, rem = divmod(e, 5)
            need(rem == 0 and (h**3-c*h) % 5 != 0, where+"residue multiplier")
        print(f"verified {triple} at 25n+{off}, 25n+{other}")
    print("PASS all nine tuples")


if __name__ == "__main__":
    try:
        need(len(sys.argv) <= 2, "expected one optional filename")
        check(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent/"certificates/rows.csv")
    except (OSError, ValueError) as exc:
        sys.exit("REJECT " + str(exc))
