"""Join permutations of Lemma 1 in three-distances-explicit.md. Python 3 standard library.

Each line of params.txt reads: p e, the e low coefficients of a monic polynomial
of degree e over F_p, the directions d0..d5, then alpha beta gamma a b c1 c2.
A field element is coded by its coefficients in base p, constant term first.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def field(p, red):
    assert p >= 3 and all(p % j for j in range(2, p) if j*j <= p)
    e, q = len(red), p**len(red)
    vec = [[i//p**j % p for j in range(e)] for i in range(q)]
    code = lambda c: sum(x*p**j for j, x in enumerate(c))
    add = [[code([(x+y) % p for x, y in zip(a, b)]) for b in vec] for a in vec]
    # Multiplication by the class of x, then by any polynomial. No primitive element is assumed.
    def shift(c):
        h = c[-1]
        return [(u-h*r) % p for u, r in zip([0]+c[:-1], red)]
    mul = []
    for a in vec:
        powers = [a]
        for _ in range(e-1):
            powers.append(shift(powers[-1]))
        mul.append([code([sum(b[i]*powers[i][j] for i in range(e)) % p for j in range(e)]) for b in vec])
    inv = [None]+[row.index(1) for row in mul[1:]]   # fails unless the quotient is a field
    neg = [row.index(0) for row in add]
    return q, add, mul, neg, inv


def check(line):
    z = list(map(int, line.split()))
    p, e = z[:2]
    red, d = z[2:2+e], z[2+e:8+e]
    al, be, ga, a, b, c1, c2 = z[8+e:]
    q, add, mul, neg, inv = field(p, red)
    assert len(set(d)) == 6
    sub = lambda s, t: add[s][neg[t]]
    squares = {mul[x][x] for x in range(1, q)}
    delta = sub(add[al][ga], be)
    kappa = sub(delta, mul[mul[ga][be]][inv[al]])
    # The hypotheses of Lemma 1.
    assert al and be and ga and al != be and add[al][ga]
    assert mul[a][b] in squares and mul[add[a][kappa]][add[b][kappa]] in squares
    h = [add[mul[delta][v]][mul[a if v in squares or v == 0 else b][v]] for v in range(q)]
    H = [[add[k % q][mul[s][k//q]] for k in range(q*q)] for s in d]
    ku, kv = mul[sub(d[2], d[1])], mul[sub(d[1], d[0])]
    i3, i5 = mul[inv[sub(d[5], d[4])]], mul[inv[sub(d[4], d[3])]]
    iy, m3 = mul[inv[sub(d[5], d[3])]], mul[d[3]]
    P = []
    for k in range(q*q):
        u, v = ku[H[0][k]], kv[H[2][k]]
        U = add[add[mul[al][u]][mul[be][v]]][c1]
        V = add[add[mul[ga][u]][h[v]]][c2]
        h3 = i3[U]
        y = iy[sub(i5[V], h3)]
        P.append(sub(h3, m3[y]) + q*y)
    # One cycle through all states.
    k = steps = 0
    while True:
        k = P[k]
        steps += 1
        if k == 0:
            break
        assert steps < q*q
    assert steps == q*q
    # The six maps in (2), directly.
    for i in range(3):
        for j in range(3, i+4):
            seen = bytearray(q*q)
            left, right = H[i], H[j]
            for k in range(q*q):
                seen[left[k]*q + right[P[k]]] = 1
            assert all(seen)
    return q


def grid(orders):
    """Products of listed orders >= 25: ratios from 12,000 to beyond 300,000."""
    top = 400_000
    members, layer = set(), {1}
    while layer:
        layer = {x*q for x in layer for q in orders if q >= 25 and x*q <= top} - members
        members |= layer
    run = [v for v in sorted(members) if v >= 12_000]
    run = run[:next(i for i, v in enumerate(run) if v >= 300_000)+1]
    assert 100*run[0] <= 103*12_000
    assert all(10_000*y < 10_065*x for x, y in zip(run, run[1:]))
    return run


def main():
    orders = [check(l) for l in (HERE/"params.txt").read_text().splitlines() if l.strip()]
    assert len(orders) == len(set(orders)) == 71
    big = sorted(q for q in orders if q >= 17)
    text = (HERE.parent/"three-distances-explicit.md").read_text()
    printed = re.search(r"^17, 19, 23, .*\.$", text, re.M).group(0)
    assert big == [int(x) for x in printed.rstrip(".").split(",")] and len(big) == 67
    print("Lemma 1: 71 permutations are single cycles with all six projections bijective.")
    print("The 67 orders from 17 on are those printed in the proof.")
    run = grid(big)
    print(f"Product grid: {len(run)} members from {run[0]} to {run[-1]}, consecutive ratios below 1.0065.")
    # Slack of the two ratio inequalities in section 6, linear with positive slope.
    assert 1800*(4_000_001-73_406) - 1751*4_000_001 > 0 and 1800 > 1751
    assert 65_000*(8_000_001-73_406) - 64_375*8_000_001 > 0 and 65_000 > 64_375
    print("Ratio inequalities of the two infinite steps hold.")


if __name__ == "__main__":
    main()
