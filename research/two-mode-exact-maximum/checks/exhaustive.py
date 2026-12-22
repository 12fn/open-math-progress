"""Prove small exact maxima over all connected graphs by interval separation.

The root is row 0. Nonzero column masks encode neighborhoods in the
root part, with the low bit for row 0. Columns are unordered.
"""
from itertools import combinations_with_replacement, permutations
from math import comb
from candidates import S, Interval, iv
import sys


def matrix(m, cols):
    rows = [sum(1 << h for h, c in enumerate(cols) if c >> i & 1)
            for i in range(m)]
    return [[(a & b).bit_count() for a in rows] for b in rows]


def connected(J):
    seen = {0}
    for _ in J:
        new = seen | {i for i, row in enumerate(J) if any(row[j] for j in seen)}
        if new == seen:
            break
        seen = new
    return len(J) == len(seen)


def canonical(m, cols):
    return min(tuple(sorted(sum((c >> i & 1) << j for i, j in enumerate((0,)+p))
                            for c in cols))
               for p in permutations(range(1, m)))


def square(P):
    # P symmetric
    return [[sum(x*y for x, y in zip(a, b)) for a in P] for b in P]


def enclose(J, n, P):
    # Every row relative to row zero is between the extreme ratios.
    t = [iv(1)]
    for row in P[1:]:
        lo = min(S*x//y for x, y in zip(row, P[0]))
        hi = max(-(-S*x//y) for x, y in zip(row, P[0]))
        t.append(Interval(lo, hi))
    mu = sum(x*y for x, y in zip(J[0], t))
    lam = mu.sqrt()
    num = len(J)+n-sum((1+J[i][i]/lam)*x for i, x in enumerate(t))
    return num / sum(x*x for x in t).sqrt()


def verify(m, n):
    if m < 2 or n < 1:
        raise ValueError("need m>=2, n>=1")
    count = total = 0
    contenders = []
    best = None
    for cols in combinations_with_replacement(range(1, 1 << m), n):
        total += 1
        J = matrix(m, cols)
        if not connected(J):
            continue
        count += 1
        P = J
        exponent = 1
        while exponent < max(16, m-1):
            P = square(P)
            exponent *= 2
        score = enclose(J, n, P)
        if best is None or score.hi >= best:
            contenders.append((cols, J, P))
            best = max(best, score.lo) if best is not None else score.lo
    if total != comb((1 << m)+n-2, n) or not contenders:
        raise ArithmeticError("incomplete enumeration")
    for _ in range(10):
        keep = []
        for cols, J, P in contenders:
            score = enclose(J, n, P)
            best = max(best, score.lo)
            if score.hi >= best:
                keep.append((cols, J, P, score))
        live = [(cols, J, P, sc) for cols, J, P, sc in keep if sc.hi >= best]
        if not live:
            raise ArithmeticError("inconsistent bounds")
        if len(live) <= 100:
            orbits = {canonical(m, c) for c, _, _, _ in live}
            if len(orbits) == 1 and live[0][3].hi-live[0][3].lo < S//10**11:
                winner = orbits.pop()
                print(m, n, count, winner, live[0][3].bounds(10), flush=True)
                return winner
        contenders = [(c, J, square(P)) for c, J, P, _ in live]
    raise ArithmeticError("unresolved comparison")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        verify(int(sys.argv[1]), int(sys.argv[2]))
    else:
        for m, limit in [(2, 32), (3, 12), (4, 6), (5, 4), (6, 3)]:
            for n in range(1, limit+1):
                verify(m, n)

