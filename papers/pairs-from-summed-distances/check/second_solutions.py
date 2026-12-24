"""Proof with interval arithmetic that 12 pairs in space do not determine the configuration, for the exponents -2, 1, 3, 4
(Proposition 5 in paper/paper.pdf).

data/second_solutions.txt contains, for each exponent, a configuration p (exact) and a point q. The program proves:
some configuration q' within 10^-12 of q, in every coordinate, has the same 66 sums as p, its derivative has rank 66,
and |x_i - y_i| for q' is different from its value for p, for every i. So q' is not p up to a rigid motion and swaps.

Method: six coordinates of q are kept fixed. F is the difference of the sums, a map from R^66 to R^66, and Y is an
approximate inverse of its derivative. If |Y F(q)| + c r < r, where c < 1 is a bound for |1 - Y F'| on the box of half
width r around q (maximum norm), then z -> z - Y F(z) is a contraction of the box, and its fixed point is a zero of F.
Numbers are pairs (low, high) of integers in units of 2^-200, and all roundings go outwards.
Python 3.9 or later, standard library only.
"""
import os
import sys
from math import isqrt

S = 200
ONE = 1 << S
R = ONE // 10 ** 12 + 1                                         # half width of the box
FIXED = (0, 1, 2, 7, 8, 14)                                     # these coordinates of q are not moved
FREE = [k for k in range(72) if k not in FIXED]
PAIRS = [(i, j) for i in range(12) for j in range(i + 1, 12)]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def mul(a, b):
    c = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(c) >> S, -(-max(c) >> S)


def square(a):
    c = mul(a, a)
    return max(c[0], 0), c[1]


def inverse(a):                                                 # only for positive intervals
    if a[0] <= 0:
        raise ZeroDivisionError("interval is not positive")
    return ONE * ONE // a[1], -(-ONE * ONE // a[0])


def root(a):
    return isqrt(a[0] << S), isqrt(a[1] << S) + 1


def power(q, e):                                                # q^(e/2) for q = |v|^2
    base = q if e % 2 == 0 else root(q)
    n = abs(e) // 2 if e % 2 == 0 else abs(e)
    out = (ONE, ONE)
    for _ in range(n):
        out = mul(out, base)
    return out if e >= 0 else inverse(out)


def size(a):
    return max(abs(a[0]), abs(a[1]))


def decimal(s):                                                 # exact decimal to an interval
    sign, s = (-1, s[1:]) if s[0] == "-" else (1, s)
    whole, _, part = s.partition(".")
    n, d = sign * int(whole + part), 10 ** len(part)
    return n * ONE // d, -(-n * ONE // d)


def sums_and_derivative(z, alpha, derivative):
    F, J = [], []
    for i, j in PAIRS:
        total, row = (0, 0), {}
        for a in (0, 3):
            for b in (0, 3):
                v = [sub(z[6 * i + a + k], z[6 * j + b + k]) for k in range(3)]
                q = add(add(square(v[0]), square(v[1])), square(v[2]))
                total = add(total, power(q, alpha))
                if derivative:
                    w = power(q, alpha - 2)
                    for k in range(3):
                        t = mul(w, v[k])
                        t = (alpha * t[0], alpha * t[1]) if alpha > 0 else (alpha * t[1], alpha * t[0])
                        c = 6 * i + a + k
                        row[c] = add(row.get(c, (0, 0)), t)
                        c = 6 * j + b + k
                        row[c] = sub(row.get(c, (0, 0)), t)
        F.append(total)
        J.append(row)
    return F, J


def float_inverse(M):
    n = len(M)
    M = [r[:] + [float(i == j) for j in range(n)] for i, r in enumerate(M)]
    for k in range(n):
        p = max(range(k, n), key=lambda r: abs(M[r][k]))
        M[k], M[p] = M[p], M[k]
        f = M[k][k]
        M[k] = [x / f for x in M[k]]
        for r in range(n):
            if r != k and M[r][k]:
                f = M[r][k]
                M[r] = [x - f * y for x, y in zip(M[r], M[k])]
    return [r[n:] for r in M]


def inner(z):                                                   # |x_i - y_i|^2 for the twelve pairs
    out = []
    for i in range(12):
        v = [sub(z[6 * i + k], z[6 * i + 3 + k]) for k in range(3)]
        out.append(add(add(square(v[0]), square(v[1])), square(v[2])))
    return out


def prove(alpha, p, q):
    """p, q: lists of 72 intervals. Returns (proved, contraction constant, number of pairs with different inner distance)."""
    box = [(z[0] - R, z[1] + R) if k in FREE else z for k, z in enumerate(q)]
    try:
        Fp = sums_and_derivative(p, alpha, False)[0]
        Fq, Jq = sums_and_derivative(q, alpha, True)
        J = sums_and_derivative(box, alpha, True)[1]
        Y = float_inverse([[(r.get(k, (0, 0))[0] / ONE) for k in FREE] for r in Jq])
        Y = [[int(x * 2 ** 80) << (S - 80) for x in r] for r in Y]
    except ZeroDivisionError:
        return False, 9.9, 0
    F = [sub(a, b) for a, b in zip(Fq, Fp)]
    worst = first = 0
    for r, row in enumerate(Y):
        t = (0, 0)
        for y, f in zip(row, F):
            t = add(t, mul((y, y), f))
        first = max(first, size(t))
        entries = {k: (0, 0) for k in FREE}
        for y, line in zip(row, J):
            for k, x in line.items():
                if k in entries:
                    entries[k] = add(entries[k], mul((y, y), x))
        entries[FREE[r]] = sub(entries[FREE[r]], (ONE, ONE))
        worst = max(worst, sum(size(e) for e in entries.values()))
    solved = worst < ONE and first * ONE + worst * R < R * ONE
    different = sum(a[1] < b[0] or b[1] < a[0] for a, b in zip(inner(p), inner(box)))
    return solved and different > 0, worst / ONE, different


def derivative_agrees(alpha, q):
    """Test of the formula for the derivative with the mean value theorem: F(q + s) - F(q) lies in F'(box) s, for one step s."""
    s = [(R if k % 2 else -R) // (1 + k % 7) for k in range(72)]
    moved = [(z[0] + t, z[1] + t) for z, t in zip(q, s)]
    box = [(min(a[0], b[0]), max(a[1], b[1])) for a, b in zip(q, moved)]
    old, new = (sums_and_derivative(z, alpha, False)[0] for z in (q, moved))
    for f, g, row in zip(old, new, sums_and_derivative(box, alpha, True)[1]):
        t = (0, 0)
        for k, x in row.items():
            t = add(t, mul((s[k], s[k]), x))
        d = sub(g, f)
        if d[1] < t[0] or t[1] < d[0]:
            return False
    return True


def read(path):
    out = {}
    with open(path) as f:
        for line in f:
            w = line.split()
            if w[0] == "exponent":
                now = out[int(w[1])] = ([], [])
            elif w[0] != "#":
                now[w[0][0] == "q"].extend(decimal(x) for x in w[1:])
    return {a: ([(x // 1000, -(-y // 1000)) for x, y in p], q) for a, (p, q) in out.items()}


def main():
    ok = True
    cases = read(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "second_solutions.txt"))
    ok &= sorted(cases) == [-2, 1, 3, 4] and all(len(p) == len(q) == 72 for p, q in cases.values())
    for alpha, (p, q) in cases.items():
        good, c, different = prove(alpha, p, q)
        good = good and c < 0.00001 and different == 12 and derivative_agrees(alpha, q)
        ok &= good
        print(f"exponent {alpha}: second solution", f"proved, contraction constant below 0.00001, {different} of 12 inner distances differ"
              if good else "NOT PROVED", flush=True)
    p, q = cases[-2]
    moved = [(p[0][0] + ONE // 10 ** 6, p[0][1] + ONE // 10 ** 6)] + p[1:]
    shifted = q[:30] + [(q[30][0] + 2 * R, q[30][1] + 2 * R)] + q[31:]
    swapped = [p[k + 3 if k % 6 < 3 else k - 3] for k in range(72)]
    plant = [prove(-2, moved, q)[0], prove(-2, p, shifted)[0], prove(-4, p, q)[0], prove(-2, p, p)[0], prove(-2, p, swapped)[0]]
    ok &= not any(plant)
    print("planted errors (p moved by 10^-6, q moved by 2 * 10^-12, wrong exponent, q = p, q = p with swaps):",
          f"{len(plant)}, all noticed" if not any(plant) else "NOT NOTICED")
    print("SECOND SOLUTIONS: ALL TESTS PASS" if ok else "SECOND SOLUTIONS: FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
