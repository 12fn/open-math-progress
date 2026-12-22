"""The overlap with MathOverflow 217457, in exact fractions.

Seasonal system (9), rows r_n = (alpha_n, beta_n) with the bars left out,
against the two sequences of MathOverflow 217457 for three independent laws.
Standard library only.
"""
from fractions import Fraction as Q
from random import Random

rnd = Random(217457)


def law(first, length):
    w = [0] * first + [rnd.randint(1, 9)] + [rnd.choice([0, 1, 3, 20]) for _ in range(length)]
    return [Q(t, sum(w)) for t in w]


def at(p):
    return lambda i: p[i] if 0 <= i < len(p) else Q(0)


def seasonal(x, y, N):
    """Table and recursions on p. 6 of arXiv:2104.14771v1."""
    X, Y = at(x), at(y)
    s = [sum(X(i) * Y(k - i) for i in range(k + 1)) for k in range(N + 3)]
    t1, t2 = sum(x[2:], Q(0)), sum(x[3:], Q(0))
    c = s[1] + t1 * Y(0)
    r = [(Q(1), Q(0)), (Q(0), Q(1)), (-1 / c, -(sum(s[:3]) + t2 * Y(0) + t1 * Y(1)) / c)]
    for n in range(3, N):
        a = r[n - 3][0] - sum(s[n + 1 - k] * r[k][0] for k in range(1, n)) + X(n - 1) * Y(0) * r[2][0]
        b = (r[n - 3][1] - sum(s[n + 1 - k] * r[k][1] for k in range(1, n))
             + X(n) * Y(0) + X(n - 1) * Y(1) + X(n - 1) * Y(0) * r[2][1])
        r.append((a / s[1], b / s[1]))
    return r


def three_season(a, b, c, N):
    """The sequences of MathOverflow 217457 (Theorem 5 of arXiv:1601.01153)."""
    A, B, C = at(a), at(b), at(c)
    ab = [sum(A(i) * B(k - i) for i in range(k + 1)) for k in range(N + 1)]
    s = [sum(ab[i] * C(k - i) for i in range(k + 1)) for k in range(N + 1)]
    r = [(Q(1), Q(0)), (Q(0), Q(1)), (-1 / (B(0) * C(0)), -C(1) / C(0) - 1 / B(0))]
    for n in range(3, N):
        p = r[n - 3][0] - sum(s[k] * r[n - k][0] for k in range(1, n)) - A(n - 2)
        q = r[n - 3][1] - sum(s[k] * r[n - k][1] for k in range(1, n)) - A(n - 2) * C(0) + C(0) * ab[n - 1]
        r.append((p / s[0], q / s[0]))
    return r, s


det = lambda p, q: p[0] * q[1] - p[1] * q[0]
N = 20
for t in range(60):
    if t % 2:
        x, y = law(1, 5), law(0, 5)
        triple = (x[1:], [Q(1)], y)
    else:
        x, y = law(0, 5), law(1, 5)
        triple = ([Q(1)], x, y[1:])
    r = seasonal(x, y, N)
    q, s = three_season(*triple, N)
    assert r == q
    assert s[0] == (x[1] * y[0] if t % 2 else x[0] * y[1])
    gap_two = []
    for n in range(N - 2):
        D = det([a - b for a, b in zip(r[n + 1], r[n])], [a - b for a, b in zip(r[n + 2], r[n])])
        gap_two.append(det(r[n], r[n + 2]))
        assert D == det(r[n], r[n + 1]) + det(r[n + 1], r[n + 2]) - gap_two[-1]
    assert all(0 < det(r[n], r[n + 1]) <= det(r[n + 1], r[n + 2]) for n in range(N - 2))
print('60 pairs of laws: seasonal rows (9) equal the three-season rows, n = 0..19.')
print('The expansion into two adjacent minors and one gap-two minor holds.')
# The 2020 paper with premium three: two seasons with zero claims, then Z.
for t in range(30):
    z = law(0, 6)
    h = at(z)
    r = [(Q(1), Q(0)), (Q(0), Q(1)), (-1 / z[0], -(h(0) + h(1)) / z[0])]
    for n in range(3, N):
        r.append(tuple((r[n - 3][j] - sum(h(n - m) * r[m][j] for m in range(1, n))) / z[0] for j in (0, 1)))
    assert r == three_season([Q(1)], [Q(1)], z, N)[0]
    assert all(0 < det(r[n], r[n + 1]) <= det(r[n + 1], r[n + 2]) for n in range(N - 2))
print('30 laws: the 2020 rows for premium three are also three-season rows.')
# Zero claims in the second and third season, a fair coin in the first.
r, _ = three_season([Q(1, 2), Q(1, 2)], [Q(1)], [Q(1)], 5)
assert det(r[0], r[1]) == det(r[1], r[2]) == 1
print('ricnov\'s equality case: the first two adjacent minors are both 1.')
