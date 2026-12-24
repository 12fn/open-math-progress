"""Tests for the paper. Tests, not proofs. Standard library only."""
import random
import sys
from fractions import Fraction as Fr
from math import exp, expm1

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
import beta as B

THIRD, HALF = Fr(1, 3), Fr(1, 2)


def close(x, y, eps):
    assert abs(x - y) <= eps * (1 + abs(y)), (x, y)


def grid(u, lo, hi, n):
    return [u + lo * (hi / lo) ** (k / n) for k in range(n + 1)] if u > 0 else [lo * (hi / lo) ** (k / n) for k in range(n + 1)]


def shape(values):
    """'up', 'down', 'up-down' or 'other' for a sequence of numbers."""
    s = ["+" if y > x else "-" for x, y in zip(values, values[1:])]
    k = "".join(c for i, c in enumerate(s) if i == 0 or s[i - 1] != c)
    return {"+": "up", "-": "down", "+-": "up-down"}.get(k, "other")


# 1. exact arithmetic, integers a and b
def exact_examples():
    assert [B.exact(a, 5, THIRD) for a in (1, 2)] == [Fr(660482, 1419857), Fr(1909, 4096)]
    assert B.exact(2, 5, THIRD) - B.exact(1, 5, THIRD) == Fr(5172741, 5815734272) > 0
    assert [B.exact(2, b, THIRD) > B.exact(1, b, THIRD) for b in range(2, 13)] == [False] * 3 + [True] * 8
    v = [B.exact(a, 1000, THIRD) for a in range(1, 18)]
    assert shape(v) == "up-down" and v.index(max(v)) == 13
    for b in (100, 1000):
        assert B.exact(1, b, Fr(3, 10)) < B.exact(2, b, Fr(3, 10))
    for b in (1, 2, 5, 17):
        for u, want in ((Fr(-3, 2), "down"), (Fr(0), "down"), (HALF, "up"), (Fr(3, 4), "up"), (Fr(1), "up")):
            assert shape([B.exact(a, b, u) for a in range(1, 25)]) == want, (b, u)


def eighth_powers():
    """b = 2, u = 1/5, real a: p = z^a (a+1-az), compared through eighth powers."""
    def p8(a):
        z = (a - Fr(1, 5)) / (a + Fr(9, 5))
        return z ** int(8 * a) * (a + 1 - a * z) ** 8
    assert p8(Fr(1, 4)) < p8(Fr(3, 8)) > p8(HALF) > p8(Fr(1)) > p8(Fr(2))


# 2. the lemmas
def lemma_1(swap=False):
    for a, t, b in ((1.3, .9, .5), (4, 3.3, 2.5), (2, 3.5, 1.7), (.6, .4, 8), (3, 40, 2)):
        h = 1e-4
        minus_Fa = (B.F(a - h, t, b) - B.F(a + h, t, b)) / (2 * h)
        w = (B.F(a, t * (1 + h), b) - B.F(a, t * (1 - h), b)) / (2 * h * t)
        close(minus_Fa / w, B.ratio(a, t, b, swap), 3e-6)


def ratio_increases():
    for a, b in ((.3, .5), (2, 1), (5, 7)):
        assert shape([B.ratio(a, t, b) for t in (.01, .1, .5, 1, 3, 10, 50)]) == "up"


def lemma_2(wrong=False):
    for b, u, t in ((2, .2, 3), (.6, .4, 4), (5, -.5, 5)):
        c = 1 if wrong else b
        lap = B.gauss(lambda X: exp(-t * X) * B.J(X, c, u), 0, 12, 3)
        close((B.ratio(t + u, t, b) - 1) / (t * (t + b)), lap, 1e-7)
    for X, b, u in ((1.5, 2, .2), (4, .6, .3), (3, 1, .1)):
        close(B.J(X, b, u), B.J_definition(X, b, u), 1e-7)


def lemma_3():
    for X in (.5, 3, 9):
        for u in (-1, .2, .5):
            assert shape([B.P(X * k / 6, X, u) for k in range(7)]) == "up"
            close(B.gauss(lambda q: B.P(q, X, u), 0, X, 2), B.gauss(lambda w: w * exp(-u * w) / -expm1(-w), 0, X, 2), 1e-7)


def J_one():
    """(J_1' + u J_1) = (1-e^-X)(1/X - 1/(e^X-1) - u)."""
    for X, u in ((.7, .3), (2, .1), (5, .45)):
        d = (B.J(X + 1e-4, 1, u) - B.J(X - 1e-4, 1, u)) / 2e-4
        close(d + u * B.J(X, 1, u), -expm1(-X) * (1 / X - 1 / expm1(X) - u), 1e-7)


def zeros_of_J():
    """J_b falls at its zero, and the function D of the main case increases in z there."""
    for b, u in ((1.5, .3), (3, .2), (3, .4), (20, .25), (.5, .25), (.5, .4), (.1, .45)):
        lo, hi = .02, 40.
        for _ in range(45):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if B.J(m, b, u) > 0 else (lo, m)
        X, h = lo, 1e-4
        assert B.J(X * .5, b, u) > 0 > B.J(X * 1.5, b, u) and B.J(X + h, b, u) < B.J(X - h, b, u)
        g = X * exp(-u * X) / -expm1(-X) - 1
        L = g / B.J(X, 1e-9, u) - 1 / X
        D = [(B.P(z * (X + h), X + h, u) - B.P(z * (X - h), X - h, u)) / (2 * h) - L * (B.P(z * X, X, u) - 1) for z in (0, .25, .5, .75, 1)]
        assert shape(D) == "up" and D[0] < 0 < D[-1]


# 3. monotonicity on a grid of real a
def pattern(b, u, lo=1e-3, hi=300., n=90):
    return shape([B.p(a, b, u) for a in grid(u, lo, hi, n)])


def theorem_grid():
    count = 0
    for b in (.1, .35, .8, 1, 1.4, 2, 3.7, 5, 12, 40):
        hi = 300. if b == int(b) else 60.
        for u in (-3, -.4, 0, .02, .1, .2, .3, 1 / 3, .4, .45, .5, .6, 1, 2.5):
            want = "down" if u <= 0 else "up" if u >= .5 else "up-down"
            assert pattern(b, u, hi=hi) == want, (b, u, pattern(b, u, hi=hi))
            count += 1
    return count


def chord_lemma(reverse=False):
    rnd = random.Random(7)
    for _ in range(300):
        b, a = rnd.choice((.2, .7, 1, 2, 3, 6.5, 20)), 10 ** rnd.uniform(-1.3, 1.5)
        c = a * (1 + 10 ** rnd.uniform(-1.5, 1))
        us = sorted([a - 10 ** (-1.5 + .25 * i) for i in range(16)] + [a * j / 12 for j in range(1, 12)])
        s = [x < y for x, y in ((B.p(a, b, u), B.p(c, b, u)) for u in us) if y < 1 - 1e-9]   # not at the rounding level
        assert s == sorted(s, reverse=reverse), (a, c, b)


def border(top=None):
    """The number U(a,b): increasing in a; the values of the table for a = 1; the borders for integers."""
    for b in (1, 2, 5, 30, 200):
        v = [B.U(a, b) for a in (.05, .1, .3, .6, 1, 2, 5, 20, 100)]
        assert shape(v) == "up" and all(0 < x < min(a, .5) for x, a in zip(v, (.05, .1, .3, .6, 1, 2, 5, 20, 100)))
    first, second = [], []
    for b in (1, 2, 5, 10, 100, 1000, None):
        first.append(f"{B.U(1, b):.4f}")
        lo, hi = 0., .5
        for _ in range(50):
            m = (lo + hi) / 2
            less = B.p(1, b, m) < B.p(2, b, m) if b else B.pgamma(1, m) < B.pgamma(2, m)
            lo, hi = (lo, m) if less else (m, hi)
        second.append(f"{lo:.4f}")
    assert first == (top or ["0.3492", "0.3265", "0.2986", "0.2838", "0.2661", "0.2641", "0.2638"]), first
    assert second == ["0.3820", "0.3601", "0.3290", "0.3102", "0.2852", "0.2821", "0.2817"], second


POINTS = ((1, 0, .31), (1, 1, .31), (4, 0, .23), (4, .5, .23), (2, 0, .3), (9, .3, .21))


def planted(name, f, *args, **kw):
    try:
        f(*args, **kw)
    except AssertionError:
        print("planted error noticed:", name)
        return
    sys.exit("PLANTED ERROR NOT NOTICED: " + name)


def wrong_half():
    assert pattern(3, .49, hi=300.) == "up"


def wrong_third():
    assert shape([B.exact(a, 5, THIRD) for a in range(1, 12)]) == "down"


if __name__ == "__main__":
    if sys.argv[1:] == ["points"]:
        for x in POINTS:
            print(*x, f"{B.Q(*x):.9f}")
        sys.exit()
    exact_examples(), eighth_powers()
    print("exact examples: ok")
    lemma_1(), ratio_increases(), lemma_2(), lemma_3(), J_one()
    print("the formulas for p' and J_b, the Laplace transform, the facts on P, against numerical values: ok")
    zeros_of_J()
    print("J_b falls at its zero, D increases in z, 7 pairs (b,u): ok")
    print(f"shape of p on a grid of real a, {theorem_grid()} pairs (b,u): ok")
    chord_lemma(), border()
    print("chord lemma, 300 random triples; the border U(a,b) and the table: ok")
    planted("D with t and b exchanged", lemma_1, True)
    planted("weight e^-q instead of e^-bq", lemma_2, True)
    planted("increasing for u = 0.49", wrong_half)
    planted("decreasing for u = 1/3, b = 5, integers", wrong_third)
    planted("chord lemma in the other direction", chord_lemma, True)
    planted("border at 1/3 for b = 1", border, ["0.3333"] * 7)
    print("ALL TESTS PASS")
