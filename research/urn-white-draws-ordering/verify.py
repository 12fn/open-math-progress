"""Exact checks (fractions) of the theorem on the number of white draws, straight from the urn.
r, w are the chances that a drawn red, white ball is kept out. An empty urn gives no more draws."""
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def law(n, R, W, r, w):
    """[P(X = 0), ..., P(X = n)], by the first draw."""
    if n == 0 or R + W == 0:
        return (F(1),) + (F(0),) * n
    out, p = [F(0)] * (n + 1), F(W, R + W)
    for chance, R1, W1, white in ((p * w, R, W - 1, 1), (p * (1 - w), R, W, 1),
                                  ((1 - p) * r, R - 1, W, 0), ((1 - p) * (1 - r), R, W, 0)):
        if chance:
            for k, x in enumerate(law(n - 1, R1, W1, r, w)):
                out[k + white] += chance * x
    return tuple(out)


def tails(*a):
    """[P(X >= 1), ..., P(X >= n)]"""
    t, s = [], F(0)
    for x in law(*a)[:0:-1]:
        s += x
        t.append(s)
    return t[::-1]


def mean(*a):
    return sum(k * x for k, x in enumerate(law(*a)))


def below(s, t):
    return all(x <= y for x, y in zip(s, t))


if __name__ == "__main__":
    # The example: two draws from two red and two white balls.
    G = [F(0), F(1, 3), F(1, 2), F(9, 10), F(1)]
    for r in G:
        for w in G:
            assert tails(2, 2, 2, r, w) == [F(3, 4) + r / 12, F(1, 4) - w / 12]
            assert mean(2, 2, 2, r, w) == 1 + (r - w) / 12
    print("example: P(X>=1) = 3/4 + r/12, P(X>=2) = 1/4 - w/12, mean 1 + (r-w)/12")

    # Rows of Table 2 of the source: n = 3, R = 4, W = 3.
    table = {("2/3", "1/3"): (.13955296, .45537199, .342727567, .0623474787, 1.32786956),
             ("1/3", "2/3"): (.16365403, .474354821, .316358925, .0456322211, 1.24396933),
             ("1/2", "1/2"): (.151749271, .464820214, .329397473, .0540330418, 1.28571429),
             ("4/5", "1/2"): (.129586006, .470919339, .345461613, .054033042, 1.32394169),
             ("1/2", "4/5"): (.151749271, .487531584, .321869776, .0388493683, 1.24781924),
             ("1/10", "1/2"): (.179830904, .458157434, .30797862, .0540330418, 1.2362138),
             ("1/2", "1/10"): (.151749271, .434538387, .339869776, .073842566, 1.33580564)}
    for (r, w), row in table.items():
        a = (3, 4, 3, F(r), F(w))
        assert all(abs(float(x) - y) < 1e-7 for x, y in zip(law(*a) + (mean(*a),), row)), (r, w)
    print("Table 2 of the source:", len(table), "rows agree")

    # Theorem 1: all tails are ordered. Also for n > R + W, where the urn can run empty.
    # Theorem 2: strictness of one tail and of the mean, for n <= R + W.
    tests = strict = 0
    for R in range(6):
        for W in range(6):
            for n in range(1, R + W + 3):
                for x in G:
                    for i in range(4):
                        lo, hi = G[i], G[i + 1]
                        pairs = [((n, R, W, lo, x), (n, R, W, hi, x)),      # r up
                                 ((n, R, W, x, hi), (n, R, W, x, lo))]      # w down
                        for a, b in pairs:
                            s, t = tails(*a), tails(*b)
                            assert below(s, t)
                            tests += 1
                            if R and W and 2 <= n <= R + W:
                                assert mean(*a) < mean(*b)
                                strict += 1
                        a, b = pairs[1]
                        if R and W and 2 <= n <= R + W:
                            k = max(2, n - R + 1)
                            assert tails(*a)[k - 1] < tails(*b)[k - 1]
                    for y in G:
                        t = tails(n, R, W, x, y)
                        assert below(t, tails(n, R, W + 1, x, y))
                        assert below(tails(n, R + 1, W, x, y), t)
                        tests += 2
                        if n <= R + W:
                            up, right = mean(n, R, W + 1, x, y), mean(n, R + 1, W, x, y)
                            m = mean(n, R, W, x, y)
                            assert (m < up) == (R > 0) and (right < m) == (W > 0)
                            # The bounds of the second proof.
                            assert 0 <= y * (up - m) <= 1 and 0 <= x * (m - right) <= 1
                            k = max(1, n - R + 1)
                            assert not R or t[k - 1] < tails(n, R, W + 1, x, y)[k - 1]
                            strict += 1
    print("Theorem 1:", tests, "comparisons of all tails, R, W <= 5, n <= R+W+2")
    print("Theorem 2 and the bounds of the second proof:", strict, "cases")

    # Conjecture 5.3 and inequality (28) in the form and range of the source.
    c = 0
    for R in range(2, 7):
        for W in range(2, 7):
            for n in range(2, min(R, W) + 1):
                for r in G:
                    for w in G:
                        m = mean(n, R, W, r, w)
                        assert mean(n, R, W, F(0), F(1)) <= m <= mean(n, R, W, F(1), F(0))
                        assert mean(n - 1, R, W - 1, r, w) < mean(n - 1, R, W, r, w)
                        assert (m == n * F(W, R + W)) if r == w else (m > n * F(W, R + W)) == (r > w)
                        c += 1
    print("Conjecture 5.3 and (28):", c, "cases, R, W <= 6")

    # The one-ball difference alone can pass 1, so the factor w in the bound is needed.
    big = mean(4, 4, 1, F(1), F(0)) - mean(4, 4, 0, F(1), F(0))
    assert big == F(33803, 30000)
    print("four draws, red kept out, white put back: 4 red + 1 white give", big, "white draws")

    # Conjecture 4.1: numerical values of c(n,n,n) = E(n,n,n)/(n/2) for r = 0, w = 1.
    def c_nnn(n):
        p = [1.0]
        for _ in range(n):
            q = [0.0] * (len(p) + 1)
            for k, x in enumerate(p):
                a = (n - k) / (2 * n - k)
                q[k + 1] += x * a
                q[k] += x * (1 - a)
            p = q
        return 2 * sum(k * x for k, x in enumerate(p)) / n
    v = [c_nnn(n) for n in range(1, 301)]
    assert all(x > y for x, y in zip(v, v[1:]))
    o = 0.5
    for _ in range(100):
        o = (o + 2.718281828459045 ** -o) / 2
    print("c(n,n,n) for n = 2, 10, 100, 300: %.6f %.6f %.6f %.6f, limit %.6f"
          % (v[1], v[9], v[99], v[299], 2 - 2 * o))
    print("ALL CHECKS PASS")
