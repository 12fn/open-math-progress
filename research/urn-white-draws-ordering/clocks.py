"""Tests the embedding itself.
1. P(S_k < T_{n-k+1}) is computed exactly by integrating densities, without looking at the order
   of the draws, and compared with P(X >= k) from the urn.
2. The coupling: two urns driven by the same random numbers; the white counts must be ordered
   after every draw."""
from fractions import Fraction as F
from math import factorial as f, log
import random
from verify import tails

# A function sum c * t^p * exp(-a t) is a dictionary {(p, a): c}.


def plus(g, h, c=1):
    for key, x in h.items():
        g[key] = g.get(key, 0) + c * x


def convolve(g, m):
    """Density of S + E, where S has density g and E is exponential with rate m."""
    out = {}
    for (p, a), c in g.items():
        if a == m:
            plus(out, {(p + 1, m): c * m / F(p + 1)})
        else:
            d = m - a
            plus(out, {(i, a): c * m * (-1) ** (p - i) * f(p) / (f(i) * F(d) ** (p - i + 1))
                       for i in range(p + 1)})
            plus(out, {(0, m): -c * m * (-1) ** p * f(p) / F(d) ** (p + 1)})
    return out


def ring_densities(balls, keep_out, K):
    """Densities of the times of ring 1, ..., K of one colour (total mass < 1 if it can run out)."""
    now, out = {balls: None}, []                 # None: the point mass at time 0
    for _ in range(K):
        total, new = {}, {}
        for m, g in now.items():
            if m == 0:
                continue
            h = {(0, m): F(m)} if g is None else convolve(g, m)
            plus(total, h)
            for m1, c in ((m - 1, keep_out), (m, 1 - keep_out)):
                if c:
                    plus(new.setdefault(m1, {}), h, c)
        out.append(total)
        now = new
    return out


def earlier(g, h):
    """P(S < T) for independent S, T with densities g, h; missing mass means 'never'."""
    ans = sum(c * f(p) / F(a) ** (p + 1) for (p, a), c in g.items())
    for (p, a), c in g.items():                  # subtract P(T <= S < infinity)
        for (q, b), e in h.items():
            ans -= c * e * f(q) / F(b) ** (q + 1) * f(p) / F(a) ** (p + 1)
            for i in range(q + 1):
                ans += c * e * f(q) / (f(i) * F(b) ** (q - i + 1)) * f(p + i) / F(a + b) ** (p + i + 1)
    return ans


cases = 0
for r in (F(0), F(1, 3), F(1)):
    for w in (F(0), F(2, 5), F(1)):
        for R in range(4):
            for W in range(4):
                white, red = ring_densities(W, w, 7), ring_densities(R, r, 7)
                for n in range(1, R + W + 2):
                    t = tails(n, R, W, r, w)
                    for k in range(1, n + 1):
                        assert earlier(white[k - 1], red[n - k]) == t[k - 1]
                        cases += 1
print("P(S_k < T_(n-k+1)) = P(X >= k):", cases, "exact cases, R, W <= 3, n <= R+W+1")


def rings(balls, keep_out, E, coins):
    t, out = 0.0, []
    for e, u in zip(E, coins):
        if balls == 0:
            break
        t += e / balls
        out.append(t)
        balls -= u < keep_out
    return out


random.seed(20261222)
rnd, draws, differ = random.random, 0, 0
for _ in range(20000):
    R, W, r, w = random.randrange(7), random.randrange(7), rnd(), rnd()
    R1, W1 = random.randint(0, R), W + random.randrange(3)       # fewer red, more white balls
    r1, w1 = r + (1 - r) * rnd(), w * rnd()                      # r up, w down
    E, U, D, V = ([-log(1 - rnd()) if i % 2 == 0 else rnd() for _ in range(15)] for i in range(4))
    counts = []
    for a, b, x, y in ((R, W, r, w), (R1, W1, r1, w1)):
        order = sorted([(t, 1) for t in rings(b, y, E, U)] + [(t, 0) for t in rings(a, x, D, V)])
        s, c = 0, []
        for _, white in order[:15]:
            s += white
            c.append(s)
        counts.append(c)
    for x, y in zip(*counts):
        assert x <= y
        draws += 1
        differ += x < y
print("coupling: 20000 random pairs of urns,", draws, "draws, white counts always ordered,",
      "different after", differ, "draws")
print("ALL CHECKS PASS")
