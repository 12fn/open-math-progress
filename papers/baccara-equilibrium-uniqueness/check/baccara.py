"""Baccara chemin de fer, Model B3, in exact integer arithmetic. Written by the AI session that wrote the paper, from the rules
in Section 1 of the paper; no code of the two earlier sessions is used.

A Banker square is l = (j, k): Banker's hand j and the third card k of Player (k = NONE if Player stands). For a square l
and a Player hand h of total 5 the data are
    u[l]    = (a, b): gain of Banker from drawing at l if Player stands on all five hands: a - alpha b
    D[l][h] , W[l][h]: change of this gain if Player draws at h: D - alpha W
    c[h]    : g_h(y) = c[h] - sum_l y_l D[l][h] is the gain of Player from drawing at h.
All numbers are probabilities times 52d (52d-1) ... (52d-5), so they are integers, and polynomials in d of degree at most 6."""
from fractions import Fraction as F

FIVE = [(0, 5), (1, 4), (2, 3), (6, 9), (7, 8)]
NONE = 10                                    # "no third card of Player"
HANDS = [(a, b) for a in range(10) for b in range(a, 10) if (a + b) % 10 <= 7]
SQUARES = [(j, k) for j in HANDS for k in range(11)]
TOP = F(1, 10)                               # largest commission
H0 = 1                                       # the hand (1,4)
DRAWS, STANDS = (0, 3, 4), 2                 # (0,5), (6,9), (7,8) draw; (2,3) stands


def result(b, p):                            # (parlor payoff of Banker, 1 if Banker wins)
    return (1, 1) if b > p else (-1, 0) if b < p else (0, 0)


class Shoe:
    def __init__(self, d, tens=16):
        self.left = [tens * d] + [4 * d] * 9
        self.size = sum(self.left)

    def take(self, v):                       # number of ways to take a card of value v, and take it
        w = self.left[v]
        self.left[v] -= 1
        return w

    def back(self, *cards):
        for v in cards:
            self.left[v] += 1


def data(d, error=None):
    """error: None, or the name of a planted error (used by check.py only)."""
    shoe = Shoe(d, 4 if error == "tens" else 16)
    n = shoe.size
    u = {l: [0, 0] for l in SQUARES}
    D = {l: [0] * 5 for l in SQUARES}
    W = {l: [0] * 5 for l in SQUARES}
    c = [0] * 5
    for h in HANDS:
        ph = sum(h) % 10
        five = FIVE.index(h) if ph == 5 else None
        wh = shoe.take(h[0]) * shoe.take(h[1]) * (1 if h[0] == h[1] else 2)
        for j in HANDS:
            pj = sum(j) % 10
            w = wh * shoe.take(j[0]) * shoe.take(j[1]) * (1 if j[0] == j[1] else 2)
            for k in range(11):
                if (k == NONE and ph <= 4) or (k != NONE and ph >= 6) or w == 0:
                    continue
                if k == NONE:
                    p, v, m = ph, w * (n - 5), n - 4
                else:
                    p, v, m = (ph + k) % 10, w * shoe.take(k), n - 5
                s = result(pj, p)
                stand = [v * m * s[0], v * m * s[1]]
                draw = [0, 0]
                for z in range(10):          # Banker's third card
                    r = result((pj + z) % 10, p)
                    draw[0] += v * shoe.left[z] * r[0]
                    draw[1] += v * shoe.left[z] * r[1]
                if k != NONE:
                    shoe.back(k)
                x, y = draw[0] - stand[0], draw[1] - stand[1]
                if error == "commission":    # commission on the wrong side
                    y = (draw[1] - draw[0]) - (stand[1] - stand[0])
                l = (j, k)
                if five is None:
                    u[l][0] += x
                    u[l][1] += y
                elif k == NONE:              # seen only if Player stands
                    u[l][0] += x
                    u[l][1] += y
                    D[l][five] -= x if error != "sign" else -x
                    W[l][five] -= y if error != "sign" else -y
                    c[five] += stand[0]
                else:                        # seen only if Player draws
                    D[l][five] += x
                    W[l][five] += y
                    c[five] -= stand[0]
            shoe.back(*j)
        shoe.back(*h)
    return u, D, W, c


def play(d, xs, ys):
    """Expected (parlor payoff of Banker, Banker wins), times 52d ... (52d-5), for pure strategies: xs = set of hands of
    total 5 where Player draws, ys(j, k) = does Banker draw. Deals the cards one by one. Does not use data()."""
    shoe = Shoe(d)
    n = shoe.size
    tot = win = 0
    for a in range(10):
        w1 = shoe.take(a)
        for b in range(10):
            w2 = w1 * shoe.take(b)
            for e in range(10):
                w3 = w2 * shoe.take(e)
                for f in range(10):
                    w = w3 * shoe.take(f)
                    if w:
                        p, q = (a + b) % 10, (e + f) % 10
                        j = (min(e, f), max(e, f))
                        if p >= 8 or q >= 8:
                            ends = [(w * (n - 4) * (n - 5), q, p)]
                        else:
                            ends = []
                            if p <= 4 or (p == 5 and (min(a, b), max(a, b)) in xs):
                                third = [(k, (p + k) % 10) for k in range(10)]
                            else:
                                third = [(NONE, p)]
                            for k, p2 in third:
                                v, m = (w * (n - 5), n - 4) if k == NONE else (w * shoe.take(k), n - 5)
                                if v and ys(j, k):
                                    ends += [(v * shoe.left[z], (q + z) % 10, p2) for z in range(10)]
                                elif v:
                                    ends.append((v * m, q, p2))
                                if k != NONE:
                                    shoe.back(k)
                        for v, b2, p2 in ends:
                            if b2 > p2:
                                tot += v
                                win += v
                            elif b2 < p2:
                                tot -= v
                    shoe.back(f)
                shoe.back(e)
            shoe.back(b)
        shoe.back(a)
    return tot, win


def norm(d):
    r = 1
    for i in range(6):
        r *= 52 * d - i
    return r


def corners(u, D, W, l, tenth):
    """10 (a - alpha b) at the 32 corners of Player's cube, alpha = tenth/10. Multi-affine, so the extremes are here."""
    v = [10 * u[l][0] - tenth * u[l][1]]
    for h in range(5):
        s = 10 * D[l][h] - tenth * W[l][h]
        v += [z + s for z in v]
    return v


def line(u, D, W, l):
    """gain of Banker at l against x = (1, s, 0, 1, 1): (a0 + a1 alpha) + (b0 + b1 alpha) s"""
    return (u[l][0] + sum(D[l][h] for h in DRAWS), -u[l][1] - sum(W[l][h] for h in DRAWS)), (D[l][H0], -W[l][H0])


def quadratic(li, ls):
    """Coefficients in alpha of a_l b_* - a_* b_l. If b_* > 0 this has the sign of the gain at l where the gain at * is 0."""
    (a, b), (e, f) = li, ls
    return (a[0] * f[0] - e[0] * b[0], a[0] * f[1] + a[1] * f[0] - e[0] * b[1] - e[1] * b[0], a[1] * f[1] - e[1] * b[1])


def name(l):
    return "((%d,%d),%s)" % (l[0] + (("-" if l[1] == NONE else str(l[1])),))
