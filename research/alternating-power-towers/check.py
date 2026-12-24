"""Checks for the page on alternating power towers. Standard Python only (3.9 or later), about one second.
Every number is enclosed in an interval. Sums, products and quotients are rounded outward. The decimal module rounds
exp and ln correctly, and these results are widened by one unit in the last of 60 digits. A statement counts as
checked only if it holds for the whole interval.
The proof in PROOF.md does not use this program."""
from decimal import Decimal as D, getcontext, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F

getcontext().prec = 60
getcontext().Emax, getcontext().Emin = 10**15, -10**15
LO = Context(prec=60, rounding=ROUND_FLOOR, Emax=10**15, Emin=-10**15)
HI = Context(prec=60, rounding=ROUND_CEILING, Emax=10**15, Emin=-10**15)
BIG = D(10) ** 6          # sequences are followed up to this size


class I:
    """An interval [l, h] of real numbers."""
    def __init__(s, l, h=None):
        s.l, s.h = D(l), D(l if h is None else h)

    def __add__(s, t): return I(LO.add(s.l, t.l), HI.add(s.h, t.h))
    def __sub__(s, t): return I(LO.subtract(s.l, t.h), HI.subtract(s.h, t.l))

    def __mul__(s, t):
        p = [(x, y) for x in (s.l, s.h) for y in (t.l, t.h)]
        return I(min(LO.multiply(x, y) for x, y in p), max(HI.multiply(x, y) for x, y in p))

    def __truediv__(s, t):                    # only for t > 0
        assert t.l > 0
        p = [(x, y) for x in (s.l, s.h) for y in (t.l, t.h)]
        return I(min(LO.divide(x, y) for x, y in p), max(HI.divide(x, y) for x, y in p))

    def exp(s): return I(LO.next_minus(s.l.exp()), HI.next_plus(s.h.exp()))
    def ln(s): return I(LO.next_minus(s.l.ln()), HI.next_plus(s.h.ln()))
    def __lt__(s, t): return s.h < t.l        # certainly smaller
    def __str__(s): return f"{(s.l + s.h) / 2:.7f}"


ONE = I(1)


def tower(a, b, n):
    """(a_k, b_k) for k = 1, ..., n; stops early when a number passes BIG."""
    la, lb, x, y, out = a.ln(), b.ln(), a, b, [(a, b)]
    while len(out) < n and x.h < BIG and y.h < BIG:
        x, y = (y * la).exp(), (x * lb).exp()
        out.append((x, y))
    return out


def order(a, b, n):
    """'<' if certainly a_n < b_n, '>' if certainly a_n > b_n (n even), '?' otherwise.
    A reversal at a smaller even index stays (Lemma 2 of PROOF.md)."""
    t = tower(a, b, n)
    if any(y < x for x, y in t[1::2]):
        return ">"
    if len(t) < n:                            # one step further, by logarithms
        x, y = t[-1]
        if (len(t) + 1) % 2 == 0 and x * b.ln() < y * a.ln():
            return ">"
        return "?"
    x, y = t[-1]
    return "<" if x < y else "?"


def boundary(a):
    """u with a = exp(u e^(-1/u)) and beta(a) = exp(e^(-u)/u), both enclosed; needs 1 < a < e^(1/e)."""
    la, l, h = a.ln(), D(0), D(1)
    for _ in range(170):
        m = (l + h) / 2
        if m == l or m == h:
            break
        v = I(m) * (I(-1) / I(m)).exp()
        if v < la: l = m
        elif la < v: h = m
        else: break
    u = I(l, h)
    return u, ((I(0) - u).exp() / u).exp()


def say(text, ok):
    print(("ok    " if ok else "WRONG ") + text)
    return ok


good = True
print("1. The example a = 1.1, b = 2, with exact fractions")
good &= say("1.1^3 = 1.331 is at most 1.5", F(11, 10) ** 3 == F(1331, 1000) <= F(3, 2))
good &= say("2^1.5 is at most 3, because 2^3 = 8 is at most 9", 2 ** 3 <= 3 ** 2)
for k, (x, y) in enumerate(tower(I("1.1"), I(2), 10), 1):
    print(f"      n = {k:2}   a_n = {x}   b_n = {y}")

print("2. Theorem 2.1 of the source: b_2m/a_2m < b_2m-1/a_2m-1 < b_2m+1/a_2m+1")
count, fine = 0, True
for i in range(1, 31):
    for j in range(1, 31):
        t = tower(I(1) + I(i) / I(20), I(1) + I(i) / I(20) + I(j) / I(20), 14)
        for m in range(1, len(t) - 1, 2):
            (x1, y1), (x2, y2), (x3, y3) = t[m - 1:m + 2]
            fine &= y2 * x1 < y1 * x2 and y1 * x3 < y3 * x1
            count += 1
good &= say(f"{count} cases on a grid with 900 pairs (a, b)", fine and count > 1500)

print("3. The boundary beta(a) for 1 < a < e^(1/e) = 1.4446679")
table = {}
for a in ("1.05", "1.1", "1.2", "1.3", "1.4", "1.44"):
    u, be = boundary(I(a))
    x, y = u.exp(), (ONE / u).exp()           # the limits at b = beta(a)
    r1, r2 = y * I(a).ln() - x.ln(), x * be.ln() - y.ln()
    small = max(abs(v) for v in (r1.l, r1.h, r2.l, r2.h)) < D(10) ** -40
    table[a] = be
    good &= say(f"a = {a:4}   u = {u}   beta = {be}   limits {x} < {y}", small and I(a) < be and x < y)

print("4. The order changes between these values of b (n = height of the towers)")
steps = {"1.1": {2: "43.55774", 4: "7.07885", 6: "4.48024", 10: "3.37393", 20: "2.91747", 100: "2.75733", 1000: "2.74983"},
         "1.2": {2: "19.57632", 4: "4.19550", 6: "2.87589", 10: "2.28981", 20: "2.04293", 100: "1.95557", 1000: "1.95147"},
         "1.4": {2: "9.26136", 4: "2.65483", 6: "1.98271", 10: "1.67435", 20: "1.54287", 100: "1.49619", 1000: "1.49399"}}
for a, row in steps.items():
    for n, t in row.items():
        lo, hi = I(D(t) - D("0.00002")), I(D(t) + D("0.00002"))
        good &= say(f"a = {a}, n = {n:4}: a_n < b_n at b = {lo.l}, a_n > b_n at b = {hi.l}",
                    order(I(a), lo, n) == "<" and order(I(a), hi, n) == ">" and table[a] < hi)

print("5. Single pairs")
good &= say("a = 1.1, b = 2.74: a_n < b_n for all even n up to 1000",
            all(x < y for x, y in tower(I("1.1"), I("2.74"), 1000)))
t = tower(I("1.1"), I("2.8"), 38)
good &= say(f"a = 1.1, b = 2.8: a_n < b_n for n = 1, ..., 37, but a_38 = {t[37][0].l:.1f} > b_38 = {t[37][1].l:.1f}",
            len(t) == 38 and all(x < y for x, y in t[:37]) and t[37][1] < t[37][0])
good &= say("a = 2, b = 3: 8 < 9, but 2^(3^8) > 3^(2^9)", 2 ** 3 < 3 ** 2 and 2 ** 3 ** 8 > 3 ** 2 ** 9)
good &= say("a = 1.5, b = 7: a_4 > b_4, found from the logarithms of both numbers",
            len(tower(I("1.5"), I(7), 4)) == 3 and order(I("1.5"), I(7), 4) == ">")

print("6. Planted errors: false statements must not pass")
planted = [
    ("a_n < b_n for a = 1.1, b = 2.8, n = 38", order(I("1.1"), I("2.8"), 38) == "<"),
    ("a_n > b_n for a = 1.1, b = 2.7, n = 1000", order(I("1.1"), I("2.7"), 1000) == ">"),
    ("beta(1.1) < 2.7497", table["1.1"] < I("2.7497")),
    ("beta(1.1) > 2.7498", I("2.7498") < table["1.1"]),
    ("b_2/a_2 > b_1/a_1 for a = 2, b = 3", F(9, 8) > F(3, 2)),
    ("1.1^5 is at most 1.5", F(11, 10) ** 5 <= F(3, 2)),
    ("the towers for a = b = 1.1 differ at n = 2", order(I("1.1"), I("1.1"), 2) != "?"),
]
for text, passed in planted:
    good &= say(f"recognised as false: {text}", not passed)
print("ALL CHECKS PASS" if good else "SOME CHECK FAILED")
raise SystemExit(0 if good else 1)
