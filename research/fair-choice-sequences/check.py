"""Checks for the page. Standard Python only, a few seconds. Everything is exact (integers and
fractions). T_L and T_R are the totals of Luis and Rita added over all p! rankings, p = number of items.
Lemma 4 of the paper reads for them: the player who has the first turn gets p (p! + T), the other (p+1) T."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial

FA = [factorial(i) for i in range(100)]


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def step(c, p, s):
    """One more turn at the front, so that p items are there."""
    return (p * (FA[p] + s[0]), (p + 1) * s[1]) if c == "L" else ((p + 1) * s[0], p * (FA[p] + s[1]))


def totals(w):
    s = (0, 0)
    for p, c in enumerate(reversed(w), 1):
        s = step(c, p, s)
    return s


def values(w):
    a, b = totals(w)
    return F(a, FA[len(w)]), F(b, FA[len(w)])


def adv(w):
    a, b = values(w)
    return a - b


def played(w):
    """The game itself, for all rankings of Rita."""
    N, t = len(w), [0, 0]
    for pi in permutations(range(1, N + 1)):
        left = set(range(N))
        for c in w:
            i = max(left) if c == "L" else max(left, key=lambda j: pi[j])
            t[c == "R"] += i + 1 if c == "L" else pi[i]
            left.remove(i)
    return tuple(t)


def rows(w):
    return [w[i:].count("L") for i, c in enumerate(w) if c == "R"]


def dominates(u, v):
    a, b = rows(u), rows(v)
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(a) + 1))


def policies(n):
    return [w for w in map("".join, product("LR", repeat=2 * n)) if w.count("L") == n]


def other(w):
    return w.translate(str.maketrans("LR", "RL"))


# 1. the recursion against the game
assert all(totals(w) == played(w) for N in range(1, 7) for w in product("LR", repeat=N))
must_fail(lambda: (lambda s: (s[0], s[1] + 1))(totals("LRRL")) == played("LRRL"))
print("1. the recursion agrees with the game, played for all rankings, for all 126 words with 1 to 6 letters")
for w in ("LRLR", "LRRL", "RLLR"):
    print("   %s: Luis %s, Rita %s, partition %s" % (w, *values(w), rows(w)))

# 2. data of the paper
assert [rows(w) for w in ("LRLRRLRL", "LRRLRLRL", "LLRRLRLR")] == [[3, 2, 2, 1], [3, 3, 2, 1], [2, 2, 1, 0]]
assert adv("LLLRRRRLLRRRLL") == 0 and abs(adv("LR" * 7) - F(395, 100)) < F(1, 200)
table = {8: "LRRLRLLR", 10: "LRRLLRLRRL", 12: "LRLRLRLRRLRL*", 14: "LRRLLRRLLRLRRL", 16: "LRRLRLRLRLRLLRLR*",
         18: "LRRLLRRLLRRLLRLRRL"}
for w in table.values():
    assert (adv(w.strip("*")) < 0) == w.endswith("*")
print("2. the partitions of page 18, the signs in Table 1 and two values of page 29 agree")

# 3. Conjecture 10, small boxes: the definition, and the chains of moves
for n in range(1, 6):
    P = policies(n)
    val = {w: adv(w) for w in P}
    dom = {(u, v) for u in P for v in P if u != v and sum(rows(u)) == sum(rows(v)) and dominates(u, v)}
    assert all(val[u] > val[v] for u, v in dom)
    moves = set()
    for v in P:                                                         # a LR L^k RL g  ->  a R L^(k+2) R g
        for i in range(2 * n):
            for k in range(n):
                old = "LR" + "L" * k + "RL"
                if v[i:].startswith(old):
                    u = v[:i] + "R" + "L" * (k + 2) + "R" + v[i + k + 4:]
                    moves |= {(u, v), (other(v), other(u))}
    assert moves <= dom
    reach = set(moves)
    while True:
        new = {(a, d) for a, b in reach for c, d in moves if b == c} - reach
        if not new:
            break
        reach |= new
    assert reach == dom
print("3. boxes up to 5 x 5: Conjecture 10 is true, and all dominance relations come from the moves")

# 4. the two examples and the formulas
def pair(n, m, k):
    a = "L" * (n - k - 2) + "R" * (n - m - 2)
    return a + "R" + "L" * (k + 2) + "R" + "R" * m, a + "LR" + "L" * k + "RL" + "R" * m


def is_counterexample(u, v):
    n = len(u) // 2
    return (all(w.count("L") == w.count("R") == n for w in (u, v)) and len(v) == 2 * n and u != v
            and sum(rows(u)) == sum(rows(v)) and dominates(u, v) and adv(u) < adv(v))


for n, m, k, d in ((36, 6, 1, F(-1, 2640)), (38, 7, 0, F(-89, 48708))):
    u, v = pair(n, m, k)
    assert is_counterexample(u, v) and adv(u) - adv(v) == d
    must_fail(lambda: is_counterexample(v, u))
    x, y = values(u), values(v)
    print("4. %d items: rows %s against %s, change for Luis %s, for Rita %s, for the advantage %s"
          % (2 * n, rows(u)[n - m - 2:n - m], rows(v)[n - m - 2:n - m], x[0] - y[0], x[1] - y[1], d))
u, v = pair(35, 6, 1)
must_fail(lambda: is_counterexample(u, v))
for n in range(8, 49):
    u, v = pair(n, 6, 1)
    d = adv(u) - adv(v)
    assert d == F(13, 66) * F(2 * n + 1, n + 4) - F(19, 176) * F(n + 4, 12) and (d < 0) == (n >= 36)
for m in range(1, 12):
    for n in range(m + 2, 49):
        u, v = pair(n, m, 0)
        A, C = F(n + 3, m + 5), F(2 * n + 1, n + 3)
        assert adv(u) - adv(v) == (C * (m + 2) - A * (m - 2)) / ((m + 2) * (m + 4))
        assert (adv(u) < adv(v)) == (m > 2 and F((n + 3) ** 2, 2 * n + 1) > F((m + 2) * (m + 5), m - 2))
        assert adv(u) > adv(v) or n >= 38
print("   both formulas of PROOF.md are right for n up to 48")


# 5. Conjecture 10 for all moves up to 72 items (Section 4 of PROOF.md)
def low(P):
    """The points that are smallest for some positive weights."""
    out = []
    for x, y in sorted(P):
        if out and y >= out[-1][1]:
            continue
        while len(out) > 1 and ((out[-1][0] - out[-2][0]) * (y - out[-2][1])
                                <= (out[-1][1] - out[-2][1]) * (x - out[-2][0])):
            out.pop()
        out.append((x, y))
    return out


def ends(limit):
    H = {(0, 0): [(0, 0)]}
    for m in range(1, 2 * limit - 3):
        for l in range(max(0, m - limit), min(m, limit) + 1):
            H[l, m - l] = low([step("L", m, s) for s in H.get((l - 1, m - l), [])]
                              + [step("R", m, s) for s in H.get((l, m - l - 1), [])])
    return H


def failures(limit):
    bad, tests = {}, 0
    for (l, r), h in ends(limit).items():
        assert set(h) <= {totals("L" * l + "R" * r), totals("R" * r + "L" * l)}     # never more than two corners
        m = l + r
        for k in range(limit - l - 1):
            q = m + k + 4

            def run(w, s):
                for i, c in enumerate(reversed(w), 1):
                    s = step(c, m + i, s)
                return s
            new, old = "R" + "L" * (k + 2) + "R", "LR" + "L" * k + "RL"
            V = []
            for s in h:
                a, b = run(new, s), run(old, s)
                V.append((a[0] - b[0], b[1] - a[1]))
            a, b, c, d = run(new, (0, 0)), run(old, (0, 0)), run(new, (1, 1)), run(old, (1, 1))
            assert c[0] - a[0] > d[0] - b[0] and c[1] - a[1] < d[1] - b[1]      # X_1 > 0 and Y_1 > 0
            for n in range(max(l + k + 2, r + 2), limit + 1):
                x, y = q + 1 + n - r - 2, q + 1 + n - l - k - 2
                for A, C in ((x * x, (q + 1) * (2 * n + 1)), ((q + 1) * (2 * n + 1), y * y)):
                    tests += 1
                    if min(A * X + C * Y for X, Y in V) <= 0:
                        bad.setdefault(n, set()).add((l, r, k))
    assert tests == sum(n * (n - 1) ** 2 for n in range(2, limit + 1))          # all l, r, k, n and both ends
    return bad


for (l, r), h in ends(7).items():                                       # the hulls against all words
    if l + r <= 9:
        S = [totals(w) for w in product("LR", repeat=l + r) if w.count("L") == l]
        assert set(h) <= set(S) and all(min(a * x + b * y for x, y in h) == min(a * x + b * y for x, y in S)
                                        for a, b in ((1, 0), (0, 1), (1, 1), (1, 3), (5, 2), (1, 50), (50, 1)))
bad = failures(36)
assert bad == {36: {(0, 6, 1)}}
print("5. all moves in all boxes up to 36 x 36: Conjecture 10 holds up to 70 items, and at 72 items the only")
print("   type of move that fails is k = 1 with the end RRRRRR (up to exchange of the players)")


# 6. Conjecture 16
def boolean(n):
    """|T_L - T_R| and the smaller total for all words of the Boolean set that end in LR."""
    S = [("", (0, 0))]
    for p in range(1, 2 * n, 2):
        S = [(c + w, step(c[0], p + 1, step(c[1], p, s))) for w, s in S for c in (("LR", "RL") if p > 1 else ("LR",))]
    return [(abs(a - b), min(a, b), w) for w, (a, b) in S]


def fronts(limit):
    """Best pairs of totals for all words: a pair is dropped if another word is better for both players."""
    H, best = {(0, 0): [(0, 0, "")]}, {}
    for m in range(1, 2 * limit + 1):
        for l in range(max(0, m - limit), min(m, limit) + 1):
            Q = [step("L", m, s) + ("L" + s[2],) for s in H.get((l - 1, m - l), [])]
            Q += [step("R", m, s) + ("R" + s[2],) for s in H.get((l, m - l - 1), [])]
            top, out = -1, []
            for s in sorted(Q, reverse=True):
                if s[1] > top:
                    out.append(s)
                    top = s[1]
            H[l, m - l] = out
        if m % 2 == 0:
            best[m // 2] = max(H[m // 2, m // 2], key=lambda s: min(s[:2]))
    return best


for n in range(1, 7):
    top = max(min(totals(w)) for w in policies(n))
    assert top == min(fronts(n)[n][:2])
best = fronts(18)
true, outside, rest = [], [], []
print("6. items, smallest |L_adv| in the Boolean set, smaller total there, best smaller total in the set, and of all")
for n in range(1, 19):
    B = boolean(n)
    fair = min(b[0] for b in B)
    fairest = [b for b in B if b[0] == fair]
    inset = max(b[1] for b in B)
    allmax = min(best[n][:2])
    assert len(fairest) == 1 and inset <= allmax
    show = [float(F(x, FA[2 * n])) for x in (fair, fairest[0][1], inset, allmax)]
    print("   %2d  %.7f  %11.6f  %11.6f  %11.6f  %s" % (2 * n, *show, "true" if fairest[0][1] == allmax else "FALSE"))
    if 2 * n in table and n != 9:
        assert table[2 * n].strip("*") in (fairest[0][2], other(fairest[0][2]))
    (true if fairest[0][1] == allmax else rest).append(2 * n)
    if inset < allmax:
        outside.append(2 * n)
    if n == 9:
        F18, W18 = "LRLRRLRLRLRLLRRLLR", "LRLRLRLRLRRLLRRLRL"
        assert fairest[0][2] == F18 and [b[2] for b in B if b[1] == inset] == [other(W18)]
        assert values(F18) == (F(529917, 4760), F(41262281, 370656)) and adv(F18) == F(1057249, 220540320)
        assert values(W18) == (F(270750, 2431), F(32318411, 290304))
        t = table[18]
        assert adv(t) == F(247, 20160) > adv(F18) and min(values(t)) < min(values(W18))
        assert sorted(b[0] for b in B)[1] == adv(t) * FA[18]                    # the second fairest pair
    if n == 13:
        W26 = "LRLLRRRLLRLRLRLRLRRLRLRLRL"
        assert min(values(W26)) == F(9483975, 41216) == F(allmax, FA[26])
        assert F(inset, FA[26]) == F(15079905, 65536)
assert true == [2, 4, 6, 8, 10, 12, 14, 16, 20] and outside == [26, 28]
print("   true for %s items, false for %s items" % (", ".join(map(str, true)), ", ".join(map(str, rest))))
print("   the min-max optimal policies are outside the Boolean set for %s items" % " and ".join(map(str, outside)))


# 7. Theorem 11 (true): the move LRRL -> RLLR inside the Boolean set
for n in range(2, 9):
    for w in map("".join, product(("LR", "RL"), repeat=n)):
        for i in range(0, 2 * n - 2, 2):
            if w[i:i + 4] == "LRRL":
                assert adv(w[:i] + "RLLR" + w[i + 4:]) > adv(w)
print("7. Theorem 11 of the paper agrees for all words of the Boolean set up to 16 items")
print("ALL TESTS PASS")
