"""Checks for "How many entries of a matrix power are positive?" (a conjecture of J. L. Palacios, 1986).
Exact integer arithmetic only, standard Python. Run: python3 check.py   (about two seconds)

A pattern is a list of rows, every row is a set of columns stored as the bits of an integer (bit 0 = column 1)."""
import random
from itertools import permutations

random.seed(1986)
ones = int.bit_count if hasattr(int, "bit_count") else lambda x: bin(x).count("1")


def F(r, s):
    """The columns with a positive entry in a row of the set s."""
    out = 0
    for i, row in enumerate(r):
        if s >> i & 1:
            out |= row
    return out


def connected(r):
    """The definition of the paper: irreducible, and F(I) meets F(complement of I) for every proper nonempty I."""
    m, full = len(r), (1 << len(r)) - 1
    f = [0] * (full + 1)
    for s in range(1, full + 1):
        low = s & -s
        f[s] = f[s ^ low] | r[low.bit_length() - 1]
    if f[full] != full:
        return False
    return all(f[s] & f[full ^ s] and f[s] & ~s for s in range(1, full))


def counts(r, steps=None):
    """k(A), k(A^2), ... until the matrix is full, or for the given number of steps."""
    m, p, out = len(r), list(r), []
    while True:
        out.append(sum(map(ones, p)))
        if len(out) == steps or (steps is None and out[-1] == m * m):
            return out
        p = [F(r, x) for x in p]


def rows(*sets):
    return [sum(1 << j - 1 for j in s) for s in sets]


def star(m):
    """The example: row 1 = columns 2..m, row 2 = columns 1 and 2, the other rows = column 1."""
    return rows(range(2, m + 1), (1, 2), *[(1,)] * (m - 2))


def arrow(m):
    """The second example: a star with one arrow from 3 to 2 in place of the loop at 2."""
    return rows(range(2, m + 1), (1,), (1, 2), *[(1,)] * (m - 3))


def transpose(r):
    return [sum(1 << i for i, row in enumerate(r) if row >> j & 1) for j in range(len(r))]


def times(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def show(p, m):
    return " ".join("{" + ",".join(str(j + 1) for j in range(m) if x >> j & 1) + "}" for x in p)


# 1. the example
r = star(5)
print("1. the example for M = 5; for every row the columns with a positive entry, and their number")
p = r
for n in (1, 2, 3, 4):
    print(f"   power {n}: {show(p, 5)}  k = {sum(map(ones, p))}")
    p = [F(r, x) for x in p]
for m in range(3, 13):
    for e in (star(m), arrow(m)):
        assert connected(e)
        assert counts(e)[:3] == [2 * m - 1, m * m - 2 * m + 4, 4 * m - 4]
        a = [[row >> j & 1 for j in range(m)] for row in e]           # the same with ordinary matrix products
        b = times(a, a)
        assert [sum(x > 0 for y in q for x in y) for q in (a, b, times(b, a))] == counts(e)[:3]
    assert transpose(star(m)) == star(m)
print("   M = 3..12: connected, symmetric, k = 2M-1, M^2-2M+4, 4M-4; the star with an arrow has the same three numbers")

# 2. small orders, all matrices
print("2. all 0-1 matrices of order M: connected ones, those with a fall, largest exponent")
for m in (2, 3, 4):
    good = bad = longest = 0
    for x in range(1 << m * m):
        r = [x >> m * i & (1 << m) - 1 for i in range(m)]
        if 0 in r or not connected(r):
            continue
        c = counts(r)
        good += 1
        bad += any(a > b for a, b in zip(c, c[1:]))
        longest = max(longest, len(c))
    print(f"   M = {m}: {good} {bad} {longest}")
    assert bad == 0


# 3. the proof, step by step, on random connected matrices
def matching(r):
    """The largest number of positive entries in different rows and columns."""
    owner = {}

    def place(i, seen):
        for j in range(len(r)):
            if r[i] >> j & 1 and j not in seen:
                seen.add(j)
                if j not in owner or place(owner[j], seen):
                    owner[j] = i
                    return True
        return False
    return sum(place(i, set()) for i in range(len(r)))


def hub_form(r):
    """Is there a row h such that all other rows live in two columns?"""
    for h in range(len(r)):
        other = 0
        for i, row in enumerate(r):
            if i != h:
                other |= row
        if ones(other) <= 2:
            return True
    return False


def largest_fall(c):
    return max([a - b for a, b in zip(c, c[1:])], default=0)


tested, by_t, attained = 0, {}, 0
for m in range(4, 10):
    want = tested + 1500
    while tested < want:
        kind = random.random()
        if kind < .5:                                  # sparse random matrices
            r = [sum(1 << j for j in range(m) if random.random() < 1.6 / m) or 1 << random.randrange(m) for _ in range(m)]
        else:                                          # few rows and columns carry everything
            a, b = random.sample(range(m), 2)
            r = [random.choice((1 << a, 1 << b, 1 << a | 1 << b, 1 << a, 1 << a)) for _ in range(m)]
            for h in random.sample(range(m), random.choice((1, 1, 2))) + ([a] if kind < .9 else []):
                r[h] = random.getrandbits(m) | random.getrandbits(m) | random.getrandbits(m) or 1
            if kind < .7:
                r = transpose(r)
        if 0 in r or not connected(r):
            continue
        tested += 1
        t, c = matching(r), counts(r)
        d = largest_fall(c)
        assert connected(transpose(r)) and counts(transpose(r)) == c
        assert d <= max(0, (m - t) * (m - 2))                                     # Lemma 2
        assert t >= 4 or hub_form(r) or hub_form(transpose(r))                    # Lemma 3
        assert d <= (m - 2) * (m - 4)                                             # Theorem 2
        by_t[t] = by_t.get(t, 0) + 1
        attained += d == (m - 2) * (m - 4) and m > 4
print(f"3. {tested} random connected matrices of order 4 to 9: Lemmas 2 and 3 and the bound hold; the bound is attained {attained} times")
print("   by largest matching:", ", ".join(f"{t}: {by_t[t]}" for t in sorted(by_t)))
assert attained and by_t.get(3, 0) > 100

# 4. all matrices of the hub form, for the orders 4 to 7 (row 1 is the hub, column 2 the second column)
checked = 0
for m in range(4, 8):
    top, best = (1 << m) - 1, 0
    for h in range(1, top + 1):
        for x in range(3 ** (m - 1)):
            r = [h]
            for _ in range(m - 1):
                r.append(x % 3 + 1)
                x //= 3
            if r[1:] != r[1:2] + sorted(r[2:]) or not connected(r):
                continue
            checked += 1
            best = max(best, largest_fall(counts(r)))
    assert best == (m - 2) * (m - 4)
print(f"4. {checked} matrices of the hub form, orders 4 to 7: the largest fall is (M-2)(M-4) = 0, 3, 8, 15")

# 5. examples of other papers
sidak = rows((1, 2), (3, 4, 5), *[(6, 7, 8)] * 3, *[(9,)] * 3, (1,))
parrish = rows((1, 2, 3), (3,), (2, 4), (3,))
A = rows((1, 2, 3, 4), (1,), (1,), (1,))
B = rows((1, 2, 3, 4), (4,), (4,), (4,))
C = rows((2, 3), (3, 4), (1, 4), (1,))
D = rows((1, 2), (2, 3), (3, 4), (4,))
assert counts(sidak)[:2] == [18, 16] and not connected(sidak)
assert counts(parrish, 3)[1:] == [9, 8] and not connected(parrish)
assert counts(A) == [7, 16] and counts(C) == [7, 10, 14, 16] and connected(A) and connected(C)
assert counts(B, 6) == [7] * 6 and counts(D, 6) == [7, 9, 10, 10, 10, 10] and not connected(B) and not connected(D)
print("5. the example of Sidak (order 9): 18, 16, ... it is not connected; Parrish: 9, 8, not irreducible; the four examples of Palacios agree")

# 6. remarks
for m in range(5, 13):
    t = rows((*range(2, m + 1),), (1, 3), (1, 2), *[(1,)] * (m - 3))               # triangle with leaves, zero diagonal
    assert connected(t) and transpose(t) == t
    assert counts(t)[1] - counts(t)[2] == (m - 3) * (m - 5)
t = rows((2, 3, 4, 5, 6), (1, 3), (1, 2), (1,), (1,), (1,))
print("6. triangle 1, 2, 3 with three leaves at 1:", counts(t), "symmetric with zero diagonal; in general the fall is (M-3)(M-5)")
u = rows((2, 3, 4, 6), (1,), (1,), (1, 5), (2, 4, 5), (1,))
assert connected(u)
print("   order 6, two falls in one sequence:", counts(u))
assert sum(a > b for a, b in zip(counts(u), counts(u)[1:])) == 2

# 7. the second question of the paper: large exponents
print("7. examples with a large exponent (lower bounds only)")
for text in ("01000 00101 10011 11000 10000", "000101 000011 110001 001010 100000 000010",
             "0000110 0010000 0000010 1010010 0100001 0000100 0111000",
             "00000001 10000000 01001000 01000000 11000010 00110001 10000101 00100000",
             "001000101 000001010 010001001 000000001 000100100 000010000 010000001 100110000 000001000"):
    r = [int(w[::-1], 2) for w in text.split()]
    m = len(r)
    assert connected(r)
    print(f"   M = {m}: {len(counts(r))}, the bound for all primitive matrices is {m * m - 2 * m + 2}")

# 8. planted errors
planted = 0
planted += counts(star(5))[2] >= counts(star(5))[1]                                # "the conjecture holds for the example"
planted += not connected(star(5))                                                  # "the example is not connected"
planted += largest_fall(counts(star(7))) <= (7 - 2) * (7 - 4) - 1                  # "the bound can be lowered by one"
planted += connected(rows((2, 3, 4, 5), (1,), (1,), (1,), (1,)))                   # "a star without the loop is connected"
planted += largest_fall(counts(sidak)) <= 0                                        # "primitive is enough"
assert planted == 0
print("8. 5 planted errors are caught")
print("ALL TESTS PASS")
