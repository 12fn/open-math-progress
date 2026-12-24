"""Weights of words straight from the definition of the rhombic staircase tableaux.

Definitions 3.4, 3.7 and 3.8 of Corteel, Mandelshtam and Williams (arXiv:1510.05023v2, pp. 7-9), with u = 1.
All tableaux are listed one by one. No relation between weights is used, so the listing can test the relations.
"""
from functools import lru_cache
from itertools import combinations, product


def tableaux(word):
    """Yields (letters, power of q) for every tableau of type word. Letters a, b, c, d = alpha, beta, gamma, delta."""
    def columns(j, rows, grey, greek, power):
        # rows: the last label to the right in each horizontal strip, lowest strip last
        if j == len(word):
            yield greek, power
            return
        if word[j] == "A":                       # a column of tall rhombi only
            def tall(k, rows, greek, power):
                if k == len(rows):
                    yield from columns(j + 1, rows, grey + 1, greek, power)
                    return
                see = rows[k]
                yield from tall(k + 1, rows, greek, power + {"b": 0, "d": 2, "a": 1, "c": 1}[see])
                if see in "ac":                  # left of a beta or delta all is empty
                    yield from tall(k + 1, rows[:k] + "b" + rows[k + 1:], greek + "b", power)
                    yield from tall(k + 1, rows[:k] + "d" + rows[k + 1:], greek + "d", power + 1)
            yield from tall(0, rows, greek, power)
            return

        def square(k, rows, below, closed, greek, power):   # upwards; closed: an alpha or gamma is below
            if k < 0:
                yield from short(grey, rows, below, closed, greek, power)
                return
            see = rows[k]
            empty = int(see == "d") if see in "bd" else int(below in "bc")
            yield from square(k - 1, rows, below, closed, greek, power + empty)
            if closed or see in "bd":
                return
            for x in "abcd":
                yield from square(k - 1, rows[:k] + x + rows[k + 1:], x, x in "ac", greek + x, power)

        def short(k, rows, below, closed, greek, power):    # the short rhombi on top
            if k == 0:
                yield from columns(j + 1, rows, grey, greek, power)
                return
            yield from short(k - 1, rows, below, closed, greek, power + {"a": 0, "c": 2, "b": 1, "d": 1}[below])
            if not closed:
                yield from short(k - 1, rows, "a", True, greek + "a", power)
                yield from short(k - 1, rows, "c", True, greek + "c", power + 1)

        for x in ("ad" if word[j] == "D" else "bc"):        # the corner square
            yield from square(len(rows) - 1, rows + x, x, x in "ac", greek + x, power)
    yield from columns(0, "", 0, "", 0)


@lru_cache(maxsize=None)
def polynomial(word):
    """The weight p(word) as a tuple of (exponents of alpha, beta, gamma, delta, q; coefficient)."""
    p = {}
    for g, e in tableaux(word):
        m = (g.count("a"), g.count("b"), g.count("c"), g.count("d"), e)
        p[m] = p.get(m, 0) + 1
    return tuple(sorted(p.items()))


def words(n, r):
    """All words with n letters D or E and r letters A."""
    for grey in combinations(range(n + r), r):
        for c in product("DE", repeat=n):
            c = iter(c)
            yield "".join("A" if i in grey else next(c) for i in range(n + r))


def weight(word, al, be, ga, de, q, mod=None):
    """The value of p(word): exact numbers, or residues if mod is given."""
    if mod:
        return sum(c * pow(al, i, mod) * pow(be, j, mod) * pow(ga, k, mod) * pow(de, l, mod) * pow(q, e, mod)
                   for (i, j, k, l, e), c in polynomial(word)) % mod
    return sum(c * al**i * be**j * ga**k * de**l * q**e for (i, j, k, l, e), c in polynomial(word))


def total(n, r, al, be, ga, de, q, xi=1, mod=None):
    s = sum(weight(w, al, be, ga, de, q, mod) * xi**w.count("D") for w in words(n, r))
    return s % mod if mod else s
