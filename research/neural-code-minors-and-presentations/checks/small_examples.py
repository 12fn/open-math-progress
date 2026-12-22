"""Second check of the statements on small intervals in extensions.md. Standard library only.

Conventions of Jeffs's dissertation. A code with n nonempty words is stored as a frozenset of
trunks, each trunk a set of rows 0..n-1. The minors of a code are the subfamilies of its trunks
that are closed under nonempty intersections; rows that no longer differ are merged and rows in
no trunk become the empty word (proof in extensions.md)."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations


def trunks_of(words):
    """Literal code, e.g. '13 23 123', the empty word understood. Runs through every
    nonempty set of neurons, as in the definition."""
    words = [frozenset(w) for w in words.split()]
    neurons = sorted(frozenset().union(*words))
    out = set()
    for k in range(1, len(neurons) + 1):
        for s in combinations(neurons, k):
            out.add(frozenset(i for i, w in enumerate(words) if w >= set(s)))
    return len(words), frozenset(out - {frozenset()})


@lru_cache(None)
def reduce(n, family):
    """merge equal rows, drop uncovered ones, choose the least relabelling"""
    rows = {frozenset(t for t in family if x in t) for x in range(n)} - {frozenset()}
    rows = sorted(rows, key=lambda r: sorted(map(sorted, r)))
    index = [[i for i, r in enumerate(rows) if t in r] for t in family]
    best = min(tuple(sorted(sum(1 << p[i] for i in t) for t in index))
               for p in permutations(range(len(rows))))
    return len(rows), best


def decode(code):
    n, masks = code
    return n, frozenset(frozenset(i for i in range(n) if m >> i & 1) for m in masks)


@lru_cache(None)
def minors(code):
    """all isomorphism classes of minors, as reduced codes"""
    n, fam = decode(code)
    fam = sorted(fam, key=lambda t: (len(t), sorted(t)))
    out = set()

    def go(i, chosen):                       # small trunks first, so meets come before
        if i == len(fam):
            out.add(reduce(n, frozenset(chosen)))
            return
        go(i + 1, chosen)
        t = fam[i]
        if all(not (t & s) or (t & s) in chosen for s in chosen):
            go(i + 1, chosen | {t})

    go(0, frozenset())
    return frozenset(out)


def counts(low, top):
    c = Counter(len(d[1]) for d in minors(top) if low in minors(d))
    return [c[r] for r in range(len(low[1]), len(top[1]) + 1)]


def unimodal(c):
    i = 0
    while i + 1 < len(c) and c[i] <= c[i + 1]:
        i += 1
    while i + 1 < len(c) and c[i] >= c[i + 1]:
        i += 1
    return i == len(c) - 1


def explicit():
    empty = (0, ())
    one = reduce(*trunks_of("13 23 123"))
    print("one block:", counts(empty, one))
    assert counts(empty, one) == [1, 1, 1, 2, 1]
    two = reduce(*trunks_of("13 23 123 46 56 456"))
    print("all minors of the two-block code:", counts(empty, two))
    assert counts(empty, two) == [1, 1, 2, 3, 4, 3, 4, 2, 1]
    low, top = (reduce(*trunks_of(w)) for w in ("1 2 3 123", "2 3 4 124 125 345"))
    print("ranks", len(low[1]), "to", len(top[1]), "seven-word top:", counts(low, top))
    assert (len(low[1]), len(top[1]), counts(low, top)) == (4, 8, [1, 2, 1, 2, 1])
    S = lambda s: frozenset(frozenset("abcde".index(c) for c in t) for t in s.split())
    low, top = reduce(5, S("b ab d be bce")), reduce(5, S("b ab d be bce a c ac acd"))
    print("ranks", len(low[1]), "to", len(top[1]), "six-word top:", counts(low, top))
    assert (len(low[1]), len(top[1]), counts(low, top)) == (5, 9, [1, 2, 1, 2, 1])


def printed():
    """the seven codes printed in README.md: ranks, no two isomorphic, exactly one interval"""
    table = {5: ["1 3 5 23 123"], 6: ["14 3 5 23 123", "1 34 5 23 123"], 7: ["14 36 5 23 123"],
             8: ["16 36 5 23 123", "14 34 45 23 123"], 9: ["146 346 45 23 123"]}
    codes = {r: {reduce(*trunks_of(w)) for w in row} for r, row in table.items()}
    assert all(len(c[1]) == r for r in codes for c in codes[r])
    assert [len(codes[r]) for r in range(5, 10)] == [1, 2, 1, 2, 1]
    (low,), (top,) = codes[5], codes[9]
    assert set().union(*codes.values()) == {d for d in minors(top) if low in minors(d)}
    small = {reduce(*trunks_of(w)) for w in ("1", "1 12", "1 2", "12 1 3")}
    low, top = reduce(*trunks_of("1")), reduce(*trunks_of("12 1 3"))
    assert small == {d for d in minors(top) if low in minors(d)} and counts(low, top) == [1, 2, 1]
    print("the codes printed in README.md: both intervals are complete")


def few_words():
    """every code with at most four nonempty words, and every interval below it"""
    codes = {(0, ())}
    for n in range(1, 5):
        sets = [frozenset(s) for k in range(1, n + 1) for s in combinations(range(n), k)]

        def go(i, chosen):
            if i == len(sets):
                c = reduce(n, frozenset(chosen))
                if c[0] == n:
                    codes.add(c)
                return
            go(i + 1, chosen)
            t = sets[i]
            if all(not (t & s) or (t & s) in chosen for s in chosen):
                go(i + 1, chosen | {t})

        go(0, frozenset())
    tested = 0
    for top in codes:
        assert minors(top) <= codes
        for low in minors(top):
            tested += 1
            assert unimodal(counts(low, top))
    print("at most five words:", len(codes), "codes,", tested, "intervals, all unimodal")


if __name__ == "__main__":
    explicit()
    printed()
    few_words()
