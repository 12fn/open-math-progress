"""Tests for the paper: the diameter of the lifted TASEP. Tests, not proofs. Standard library only."""
import random
import sys
from collections import Counter
from itertools import combinations

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
import tasep as T


def formula(N, L):
    return N * (L - N) + 2 * N - 3


def states(N, L):
    for x in combinations(range(L), N):
        for a in range(N):
            yield x, a


def starts(N, L):
    """One start for each class of states under translation: the pointer is at site 0."""
    for rest in combinations(range(1, L), N - 1):
        yield (0,) + rest


# 1. breadth-first search from the definition
def search(N, L):
    """Diameter, number of extremal pairs up to translation, and whether the extremal pair is (A, B)."""
    best, pairs = -1, []
    for x in starts(N, L):
        dist = T.distances((frozenset(x), 0), L)
        assert len(dist) == sum(1 for _ in states(N, L)), "not connected"
        top = max(dist.values())
        if top > best:
            best, pairs = top, []
        if top == best:
            pairs += [(x, s) for s, v in dist.items() if v == top]
    good = all(T.is_AB(x, 0, tuple(sorted(s[0])), sorted(s[0]).index(s[1]), L) for x, s in pairs)
    return best, len(pairs), good


def test_search(top):
    for N in range(1, top):
        row = []
        for L in range(N + 1, top + 1):
            d, k, good = search(N, L)
            if N == 1:
                assert d == L - 1
            elif N == 2:
                assert d == formula(N, L) and k == (3 if L == 3 else 4)
            else:
                assert d == formula(N, L) and k == 1 and good
            row.append(f"{d}" if N >= 3 else f"{d} ({k})")
        print(f"  N = {N:2d}, L = {N + 1}..{top}: " + " ".join(row))


# 2. the paths of the proof, executed step by step
def test_pair(x, a, y, b, L, cases):
    word, case = T.connect(x, a, y, b, L)
    s = (frozenset(v % L for v in x), x[a] % L)
    for letter in word:
        s = T.step(s, letter, L)
    assert s == (frozenset(v % L for v in y), y[b] % L), "wrong end"
    F = formula(len(x), L)
    if T.is_AB(x, a, y, b, L):
        assert len(word) == F, "the path from A to B has the wrong length"
    else:
        assert len(word) < F, ("path too long", x, a, y, b, L, case, len(word), F)
    cases[case] += 1
    return F - len(word)


def test_paths(sizes):
    cases = Counter()
    for N, top in sizes:
        for L in range(N + 1, top + 1):
            for x in starts(N, L):
                for y, b in states(N, L):
                    test_pair(x, 0, y, b, L, cases)
    return cases


def packed(rng, N, L):
    """A configuration of a few packed groups."""
    k = rng.randint(1, min(4, N))
    cut = [0] + sorted(rng.sample(range(1, N), k - 1)) + [N]
    gaps = [0] * k
    for _ in range(L - N):
        gaps[rng.randrange(k) if rng.random() < .5 else 0] += 1
    pos, out = rng.randrange(L), []
    for i in range(k):
        out += [(pos + j) % L for j in range(cut[i + 1] - cut[i])]
        pos += cut[i + 1] - cut[i] + gaps[i]
    return tuple(sorted(out))


def close(rng, x, L):
    """Some particles of x moved forward a little."""
    y = list(x)
    for _ in range(rng.randint(0, 3 * len(x))):
        i = rng.randrange(len(y))
        if (y[i] + 1) % L not in y:
            y[i] = (y[i] + 1) % L
    return tuple(sorted(y))


def test_random(seed, count, top):
    rng, cases, slack = random.Random(seed), Counter(), Counter()
    for _ in range(count):
        N, H = rng.randint(3, top), rng.randint(1, top)
        L = N + H
        shape = lambda: tuple(sorted(rng.sample(range(L), N))) if rng.random() < .4 else packed(rng, N, L)
        x = shape()
        y = shape() if rng.random() < .5 else close(rng, x, L)
        slack[min(test_pair(x, rng.randrange(N), y, rng.randrange(N), L, cases), 3)] += 1
    return cases, slack


# 3. time reversal: d(X, Y) = d(Theta Y, Theta X), Theta = first part of a step, then the reflection x -> -x
def theta(s, L):
    sites, p = T.step(s, "F", L)
    return frozenset(-v % L for v in sites), -p % L


def test_reversal(top, theta):
    for L in range(3, top + 1):
        for N in range(2, L):
            all_states = [(frozenset(x), x[a]) for x, a in states(N, L)]
            dist = {s: T.distances(s, L) for s in all_states}
            for s in all_states:
                assert theta(theta(s, L), L) == s
                assert all(v == dist[theta(t, L)][theta(s, L)] for t, v in dist[s].items()), "not symmetric"


# 4. planted errors
def caught(name, f):
    try:
        f()
    except (AssertionError, T.PlanError):
        print(f"  caught: {name}")
        return
    print(f"NOT CAUGHT: {name}")
    sys.exit(1)


def planted():
    def value(shift):
        def run():
            assert search(4, 7)[0] == formula(4, 7) + shift
        return run
    caught("diameter one larger", value(1))
    caught("diameter one smaller", value(-1))

    def swapped(name, new, f):
        old = getattr(T, name)
        def run():
            setattr(T, name, new)
            try:
                f()
            finally:
                setattr(T, name, old)
        return run
    small = lambda: test_paths([(3, 7), (4, 7)])

    def slow(s, letter, L):                                  # pullback also when it should be forward, at the front of a group
        q = (s[1] + 1) % L
        return true_step(s, "B" if q not in s[0] and (q + 1) % L in s[0] else letter, L)
    true_step = T.step
    caught("wrong rule for the pointer", swapped("step", slow, small))
    caught("Block Lemma without cuts", swapped("CUTS", False, lambda: test_random(5, 3000, 9)))

    def short_turn(w, y, i, c):                              # forgets that labels up to c must stay behind
        w.move(i, y(i) + 1, True)
        for o in range(i - 1, i - w.N, -1):
            w.move(o, y(o + 1), True)
        w.move(i, y(i + 1))
        for o in range(i, c):
            w.hand(o)
            w.move(o + 1, y(o + 2))
    caught("Turn Lemma without waiting labels", swapped("turn", short_turn, small))
    caught("(A, B) not recognised as the exception", swapped("is_AB", lambda *args: False, small))
    caught("time reversal without the first part of the step", lambda: test_reversal(5, lambda s, L: (frozenset(-v % L for v in s[0]), -s[1] % L)))
    caught("another pair taken for (A, B)", swapped("is_AB", lambda x, a, y, b, L: y[b] == x[a] and a == b, small))


if __name__ == "__main__":
    print("1. Breadth-first search. Diameter for each N and L, for N < 3 with the number of extremal pairs up to translation:")
    test_search(11)
    print("   For N >= 3 always N(L-N)+2N-3, and only the pair (A, B). For N = 1: L-1. For N = 2: the formula, 3 or 4 pairs.")
    print("2. The paths of the proof, step by step. Shorter than the formula for all pairs but (A, B), equal for (A, B).")
    c = test_paths([(3, 11), (4, 10), (5, 9), (6, 9), (7, 9)])
    print("  all pairs with N = 3, L <= 11; N = 4, L <= 10; N = 5, 6, 7, L <= 9:", sum(c.values()), "pairs")
    print("  cases:", ", ".join(f"{k}: {v}" for k, v in sorted(c.items())))
    r, slack = test_random(1, 40000, 16)
    print("  random pairs, N <= 16, L - N <= 16:", sum(r.values()))
    print("  cases:", ", ".join(f"{k}: {v}" for k, v in sorted(r.items())))
    print("  formula minus length of the path:", ", ".join(f"{k if k < 3 else '3 or more'}: {v}" for k, v in sorted(slack.items())))
    test_reversal(7, theta)
    print("3. Time reversal: d(X, Y) = d(Theta Y, Theta X) for all pairs, 2 <= N < L <= 7.")
    print("4. Planted errors:")
    planted()
    print("ALL TESTS PASS")
