"""Second check of the part of extensions.md on lifts in the dissertation's conventions.
Standard library only.

Every code contains the empty word, and proper trunks pull back to proper trunks. So each output
neuron of a morphism out of a simplicial complex is never present, or tests a NONEMPTY face.
Usage: strict_lifts.py [N]   (criterion for all codes with at most N words, default 7)"""
import sys
from itertools import combinations, permutations, product


def subsets(xs):
    xs = list(xs)
    for k in range(len(xs) + 1):
        for s in combinations(xs, k):
            yield frozenset(s)


def proper_trunks(code):
    """literal: every nonempty set of neurons, and the empty trunk"""
    ground = frozenset().union(*code)
    return {frozenset(c for c in code if s <= c) for s in subsets(ground) if s} | {frozenset()}


def is_morphism(f, source, target):
    S = proper_trunks(source)
    return all(frozenset(x for x in source if f[x] in T) in S for T in proper_trunks(target))


def patterns(code):
    """nonempty patterns omitting the empty word: sets p of words such that every down-set
    of a word minus p is again the down-set of a word"""
    code = sorted(code, key=lambda c: (len(c), sorted(c)))
    down = {c: frozenset(x for x in code if x <= c) for c in code}
    principal = set(down.values())
    return [p for p in subsets(c for c in code if c)
            if p and all(d - p in principal for d in down.values())]


def separates(family, code):
    return all(any(x in p and y not in p for p in family)
               for x in code for y in code if not x <= y)


def universal(code):
    P = patterns(code)
    return P, [q for q in P if not separates([p for p in P if not q <= p], code)]


def criterion(code):
    P, Q = universal(code)
    return all(frozenset().union(*[q for q in Q if q <= p]) == p for p in P)


def W(text):
    return [frozenset()] + [frozenset(w) for w in text.split()]


def example():
    code = W("1 2 3 4 5 123 145")
    assert all(a & b in code for a in code for b in code)
    faces = {s for t in ("pqr", "pqs") for s in subsets(t)}
    lists = []
    for tests in (("pq", "pr", "qr", "ps", "qs"), ("pq", "pr", "qr", "qs", "ps")):
        g = {t: frozenset(str(i + 1) for i, a in enumerate(tests) if set(a) <= t) for t in faces}
        assert set(g.values()) == set(code) and is_morphism(g, faces, code)
        least = {x: frozenset.intersection(*[t for t in faces if x <= g[t]]) for x in code}
        lists.append([frozenset(x for x in code if v in least[x]) for v in "pqrs"])
    good = [p for p in patterns(code) if frozenset("1") in p and frozenset("2") not in p]
    assert good and separates(patterns(code), code)
    for p in good:
        assert not all(any(p <= q for q in ps) for ps in lists)
    print("8-word code: two presentations checked,", len(good),
          "candidate patterns, none fits both. No weakly terminal presentation.")
    assert not criterion(code)


# ---- the construction, tested on every presentation from complexes with at most 4 vertices ----
def complexes(n):
    big = [s for s in subsets(range(n)) if len(s) > 1]
    seen = set()

    def go(i, cur):
        if i == len(big):
            f = frozenset(cur)
            if f not in seen:
                for p in permutations(range(n)):
                    seen.add(frozenset(frozenset(p[x] for x in s) for s in f))
                yield f
            return
        yield from go(i + 1, cur)
        if all(big[i] - {x} in cur for x in big[i]):
            yield from go(i + 1, cur | {big[i]})

    yield from go(0, {frozenset()} | {frozenset([x]) for x in range(n)})


def construct(code, Q):
    """the complex K_Q and the map F_Q"""
    E = {x: frozenset(q for q in Q if x in q) for x in code}
    F = {}
    for S in subsets(Q):
        D = [x for x in code if E[x] <= S]
        bound = [c for c in code if all(x <= c for x in D)]
        if bound:
            top = [x for x in D if all(y <= x for y in D)]
            assert len(top) == 1
            F[S] = top[0]
    return F


def lifts():
    done, made = 0, {}
    for n in range(1, 5):
        for X in complexes(n):
            tests = [None] + sorted((s for s in X if s), key=sorted)
            for ts in product(tests, repeat=3):
                g = {t: frozenset(i for i, a in enumerate(ts) if a is not None and a <= t)
                     for t in X}
                code = frozenset(g.values())
                if code not in made:
                    assert all(a & b in code for a in code for b in code) and criterion(code)
                    Q = universal(code)[1]
                    F = construct(code, Q)
                    assert set(F.values()) == code and is_morphism(F, set(F), code)
                    made[code] = Q, F
                Q, F = made[code]
                least = {x: frozenset.intersection(*[t for t in X if x <= g[t]]) for x in code}
                ps = {v: frozenset(x for x in code if v in least[x]) for v in range(n)}
                test = {q: frozenset(v for v in ps if q <= ps[v]) for q in Q}
                assert all(test.values())                 # nonempty, as the rule demands
                for t in X:
                    assert F[frozenset(q for q in Q if test[q] <= t)] == g[t]
                done += 1
    print("lift found for all", done, "presentations onto", len(made), "codes")


# ---- all intersection-complete codes with at most N words, as meet-semilattices ----
def canonical(up):
    """up[x] = set of elements >= x. Colour refinement, then branching."""
    n = len(up)
    down = [frozenset(y for y in range(n) if x in up[y]) for x in range(n)]

    def refine(col):
        while True:
            key = [(col[x], sorted(col[y] for y in up[x]), sorted(col[y] for y in down[x]))
                   for x in range(n)]
            order = sorted(key)
            new = [order.index(k) for k in key]
            if new == col:
                return col
            col = new

    def go(col):
        col = refine(col)
        cells = [[x for x in range(n) if col[x] == c] for c in sorted(set(col))]
        cell = next((c for c in cells if len(c) > 1), None)
        if cell is None:
            return tuple(sum(1 << col[y] for y in up[x]) for c in cells for x in c)
        a = cell[0]
        same = all(up[x] - {x} == up[a] - {a} and down[x] - {x} == down[a] - {a} for x in cell)
        return min(go([2 * c + (x == y) for y, c in enumerate(col)])
                   for x in (cell[:1] if same else cell))

    return go([0] * n)


def codes_by_size(N):
    """insert an atom under an up-set U such that nonzero meets of members of U stay in U"""
    level = [[frozenset([0])]]
    yield level
    for n in range(1, N):
        seen, new = set(), []
        for up in level:
            def meet(x, y):
                return min((z for z in range(n) if x in up[z] and y in up[z]),
                           key=lambda z: len(up[z]))
            for U in subsets(range(1, n)):
                if any(up[x] - U for x in U) or \
                        any(meet(x, y) and meet(x, y) not in U for x, y in combinations(U, 2)):
                    continue
                grown = [up[0] | {n}] + up[1:] + [U | {n}]
                key = canonical(grown)
                if key not in seen:
                    seen.add(key)
                    new.append(grown)
        level = new
        yield level


def word_code(up):
    """a code with this inclusion order: word x is the set of nonzero elements below x"""
    n = len(up)
    return [frozenset(y for y in range(1, n) if x in up[y]) for x in range(n)]


def table(N):
    expected = [1, 1, 2, 5, 15, 53, 222, 1078]
    second = canonical_of(W("1 2 3 4 15 2346 1257"))
    first = canonical_of(W("1 2 3 4 5 123 145"))
    for n, level in enumerate(codes_by_size(N), 1):
        bad = [up for up in level if not criterion(word_code(up))]
        print(n, "words:", len(level), "codes,", len(bad), "without a weakly terminal presentation")
        assert len(level) == expected[n - 1]
        assert {canonical(up) for up in bad} == ({first, second} if n == 8 else set())


def canonical_of(code):
    code = sorted(code, key=len)
    return canonical([frozenset(j for j, d in enumerate(code) if c <= d) for c in code])


if __name__ == "__main__":
    example()
    lifts()
    table(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
