"""Standalone certificate verifier. Python 3.9+ standard library only."""
from itertools import combinations
from pathlib import Path
import sys

empty = frozenset()
v = frozenset({9})
marker = frozenset({10})


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def parse(s):
    require(s and all(c in "123456789" for c in s)
            and ''.join(sorted(set(s))) == s, f"invalid face {s!r}")
    return frozenset(map(int, s))


def subsets(s):
    for n in range(len(s)+1):
        yield from map(frozenset, combinations(s, n))


def generated(words):
    return {t for w in words for t in subsets(w)}


def link(X, a):
    require(a in X, "link of nonface")
    return {t-a for t in X if a <= t}


def replay(X, steps, goal=None):
    X = X.copy()
    for i, (a, b) in enumerate(steps, 1):
        require(a and a < b and len(b-a) == 1 and
                {s for s in X if a <= s} == {a, b}, f"illegal pair {i}: {a}, {b}")
        X.difference_update([a, b])
    if goal is not None:
        require(X == goal, "wrong endpoint")
        return
    require(empty in X and len(X) == 2 and max(map(len, X)) == 1, "wrong endpoint")


def cone(X, apex):
    require(apex in X and all(t | apex in X for t in X), "not a cone")
    replay(X, [(t, t | apex) for t in sorted(X, key=len, reverse=True)
               if t and not t & apex])


def reduced(C, ground):
    for i in ground:
        T = {s for s in C if i in s}
        require(T and all(T != {s for s in C if a <= s}
                          for a in subsets(ground-{i})), f"unreduced at {i}")


def onto(C, F, f):
    require({f(w) for w in C} == F, "wrong image")
    require(len(C) > len(F), "not a proper minor")
    for a in subsets(frozenset.union(*F)):
        require({w for w in C if a <= f(w)} == {w for w in C if a <= w},
                "trunk preimage")


def dup(s):
    return s | v if 1 in s else s


def delete(s):
    return s-v


def mark(C):
    return {empty} | {s | marker for s in C}


def verify(data):
    rows = [r.split() for r in data.splitlines()]
    require([r[:1] for r in rows] == [[k] for k in "D extra K L B".split()], "rows")
    d, e = [r[1:] for r in rows[:2]]
    require(d == "135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238".split()
            and e == ["1279", "1289", "1789"], "incorrect generators")
    D = generated(map(parse, d))
    K = D | generated(map(parse, e))
    L = link(K, v)
    require(L == generated(map(parse, ["127", "128", "178"])), "link 9")
    require({t for t in K if 9 not in t} == D, "deletion")
    require([len(X) for X in [D, K, L]] == [50, 64, 14], "counts")
    require([sum(len(t) == j for t in D) for j in range(4)] == [1,8,24,17], "f-vector")
    facets = {a for a in D if not any(a < b for b in D)}
    require(facets == set(map(parse, d)), "facets")
    for a in D-facets:
        require(sum(a < b for b in facets) >= 2, "free face in D")
    C, F = K-{empty, v}, D-{empty}
    H = {dup(w) for w in F}
    B = generated(H)
    require(B == D | {t | v for t in D if t | {1} in D}, "duplicate complex")
    base = generated(map(parse, ["27", "28", "78"]))
    outside = link(D, frozenset({1})) - base
    replay(B, [(q | v, q | v | {1}) for q in sorted(outside, key=len, reverse=True)], K)
    for X, row, end in zip([K, L, B], rows[2:], "684"):
        replay(X, [tuple(map(parse, pair.split('/'))) for pair in row[1:]],
               {empty, parse(end)})
    for m in [empty, marker]:
        g = mark if m else lambda c: c
        source, target, twin = map(g, [C, F, H])
        reduced(source, frozenset(range(1,10)) | m)
        reduced(target, frozenset(range(1,9)) | m)
        onto(source, target, delete)
        require({delete(w) for w in source} == g({delete(w) for w in C}), "commutation")
        require({dup(w) for w in target} == twin and all(dup(delete(w)) == w for w in twin)
                and all(delete(dup(w)) == w for w in target), "inverses")
        for a in subsets(frozenset.union(*twin)):
            b = delete(a) | ({1} if 9 in a else set())
            require(all((a <= dup(w)) == (b <= w) for w in target), "duplicate trunk")
            require(all((b <= delete(w)) == (b <= w) for w in twin), "inverse trunk")
        for code, X, expected in [(source, K, {empty: K, v: L}),
                                   (target, D, {empty: D}), (twin, B, {empty: B})]:
            Y = generated(code)
            require(Y == X | {a | m for a in X}, "generated complex")
            for a, Z in expected.items():
                require(a | m not in code and link(Y, a | m) == Z, "essential link")
            for a in Y-code:
                if m and not m <= a:
                    require(a, "empty word omitted")
                    cone(link(Y, a), m)
                elif a-m not in expected:
                    require(code == twin and (1 in a) != (9 in a), "unaccounted gap")
                    cone(link(Y, a), frozenset({1,9})-a)
        print("marked" if m else "original", "source, target, duplicate sizes",
              len(source), len(target), len(twin))
    print("PASS: K, link, duplicate pairs", *(len(row)-1 for row in rows[2:]),
          "| no free face in D")


if __name__ == "__main__":
    verify((Path(sys.argv[1]) if len(sys.argv)>1 else
            Path(__file__).with_name("certificate.txt")).read_text())
