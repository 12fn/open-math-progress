#!/usr/bin/env python3
"""Verify the interval of six-word codes directly from incidence tables, using only Python 3."""
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

CERT = Path(__file__).with_name("certificate.json")
ROWS = tuple(range(5))
LOWER = [1, 2, 6, 10, 26]
UPPER = [1, 2, 3, 4, 5, 8, 13, 18, 22]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def subsets(items):
    for size in range(len(items) + 1):
        for part in combinations(items, size):
            yield frozenset(part)


def decode(mask):
    require(type(mask) is int and 0 < mask < 32, "invalid trunk")
    return frozenset(i for i in ROWS if mask // (2**i) % 2)


def family(values):
    require(type(values) is list, "expected list")
    out = frozenset(map(decode, values))
    require(len(out) == len(values), "repeated trunk")
    return out


def rename(T, p):
    return frozenset(frozenset(p[x] for x in s) for s in T)


def incidence(T):
    # Neurons are named by their supports. Enumerate designations, including
    # multi-neuron ones, so the rank check does not assume meet closure.
    words = [frozenset(s for s in T if x in s) for x in ROWS] + [frozenset()]
    require(len(set(words)) == 6, "rows do not give six distinct words")
    trunks = set()
    for designation in subsets(T):
        if designation:
            support = frozenset(i for i, w in enumerate(words) if designation <= w)
            if support:
                trunks.add(support)
    return frozenset(trunks)


def check(c):
    require(type(c) is dict and set(c) == {"lower", "upper", "lower_to_upper",
            "base", "additions", "profile"}, "certificate fields")
    require(c["lower"] == LOWER and c["upper"] == UPPER, "endpoint mismatch")
    L, U, B = (family(c[key]) for key in ("lower", "upper", "base"))
    require(incidence(L) == L and incidence(U) == U, "endpoint rank")
    P = list(permutations(ROWS))
    embeddings = [(p, rename(L, p)) for p in P if rename(L, p) <= U]
    perm = c["lower_to_upper"]
    require(type(perm) is list and all(type(x) is int for x in perm)
            and embeddings == [(tuple(perm), B)], "lower embedding")
    require([p for p in P if rename(B, p) <= U] == [ROWS], "rigidity")
    # No covers or dependency rules. Inspect every subset of the upper trunks.
    actual = set()
    for T in subsets(U):
        if any(image <= T for _, image in embeddings) and incidence(T) == T:
            actual.add(T)
    require(type(c["additions"]) is list, "additions list")
    claimed = [family(a) for a in c["additions"]]
    require(len(claimed) == len(actual) and set(claimed) == {T - B for T in actual},
            "wrong list of subfamilies")
    # Cross-check the four dependencies in the hand proof, independently of
    # certificate order. Also test the two invariants mentioned in the notes.
    optional = U - B
    small = frozenset(s for s in optional if len(s) == 1)
    require(len(small) == len(optional-small) == 2, "optional levels")
    ideals = {B | D for D in subsets(optional) if D <= small or small <= D}
    require(ideals == actual, "order ideal description")
    six = [T for T in actual if len(T) == 6]
    degrees = {tuple(sorted(sum(i in s for s in T) for i in ROWS)) for T in six}
    require(len(degrees) == 1, "degree comparison")
    inside = {sum(len(s) == 1 and s <= t for s in T) for T in six for t in T if len(t) == 3}
    require(inside == {1, 2}, "singletons in triple")
    # Quotient explicitly, even though rigidity already guarantees distinctness.
    classes = {min(tuple(sorted(sum(2**i for i in t) for t in rename(T, p)))
                   for p in P) for T in actual}
    require(len(classes) == len(actual), "isomorphic entries")
    profile = [sum(len(rep) == r for rep in classes) for r in range(len(L), len(U)+1)]
    require(type(c["profile"]) is list and all(type(x) is int for x in c["profile"])
            and c["profile"] == profile == [1, 2, 1, 2, 1], "rank counts")
    require(profile[1] > profile[2] < profile[3], "no strict valley")
    return profile


if __name__ == "__main__":
    try:
        data = json.loads((Path(sys.argv[1]) if len(sys.argv) > 1 else CERT).read_text())
        print("Verified ranks 5 through 9:", check(data))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        sys.exit(f"Rejected: {exc}")
