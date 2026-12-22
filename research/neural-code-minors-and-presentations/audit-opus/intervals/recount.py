#!/usr/bin/env python3
"""Referee recount, written from the dissertation's definitions (1.3.1, 1.3.3, 3.1.1,
3.2.1/3.2.3, 4.1.1, 4.3.1, 4.5.13). Imports nothing from the author's folder.

A code here is a literal set of codewords, each a frozenset of neurons, containing the
empty word. The two endpoint codes are typed in from the text of the page.
Trunks are found by running through every nonempty set of neurons. Morphisms are
tested literally: the preimage of EVERY proper trunk must be a proper trunk.
No word count, row relabelling, closure or 'empty word goes to empty word' shortcut."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict

E = frozenset()

def powerset(xs):
    xs = list(xs)
    for r in range(len(xs) + 1):
        yield from map(frozenset, combinations(xs, r))

def code_from_supports(supports, rows, blank):
    return frozenset([frozenset(s for s in supports if r in s) for r in rows]
                     + ([E] if blank else []))

def proper_trunks(C):
    """all trunks other than C itself, INCLUDING the empty one (Def 1.3.3)"""
    neurons = frozenset().union(*C)
    T = {frozenset()}
    for sigma in powerset(neurons):
        if sigma:
            T.add(frozenset(c for c in C if sigma <= c))
    T.discard(C)
    return frozenset(T)

def rank(C):
    return len(proper_trunks(C) - {frozenset()})

def is_morphism(f, C, TC, TD):
    return all(frozenset(c for c in C if f[c] in T) in TC for T in TD)

def surjective_morphism(C, D):
    """literal search over all functions C -> D; returns how many work"""
    C1, D1 = list(C), list(D)
    if len(C1) < len(D1):
        return 0
    TC, TD, n = proper_trunks(C), proper_trunks(D), 0
    for values in product(D1, repeat=len(C1)):
        if len(set(values)) == len(D1) and is_morphism(dict(zip(C1, values)), C, TC, TD):
            n += 1
    return n

def isomorphic(C, D):
    if len(C) != len(D) or rank(C) != rank(D):
        return False
    C1, TC, TD = list(C), proper_trunks(C), proper_trunks(D)
    for values in permutations(D):
        f = dict(zip(C1, values)); g = dict(zip(values, C1))
        if is_morphism(f, C, TC, TD) and is_morphism(g, D, TD, TC):
            return True
    return False

def all_minors(C):
    """Every minor is the image under the morphism determined by a collection of proper
    trunks (Theorem 3.2.3); repeated trunks only repeat neurons, which is an isomorphism."""
    T = list(proper_trunks(C) - {frozenset()})
    classes = defaultdict(list)
    for pick in powerset(range(len(T))):
        D = frozenset(frozenset(j for j in pick if c in T[j]) for c in C)
        key = (len(D), rank(D), tuple(sorted(len(t) for t in proper_trunks(D))))
        if not any(isomorphic(D, X) for X in classes[key]):
            classes[key].append(D)
    return [D for v in classes.values() for D in v]

def show(D):
    return "{" + ", ".join(sorted("".join(map(str, sorted(w))) or "0" for w in D)) + "}"

if __name__ == "__main__":
    fs = lambda s: frozenset(s)
    LOW = [fs(x) for x in ("b", "ab", "d", "be", "bce")]
    UP = LOW + [fs(x) for x in ("a", "c", "ac", "acd")]
    L, U = (code_from_supports(S, "abcde", True) for S in (LOW, UP))
    print("words", len(L), len(U), " ranks", rank(L), rank(U))
    M = all_minors(U)
    print("minor classes of the upper code:", len(M))
    print("  by word count", sorted(Counter(map(len, M)).items()))
    print("  whole downset by rank", sorted(Counter(map(rank, M)).items()))
    I = [(D, n) for D in M if (n := surjective_morphism(D, L))]
    print("interval by rank ", sorted(Counter(rank(D) for D, _ in I).items()))
    print("interval by word count", Counter(len(D) for D, _ in I))
    print("numbers of surjective morphisms down to the lower code", [n for _, n in I])
    print("surjective morphisms upper -> lower, literal search over 6^6:",
          surjective_morphism(U, L))
    # order inside the interval
    R = sorted(I, key=lambda z: rank(z[0]))
    print("cover pairs", sum(1 for x, _ in R for y, _ in R
          if rank(y) == rank(x) + 1 and surjective_morphism(y, x)))

    # An earlier draft said: 'The lower triple and its two incident pairs force a unique placement'
    def placements(fam):
        out = []
        for p in permutations("abcde"):
            m = dict(zip("abcde", p))
            if {frozenset(m[x] for x in s) for s in fam} <= set(UP):
                out.append("".join(p))
        return out
    print("placements of the full lower family:", placements(LOW))
    print("placements of bce, be, ab only     :", placements([fs("bce"), fs("be"), fs("ab")]))
    print("placements without the singleton d :", placements([fs("bce"), fs("be"), fs("ab"), fs("b")]))
    print("placements of bce, be, ab, d       :", placements([fs("bce"), fs("be"), fs("ab"), fs("d")]))
