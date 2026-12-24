"""Theorem 2 (Z/d + Z/d): exact identities between integer polynomials in s for the four families of chord diagrams.
Standard library only. A polynomial is a tuple of integer coefficients, constant term first."""
import os
import sys
from itertools import combinations, permutations

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from critgroups import connected, interlace, plus_one, smith  # noqa: E402

# name, word, multiplicities of a, b, c, ..., d, smallest s
FAMILIES = [
    ("d = 4s", "abcadcebfedf", ((1,), (1,), (-1, 2), (1,), (1,), (-1, 2)), (0, 4), 1),
    ("d = 4s+1", "abcadcedfebf", ((-1, 1), (2,), (2,), (2,), (-1, 1), (2,)), (1, 4), 2),
    ("d = 4s+2", "abcdabcd", ((1,), (0, 2), (1,), (1, 4)), (2, 4), 1),
    ("d = 4s+3", "abcadcedfebf", ((1,), (2,), (0, 2), (1,), (2,), (0, 1)), (3, 4), 1),
]


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q):
    n = max(len(p), len(q))
    return trim((p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n))


def mul(p, q):
    out = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def pdet(M):
    total = ()
    for perm in permutations(range(len(M))):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(len(perm)) for j in range(i + 1, len(perm)))
        term = (sign,)
        for i, j in enumerate(perm):
            term = mul(term, M[i][j])
            if not term:
                break
        total = add(total, term)
    return total


def divisible(p, d):
    """p = d * q with an integral polynomial q?"""
    p = list(p)
    while len(p) >= len(d):
        if p[-1] % d[-1]:
            return False
        q, k = p[-1] // d[-1], len(p) - len(d)
        p = [x - (q * d[i - k] if i >= k else 0) for i, x in enumerate(p)][:-1]
    return not any(p)


def value(p, s):
    return sum(c * s ** i for i, c in enumerate(p))


def matrix(word, mult):
    """I + A D with D the diagonal matrix of the multiplicities."""
    A = interlace(word)
    return [[add((int(i == j),), mul((A[i][j],), mult[j])) for j in range(len(A))] for i in range(len(A))]


def verify(word, mult, d, start):
    """All statements of the proof. Returns (ok, small (k-2)-minors used)."""
    M, k = matrix(word, mult), len(mult)
    if not connected(interlace(word)) or min(value(m, start) for m in mult) < 1 or min(m[-1] for m in mult) < 1:
        return False, []
    if pdet(M) != mul(d, d):
        return False, []
    sub = {n: [(R, C) for R in combinations(range(k), n) for C in combinations(range(k), n)] for n in (k - 1, k - 2)}
    if not all(divisible(pdet([[M[i][j] for j in C] for i in R]), d) for R, C in sub[k - 1]):
        return False, []
    linear = {}
    for R, C in sub[k - 2]:
        p = pdet([[M[i][j] for j in C] for i in R])
        if p in ((1,), (-1,)):
            return True, [(R, C, p)]
        if 0 < len(p) <= 2:
            linear.setdefault(p, (R, C, p))
    for p, q in combinations(sorted(linear), 2):         # integers x, y with x p + y q = 1
        for x in range(-6, 7):
            for y in range(-6, 7):
                if add(mul((x,), p), mul((y,), q)) == (1,):
                    return True, [linear[p], linear[q], (x, y)]
                if add(mul((x,), p), mul((0, y), q)) == (1,) or add(mul((x, x), p), mul((y,), q)) == (1,):
                    return True, [linear[p], linear[q], "combination with a factor s"]
    return False, []


def expand(word, mult):
    """The chord diagram in which chord number i is replaced by mult[i] parallel chords."""
    names, seen, out = list(dict.fromkeys(word)), set(), []
    for c in word:
        block = [(c, i) for i in range(mult[names.index(c)])]
        out += block[::-1] if c in seen else block
        seen.add(c)
    return out


def run():
    ok = True
    for name, word, mult, d, start in FAMILIES:
        good, used = verify(word, mult, d, start)
        for s in range(start, start + 3):
            m = [value(p, s) for p in mult]
            A = interlace(expand(word, m))
            good &= connected(A) and smith(plus_one(A)) == (value(d, s),) * 2
        ok &= good
        print(f"  {name}: {word}, identities and three examples {'hold' if good else 'FAIL'}; minors used: {used}")
    bad = FAMILIES[2]
    planted, _ = verify(bad[1], ((1,), (0, 2), (1,), (2, 4)), bad[3], bad[4])
    print("  planted error (one multiplicity 4s+2 instead of 4s+1) caught:", not planted)
    return ok and not planted


if __name__ == "__main__":
    print("ok" if run() else "FAIL")
