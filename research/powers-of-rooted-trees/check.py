"""Exact tests for the page on powers of rooted trees. Standard library only.

A tree is the sorted tuple of its branches at the root; the one-vertex tree is ().
Every failed test stops the program with a non-zero exit code (no 'assert' is used).
"""
import sys
from functools import lru_cache
from itertools import combinations_with_replacement

ONE = ()


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


@lru_cache(None)
def size(t):
    return 1 + sum(size(b) for b in t)


def add(*trees):                                  # glue the roots
    return tuple(sorted(b for t in trees for b in t))


@lru_cache(None)
def mul(a, b):                                    # a copy of b at every vertex of a
    return tuple(sorted(b + tuple(mul(c, b) for c in a)))


def power(t, k):
    r = t
    for _ in range(k - 1):
        r = mul(r, t)
    return r


def all_trees(n_max):
    trees = {1: [ONE]}

    def forests(total, largest):
        if total == 0:
            yield ()
            return
        for s in range(min(total, largest), 0, -1):
            for copies in range(total // s, 0, -1):
                for some in combinations_with_replacement(trees[s], copies):
                    for rest in forests(total - copies * s, s - 1):
                        yield some + rest

    for n in range(2, n_max + 1):
        trees[n] = [tuple(sorted(f)) for f in forests(n - 1, n - 1)]
        need(len(set(trees[n])) == len(trees[n]) and all(size(t) == n for t in trees[n]), f"list of trees, n = {n}")
    return trees


def main():
    trees = all_trees(10)
    count = {n: len(trees[n]) for n in trees}
    need([count[n] for n in range(1, 11)] == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719], "numbers of trees")
    print("rooted trees with 1 to 10 vertices:", *count.values())

    small = [t for n in range(1, 5) for t in trees[n]]
    need(all(mul(mul(a, b), c) == mul(a, mul(b, c)) for a in small for b in small for c in small), "associative")

    # Lemmas 1 and 2, all products with at most 10 vertices
    pairs = 0
    for n in range(2, 11):
        found = {}
        for d in range(1, n + 1):
            if n % d == 0:
                for p in trees[n // d]:
                    for x in trees[d]:
                        found.setdefault(mul(p, x), []).append((p, x))
        for ways in found.values():
            for p, x in ways:
                for q, z in ways:
                    if size(x) <= size(z):
                        pairs += 1
                        need(x != z or p == q, "Lemma 2")
                        need(size(z) % size(x) == 0 and any(mul(w, x) == z for w in trees[size(z) // size(x)]), "Lemma 1")
    print(f"Lemmas 1 and 2: {pairs} pairs of factorisations P.X = Q.Z with at most 10 vertices, no failure")

    # number of mult-prime trees: brute force against the recursion
    prime = {}
    for n in range(2, 11):
        composite = {mul(a, b) for d in range(2, n) if n % d == 0 for a in trees[d] for b in trees[n // d]}
        prime[n] = count[n] - len(composite)
        need(count[n] == sum(count[n // d] * prime[d] for d in range(2, n + 1) if n % d == 0), "recursion for prime trees")
    print("mult-prime trees with 2 to 10 vertices:", *prime.values(), "(the recursion agrees)")

    # Luccio's sizes: squares, X^2 + Y^2 = Z^2
    for a, b, c in ((4, 7, 8), (5, 5, 7)):
        need(a * a + b * b - 1 == c * c, "size condition")
        squares = {power(z, 2) for z in trees[c]}
        hits = sum(add(power(x, 2), power(y, 2)) in squares for x in trees[a] for y in trees[b])
        need(hits == 0, f"sizes {(a, b, c)}")
        print(f"X^2 + Y^2 = Z^2 with {a}, {b}, {c} vertices: {count[a] * count[b]} pairs (X, Y), {hits} solutions")

    # sums of two or three nontrivial powers, all exponents >= 2
    limit, powers = 130, {}
    for n in range(2, 11):
        k = 2
        while n ** k <= limit:
            powers.setdefault(n ** k, set()).update(power(t, k) for t in trees[n])
            k += 1
    for terms in (2, 3):
        tested = 0
        for sizes in combinations_with_replacement(sorted(powers), terms):
            total = sum(sizes) - terms + 1
            work = 1
            for s in sizes:
                work *= len(powers[s])
            if total not in powers or work > 60000:
                continue
            sums = [ONE]
            for s in sizes:
                sums = [add(r, p) for r in sums for p in powers[s]]
            need(not any(r in powers[total] for r in sums), f"sum of powers, sizes {sizes}")
            tested += len(sums)
        need(tested > 0, "nothing tested")
        print(f"sums of {terms} nontrivial powers whose size is the size of a power: {tested} tested, none is a power")

    # the near miss with an exponent 1
    y = (ONE,)
    z = tuple(sorted((ONE, y)))
    x = tuple(sorted((z, mul(y, z))))
    need(add(x, power(y, 2)) == power(z, 2) and x != ONE, "near miss")
    print(f"near miss: X + Y^2 = Z^2 with {size(x)}, {size(y)} and {size(z)} vertices is true (X has exponent 1)")
    need(all(power(t, k) != x for n in range(2, 5) for t in trees[n] for k in (2, 3)), "X is not a power")
    print("ALL TESTS PASS")


if __name__ == "__main__":
    main()
