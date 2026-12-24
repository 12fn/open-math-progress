"""Checks for README.md and PROOF.md. Standard Python only, whole numbers only, one process, about 25 seconds.
H is always the complement of G: its edges are the pairs of strangers."""
from itertools import combinations, product


def cycle7(u, v):
    return (u - v) % 7 in (1, 6)


def cuts(n, H):
    """S[U] = |U|(n - |U|) - 2 * (edges of H between U and the rest), for all sets U (bit masks)."""
    A = [0] * n
    for u, v in H:
        A[u] |= 1 << v
        A[v] |= 1 << u
    s = [n - 1 - 2 * a.bit_count() for a in A]
    S = [0] * (1 << n)
    for U in range(1, 1 << n):
        v = (U & -U).bit_length() - 1
        R = U & (U - 1)
        S[U] = S[R] + s[v] - 2 * (R.bit_count() - 2 * (R & A[v]).bit_count())
    return S, A


def report(n, H):
    """(is G s-maximal, vertices v for which G - v is s-maximal), from all sets."""
    S, A = cuts(n, H)
    if min(S) < 0:
        return False, None
    good = [v for v in range(n)
            if all(S[U] - U.bit_count() + 2 * (U & A[v]).bit_count() >= 0 for U in range(1 << n) if not U >> v & 1)]
    return True, good


def example(n):
    """The strangers in the example with n vertices."""
    if n == 16:
        return [(u, v) for u, v in combinations(range(16), 2) if v - u in (1, 3, 8, 13, 15)]
    if n % 2:
        H = [(u, v) for u, v in combinations(range(7), 2) if cycle7(u, v)]
        plus, minus, first = (1, 2, 3), (4, 5, 6), 7
    else:
        H = [(u, v) for u, v in combinations(range(14), 2) if cycle7(u // 2, v // 2)]
        plus, minus, first = (2, 3, 4, 5, 6, 8), (7, 9, 10, 11, 12, 13), 14
    for x in range(first, n, 2):
        H += [(b, x) for b in minus] + [(b, x + 1) for b in plus]
    return H


print("1. Seven people, by the definition itself")
friends = {frozenset(p) for p in combinations(range(7), 2) if not cycle7(*p)}


def switched(E, V, U):
    return {frozenset(p) for p in combinations(V, 2) if (frozenset(p) in E) != (len(set(p) & U) == 1)}


def most(E, V):
    V = list(V)
    return max(len(switched(E, V, set(U))) for r in range(len(V) + 1) for U in combinations(V, r))


print("   friendships:", len(friends), " most after any switching:", most(friends, range(7)))
for v in range(7):
    V = [u for u in range(7) if u != v]
    E = {e for e in friends if v not in e}
    assert (len(E), most(E, V)) == (10, 11)
print("   without any one person: 10 friendships, most after a switching: 11, for each of the 7 persons")

print("2. All labelled graphs with 2 to 6 vertices (7 and 8: exhaustive.cpp)")
for n in range(2, 7):
    P = list(combinations(range(n), 2))
    total = bad = 0
    for m in range(1 << len(P)):
        ok, good = (False, None) if 2 * m.bit_count() > len(P) else report(n, [p for i, p in enumerate(P) if m >> i & 1])
        if ok and n < 6:        # the list of good vertices against a direct count in G - v
            H = [p for i, p in enumerate(P) if m >> i & 1]
            assert good == [v for v in range(n) if min(cuts(n - 1, [(a - (a > v), b - (b > v)) for a, b in H if v not in (a, b)])[0]) >= 0]
        total += ok
        bad += ok and not good
    print(f"   n = {n}: {total} s-maximal graphs, {bad} without a good vertex")
    assert bad == 0

print("3. The examples with n vertices, by all sets")
for n in (7, 9, 11, 13, 14, 15, 16, 18):
    assert report(n, example(n)) == (True, [])
    print(f"   n = {n}: s-maximal, and no vertex can be deleted")

print("4. The conditions on the base graph, for all sets A (these give all larger n)")
for t, signs in ((1, (0, 1, 1, 1, -1, -1, -1)), (2, (0, 0, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1))):
    n = 7 * t
    S, _ = cuts(n, [(u, v) for u, v in combinations(range(n), 2) if cycle7(u // t, v // t)])
    least = {}
    for A in range(1 << n):
        l = abs(sum(signs[b] for b in range(n) if A >> b & 1))
        least[l] = min(least.get(l, 999), S[A])
    print(f"   {n} vertices: least S(A) for |L(A)| = 0, 1, 2, ...:", [least[l] for l in sorted(least)])
    assert min(least.values()) == 0
    assert all(least[l] >= (l * (l - 1) if t == 1 else (l - 1) ** 2) for l in least if t == 1 or l >= 3)

print("5. The formula for S with m pairs against the direct count")
for n, m, t in ((11, 2, 1), (18, 2, 2)):
    base = 7 * t
    signs = (0, 1, 1, 1, -1, -1, -1) if t == 1 else (0, 0, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1)
    S0, _ = cuts(base, [(u, v) for u, v in combinations(range(base), 2) if cycle7(u // t, v // t)])
    S, _ = cuts(n, example(n))
    for U in range(1 << n):
        A, Q = U & ((1 << base) - 1), U >> base
        T, c = (A & ((1 << t) - 1)).bit_count(), Q.bit_count()
        delta = sum((1 if i % 2 == 0 else -1) for i in range(2 * m) if Q >> i & 1)
        L = sum(signs[b] for b in range(base) if A >> b & 1)
        assert S[U] == S0[A] + T * (2 * m - c) + (t - T) * c + c * (2 * m - c) - 2 * delta * L
    print(f"   n = {n}: equal for all {1 << n} sets")

print("6. Deleting several vertices")
H = example(7)
for r in range(1, 7):
    left = [K for K in combinations(range(7), 7 - r)
            if min(cuts(7 - r, [(K.index(a), K.index(b)) for a, b in H if a in K and b in K])[0]) >= 0]
    print(f"   7 vertices, {r} deleted: {len(left)} s-maximal graphs remain")
    if left:
        assert r == 2
        break


def class_ok(a):
    n = sum(a)
    for M in range(1, 64):
        k = sum(a[i] for i in range(7) if M >> i & 1)
        c = sum(a[i] * a[(i + 1) % 7] for i in range(7) if (M >> i & 1) != (M >> (i + 1) % 7 & 1))
        if 2 * c > k * (n - k):
            return False
    return True


for N in range(1, 7):
    best = max(sum(a) for a in product(range(N + 1), repeat=7) if len(set(a)) > 1 and class_ok(a))
    assert 2 * N <= 7 * (7 * N - best)
    print(f"   classes of at most {N} vertices, not all equal: at most {best} of {7 * N} vertices can remain")

print("7. Planted errors")
wrong = [report(8, [(0, 1), (2, 3), (4, 5), (6, 7)]) == (True, []),
         report(16, [(u, v) for u, v in combinations(range(14), 2) if cycle7(u // 2, v // 2)]
                + [(b, 14) for b in (7, 9, 10, 11, 12, 13)] + [(b, 15) for b in (2, 3, 4, 5, 6, 8)]) == (True, []),
         report(7, H[:-1]) == (True, []), report(9, example(9)[:-1]) == (True, []),
         class_ok((2, 2, 2, 2, 2, 2, 1))]
assert not any(wrong)
print("   5 false statements are recognised as false")
print("ALL CHECKS PASS")
