"""Power dominating sets of the complete m-ary tree of height h. Standard library only.

Counts by size (Proposition 1 of the paper), the process itself (Definition 1 of the source, arXiv 2201.09111), the criterion of
Lemma 1, and the formulas of Theorem 1. Example, for the binary tree with 2047 vertices:

    python3 power_trees.py 2 10 1821        # number of vertices, share of sets of size 1821 that work, formula
"""
import sys
from math import comb, exp, log


def size(m, h):
    return (m ** (h + 1) - 1) // (m - 1)


def tree(m, h):
    """Vertices 0..n-1, the root is 0, the children of v are m v + 1, ..., m v + m. Returns children and heights."""
    n = size(m, h)
    ch = [[c for c in range(m * v + 1, m * v + m + 1) if c < n] for v in range(n)]
    ht = [0] * n
    for v in reversed(range(n)):
        ht[v] = ht[ch[v][0]] + 1 if ch[v] else 0
    return ch, ht


# ---- the process, from the definition

def neighbours(m, h):
    ch, _ = tree(m, h)
    nb = [0] * len(ch)
    for v, c in enumerate(ch):
        for w in c:
            nb[v] |= 1 << w
            nb[w] |= 1 << v
    return nb


def observed(nb, S):
    """Bit mask of the vertices observed at the end, for the bit mask S of the sensors."""
    n = len(nb)
    P = S
    for v in range(n):
        if S >> v & 1:
            P |= nb[v]
    while True:
        old = P
        for v in range(n):
            if P >> v & 1:
                free = nb[v] & ~P
                if free and free & (free - 1) == 0:
                    P |= free
        if P == old:
            return P


# ---- the criterion of Lemma 1

def criterion(ch, ht, S, need=2, root=True):
    """True if S is power dominating by Lemma 1. need and root are changed only to plant errors."""
    L = [False] * len(ch)
    for v in reversed(range(len(ch))):
        k = sum(L[c] for c in ch[v])
        if not S >> v & 1:
            if ht[v] % 2 == 0:
                L[v] = k == len(ch[v])
            else:
                if k >= need:
                    return False
                L[v] = k > 0
    return not (root and ht[0] % 2 == 0 and L[0])


# ---- the recursion of Proposition 1; a polynomial is one integer in base 2^B

def counts(m, h, top=None, plant=None):
    """List a with a[u] = number of power dominating sets with n - u elements, for u = 0..top (default n)."""
    n = size(m, h)
    top = n if top is None else min(top, n)
    B = (n if 2 * top >= n else comb(n, top).bit_length()) + 2
    mask = (1 << B * (top + 1)) - 1

    def power(a, e):
        r = 1
        while e:
            if e & 1:
                r = r * a & mask
            e >>= 1
            if e:
                a = a * a & mask
        return r

    E, H = 1, 1 << B                    # one vertex: in S, or not in S (one missing vertex)
    for j in range(1, h + 1):
        F = power(E + H, m)
        if j % 2:
            G = power(E, m - 1)
            E, H = F + (G * E & mask) * (1 << B) & mask, (H * G & mask) * (1 if plant else m) << B & mask
        else:
            Hm = power(H, m)
            E, H = F + (F - Hm << B) & mask, Hm << B & mask
    N = E + H if h % 2 else E
    return [N >> B * u & (1 << B) - 1 for u in range(top + 1)]


def least(m, h):
    """(number of sets with one element in each cluster and no other element) that are power dominating, by the short recursion."""
    e, g = 1, m if m == 2 else 0
    for j in range(2, h + 1):
        if j % 2:
            e, g = e ** m, m * g * e ** (m - 1)
        else:
            e, g = (e + g) ** m - g ** m, g ** m
    return e + g if h % 2 else e


# ---- the formulas of Theorem 1

def lam(m, n, u):
    return (m - 1) ** 2 * u ** 3 / (2 * m * n * n)


def law(m, n, u, second=2 / 3):
    return exp(-lam(m, n, u) * (1 - second * (m - 2) * u / n))


def missing(m, n, alpha, second=2 / 9):
    """Main terms of n - k_alpha."""
    c = (2 * m * log(1 / alpha) / (m - 1) ** 2) ** (1 / 3)
    return c * n ** (2 / 3) + second * (m - 2) * c * c * n ** (1 / 3)


def threshold(a, n, alpha):
    """n - k_alpha exactly, from the list a = counts(...); alpha = (numerator, denominator)."""
    p, q = alpha
    u = 0
    while a[u + 1] * q >= p * comb(n, u + 1):
        u += 1
    return u


if __name__ == "__main__":
    m, h, k = map(int, sys.argv[1:4])
    n = size(m, h)
    N = counts(m, h, n - k)[n - k]
    print(f"n = {n}, k = {k}, {n - k} vertices without a sensor")
    print(f"share of the sets of size {k} that observe everything: {N / comb(n, k):.4f}, formula {law(m, n, n - k):.4f}")
