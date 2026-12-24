"""Matrices of Algorithm 1, the criterion (C), and a direct test of the WAX decomposition H = W A X, A = At (x) I_L.

Standard library only. Exact arithmetic: modulo a prime, or with fractions (p = None).
A matrix is a list of rows. H is a list of blocks H_1, ..., H_MP, each L x K.
"""
from fractions import Fraction
from itertools import combinations

PRIME = 2**61 - 1


def inverse(x, p):
    return Fraction(1) / x if p is None else pow(x, p - 2, p)


def red(x, p):
    return x if p is None else x % p


def echelon(rows, p=PRIME):
    """Reduced row echelon form without zero rows, and the pivot columns."""
    m = [[Fraction(x) if p is None else x % p for x in r] for r in rows]
    piv, r = [], 0
    for c in range(len(m[0]) if m else 0):
        k = next((i for i in range(r, len(m)) if m[i][c]), None)
        if k is None:
            continue
        m[r], m[k] = m[k], m[r]
        f = inverse(m[r][c], p)
        m[r] = [red(x * f, p) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                g, top = m[i][c], m[r]
                m[i] = [red(x - g * y, p) if y else x for x, y in zip(m[i], top)]
        piv.append(c)
        r += 1
        if r == len(m):
            break
    return m[:r], piv


def rank(rows, p=PRIME):
    return len(echelon(rows, p)[1]) if rows else 0


def kernel(rows, n, p=PRIME):
    """A basis of all v of length n with rows . v = 0."""
    m, piv = echelon(rows, p)
    out = []
    for c in (c for c in range(n) if c not in piv):
        v = [0] * n
        v[c] = 1
        for row, d in zip(m, piv):
            v[d] = red(-row[c], p)
        out.append(v)
    return out


def mul(a, b, p=PRIME):
    cols = list(zip(*b))
    return [[red(sum(x * y for x, y in zip(r, c)), p) for c in cols] for r in a]


def invert(a, p=PRIME):
    n = len(a)
    m, piv = echelon([list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(a)], p)
    return [r[n:] for r in m] if piv == list(range(n)) else None


def euclid_matrix(q, p):
    """The q x p matrix P(q,p) of the paper: greedy filling with identity blocks, the largest first."""
    b = [[0] * p for _ in range(q)]
    row = col = 0
    while row < q and col < p:
        h, w = q - row, p - col
        s = min(h, w)
        for k in range(max(h, w) // s):
            for i in range(s):
                b[row + i][col + i] = 1
            if h >= w:
                row += s
            else:
                col += s
    return b


def combining(MP, TP, alpha):
    """At = [ I ; (alpha | P(Phi, TP-1)) ]."""
    top = [[int(i == j) for j in range(TP)] for i in range(TP)]
    return top + [[a] + r for a, r in zip(alpha, euclid_matrix(MP - TP, TP - 1))]


def criterion(At, L, K, p=PRIME, shift=1):
    """(C): K (r(C) - 1) >= (K - L)(|C| - 1) for every nonempty set C of rows. shift is used for a planted error only."""
    return all(K * (rank([At[i] for i in c], p) - 1) >= (K - L) * (s - shift)
               for s in range(1, len(At) + 1) for c in combinations(range(len(At)), s))


def solutions(At, H, p=PRIME):
    """All (v_1..v_MP, x_1..x_TP) with v_m H_m = sum_t At[m][t] x_t. This is one row of W^-1 H = A X."""
    MP, TP, L, K = len(At), len(At[0]), len(H[0]), len(H[0][0])
    eq = []
    for m in range(MP):
        for k in range(K):
            e = [0] * (MP * L + TP * K)
            for l in range(L):
                e[m * L + l] = H[m][l][k]
            for t in range(TP):
                e[MP * L + t * K + k] = -At[m][t]
            eq.append(e)
    return kernel(eq, MP * L + TP * K, p)


def decompose(At, H, rng, p=PRIME):
    """Take L random solutions as the rows of W^-1 and X. Returns (W, X), or None if a block is singular."""
    MP, TP, L, K = len(At), len(At[0]), len(H[0]), len(H[0][0])
    s = solutions(At, H, p)
    if not s:
        return None
    y = mul([[rng.randrange(p or 1000) for _ in s] for _ in range(L)], s, p)
    W = [invert([r[m * L:(m + 1) * L] for r in y], p) for m in range(MP)]
    if None in W:
        return None
    return W, [[r[MP * L + t * K:MP * L + (t + 1) * K] for r in y] for t in range(TP)]


def product(At, W, X, p=PRIME):
    """The blocks of W (At (x) I_L) X."""
    L, K = len(X[0]), len(X[0][0])
    return [mul(W[m], [[red(sum(At[m][t] * X[t][l][k] for t in range(len(X))), p) for k in range(K)] for l in range(L)], p)
            for m in range(len(At))]
