"""Exact certificate for finiteness: Proposition 4 (ii) in paper/paper.pdf, for d = 2, ..., 8 or for the dimensions given as arguments.

A(b) = A0 + b*A1, b = alpha - 2, is the limit matrix of the paper. Row (i, j), with v = c_i - c_j, sends (u, w) to
    |v|^2 (u_i - u_j).v + |v|^2 (w_i.h_i + w_j.h_j) + b [ (w_i.v)(h_i.v) + (w_j.v)(h_j.v) ].
D = d(d+1)/2 columns of u are left out. r = 2dn - D rows are chosen. P(b) is the determinant, a polynomial with integer coefficients.
Everything is computed modulo the prime L. The program shows for two sets of data
    degree of P mod L = dn,   P = b^(n(d-1)) * ...,   and   gcd(P, P') mod L = b^(n(d-1)).
By the argument in the paper, P and P' then have no common root except b = 0, that is alpha = 2.
Python 3.9 or later, standard library only.
"""
import sys

L = 1000000007
TABLE = {2: 9, 3: 12, 4: 16, 5: 20, 6: 24, 7: 27, 8: 31}      # n_d of the paper


def is_prime(m):
    return m > 1 and all(m % k for k in range(2, int(m ** 0.5) + 2))


def numbers(seed, bound):                                       # a small fixed generator, the same on every computer
    x = seed
    while True:
        x = (1103515245 * x + 12345) % 2 ** 31
        yield (x >> 12) % (2 * bound + 1) - bound


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def data(d, n, seed):
    g = numbers(seed, 40)
    return [[next(g) for _ in range(d)] for _ in range(n)], [[next(g) for _ in range(d)] for _ in range(n)]


def pencil(d, n, c, h):
    """Rows of A0 and of the w-part of A1. Columns: dn - D columns of u, then dn columns of w."""
    gone = {d * a + k for a in range(d) for k in range(a, d)}   # point a < d keeps only its coordinates k < a
    keep = [k for k in range(d * n) if k not in gone]
    A0, A1 = [], []
    for i in range(n):
        for j in range(i + 1, n):
            v = [x - y for x, y in zip(c[i], c[j])]
            q = dot(v, v)
            u, w0, w1 = [0] * (d * n), [0] * (d * n), [0] * (d * n)
            for k in range(d):
                u[d * i + k], u[d * j + k] = q * v[k], -q * v[k]
                for a in (i, j):
                    w0[d * a + k] = q * h[a][k]
                    w1[d * a + k] = dot(h[a], v) * v[k]
            A0.append([u[k] for k in keep] + w0)
            A1.append(w1)
    return A0, A1


def at(row0, row1, b):                                          # the row of A0 + b*A1 modulo L
    s = len(row0) - len(row1)
    return [x % L for x in row0[:s]] + [(x + b * y) % L for x, y in zip(row0[s:], row1)]


def det(M):
    M, value = [r[:] for r in M], 1
    for k in range(len(M)):
        p = next((r for r in range(k, len(M)) if M[r][k]), None)
        if p is None:
            return 0
        if p != k:
            M[k], M[p], value = M[p], M[k], -value
        value = value * M[k][k] % L
        inv = pow(M[k][k], -1, L)
        top = M[k][k:]
        for r in range(k + 1, len(M)):
            f = M[r][k] * inv % L
            if f:
                M[r][k:] = [(a - f * b) % L for a, b in zip(M[r][k:], top)]
    return value % L


def rank(M):
    M, r = [[x % L for x in row] for row in M], 0
    for k in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][k]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][k], -1, L)
        for i in range(r + 1, len(M)):
            f = M[i][k] * inv % L
            if f:
                M[i] = [(a - f * b) % L for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def charpoly(H):
    """Coefficients (low to high) of det(x - H) modulo L, by reduction to Hessenberg form."""
    H, m = [r[:] for r in H], len(H)
    for k in range(1, m - 1):
        p = next((r for r in range(k, m) if H[r][k - 1]), None)
        if p is None:
            continue
        if p != k:
            H[p], H[k] = H[k], H[p]
            for r in H:
                r[p], r[k] = r[k], r[p]
        inv = pow(H[k][k - 1], -1, L)
        fs = [0] * m
        for r in range(k + 1, m):
            f = fs[r] = H[r][k - 1] * inv % L
            if f:
                H[r] = [(a - f * b) % L for a, b in zip(H[r], H[k])]
        for r in H:                                             # column k += sum of f * column r
            r[k] = (r[k] + sum(f * x for f, x in zip(fs, r) if f)) % L
    polys = [[1]]
    for k in range(m):
        new = [0] + polys[k]
        for t, a in enumerate(polys[k]):
            new[t] = (new[t] - H[k][k] * a) % L
        f = 1
        for i in range(k - 1, -1, -1):
            f = f * H[i + 1][i] % L
            g = f * H[i][k] % L
            if g:
                for t, a in enumerate(polys[i]):
                    new[t] = (new[t] - g * a) % L
        polys.append(new)
    return polys[m]


def trim(P):
    while P and P[-1] % L == 0:
        P.pop()
    return P


def polynomial(d, n, c, h, base=5):
    """The determinant P(b) of N rows that are independent for b = base, up to a constant factor; None if there are none."""
    A0, A1 = pencil(d, n, c, h)
    N, m = len(A0[0]), d * n
    M = [at(A0[r], A1[r], base) + [x % L for x in A1[r]] for r in range(len(A0))]
    names = list(range(len(M)))
    if len(M) < N:
        return None
    for k in range(N):                                          # Gauss-Jordan: solves A(base) X = A1
        p = next((r for r in range(k, len(M)) if M[r][k]), None)
        if p is None:
            return None
        M[k], M[p], names[k], names[p] = M[p], M[k], names[p], names[k]
        inv = pow(M[k][k], -1, L)
        top = [x * inv % L for x in M[k][k:]]
        M[k][k:] = top
        for r in range(len(M)):
            f = M[r][k]
            if f and r != k:
                M[r][k:] = [(a - f * b) % L for a, b in zip(M[r][k:], top)]
    X = [M[r][N:] for r in range(N - m, N)]                     # the part of X that belongs to w
    a = charpoly(X)                                             # det(1 + s X) = sum of a_j (-s)^(m-j)
    in_s = [a[m - t] * (-1) ** t % L for t in range(m + 1)]
    P = [0]
    for t in range(m, -1, -1):                                  # s = b - base
        P = [((P[i - 1] if i else 0) - base * (P[i] if i < len(P) else 0)) % L for i in range(len(P) + 1)]
        P[0] = (P[0] + in_s[t]) % L
    P = trim(P)
    chosen = [(A0[r], A1[r]) for r in names[:N]]                # test: two values of P against plain determinants
    values = [(det([at(x, y, b) for x, y in chosen]), sum(z * pow(b, t, L) for t, z in enumerate(P)) % L) for b in (3, 11)]
    if not values[0][1] or values[0][0] * values[1][1] % L != values[1][0] * values[0][1] % L:
        raise ArithmeticError("determinant test")
    return P


def gcd(P, Q):
    P, Q = P[:], Q[:]
    while Q:
        inv = pow(Q[-1], -1, L)
        while len(P) >= len(Q):
            f, s = P[-1] * inv % L, len(P) - len(Q)
            for t, a in enumerate(Q):
                P[s + t] = (P[s + t] - f * a) % L
            trim(P)
        P, Q = Q, P
    return [a * pow(P[-1], -1, L) % L for a in P]


def good(d, n, P, Q):
    """The three facts used in the paper."""
    if not P or not Q:
        return False
    low = n * (d - 1)
    return (len(P) - 1 == len(Q) - 1 == d * n and not any(P[:low]) and not any(Q[:low])
            and gcd(P, Q) == [0] * low + [1])


def direct(d, n, alpha, seed):
    """Rank modulo L of the true derivative of the map psi, for an even exponent."""
    x, y = data(d, n, seed)
    rows = []
    for i in range(n):
        for j in range(i + 1, n):
            r = [0] * (2 * d * n)
            for a, X in enumerate((x[i], y[i])):
                for b, Y in enumerate((x[j], y[j])):
                    v = [s - t for s, t in zip(X, Y)]
                    f = alpha * pow(dot(v, v) % L, alpha // 2 - 1, L)
                    for k in range(d):
                        r[2 * d * i + d * a + k] += f * v[k]
                        r[2 * d * j + d * b + k] -= f * v[k]
            rows.append(r)
    return rank(rows)


def main(dims):
    ok = is_prime(L)
    for d, n in TABLE.items():                                  # n_d is the least n > d with n(n-1)/2 >= 2dn - D
        need = lambda t: t * (t - 1) // 2 - (2 * d * t - d * (d + 1) // 2)
        ok &= need(n) >= 0 and all(need(t) < 0 for t in range(d // 2 + 1, n))
    print("table of the numbers n_d:", "right" if ok else "WRONG")
    for d in dims:
        n = TABLE[d]
        P, Q = (polynomial(d, n, *data(d, n, s)) for s in (1, 2))
        g = good(d, n, P, Q)
        ok &= g
        print(f"d = {d}, n = {n}: size {2 * d * n - d * (d + 1) // 2}, degree {d * n}, gcd = b^{n * (d - 1)}:", "right" if g else "WRONG", flush=True)
        if d > 3:
            continue
        # planted errors: twice the same data; a common root b = 1; one pair less; a pair of two equal points
        plant = [good(d, n, P, polynomial(d, n, *data(d, n, 1)))]
        shift = lambda R: [((R[i - 1] if i else 0) - (R[i] if i < len(R) else 0)) % L for i in range(len(R) + 1)]
        plant.append(gcd(shift(P), shift(Q)) == [0] * (n * (d - 1)) + [1])
        plant.append(polynomial(d, n - 1, *data(d, n - 1, 1)) is not None)
        c, h = data(d, n, 1)
        plant.append(polynomial(d, n, c, [h[0]] + [[0] * d] + h[2:]) is not None)
        ok &= not any(plant)
        print("   planted errors:", f"{len(plant)}, all noticed" if not any(plant) else "NOT NOTICED")
        full = 2 * d * n - d * (d + 1) // 2
        ranks = {a: direct(d, n, a, 3) for a in (-6, -4, -2, 2, 4, 6, 8)}
        less = {a: direct(d, n - 1, a, 3) for a in (-2, 4)}
        g = all((r == full) == (a != 2) for a, r in ranks.items()) and all(r == (n - 1) * (n - 2) // 2 for r in less.values())
        ok &= g
        print(f"   derivative of the map itself, exponents -6, -4, -2, 4, 6, 8: rank {ranks[-2]} of {full}; exponent 2: rank {ranks[2]};",
              f"{n - 1} pairs: rank {less[-2]} of {2 * d * (n - 1) - d * (d + 1) // 2}:", "right" if g else "WRONG", flush=True)
    print("RANKS: ALL TESTS PASS" if ok else "RANKS: FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main([int(a) for a in sys.argv[1:]] or list(TABLE)))
