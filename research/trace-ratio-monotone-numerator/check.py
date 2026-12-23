"""Checks for README.md. Standard library only: whole numbers and fractions in parts 1, 3 and 4,
decimal numbers with 50 digits in part 2. Stops with a message at the first failure.
Notation: b = tr(V'BV), c = tr(V'WV), rho = b/c; P is the projector on the space of V, so b = tr(PB)."""
import random
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement

getcontext().prec = 50
rnd = random.Random(8)


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------- small linear algebra, for fractions and for decimal numbers ----------
def mul(X, Y):
    T = list(zip(*Y))
    return [[sum(a * b for a, b in zip(r, t)) for t in T] for r in X]


def tr(X):
    return list(map(list, zip(*X)))


def comb(X, s, Y):
    """X + s Y"""
    return [[a + s * b for a, b in zip(r, t)] for r, t in zip(X, Y)]


def dot(X, Y):
    """tr(XY) for symmetric X, Y"""
    return sum(a * b for r, t in zip(X, Y) for a, b in zip(r, t))


def trace(X):
    return sum(X[i][i] for i in range(len(X)))


def outer(w):
    """the projector on the line of w"""
    q = sum(x * x for x in w)
    return [[x * y / q for y in w] for x in w]


def null_vector(X):
    """a vector a != 0 with Xa = 0, for a matrix with one more column than rows"""
    X, k, piv = [r[:] for r in X], len(X[0]), []
    for j in range(k):
        i = len(piv)
        if i == len(X):
            break
        m = max(range(i, len(X)), key=lambda t: abs(X[t][j]))
        if abs(X[m][j]) < D("1e-30"):
            continue
        X[i], X[m] = X[m], X[i]
        X[i] = [x / X[i][j] for x in X[i]]
        for t in range(len(X)):
            if t != i:
                f = X[t][j]
                X[t] = [x - f * y for x, y in zip(X[t], X[i])]
        piv.append(j)
    free = next(j for j in range(k) if j not in piv)
    a = [X[0][0] * 0] * k
    a[free] = a[free] + 1
    for i, j in enumerate(piv):
        a[j] = -X[i][free]
    return a


def projector(X):
    """on the column space of X (independent columns), by Gram-Schmidt without square roots"""
    P, n = None, len(X)
    for v in tr(X):
        if P:
            v = [x - sum(P[i][j] * v[j] for j in range(n)) for i, x in enumerate(v)]
        need(any(v), "independent columns")
        P = comb(P, 1, outer(v)) if P else outer(v)
    return P


def steps(B, W, X, Y, tol, psd, pd):
    """Every step of the proof for given maximisers: X spans the space for k, Y the space for k + 1."""
    P, Q = projector(X), projector(Y)
    b, c, b1, c1 = dot(P, B), dot(P, W), dot(Q, B), dot(Q, W)
    s, r = b / c, b1 / c1
    need(r <= s + tol, "step 1, the ratio does not increase")
    w = [t[0] for t in mul(Y, [[x] for x in null_vector(mul(tr(X), Y))])]
    need(all(abs(sum(x * y for x, y in zip(w, v))) <= tol for v in tr(X)), "w is orthogonal to V_k")
    L = outer(w)
    U, V1 = comb(Q, -1, L), comb(P, 1, L)
    for name, Z, k in (("U", U, len(X[0])), ("(V_k, w)", V1, len(X[0]) + 1)):
        need(abs(trace(Z) - k) <= tol and all(abs(x) <= tol for t in comb(mul(Z, Z), -1, Z) for x in t), "projector of " + name)
    beta, gamma, wB, wW = dot(U, B), dot(U, W), dot(L, B), dot(L, W)
    need(abs(b1 - beta - wB) <= tol and abs(c1 - gamma - wW) <= tol, "the traces split")
    need(b - r * c <= beta - r * gamma + tol, "comparison (1)")
    need(beta - s * gamma <= tol, "comparison (2)")
    tie = abs(s - r) <= tol
    if tie:
        need(abs(beta - s * gamma) <= tol, "r = s: U is a maximiser")
        need(abs((b + wB) - s * (c + wW)) <= tol, "r = s: (V_k, w) is a maximiser")
        need(b <= b + wB + tol and c < c + wW and beta <= b1 + tol and gamma < c1, "r = s: the two chains")
    else:
        need(gamma >= c - tol and c1 > c, "the denominator grows")
        if psd:
            need(beta >= b - tol and b1 >= b - tol, "the numerator does not decrease")
        if pd:
            need(b1 > b, "B positive definite: the numerator grows")
    return tie, b, b1, c, c1


# ---------- Part 1: diagonal matrices, all choices, whole numbers ----------
def choices(items, k):
    """the best choices of k items: rho and the list of (numerator, denominator)"""
    s = [(sum(b for b, _ in t), sum(c for _, c in t)) for t in combinations(items, k)]
    best = max(F(b, c) for b, c in s)
    return best, [t for t in s if t[0] == best * t[1]]


def diagonal(n, bs, cs):
    total = ties = 0
    for items in combinations_with_replacement([(b, c) for b in bs for c in cs], n):
        zeros = sum(c == 0 for _, c in items)
        if zeros + 1 >= n:
            continue
        psd = all(b >= 0 for b, _ in items)
        best = {k: choices(items, k) for k in range(zeros + 1, n + 1)}
        for k in range(zeros + 1, n):
            (s, low), (r, high) = best[k], best[k + 1]
            total += 1
            need(r <= s, "part 1, the ratio does not increase")
            up = [[(not psd or x[0] <= y[0]) and (x[1] < y[1] or zeros > 0 and x[1] <= y[1]) for y in high] for x in low]
            if r < s:
                need(all(map(all, up)), "part 1, the inequalities for r < s: %s, k = %d" % (items, k))
                need(not psd or all(x[1] < y[1] for x in low for y in high), "part 1, r < s: the denominator grows strictly")
            else:
                ties += 1
                need(len(low) > 1, "part 1, r = s although the best choice is unique")
            need(all(map(any, up)) and all(map(any, zip(*up))), "part 1, the two chains")
    return total, ties


print("1. Diagonal matrices, all choices of k items out of n (exact)")
for text, n, bs, cs in (("W positive definite, B semidefinite", 4, range(4), range(1, 4)), ("W positive definite, B semidefinite", 5, range(4), range(1, 4)),
                        ("B with negative entries, denominators", 4, range(-2, 3), range(1, 4)), ("W singular, k > dim ker W", 5, range(4), range(3))):
    print("   n = %d, %-38s %6d pairs (k, k+1), %5d with r = s" % ((n, text + ":") + diagonal(n, bs, cs)))


# ---------- Part 2: random symmetric matrices, 50 digits ----------
def eigen(A):
    """Jacobi's method: eigenvalues in decreasing order and the eigenvectors as rows"""
    n = len(A)
    A, Q = [r[:] for r in A], [[D(int(i == j)) for j in range(n)] for i in range(n)]
    for _ in range(60):
        if sum(abs(A[i][j]) for i in range(n) for j in range(i)) < D("1e-44"):
            break
        for i in range(n):
            for j in range(i):
                if abs(A[i][j]) < D("1e-48"):
                    continue
                h = (A[j][j] - A[i][i]) / (2 * A[i][j])
                t = (1 if h >= 0 else -1) / (abs(h) + (h * h + 1).sqrt())
                co = 1 / (t * t + 1).sqrt()
                si = t * co
                for M in (A, Q):
                    M[i], M[j] = [co * x - si * y for x, y in zip(M[i], M[j])], [si * x + co * y for x, y in zip(M[i], M[j])]
                for row in A:
                    row[i], row[j] = co * row[i] - si * row[j], si * row[i] + co * row[j]
    else:
        need(False, "Jacobi's method does not converge")
    order = sorted(range(n), key=lambda i: -A[i][i])
    return [A[i][i] for i in order], [Q[i] for i in order]


def maximiser(B, W, k):
    r = trace(B) / trace(W)
    for _ in range(100):
        ev, Q = eigen(comb(B, -r, W))
        X = tr(Q[:k])
        P = projector(X)
        new = dot(P, B) / dot(P, W)
        if abs(sum(ev[:k])) < D("1e-38"):
            return X, new          # the k largest eigenvalues of B - rW have sum 0: no frame has a larger ratio
        r = new
    need(False, "no convergence to a maximiser")


def gram(n, m, stretch):
    G = [[D(rnd.randint(-99, 99)) / 50 for _ in range(m)] for _ in range(n)]
    f = [D(2) ** rnd.randint(-stretch, stretch) for _ in range(n)]
    G = [[f[i] * x for x in G[i]] for i in range(n)]
    M = mul(G, tr(G))
    return [[x / trace(M) for x in t] for t in M]


tol, pairs, inner, grow = D("1e-30"), 0, 0, None
for trial in range(120):
    n = 2 + trial % 4
    stretch, rank = rnd.choice((0, 1, 2)), rnd.randint(1, n)
    psd = trial % 6 != 5
    W = comb(gram(n, n, stretch), D("0.001"), [[D(int(i == j)) for j in range(n)] for i in range(n)])
    B = gram(n, rank, stretch)
    if not psd:
        B = comb(B, D(-1) / 2, gram(n, n, 0))
    old = None
    for k in range(1, n + 1):
        X, rho = maximiser(B, W, k)
        for _ in range(5):
            Z = projector([[D(rnd.randint(-99, 99)) for _ in range(k)] for _ in range(n)])
            need(dot(Z, B) <= rho * dot(Z, W) + tol, "part 2, a random frame is better than the maximiser")
        if old:
            tie, b, b1, c, c1 = steps(B, W, old, X, tol, psd, psd and rank == n and eigen(B)[0][-1] > D("1e-20"))
            need(not tie, "part 2, no ties are expected")
            pairs += 1
            if psd:
                inner += 1
                grow = b1 / b if grow is None else min(grow, b1 / b)
        old = X
need(grow > 1 - tol, "part 2, the numerator does not decrease")
print("2. Random matrices with n = 2 to 5 (50 digits): %d pairs (k, k+1), every step of the proof holds" % pairs)
print("   B semidefinite: %d pairs, smallest quotient of the numerators %.6f" % (inner, grow))


# ---------- Part 3: r = s, for matrices that are not diagonal, fractions ----------
def positive(M):
    M = [r[:] for r in M]
    for i in range(len(M)):
        if M[i][i] <= 0:
            return False
        for j in range(i + 1, len(M)):
            f = M[j][i] / M[i][i]
            M[j] = [x - f * y for x, y in zip(M[j], M[i])]
    return True


def rational(n, m, a=3):
    return [[F(rnd.randint(-a, a)) for _ in range(m)] for _ in range(n)]


def full_rank(n, m):
    while True:
        X = rational(n, m)
        if positive(mul(tr(X), X)):
            return X


count = wrong = 0
for trial in range(300):
    n = rnd.randint(2, 5)
    t = rnd.randint(2, n)
    s = F(rnd.randint(1, 5), rnd.randint(1, 3))
    G = full_rank(n, n)
    W = mul(G, tr(G))
    T = full_rank(n, t)                                   # B = sW on the space of T, B < sW elsewhere
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    Y = mul(comb(I, -1, projector(T)), rational(n, n))
    N, f = mul(Y, tr(Y)), F(1)
    B = comb([[s * x for x in r] for r in W], -f, N)
    while not positive(B):
        f /= 4
        B = comb([[s * x for x in r] for r in W], -f, N)
    k = rnd.randint(1, t - 1)
    X, X1 = mul(T, full_rank(t, k)), mul(T, full_rank(t, k + 1))
    tie, b, b1, c, c1 = steps(B, W, X, X1, 0, True, True)
    need(tie and b == s * c and b1 == s * c1, "part 3, X and X1 are maximisers with r = s")
    count += 1
    wrong += b > b1
need(wrong > 0, "part 3, maximisers in the wrong order are expected")
print("3. r = s, matrices that are not diagonal (exact): %d pairs, the two chains work in every one" % count)
print("   (for two maximisers chosen at random the numerators are in the wrong order in %d of them)" % wrong)

# ---------- Part 4: the examples of README.md ----------
items = {"P": (5, 3), "Q": (6, 5), "R": (6, 5), "S": (2, 2)}
print("4. The examples")
table = []
for k in range(1, 5):
    best = max(F(sum(items[i][0] for i in t), sum(items[i][1] for i in t)) for t in combinations("PQRS", k))
    t = [t for t in combinations("PQRS", k) if F(sum(items[i][0] for i in t), sum(items[i][1] for i in t)) == best]
    need(len(t) == 1, "the best choice is unique")
    row = ("".join(t[0]), sum(items[i][0] for i in t[0]), sum(items[i][1] for i in t[0]))
    table.append(row)
    print("   k = %d: %-4s gain %2d, cost %2d, ratio %.3f" % (k, *row, best))
need(table == [("P", 5, 3), ("PS", 7, 5), ("PQR", 17, 13), ("PQRS", 19, 15)], "the opening example in README.md")


def values(b, c, V):
    """numerator and denominator for diagonal matrices and a list of columns"""
    return tuple(sum(m * x * x for v in V for m, x in zip(d, v)) for d in (b, c))


e = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
b, c = (20, 2, 2), (10, 1, 1)
need(b == tuple(2 * x for x in c), "B = 2W")
need(values(b, c, e[:1]) == (20, 10) and values(b, c, e[1:]) == (4, 2) and values(b, c, e[:2]) == (22, 11), "the 3 x 3 example")
need(values(b, c, e[1:2]) == (2, 1), "the 3 x 3 example, e2")
need(choices([(3, 1), (-1, 1)], 1) == (3, [(3, 1)]) and choices([(3, 1), (-1, 1)], 2) == (1, [(2, 2)]), "B = diag(3, -1)")
need(choices([(1, 1), (0, 1)], 1) == (1, [(1, 1)]) and choices([(1, 1), (0, 1)], 2) == (F(1, 2), [(1, 2)]), "B = diag(1, 0)")
print("   B = diag(20, 2, 2), W = diag(10, 1, 1): V_1 = e1 gives 20/10, V_2 = (e2, e3) gives 4/2")
print("   B = diag(3, -1), W = 1: numerators 3 and 2.  B = diag(1, 0), W = 1: numerators 1 and 1")
print("ALL TESTS PASS")
