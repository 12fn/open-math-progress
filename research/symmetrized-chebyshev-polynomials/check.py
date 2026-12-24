"""Exact checks for the page "Symmetrized Chebyshev polynomials". Integers and fractions only.
usage: python3 check.py
A Laurent polynomial is a dictionary {exponents: coefficient}; a power series in t is a list of them."""
from fractions import Fraction as F
from itertools import product
from math import comb

def show(name, ok):
    print(("ok      " if ok else "FAILED  ") + name)
    assert ok, name

def clean(p): return {e: v for e, v in p.items() if v}
def add(p, q, s=1):
    r = dict(p)
    for e, v in q.items(): r[e] = r.get(e, 0) + s * v
    return clean(r)
def mul(p, q):
    r = {}
    for a, u in p.items():
        for b, v in q.items():
            e = tuple(i + j for i, j in zip(a, b)); r[e] = r.get(e, 0) + u * v
    return clean(r)
def scale(p, c): return clean({e: c * v for e, v in p.items()})
def one(k): return {(0,) * k: 1}
def low(p): return min(p.values(), default=0)
def S(k, idx=None):
    """sum of x_i + 1/x_i over the indices in idx"""
    r = {}
    for i in (range(k) if idx is None else idx):
        for s in (1, -1): r[tuple(s if j == i else 0 for j in range(k))] = 1
    return r
def H(k, w, N, idx=None):
    """coefficients of 1/(1 - S t + w t^2) up to t^N"""
    s = S(k, idx); L = [one(k), s]
    while len(L) <= N: L.append(add(mul(s, L[-1]), L[-2], -w))
    return L[:N + 1]
def Nser(k, w, N):
    """coefficients of (S t - 2 w t^2)/(1 - S t + w t^2)"""
    h = H(k, w, N); s = S(k)
    return [{}] + [add(mul(s, h[n - 1]), h[n - 2] if n > 1 else {}, -2 * w) for n in range(1, N + 1)]
def smul(A, B):
    R = []
    for n in range(len(A)):
        r = {}
        for i in range(n + 1): r = add(r, mul(A[i], B[n - i]))
        R.append(r)
    return R
def sadd(A, B, s=1): return [add(a, b, s) for a, b in zip(A, B)]
def shift(A, m): return ([{}] * m + A)[:len(A)]
def const(L, N): return (list(L) + [{}] * (N + 1))[:N + 1]
def first_negative(L): return next((n for n, p in enumerate(L) if low(p) < 0), None)
def cheb(kind, k, c, n):
    """T_n or U_n at (c/2k) S, directly from the recursion"""
    z = scale(S(k), F(c) / (2 * k)); L = [one(k), scale(z, 1 if kind == "T" else 2)]
    while len(L) <= n: L.append(add(scale(mul(z, L[-1]), 2), L[-2], -1))
    return L[n]

print("1. The example: T_2 for two variables")
p = cheb("T", 2, F(6, 5), 2)
show("c = 6/5: the constant coefficient is -7/25, all others are positive",
     p[(0, 0)] == F(-7, 25) and all(v > 0 for e, v in p.items() if e != (0, 0)))
show("constant coefficient of T_2 is c^2/k - 1, of U_2 it is 2c^2/k - 1 (k <= 5, several c)",
     all(cheb("T", k, c, 2).get((0,) * k, 0) == F(c) ** 2 / k - 1 and
         cheb("U", k, c, 2).get((0,) * k, 0) == 2 * F(c) ** 2 / k - 1
         for k in range(1, 6) for c in (F(1, 2), F(6, 5), F(3, 2), 2, 3)))

print("2. The two generating functions, with w = (k/c)^2")
ok = True
for k, c in ((1, F(3, 2)), (2, F(6, 5)), (3, F(5, 4))):
    l = k / F(c); h = H(k, l * l, 6); m = Nser(k, l * l, 6)
    ok &= all(h[n] == scale(cheb("U", k, c, n), l ** n) for n in range(7))
    ok &= all(m[n] == scale(cheb("T", k, c, n), 2 * l ** n) for n in range(1, 7))
show("they agree with the recursions for T_n and U_n", ok)

print("3. At the bound nothing is negative")
for k, N in ((1, 30), (2, 24), (3, 13), (4, 9), (5, 7)):
    show(f"T: k = {k}, c = sqrt({k}), n <= {N}", first_negative(Nser(k, k, N)) is None)
for k, N in ((2, 24), (3, 13), (4, 9), (5, 7)):
    show(f"U: k = {k}, c = sqrt({k}/2), n <= {N}", first_negative(H(k, 2 * k, N)) is None)
show("U: k = 1, c = 1, n <= 30", first_negative(H(1, 1, 30)) is None)
show("U: k = 1, c^2 = 1/2 is not enough: first negative coefficient at n = 3", first_negative(H(1, 2, 12)) == 3)

print("4. A little below the bound T_2 and U_2 fail")
show("T: k = 1..5, w = k + 1/100", all(first_negative(Nser(k, k + F(1, 100), 2)) == 2 for k in range(1, 6)))
show("U: k = 1..5, w = 2k + 1/100", all(first_negative(H(k, 2 * k + F(1, 100), 2)) == 2 for k in range(1, 6)))

print("5. Gluing: G = AB/(1 - (A-1)(B-1))")
N = 7; A = H(4, 4, N, (0, 1)); B = H(4, 4, N, (2, 3)); u = const([one(4)], N)
a, b = sadd(A, u, -1), sadd(B, u, -1)
show("A * B = H * (1 - (A-1)(B-1)) for 2 + 2 variables up to t^7",
     smul(A, B) == smul(H(4, 8, N), sadd(u, smul(a, b), -1)))
n1, n2 = (smul(const([{}, S(4, i), scale(one(4), -8)], N), q) for i, q in (((0, 1), A), ((2, 3), B)))
show("the same for T: N * (1 - (A-1)(B-1)) = N1 B + N2 A",
     smul(Nser(4, 8, N), sadd(u, smul(a, b), -1)) == sadd(smul(n1, B), smul(n2, A)))
h, m, d = H(2, 2, N), Nser(2, 2, N), F(1, 2); f = sadd(const([one(2)], N), shift([scale(q, d) for q in h], 2), -1)
show("smaller w (Lemma 1), k = 2, from w = 2 to w = 3/2, d = 1/2: H'(1 - d t^2 H) = H, N'(1 - d t^2 H) = N + 2d t^2 H",
     smul(H(2, 2 - d, N), f) == h and smul(Nser(2, 2 - d, N), f) == sadd(m, shift([scale(q, 2 * d) for q in h], 2)))

print("6. Two variables: squares of Krawtchouk numbers")
def kraw(n, i, j): return sum((-1) ** a * comb(i, a) * comb(n - i, j - a) for a in range(j + 1))
def two(n):
    r = {}
    for i in range(n + 1):
        for j in range(n + 1): r[(n - i - j, j - i)] = r.get((n - i - j, j - i), 0) + kraw(n, i, j) * kraw(n, j, i)
    return clean(r)
h = H(2, 4, 16)
show("the formula agrees with the recursion for n <= 16", all(two(n) == h[n] for n in range(17)))
show("C(n,i) K(i,j) = C(n,j) K(j,i) for n <= 16", all(comb(n, i) * kraw(n, i, j) == comb(n, j) * kraw(n, j, i)
     for n in range(17) for i in range(n + 1) for j in range(n + 1)))

print("7. Three variables: every step up to t^10")
N = 10; s = S(2); I = one(2); W = H(2, 4, N); u = const([I], N)
eta = [I, s]
for n in range(2, N + 1):
    r = add(mul(s, eta[-1]), eta[-2], -6)
    for i in range(n - 1): r = add(r, mul(eta[i], eta[n - 2 - i]))
    eta.append(r)
s2 = mul(s, s); mu = sadd(eta, u, -1)
D = sadd(smul(mu, mu), const([{}, {}, s2], N), -1)
M = sadd(sadd(mu, const([{}, s], N), -1), const([{}, {}, I], N))
X0 = sadd(W, const([I, s, {}, s], N), -1)
dl = const([{}, s, scale(I, -1)], N)
Z = const([{}] * 4 + [scale(I, 4), scale(s, 4)], N)
K = sadd(sadd(W, u, -1), shift([scale(q, 3) for q in W], 2))
Fs = sadd(smul(dl, X0), const([{}, {}, {}, s], N), -1)
show("eta itself has exactly one negative coefficient, the constant -1 at t^2",
     [(n, e, v) for n, q in enumerate(eta) for e, v in q.items() if v < 0] == [(2, (0, 0), -1)])
def pq(i, j):
    """p_i q_j with p_0 = q_0 = 1"""
    return {(a, b): 1 for a in {i, -i} for b in {j, -j}}
def total(*L):
    r = {}
    for c, q in L: r = add(r, q, c)
    return r
s3, s4 = mul(s2, s), mul(s2, s2)
show("s^2 - 4, s^3 - 9s, s^4 - 10s^2 + 4 in p_m and q_m",
     total((1, s2), (-4, I)) == total((1, pq(2, 0)), (1, pq(0, 2)), (2, pq(1, 1))) and
     total((1, s3), (-9, s)) == total((1, pq(3, 0)), (1, pq(0, 3)), (3, pq(2, 1)), (3, pq(1, 2))) and
     total((1, s4), (-10, s2), (4, I)) == total((1, pq(4, 0)), (1, pq(0, 4)), (6, pq(2, 0)), (6, pq(0, 2)),
                                                (4, pq(1, 1)), (4, pq(3, 1)), (4, pq(1, 3)), (6, pq(2, 2))))
show("the first terms of W, X0 and F",
     W[2:5] == [total((1, s2), (-4, I)), total((1, s3), (-8, s)), total((1, s4), (-12, s2), (16, I))] and
     X0[:5] == [{}, {}, W[2], total((1, s3), (-9, s)), W[4]] and
     Fs[:5] == [{}, {}, {}, total((1, s3), (-5, s)), total((1, s4), (-10, s2), (4, I))])
show("(st - t^2) W = W - 1 + 3t^2 W", smul(dl, W) == K)
show("M = X0 + W(4t^4 + 4t^5 s + t^2 D)", M == sadd(X0, smul(W, sadd(Z, shift(D, 2)))))
show("D = 2F + 2K(4t^4 + 4t^5 s + t^2 D) + M^2 + t^4",
     D == sadd(sadd(sadd([scale(q, 2) for q in Fs], [scale(q, 2) for q in smul(K, sadd(Z, shift(D, 2)))]), smul(M, M)),
               const([{}] * 4 + [I], N)))
Q = smul(eta, eta)
show("K, X0, F, M, D, eta^2 - 1 have no negative coefficient",
     all(first_negative(q) is None for q in (K, X0, Fs, M, D, sadd(Q, u, -1))))
q = sadd(Q, u, -1); G = [I]
while len(G) <= N: G.append(total(*((1, mul(Q[i], G[len(G) - 2 - i])) for i in range(len(G) - 1))))
B = smul(eta, G); g = smul(q, G)
show("q = 2st + (s^2 - 2)t^2 + 2M + D, G - t^2 G = 1 + t^2 q G, B = eta G = 1 + t^2 q G + (st + M) G >= 0",
     q == sadd(sadd(const([{}, scale(s, 2), total((1, s2), (-2, I))], N), [scale(v, 2) for v in M]), D) and
     sadd(G, shift(G, 2), -1) == sadd(u, shift(g, 2)) and
     B == sadd(sadd(u, shift(g, 2)), smul(sadd(const([{}, s], N), M), G)) and first_negative(B) is None)
N3 = 8; lift = lambda q, j: {(a, b, j): v for (a, b), v in q.items()}
P = [[I] + [{}] * N3]
for _ in range(N3 + 1): P.append(smul(P[-1], eta[:N3 + 1]))
R = [dict() for _ in range(N3 + 1)]
for i in range(N3 + 1):
    for j in range(N3 + 1 - i):
        for n, q in enumerate(shift(P[i + j + 1], i + j)): R[n] = add(R[n], lift(q, i - j))
show("eta/((1 - z t eta)(1 - t eta/z)) = 1/(1 - (s + z + 1/z)t + 6t^2) up to t^8", R == H(3, 6, N3))
BP = [B[:N3 + 1]]
while len(BP) <= N3: BP.append(smul(BP[-1], eta[:N3 + 1]))
show("the part of this series with z^m is t^m eta^m B, for m <= 8",
     all([{e[:2]: v for e, v in q.items() if e[2] == m} for q in R] == shift(BP[m], m) for m in range(N3 + 1)))

print("8. Reduced and cyclically reduced words in the free group")
def count(r, n, cyclic=True):
    L = [i for i in range(-r, r + 1) if i]; C = {}
    def go(w, e):
        if len(w) == n:
            if not cyclic or w[0] != -w[-1]: C[tuple(e)] = C.get(tuple(e), 0) + 1
            return
        for a in L:
            if w and w[-1] == -a: continue
            e[abs(a) - 1] += 1 if a > 0 else -1; go(w + [a], e); e[abs(a) - 1] -= 1 if a > 0 else -1
    go([], [0] * r); return C
for r, N in ((2, 8), (3, 6)):
    m = Nser(r, 2 * r - 1, N)
    show(f"formula (3) of the preprint, r = {r}, lengths 1..{N}",
         all(count(r, n) == add(m[n], one(r), (r - 1) * (1 + (-1) ** n)) for n in range(1, N + 1)))
    show(f"r = {r}: without the correction term only the constant for length 2 is negative: {-2 * (r - 1)}",
         [(n, e, v) for n in range(1, N + 1) for e, v in m[n].items() if v < 0] == [(2, (0,) * r, -2 * (r - 1))])
    show(f"r = {r}: at least 4r(r-1) = {4 * r * (r - 1)} words with exponent sums 0 for every even length from 4 on",
         all(count(r, n)[(0,) * r] >= 4 * r * (r - 1) for n in range(4, N + 1, 2)))
    h = H(r, 2 * r - 1, N)
    show(f"r = {r}: reduced words are counted by (1 - t^2)/(1 - S t + (2r-1) t^2)",
         all(count(r, n, False) == add(h[n], h[n - 2] if n > 1 else {}, -1) for n in range(1, N + 1)))

print("9. Planted errors: false statements must be recognised as false")
show("T with the bound of U (k = 2, w = 4) has a negative coefficient", first_negative(Nser(2, 4, 6)) is not None)
show("U with w = 2k + 1 (k = 3) has a negative coefficient", first_negative(H(3, 7, 6)) is not None)
show("c = 1.01 is not enough for T with two variables", low(cheb("T", 2, F(101, 100), 2)) < 0)
show("gluing without the -1 is wrong", smul(A, B) != smul(H(4, 8, 7), sadd(const([one(4)], 7), smul(A, B), -1)))
print("ALL CHECKS PASS")
