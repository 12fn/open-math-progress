"""Rigorous bounds for the long-run current of the open exclusion process with piecewise constant periodic rates.
Whole-number arithmetic: a number is an integer divided by 2^BITS. Everything that is rounded is nonnegative and rounded
DOWN, so every matrix below is a true entrywise lower bound. (cert_L3.py also uses nonnegative lower bounds, but a fixed
point and a contraction; here there is neither.)
Method. State vector = probabilities of the 2^L configurations + two counters, a_0 * (time with site 1 empty) and
a_0 * (time with site 1 full). The two add up to the integral of a_0, which is known exactly. This gives an UPPER bound for
the first counter from the lower bound for the second one.
If c_j = expected entries in one period from configuration j, P = true period map, h any row, then for the periodic law p:
c.p = sum_j p_j (c_j + (hP)_j - h_j), because Pp = p. So the current per period lies between the least and the largest of these
numbers. With h >= 0 a lower bound for P gives a lower bound; with h <= 0 it gives an upper bound."""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
if not __debug__: raise SystemExit("do not run with -O: it switches the checks off")
if __name__ == "__main__" and len(sys.argv) > 1: raise SystemExit("unknown argument")

BITS = 224
ONE = 1 << BITS
getcontext().prec = 90

def moves(L):
    """(from, to, bond); bit i-1 of a configuration is site i"""
    out = []
    for s in range(1 << L):
        if not s & 1: out.append((s, s | 1, 0))
        for k in range(1, L):
            if s >> (k - 1) & 1 and not s >> k & 1: out.append((s, s ^ (3 << (k - 1)), k))
        if s >> (L - 1) & 1: out.append((s, s ^ (1 << (L - 1)), L))
    return out

def down(x): return x.numerator * ONE // x.denominator

def product(X, Y):
    """X*Y rounded down; all entries >= 0"""
    cols = list(zip(*Y)); out = []
    for row in X:
        nz = [(k, u) for k, u in enumerate(row) if u]
        out.append([sum(u * c[k] for k, u in nz) >> BITS for c in cols])
    return out

def phase(L, r, t):
    """lower bound for exp(t * generator with the two counters), as columns 'from', rows 'to'"""
    n = 1 << L; size = n + 2; mv = moves(L)
    assert len(r) == L + 1 and min(r) > 0 and t > 0, "rates and times must be positive"
    G = [[F(0)] * size for _ in range(size)]
    for s, u, k in mv: G[u][s] += r[k]; G[s][s] -= r[k]
    c = max(-G[s][s] for s in range(n))
    for s in range(n): G[n + (s & 1)][s] = r[0]                # counter n: site 1 empty, counter n+1: site 1 full
    for i in range(size): G[i][i] += c
    assert min(min(row) for row in G) >= 0
    squarings = 0; h = t
    while c * h > F(1, 2): h /= 2; squarings += 1
    K = [[down(x * h) for x in row] for row in G]
    term = [[ONE if i == j else 0 for j in range(size)] for i in range(size)]; total = [row[:] for row in term]
    for m in range(1, 46):
        term = [[x // m for x in row] for row in product(term, K)]
        total = [[x + y for x, y in zip(a, b)] for a, b in zip(total, term)]
    x = c * h; e = q = F(1)                                    # e^{-ch} from below: 1/(partial sum + bound for the tail)
    for m in range(1, 41): q *= x / m; e += q
    small = down(1 / (e + 2 * q)); assert 0 < small < ONE
    total = [[y * small >> BITS for y in row] for row in total]
    for _ in range(squarings): total = product(total, total)
    return total

def solve_exact(M, b):
    n = len(b); M = [row[:] + [x] for row, x in zip(M, b)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c]); M[c], M[p] = M[p], M[c]
        q = M[c][c]; M[c] = [x / q if x else x for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                q = M[i][c]; M[i] = [x - q * y if y else x for x, y in zip(M[i], M[c])]
    return [row[-1] for row in M]

def steady_current(r):
    """exact current at constant rational rates, from the balance equations; the same on every bond"""
    L = len(r) - 1; n = 1 << L; G = [[F(0)] * n for _ in range(n)]; mv = moves(L)
    for s, u, k in mv: G[u][s] += r[k]; G[s][s] -= r[k]
    p = solve_exact(G[:-1] + [[F(1)] * n], [F(0)] * (n - 1) + [F(1)])
    assert min(p) > 0 and all(sum(a * x for a, x in zip(row, p)) == 0 for row in G), "stationary law"
    J = [sum(r[k] * p[s] for s, u, k in mv if k == b) for b in range(L + 1)]
    assert len(set(J)) == 1; return J[0]

def period_map(phases):
    """lower bound for the map of one period (with counters), first phase first"""
    L = len(phases[0][0]) - 1; M = None
    for r, t in phases:
        E = phase(L, r, t); M = E if M is None else product(E, M)
    return M

def means(phases):
    T = sum(t for _, t in phases); return tuple(sum(r[k] * t for r, t in phases) / T for k in range(len(phases[0][0])))

def current_bounds(phases, M=None):
    """fractions lo <= J_per <= hi"""
    L = len(phases[0][0]) - 1; n = 1 << L; T = sum(t for _, t in phases); M = M or period_map(phases)
    entries = sum(r[0] * t for r, t in phases); top = -down(-entries)          # integral of a_0, rounded up
    D = lambda x: Decimal(x) / ONE
    # any row h is allowed; a good one solves h(P-1) + c = const with h_0 = 0
    A = [[D(M[i][j]) - (i == j) for i in range(1, n)] + [Decimal(-1)] for j in range(n)]; b = [-D(M[n][j]) for j in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(A[i][c])); A[c], A[p] = A[p], A[c]; b[c], b[p] = b[p], b[c]
        for i in range(c + 1, n):
            q = A[i][c] / A[c][c]
            if q: A[i] = [x - q * y for x, y in zip(A[i], A[c])]; b[i] -= q * b[c]
    z = [Decimal(0)] * n
    for i in reversed(range(n)): z[i] = (b[i] - sum(A[i][k] * z[k] for k in range(i + 1, n))) / A[i][i]
    h = [0] + [int(x * ONE) for x in z[:-1]]
    up = [x - min(h) for x in h]; dn = [x - max(h) for x in h]; assert min(up) >= 0 >= max(dn)
    lo = min(M[n][j] + (sum(up[i] * M[i][j] for i in range(n)) >> BITS) - up[j] for j in range(n))
    hi = max(top - M[n + 1][j] - (sum(-dn[i] * M[i][j] for i in range(n)) >> BITS) - dn[j] for j in range(n))
    assert lo <= hi, "the bounds cross"
    return F(lo, ONE) / T, F(hi, ONE) / T

def overlap(M, L, periods_log2):
    """lower bound for sum_i min_j (P^n)_ij, n = 2^periods_log2: over n periods the distance of two laws shrinks by 1 - overlap"""
    n = 1 << L; P = [row[:n] for row in M[:n]]
    for _ in range(periods_log2): P = product(P, P)
    k = F(sum(min(row) for row in P), ONE); assert 0 < k <= 1, "overlap"
    return k

def protocol(*rows):
    """rows 'duration: rate rate ...' with decimal or fractional numbers"""
    return [(tuple(F(x) for x in row.split(":")[1].split()), F(row.split(":")[0])) for row in rows]

if __name__ == "__main__":
    lo, hi = current_bounds(protocol("1/5: 19/20 15 1/20 1", "1/5: 1/20 15 19/20 1"))
    assert abs(lo - F("0.28325625383722862022757")) < F(1, 10**22) and hi - lo < F(1, 10**40); print("Theorem 1 again: %.15f" % lo)
    # constant rates in two phases must give the steady current
    r = "2 3 1/2 5"; lo, hi = current_bounds(protocol("1/3: " + r, "2: " + r)); J = steady_current(tuple(map(F, r.split())))
    assert lo <= J <= hi and hi - lo < F(1, 10**40); print("constant rates: %.15f" % J)
    print("CHECK PASSED")
