"""Exact checker for the r-dependent certificates.  Standard library only, rational arithmetic only.

Usage: python3 check_sos.py CERT.json [CERT.json ...]

Notation: q = r-1, x = X sqrt(beta q), y = Y sqrt(beta q), z = q Z, sigma = 10, beta = 8/3.
Scaled Lorenz system:   X' = 10(Y-X),   Y' = (q+1)X - Y - qXZ,   Z' = (8/3)(XY - Z).
Each file covers q0 <= q <= q1 and claims, with t=(q-q0)/(q1-q0),

   (q/q1)(1 - X^2 Z) - d/dt V(X,Y,Z;q)
        = sum_{i=0}^{N} C(N,i) t^i (1-t)^(N-i) * sum_{blocks b with index i} F_b^T G_b F_b,

every G_b symmetric positive definite.  The checker expands both sides as polynomials in
(X,Y,Z,q), compares all coefficients, tests every G_b by exact Gaussian elimination, checks that
every basis polynomial is zero at both equilibria (+-1,+-1,1), that the right-hand side has no other
zero (needed for the equality cases), and that the intervals cover the claimed range.
"""
import sys, json
from fractions import Fraction
from collections import defaultdict

def poly(terms):
    d = defaultdict(Fraction)
    for *e, c in terms:
        if any((not isinstance(k, int)) or k < 0 for k in e): raise ValueError("bad exponent")
        d[tuple(e)] += Fraction(c)
    return d

def times(p, r):
    d = defaultdict(Fraction)
    for a, u in p.items():
        for b, v in r.items(): d[tuple(i + j for i, j in zip(a, b))] += u * v
    return d

def add_to(p, r, c=1):
    for a, u in r.items(): p[a] += c * u

def partial(p, k):
    d = defaultdict(Fraction)
    for a, u in p.items():
        if a[k]:
            b = list(a); b[k] -= 1; d[tuple(b)] += a[k] * u
    return d

VEL = [poly([[0,1,0,0,10],[1,0,0,0,-10]]),
       poly([[1,0,0,1,1],[1,0,0,0,1],[0,1,0,0,-1],[1,0,1,1,-1]]),
       poly([[1,1,0,0,"8/3"],[0,0,1,0,"-8/3"]])]

def positive_definite(rows):
    a = [r[:] for r in rows]; n = len(a)
    for k in range(n):
        if a[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = a[i][k] / a[k][k]
            if f:
                for j in range(k, n): a[i][j] -= f * a[k][j]
    return True

def in_span(target, gens):
    """exact test: is target a rational linear combination of the polynomials gens?"""
    mons = sorted({e for g in gens + [target] for e in g})
    m = [[g.get(e, Fraction(0)) for g in gens] + [target.get(e, Fraction(0))] for e in mons]
    row = 0; w = len(gens)
    for col in range(w):
        piv = next((i for i in range(row, len(m)) if m[i][col]), None)
        if piv is None: continue
        m[row], m[piv] = m[piv], m[row]
        for i in range(row + 1, len(m)):
            f = m[i][col] / m[row][col]
            if f: m[i] = [a - f * b for a, b in zip(m[i], m[row])]
        row += 1
    return all(m[i][w] == 0 for i in range(row, len(m)))

# (X-Y)^2, (Z-1)^2 and (X^2-1)^2 vanish together only at the two equilibria (+-1,+-1,1)
TESTS = [poly([[2,0,0,0,1],[1,1,0,0,-2],[0,2,0,0,1]]), poly([[0,0,2,0,1],[0,0,1,0,-2],[0,0,0,0,1]]),
         poly([[4,0,0,0,1],[2,0,0,0,-2],[0,0,0,0,1]])]
# for degree-4 V the even basis has degree 2, so X^2-1 itself is used there
TESTS4 = TESTS[:2] + [poly([[2,0,0,0,1],[0,0,0,0,-1]])]

def value(p, pt):
    s = Fraction(0)
    for a, u in p.items():
        for x, k in zip(pt, a): u = u * x ** k
        s += u
    return s

def check(path):
    c = json.load(open(path)); q0, q1, N = Fraction(c["q0"]), Fraction(c["q1"]), c["N"]
    if not (0 <= q0 < q1): raise ValueError("bad interval")
    diff = poly([[0,0,0,1,1/q1],[2,0,1,1,-1/q1]])                 # (q/q1)(1-X^2 Z)
    V = poly(c["V"])
    if any(len(e) != 4 for e in V): raise ValueError("V shape")
    for k in range(3): add_to(diff, times(partial(V, k), VEL[k]), -1)
    up = poly([[0,0,0,1,1/(q1-q0)],[0,0,0,0,-q0/(q1-q0)]])       # t
    dn = poly([[0,0,0,1,-1/(q1-q0)],[0,0,0,0,q1/(q1-q0)]])       # 1-t
    one = poly([[0,0,0,0,1]]); per = [defaultdict(Fraction) for _ in range(N + 1)]
    spans = defaultdict(list); seen = set(); sizes = defaultdict(list)
    for b in c["blocks"]:
        i, F = b["i"], [poly([[x, y, z, 0, w] for x, y, z, w in f]) for f in b["basis"]]
        n = len(F); up_tri = b["gram"]
        if not 0 <= i <= N or len(up_tri) != n or any(len(up_tri[k]) != n - k for k in range(n)): raise ValueError("block shape")
        G = [[Fraction(0)] * n for _ in range(n)]
        for k in range(n):
            for j in range(k, n): G[k][j] = G[j][k] = Fraction(up_tri[k][j - k])
        if not positive_definite(G): raise ValueError("Gram block not positive definite")
        for f in F:
            for s in (1, -1):
                if value(f, (Fraction(s), Fraction(s), Fraction(1), Fraction(0))) != 0: raise ValueError("basis not zero at equilibrium")
        for k in range(n):
            g = defaultdict(Fraction)
            for j in range(n): add_to(g, F[j], G[k][j])
            add_to(per[i], times(F[k], g))
        spans[i] += F
        seen.add(i); sizes[i].append(n)
    if seen != set(range(N + 1)): raise ValueError("missing Bernstein index")
    for i in [N] + ([0] if q0 > 0 else []):        # weight t^N > 0 for q > q0, weight (1-t)^N > 0 at q = q0
        if not (all(in_span(p, spans[i]) for p in TESTS) or all(in_span(p, spans[i]) for p in TESTS4)):
            raise ValueError("right-hand side might vanish away from the equilibria")
    binom = 1
    for i in range(N + 1):
        w = one
        for _ in range(i): w = times(w, up)
        for _ in range(N - i): w = times(w, dn)
        add_to(diff, times(per[i], w), -binom)
        binom = binom * (N - i) // (i + 1)
    bad = [e for e, u in diff.items() if u != 0]
    if bad: raise ValueError("identity fails in %d coefficients" % len(bad))
    deg = max(sum(e[:3]) for e, u in V.items() if u)
    print("%s: OK  r in [%s, %s], deg V = %d, Gram sizes %s" % (path, 1 + q0, 1 + q1, deg, [sizes[i] for i in range(N + 1)]), flush=True)
    return q0, q1

if __name__ == "__main__":
    iv = sorted(check(p) for p in sys.argv[1:])
    if not iv: sys.exit("no certificates given")
    lo, hi = iv[0]
    for a, b in iv[1:]:
        if a > hi: sys.exit("GAP between r=%s and r=%s" % (1 + hi, 1 + a))
        hi = max(hi, b)
    print("ALL OK: certificates cover every r in [%s, %s] (use r > 1)" % (1 + lo, 1 + hi))
