#!/usr/bin/env python3
"""Exact checker for proof.md.  Standard library only; integers and Fractions, no floats.
Usage: python3 checks/check.py [certificate.json]      exit code 0 = everything verified."""
import json, sys, os
from fractions import Fraction as Q
from itertools import permutations, combinations

here = os.path.dirname(os.path.abspath(__file__))

def need(ok, msg):
    if not ok:
        raise SystemExit("REJECTED: " + msg)

# ---------- polynomials in t, low degree first ----------
def add(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]
def mul(a, b):
    r = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def power(a, n):
    r = [Q(1)]
    for _ in range(n): r = mul(r, a)
    return r
def shift(a, c):                       # a(s+c) as a polynomial in s
    r = [Q(0)]
    for x in reversed(a): r = add(mul(r, [Q(c), Q(1)]), [Q(x)])
    return r
def ev(a, x):
    r = Q(0)
    for c in reversed(a): r = r * x + c
    return r
class RF:                              # rational function num/den
    def __init__(s, n, d=(1,)): s.n = [Q(x) for x in n]; s.d = [Q(x) for x in d]
    def __add__(s, o): return RF(add(mul(s.n, o.d), mul(o.n, s.d)), mul(s.d, o.d))
    def __sub__(s, o): return RF(add(mul(s.n, o.d), mul(o.n, s.d), -1), mul(s.d, o.d))
    def at(s, x): return ev(s.n, x) / ev(s.d, x)
def positive_from_41(f, msg):
    """f(t) > 0 for every real t >= 41: after t = 41+s all coefficients are >= 0, constants > 0."""
    n, d = shift(f.n, 41), shift(f.d, 41)
    need(min(d) >= 0 and d[0] > 0, msg + " (denominator)")
    need(min(n) >= 0 and n[0] > 0, msg)
t = [0, 1]
def tp(k): return power(t, k)
def total(fs):
    r = RF([0])
    for f in fs: r = r + f
    return r

SPEC = [(5, 1), (2, 16), (-1, 10), (-3, 9)]
SYL = total(RF([m], [-l, 1]) for l, m in SPEC)

def moments_check():
    m = [sum(k * l**j for l, k in SPEC) for j in range(7)]
    need(m == [36, 0, 180, 0, 1620, 1440, 23220], "Sylvester moments")

# ---------- analytic exclusions, for every t >= 41 ----------
def series(ms):                        # sum m_j / t^(j+1)
    return total(RF([m], tp(j + 1)) for j, m in enumerate(ms))

def exclusions():
    # e >= 32
    positive_from_41(series([36, 0]) + RF([180 + 32], mul(tp(2), [7, 1])) - SYL, "case e >= 32")
    # e = 4, 8, ..., 28
    for e in range(4, 32, 4):
        m3 = -6 * Q(e, 4) * (5 + Q(e, 2))
        positive_from_41(series([36, 0, 180 + e, m3]) - SYL, "case e = %d" % e)
    # e = 0 with a triangle
    positive_from_41(series([36, 0, 180, 6, 1620]) - SYL, "case e = 0 with a triangle")
    # e = 0, no triangle, q >= 2 squares: value at q = 2, and the slope in q
    def low(q):
        m4 = 1620 + 8 * q
        m6 = 18 * m4 - 81 * 180 + 6400
        return series([36, 0, 180, 0, m4, 1080 - 40 * q]) + RF([m6], mul(tp(6), [5, 1]))
    positive_from_41(low(2) - SYL, "case q = 2")
    positive_from_41(low(3) - low(2), "monotonicity in q")

def hermite(nodes, m):
    """Lower bound for sum 1/(t-l) over the 35 non-principal eigenvalues with moments m[0..5],
    from  1/(t-l) = (P(t)-P(l))/(P(t)(t-l)) + P(l)/(P(t)(t-l)),  P(l) = prod (l-node)^2."""
    Pn = [Q(1)]
    for n in nodes: Pn = mul(Pn, mul([-n, 1], [-n, 1]))
    # (P(t)-P(l))/(t-l) = sum_j Pn[j] * sum_{i<j} l^i t^(j-1-i)
    num = [Q(0)] * 6
    for j in range(1, 7):
        for i in range(j): num[j - 1 - i] += Pn[j] * m[i]
    return RF(num, Pn)

def nonprincipal(q, p):
    return [35, -5, 180 - 25, -125, 1620 + 8 * q - 625, 10 * p - 3125]

def q1_case(c):
    # pentagon count: 12 S >= 32*13, 5p >= 32*15 + 4*10 + S
    S = -(-(32 * 13) // 12); p = -(-(520 + S) // 5)
    need(c["p_min_q1"] <= p, "pentagon bound claimed for q = 1")
    f = hermite([Q(x) for x in c["nodes_q1"]], nonprincipal(1, c["p_min_q1"])) + RF([1], [-5, 1])
    positive_from_41(f - SYL, "case q = 1")

def q0_case():
    # h(l) = (l-2)^2 (l+1)^2 (l+3); sum of h over the 35 eigenvalues = 10 (p - 144)
    h = mul(mul(power([-2, 1], 2), power([1, 1], 2)), [3, 1])
    for p in (100, 144, 200):
        m = nonprincipal(0, p)
        need(sum(a * b for a, b in zip(h, m)) == 10 * (p - 144), "h-sum identity")
    need(108 + Q(36 * 5, 5) == 144, "f >= 5 everywhere gives 144")

def ceiling(c):
    S = -(-(36 * 15) // 12); p = 108 + -(-S // 5)
    need(c["p_min_q0"] <= p, "pentagon bound claimed for q = 0")
    f = hermite([Q(x) for x in c["nodes_q0"]], nonprincipal(0, c["p_min_q0"]))
    A = Q(35, 48) / f.at(Q(41))
    need(A <= Q(c["ceiling"]), "general ceiling")
    return A

# ---------- linear algebra ----------
def trace_inverse(M):
    n = len(M); M = [[Q(x) for x in r] + [Q(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for i in range(n):
        k = next(r for r in range(i, n) if M[r][i] != 0); M[i], M[k] = M[k], M[i]
        v = M[i][i]; M[i] = [x / v for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                u = M[r][i]; M[r] = [x - u * y for x, y in zip(M[r], M[i])]
    return sum(M[i][n + i] for i in range(n))

def matmul(A, B):
    C = list(zip(*B)); return [[sum(x * y for x, y in zip(r, c)) for c in C] for r in A]

# ---------- graph facts ----------
def nbrs(edges, n=36):
    N = [set() for _ in range(n)]
    for x, y in edges:
        need(x != y and y not in N[x], "simple graph"); N[x].add(y); N[y].add(x)
    return N
def squares(N):
    s = sum(len(N[x] & N[y]) * (len(N[x] & N[y]) - 1) // 2 for x, y in combinations(range(len(N)), 2))
    return s // 2
def triangle_free(N): return all(not (N[x] & N[y]) for x in range(len(N)) for y in N[x])
def pentagons(N):                      # triangle-free regular graph: closed 5-walks / 10
    n = len(N); A = [[int(y in N[x]) for y in range(n)] for x in range(n)]
    A2 = matmul(A, A); A3 = matmul(A2, A)
    tr = sum(A2[x][y] * A3[x][y] for x in range(n) for y in range(n))
    need(tr % 10 == 0, "closed 5-walk count"); return tr // 10
def far(N, x): return set(range(len(N))) - {x} - N[x] - set().union(*(N[u] for u in N[x]))
def fval(N, x): F = far(N, x); return sum(len(N[y] & F) for y in F) // 2
def lemma_test(N):
    """Sanity test of the two counting lemmas on an actual girth-5 graph."""
    f = [fval(N, x) for x in range(36)]
    need(all(len(far(N, x)) == 10 for x in range(36)), "far-set size")
    need(5 * pentagons(N) == 540 + sum(f), "p = 108 + S/5")
    need(all(sum(f[u] for u in N[x]) >= 15 - 7 * f[x] for x in range(36)), "discharging lemma")
    return f
def drg(N, arr):
    b, cc = arr
    for x in range(36):
        d = {x: 0}; lay = [x]
        while lay:
            nx = []
            for y in lay:
                for z in N[y]:
                    if z not in d: d[z] = d[y] + 1; nx.append(z)
            lay = nx
        need(len(d) == 36, "connected")
        for y in d:
            up = sum(d[z] == d[y] + 1 for z in N[y]); dn = sum(d[z] == d[y] - 1 for z in N[y])
            need(d[y] <= 3 and up == (b + [0])[d[y]] and dn == ([0] + cc)[d[y]], "intersection array")

def design(c):
    reps = c["design"]
    need(len(reps) == 8, "8 replicates")
    for R in reps:
        need(len(R) == 6 and all(len(B) == 6 for B in R), "6 blocks of 6")
        need(sorted(x for B in R for x in B) == list(range(36)), "each replicate is a partition")
    K = [[0] * 36 for _ in range(36)]
    for R in reps:
        for B in R:
            for x in B:
                for y in B: K[x][y] += 1
    N = nbrs([(x, y) for x in range(36) for y in range(x) if K[x][y] == 2])
    need(all(K[x][y] in (1, 2) for x in range(36) for y in range(36) if x != y), "concurrences 1 and 2")
    need(all(len(s) == 5 for s in N), "5-regular")
    need(triangle_free(N) and squares(N) == 0 and pentagons(N) == 144, "girth 5 with 144 pentagons")
    drg(N, ([5, 4, 2], [1, 1, 4]))
    need(all(v == 5 for v in lemma_test(N)), "f = 5 everywhere")
    clean = [B for R in reps for B in R if all(K[x][y] == 1 for x, y in combinations(B, 2))]
    need(set(x for B in clean for x in B) == set(range(36)), "every point in a clean block")
    M = [[(48 if x == y else 0) - K[x][y] for y in range(36)] for x in range(36)]
    T = trace_inverse([[M[x][y] + 1 for y in range(36)] for x in range(36)])   # 41 I - X
    A = Q(35, 48) / (T - Q(1, 36))
    need(A == Q(7007, 8196) and T == SYL.at(Q(41)), "A value of the design")
    return len(clean)

def obstruction(c):
    N = nbrs(c["low_pentagon_graph"])
    need(all(len(s) == 5 for s in N) and triangle_free(N) and squares(N) == 0, "girth-5 graph")
    need(pentagons(N) == c["low_pentagon_count"] < 144, "pentagon count")
    lemma_test(N)
    T = trace_inverse([[(41 if x == y else 0) - int(y in N[x]) for y in range(36)] for x in range(36)])
    need(T < SYL.at(Q(41)), "graph beats Sylvester in the graph relaxation")
    return Q(35, 48) / (T - Q(1, 36))

# ---------- independent cross-check: 6-fold covers of K6 ----------
def covers(limit):
    """All 6-fold covers of K6 with no triangle and at most `limit` squares (0 or 1), up to relabelling:
    fibre 0 matched identically to all, s12 one representative per cycle type.  Built column by column
    (fibre c = the pair of matchings to fibres 1 and 2) and then joined pairwise; every survivor is
    re-tested as a plain graph."""
    I = tuple(range(6)); D = [s for s in permutations(I) if all(s[i] != i for i in I)]
    inv = {s: tuple(s.index(i) for i in I) for s in D}
    mu = lambda a, b: tuple(b[a[i]] for i in I)                # a then b
    fx = {(a, b): sum(b[a[i]] == i for i in I) for a in D for b in D}
    def cyc(s):
        seen, r = set(), []
        for i in I:
            k = 0
            while i not in seen: seen.add(i); i = s[i]; k += 1
            if k: r.append(k)
        return tuple(sorted(r))
    rep = {}
    for s in D: rep.setdefault(cyc(s), s)
    sols = []
    comm = {}
    for s12 in rep.values():
        cols = [(a, b) for a in D for b in D
                if sum(b[s12[i]] == a[i] for i in I) == 0          # triangles 1-2-c
                and sum(b[i] == a[i] for i in I) <= limit          # squares 0-1-c-2
                and fx[s12, b] <= limit and fx[inv[s12], a] <= limit]
        link = {}
        for u, (a, b) in enumerate(cols):
            for v, (a2, b2) in enumerate(cols):
                if v <= u: continue
                good = [s for s in D
                        if all(s[a[i]] != a2[i] and s[b[i]] != b2[i] for i in I)
                        and fx[a, s] <= limit and fx[b, s] <= limit
                        and sum(a[i] == a2[i] for i in I) <= limit and sum(b[i] == b2[i] for i in I) <= limit]
                if good: link[u, v] = good
        nb = {}
        for u, v in link: nb.setdefault(u, set()).add(v)
        for u, v in link:
            for w in nb[u] & nb.get(v, set()):
                for s in link[u, v]:
                    for r in link[v, w]:
                        for z in link[u, w]:
                            if any(r[s[i]] == z[i] for i in I): continue
                            E = [(i, 6 * f + i) for f in range(1, 6) for i in I] + [(6 + i, 12 + s12[i]) for i in I]
                            for f, k in ((3, u), (4, v), (5, w)):
                                E += [(6 + i, 6 * f + cols[k][0][i]) for i in I] + [(12 + i, 6 * f + cols[k][1][i]) for i in I]
                            E += [(18 + i, 24 + s[i]) for i in I] + [(24 + i, 30 + r[i]) for i in I] + [(18 + i, 30 + z[i]) for i in I]
                            N = nbrs(E)
                            if triangle_free(N) and squares(N) <= limit: sols.append(N)
    for N in sols:
        need(squares(N) == 0 and pentagons(N) == 144, "cover with other invariants")
        drg(N, ([5, 4, 2], [1, 1, 4]))
    return len(sols)

def run(cert, with_covers=True, say=print):
    moments_check(); exclusions(); q1_case(cert); q0_case()
    say("exclusions e>=4, triangles, q>=1 and the q=0 identity: verified for all t >= 41")
    A = ceiling(cert); say("general ceiling: A <= %s = %.12f..." % (cert["ceiling"], float(Q(cert["ceiling"]))))
    k = design(cert); say("explicit resolvable design: A = 7007/8196, %d clean blocks covering all points" % k)
    B = obstruction(cert); say("graph with %d pentagons beats Sylvester in the graph relaxation: %.12f > %.12f"
                               % (cert["low_pentagon_count"], float(B), 7007 / 8196))
    if with_covers: say("cover enumeration cross-check: %d solutions, all distance-regular {5,4,2;1,1,4}" % covers(0))

if __name__ == "__main__":
    f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "certificate.json")
    run(json.load(open(f))); print("ALL CHECKS PASSED")
