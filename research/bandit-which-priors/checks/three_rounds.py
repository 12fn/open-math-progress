"""Three rounds, two of three arms per round: certificate search and exact check of the two inequalities (I1), (I2) of proof.md, Theorem E.
Variables a, b, T > 0 (current odds after the first card of the common arm) and three cards u1 <= u2 <= u3. T = 1 by scaling.
D(u,x,y) = (a-b)u + x[(a-b)(u-1) - m1 + m2] - G1 + G2, summed over the six orders of the cards.
 m1 = lo(au, b, T), G1 = lo(i x, j y, m1) with i, j the other two weights of that state (in the fixed order a, b, T); m2, G2 the same for (a, bu, T).
 (I1): lo = min, a >= b, claim sum >= 0.   (I2): lo = max, a <= b, claim sum <= 0.
Method: log-space cones, exact generators; a leaf is a cone on which all lo's are decided and the polynomial is an explicit nonnegative
combination of monomials, of p - q with p >= q on the cone, and of p + s - q - r with ps = qr, p >= q, p >= r on the cone (this is (p-q)(p-r)/p).
The tree of cuts and the combinations are written to three_rounds_cert_MODE.json, for check_three_rounds.py (written separately, other method).
The combination is found by a linear program in floating point and then verified with fractions.
Usage: three_rounds.py MODE OUT.json, with MODE 1 or 2."""
import sys, itertools, time
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
if len(sys.argv) != 3 or sys.argv[1] not in ("1", "2"): sys.exit("usage: three_rounds.py MODE OUT.json, MODE 1 or 2")
import numpy as np
from scipy.optimize import linprog
DIM = 5                                     # exponents of a, b, u1, u2, u3
mode = int(sys.argv[1]); LIMIT = 1e9
add = lambda p, q: tuple(x+y for x, y in zip(p, q)); sub = lambda p, q: tuple(x-y for x, y in zip(p, q))
dot = lambda p, q: sum(x*y for x, y in zip(p, q))
E = [tuple(int(i == j) for j in range(DIM)) for i in range(DIM)]; A, B, U = E[0], E[1], E[2:]; ONE = (0,)*DIM
class Split(Exception): pass
from math import gcd, lcm
def norm(v):
    g = 0
    for x in v: g = gcd(g, x)
    return tuple(x//g for x in v)
class Cone:
    """pointed cone {z : h.z >= 0 for h in H} in R^5 with its extreme rays."""
    def __init__(s, H, R): s.H, s.R = H, R; s.cache = {}
    def sign(s, v):                         # 1: v>=0 on the cone, -1: v<=0, 0: both signs
        if v in s.cache: return s.cache[v]
        d = [dot(v, r) for r in s.R]; t = 1 if min(d) >= 0 else -1 if max(d) <= 0 else 0
        s.cache[v] = t; return t
    def cut(s, h):                          # intersection with h >= 0 (h of both signs on s)
        val = [(dot(h, r), r) for r in s.R]; act = {r: frozenset(i for i, g in enumerate(s.H) if dot(g, r) == 0) for _, r in val}
        new = [r for d, r in val if d >= 0]
        for d1, p in val:
            if d1 <= 0: continue
            for d2, q in val:
                if d2 >= 0: continue
                com = act[p] & act[q]
                if len(com) < DIM-2: continue
                if any(com <= act[r] for _, r in val if r != p and r != q): continue
                new.append(norm(tuple(d1*y - d2*x for x, y in zip(p, q))))
        return Cone(s.H + [h], sorted(set(new)))
def simplicial(H):                          # H: 5 independent vectors
    M = [[F(x) for x in h] + [F(int(i == j)) for j in range(DIM)] for i, h in enumerate(H)]; R = []
    for j in range(DIM):                    # inverse by elimination
        k = next(r for r in range(j, DIM) if M[r][j]); M[j], M[k] = M[k], M[j]; d = M[j][j]; M[j] = [x/d for x in M[j]]
        for r in range(DIM):
            if r != j: e = M[r][j]; M[r] = [x-e*y for x, y in zip(M[r], M[j])]
    for j in range(DIM):
        c = [M[i][DIM+j] for i in range(DIM)]; l = lcm(*[x.denominator for x in c]); R.append(norm(tuple(int(x*l) for x in c)))
    return Cone(list(H), R)
def lo(C, L):                               # index of the smallest (mode 1) or largest (mode 2) monomial, or Split
    best = 0
    for i in range(1, len(L)):
        t = C.sign(sub(L[best], L[i]))      # +1: L[best] >= L[i]
        if t == 0: raise Split(sub(L[best], L[i]))
        if (t == 1) == (mode == 1) and L[best] != L[i]: best = i
    return best
def poly(C):
    P = {}
    def ad(m, c): P[m] = P.get(m, 0) + c
    sg = 1 if mode == 1 else -1
    for u, x, y in itertools.permutations(U):
        ad(add(A, u), sg); ad(add(B, u), -sg); ad(add(add(A, u), x), sg); ad(add(add(B, u), x), -sg); ad(add(A, x), -sg); ad(add(B, x), sg)
        for st, s in (((add(A, u), B, ONE), -1), ((A, add(B, u), ONE), 1)):
            k = lo(C, st); rest = [st[i] for i in range(3) if i != k]; ad(add(st[k], x), s*sg)
            three = [add(rest[0], x), add(rest[1], y), st[k]]; ad(three[lo(C, three)], s*sg)
    return {m: c for m, c in P.items() if c}
def certify(C, P):
    """nonnegative combination, or None. Exact verification."""
    M = sorted(P); idx = {m: i for i, m in enumerate(M)}
    if all(c > 0 for c in P.values()): return [[str(c), [[list(m), 1]]] for m, c in P.items()]
    ge = {}
    for p in M:
        for q in M:
            if p != q and C.sign(sub(p, q)) == 1: ge[p, q] = True
    cols = [((p, 1), (q, -1)) for p, q in ge]
    for p in M:
        dn = [q for q in M if (p, q) in ge]
        for q, r in itertools.combinations(dn, 2):
            s = sub(add(q, r), p)
            if s in idx and s != q and s != r: cols.append(((p, 1), (s, 1), (q, -1), (r, -1)))
    cols += [((p, 1),) for p in M]
    G = np.zeros((len(M), len(cols)))
    for j, c in enumerate(cols):
        for m, v in c: G[idx[m], j] += v
    res = linprog(np.ones(len(cols)), A_eq=G, b_eq=[P[m] for m in M], bounds=(0, None), method="highs-ds")
    if res.status != 0: return None
    left = {m: F(c) for m, c in P.items()}; out = []
    for j, v in enumerate(res.x):
        if v > 1e-9:
            q = F(float(v)).limit_denominator(720); assert q > 0
            for m, s in cols[j]: left[m] -= q*s
            out.append([str(q), [[list(m), s] for m, s in cols[j]]])
    assert all(v == 0 for v in left.values()), "rounding"
    return out
stats = dict(leaves=0, splits=0, maxdepth=0, bad=0); t0 = time.time()
def go(C, depth):
    if time.time()-t0 > LIMIT: stats["bad"] += 1; return
    stats["maxdepth"] = max(depth, stats["maxdepth"])
    try: P = poly(C); h = None
    except Split as e: h = e.args[0]
    if h is None:
        cert = certify(C, P)
        if cert is not None:
            stats["leaves"] += 1
            if stats["leaves"] % 2000 == 0: print(stats, round(time.time()-t0), flush=True)
            return {"leaf": cert}
        neg = [m for m in P if P[m] < 0]; pos = [m for m in P if P[m] > 0]
        cand = [sub(p, q) for q in neg for p in pos if C.sign(sub(p, q)) == 0]
        # numeric look for a violation on the cone
        for r in C.R + [tuple(map(sum, zip(*C.R)))]:
            for scale in (0.05, 0.3, 1, 3):
                z = [scale*x for x in r]; v = sum(c*np.exp(dot(m, z)) for m, c in P.items()); size = sum(abs(c)*np.exp(dot(m, z)) for m, c in P.items())
                if not v >= -1e-9*size: print("VIOLATION", [float(np.exp(x)) for x in z], v/size, flush=True); stats["bad"] += 1; return
        if not cand: print("stuck", C.H, P, flush=True); stats["bad"] += 1; return
        # split where the rays disagree most evenly
        def score(h):
            d = [dot(h, r) for r in C.R]; return min(sum(x > 0 for x in d), sum(x < 0 for x in d))
        h = max(cand, key=score)
    stats["splits"] += 1
    return {"cut": norm(h), "yes": go(C.cut(norm(h)), depth+1), "no": go(C.cut(norm(tuple(-x for x in h))), depth+1)}
if __name__ == "__main__":
    base = [sub(A, B) if mode == 1 else sub(B, A), sub(U[1], U[0]), sub(U[2], U[1])]
    trees = []
    for s1 in (1, -1):
        for s2 in (1, -1): trees.append(go(simplicial(base + [tuple(s1*x for x in U[1]), tuple(s2*x for x in A)]), 0))
    print("mode", mode, stats, "seconds", round(time.time()-t0))
    assert stats["bad"] == 0
    import json
    with open(sys.argv[2], "w") as out: json.dump(trees, out, separators=(",", ":"))
    print("inequality proved"); print("pass")
