"""Independent re-implementation of proof.md (9)-(11), written from the paper only.
Marks are handled by a pluggable ring:  'joint' (dict polys in u,v,w), 'd3'/'d4' (dict polys
in s), or 'modp' (evaluation at a point mod a prime).
usage: hult.py rows N            -> prints d3 and d4 rows for n=1..N (univariate, exact)
       hult.py joint n           -> joint histogram  (o,r1,r2) count
       hult.py modp n u v w p    -> H_n(u,v,w) mod p
"""
import sys
from math import comb, factorial

H = (1, 1, -2)
TWO_OVER_H = (2, 2, -1)

def moments(n):
    """W_n(e) for all triples of sum n, by the plain sum (10) (no prefix trick)."""
    W = {(1, 0, 0): 0, (0, 1, 0): 0, (0, 0, 1): -1}
    for m in range(2, n + 1):
        Wn = {}
        for a in range(m + 1):
            for b in range(m + 1 - a):
                e = (a, b, m - a - b)
                tot = 0
                for i in range(3):
                    if e[i]:
                        c = TWO_OVER_H[i] * e[i] * (e[i] - 1) + H[i] * e[i]
                        f = list(e); f[i] -= 1
                        tot += c * W[tuple(f)]
                for i in range(3):
                    for k in range(i + 1, 3):
                        c = 2 * (H[k] * e[i] - H[i] * e[k])
                        if not c or not e[i]: continue
                        s = 0
                        for r in range(e[i]):
                            f = list(e); f[i] -= r + 1; f[k] += r
                            s += W[tuple(f)]
                        tot += c * s
                Wn[e] = tot
        W = Wn
    return W

# ---- mark rings: polys as dict exponent-tuple -> int ----
def pmul(A, B, mod=None):
    C = {}
    for ea, ca in A.items():
        for eb, cb in B.items():
            e = tuple(x + y for x, y in zip(ea, eb))
            C[e] = C.get(e, 0) + ca * cb
    if mod: C = {e: c % mod for e, c in C.items()}
    return {e: c for e, c in C.items() if c}

def padd(A, B, s=1):
    C = dict(A)
    for e, c in B.items(): C[e] = C.get(e, 0) + s * c
    return {e: c for e, c in C.items() if c}

def mark(j, kind):
    if kind == "joint": return {(j % 2, int(j % 3 == 1), int(j % 3 == 2)): 1}
    if kind == "d3": return {(j // 2,): 1}
    if kind == "d4": return {(2 * (j // 3) + int(j % 3 == 2),): 1}
    raise ValueError

def factors(n, h, kind):
    one = {(0, 0, 0) if kind == "joint" else (0,): 1}
    F = [one]
    for m in range(1, n + 1):
        acc = {}
        for j in range(1, m + 1):
            sc = h * 2 ** (j - 1) * factorial(m - 1) // factorial(m - j)
            acc = padd(acc, {e: sc * c for e, c in pmul(mark(j, kind), F[m - j]).items()})
        F.append(acc)
    return F

def evaluate(n, kind, W=None):
    W = W or moments(n)
    F1, F2 = factors(n, 1, kind), factors(n, -2, kind)
    num = {}
    for a in range(n + 1):
        for b in range(n + 1 - a):
            c = n - a - b
            w = W[(a, b, c)]
            if not w: continue
            mult = factorial(n) // (factorial(a) * factorial(b) * factorial(c))
            t = pmul(pmul(F1[a], F1[b]), F2[c])
            num = padd(num, {e: w * mult * x for e, x in t.items()})
    den = 2 ** n * factorial(n) * factorial(n - 1)
    out = {}
    for e, x in num.items():
        assert x % den == 0, ("non-integral", n, e)
        out[e] = x // den
    assert all(v > 0 for v in out.values())
    assert sum(out.values()) == 2 ** (n - 1) * factorial(n - 1)
    return out

def rows(n, W=None):
    d3 = evaluate(n, "d3", W)
    g = evaluate(n, "d4", W)
    r3 = [d3.get((i,), 0) for i in range(n // 2 + 1)]
    r4 = [0] * ((n + 1) // 3 + 1)
    for (gg,), c in g.items(): r4[(gg + 1) // 2] += c
    return r3, r4

def modp(n, u, v, w, p):
    W = moments(n)
    def mk(j): return (u if j % 2 else 1) * (v if j % 3 == 1 else 1) * (w if j % 3 == 2 else 1) % p
    def fac(h):
        F = [1]
        for m in range(1, n + 1):
            F.append(sum(h * 2 ** (j - 1) * factorial(m - 1) // factorial(m - j) * mk(j) * F[m - j] for j in range(1, m + 1)) % p)
        return F
    F1, F2 = fac(1), fac(-2)
    num = sum(W[(a, b, n - a - b)] * factorial(n) // (factorial(a) * factorial(b) * factorial(n - a - b)) * F1[a] * F1[b] * F2[n - a - b]
              for a in range(n + 1) for b in range(n + 1 - a))
    den = 2 ** n * factorial(n) * factorial(n - 1)
    return num * pow(den, -1, p) % p

if __name__ == "__main__":
    if sys.argv[1] == "rows":
        for n in range(1, int(sys.argv[2]) + 1):
            r3, r4 = rows(n)
            print("d3", n, *r3); print("d4", n, *r4); sys.stdout.flush()
    elif sys.argv[1] == "joint":
        n = int(sys.argv[2])
        for e, c in sorted(evaluate(n, "joint").items()): print(n, *e, c)
    elif sys.argv[1] == "modp":
        print(modp(*map(int, sys.argv[2:7])))
