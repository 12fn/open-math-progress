"""(a) symbolic check of T on R_j, R_j R_k against (4),(5) and the KV contraction shape;
(b) per-cycle-type check of (7) against a literal python brute force, n<=7."""
import itertools, sympy as sp
from math import factorial
from collections import Counter
from hult import moments
x, y, z = t = sp.symbols('x y z'); h = (1, 1, -2)
R = lambda j: x**j + y**j - 2*z**j
def Q(f, i, k):
    return sp.cancel((f - f.subs(t[i], t[k])) / (t[i] - t[k]))
def T(f):
    out = sum(sp.Rational(2, h[i]) * t[i] * sp.diff(f, t[i], 2) + h[i] * sp.diff(f, t[i]) for i in range(3))
    out += 2 * sum(Q(h[k]*t[i]*sp.diff(f, t[i]) - h[i]*t[k]*sp.diff(f, t[k]), i, k) for i in range(3) for k in range(i+1, 3))
    return sp.expand(out)
ok = True
for j in range(1, 9):
    rhs = j*(j-1)*R(j-1) + j*sum(R(a)*R(j-1-a) for a in range(j))
    ok &= sp.expand(T(R(j)) - rhs) == 0
for j in range(1, 6):
    for k in range(1, 6):
        lhs = T(R(j)*R(k)) - (T(R(j))*R(k) + R(j)*T(R(k)))
        ok &= sp.expand(lhs - 4*j*k*R(j+k-1)) == 0
print('identities (4),(5) for j,k small:', ok)

def types(n):
    """literal breakpoint graph cycle types of all rooted signed circular words."""
    C = Counter()
    for perm in itertools.permutations(range(2, n+1)):
        for sg in itertools.product((1, -1), repeat=n-1):
            word = [1] + [a*b for a, b in zip(perm, sg)]
            G = {}
            for i in range(n):
                a, b = word[i], word[(i+1) % n]
                out = 2*(abs(a)-1)+1 if a > 0 else 2*(abs(a)-1)
                inn = 2*(abs(b)-1) if b > 0 else 2*(abs(b)-1)+1
                G[out] = inn; G[inn] = out
            B = {}
            for g in range(n):
                hh, tt = 2*g+1, 2*((g+1) % n); B[hh] = tt; B[tt] = hh
            used = set(); lens = []
            for v in range(2*n):
                if v in used: continue
                L = 0; w = v
                while w not in used:
                    used.add(w); xx = G[w]; used.add(xx); L += 1; w = B[xx]
                lens.append(L)
            C[tuple(sorted(lens))] += 1
    return C

for n in range(1, 8):
    W = moments(n)
    C = types(n)
    bad = 0
    for p, cnt in C.items():
        poly = sp.Poly(sp.expand(sp.prod([R(j) for j in p])), x, y, z)
        lam = sum(int(c) * W[m] for m, c in zip(poly.monoms(), poly.coeffs()))
        m = Counter(p); zp = 1
        for j, mj in m.items(): zp *= j**mj * factorial(mj)
        val = sp.Rational(lam, factorial(n-1) * 2**len(p) * zp)
        bad += val != cnt
    # also types predicted nonzero but absent
    print('n', n, 'types', len(C), 'mismatches', bad, 'total', sum(C.values()))
