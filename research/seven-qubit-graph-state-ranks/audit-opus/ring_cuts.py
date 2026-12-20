"""Independent check of the explicit odd-ring cuts in proof.md §4 for m=3..7.
Uses GF(2) stabilizer formalism (X part x, Z part Gamma x) and GF(2) cut rank
(flattening rank of a graph state on A = 2^{rank_GF2 Gamma[A, V\\A]})."""
from itertools import product

def gf2rank(rows):
    rows = [int(''.join(map(str, r)), 2) for r in rows if any(r)]
    r = 0
    while rows:
        p = max(rows); rows.remove(p)
        if p == 0: continue
        r += 1
        hb = p.bit_length() - 1
        rows = [x ^ p if (x >> hb) & 1 else x for x in rows]
        rows = [x for x in rows if x]
    return r

def run(m):
    n = 2 * m + 1
    adj = [[1 if (i - j) % n in (1, n - 1) else 0 for j in range(n)] for i in range(n)]
    def word(x):
        z = [sum(adj[i][j] * x[j] for j in range(n)) % 2 for i in range(n)]
        return ''.join('IXZY'[x[i] + 2 * z[i]] for i in range(n))
    def cutrank(A):
        B = [i for i in range(n) if i not in A]
        return gf2rank([[adj[a][b] for b in B] for a in A])
    def on(S):
        # all nonidentity stabilizer words supported in S: x supported in S, and z vanishes off S
        out = []
        Sset = set(S)
        for bits in product((0, 1), repeat=len(S)):
            if not any(bits): continue
            x = [0] * n
            for s, b in zip(S, bits): x[s] = b
            w = word(x)
            if all(w[i] == 'I' for i in range(n) if i not in Sset): out.append(w)
        return out
    refl = lambda i: 0 if i == 0 else n - i
    def mk(spec):
        w = ['I'] * n
        for i, a in spec.items(): w[i] = a
        return ''.join(w)
    def reflw(w):
        return ''.join(w[refl(i)] for i in range(n))
    def conflict(P, Q):
        return any(a != b and 'I' not in (a, b) for a, b in zip(P, Q))
    ok = True; msgs = []
    def cut(A, P, Qp, axis):
        nonlocal ok
        A = sorted(A); B = [i for i in range(1, n) if i not in A]
        fa, fb = cutrank(A), cutrank(B)
        wa, wb = on([0] + A), on([0] + B)
        good = fa == m and fb == m and wa == [P] and wb == [Qp] and P[0] == axis == Qp[0]
        if not good:
            ok = False; msgs.append((A, P, Qp, fa, fb, wa, wb))
    # Y cut
    odd = list(range(1, n, 2))
    Yw = mk({0: 'Y', 1: 'Y', **{i: 'X' for i in range(3, 2 * m, 2)}})
    cut(odd, Yw, reflw(Yw), 'Y')
    # Y-count claim: side A has Y at 1, partner has X at 2
    yclaim = Yw[1] == 'Y' and reflw(Yw)[2] == 'X'
    # H cut
    H = mk({0: 'X', 2: 'Y', 3: 'Y', **{i: 'X' for i in range(5, 2 * m, 2)}})
    K0 = mk({0: 'X', 1: 'Z', n - 1: 'Z'})
    Acut = [2] + list(range(3, 2 * m, 2))
    cut(Acut, H, K0, 'X')
    cut([refl(i) for i in Acut], reflw(H), K0, 'X')
    L = {}
    for j in range(1, m - 1):
        L[j] = mk({**{i: 'X' for i in range(0, 2 * j + 1, 2)}, 2 * j + 1: 'Z', 2 * m: 'Z'})
    for j in range(1, m - 1):
        A = [i for i in range(2, n, 2) if i != 2 * j + 2] + [2 * j + 1]
        cut(A, L[j], reflw(L[m - 1 - j]), 'X')
    xpairs = [(H, L[1]), (reflw(H), reflw(L[1]))] + [(L[j], reflw(L[m - j])) for j in range(2, m - 1)]
    xconf = all(conflict(a, b) for a, b in xpairs) and len(xpairs) == m - 1
    F = {}
    for j in range(1, m):
        F[j] = mk({0: 'Z', 2 * j: 'Z', **{i: 'X' for i in range(1, 2 * j, 2)}})
    for j in range(1, m):
        A = list(range(1, 2 * j, 2)) + [2 * j] + list(range(2 * j + 3, 2 * m, 2))
        cut(A, F[j], reflw(F[m - j]), 'Z')
    zpairs = [(F[j], reflw(F[m + 1 - j])) for j in range(2, m)]
    zconf = all(conflict(a, b) for a, b in zpairs) and len(zpairs) == m - 2
    print(f'm={m} n={n}: all cuts ok={ok} Yclaim={yclaim} X conflicts ok={xconf} ({len(xpairs)}) Z conflicts ok={zconf} ({len(zpairs)})', msgs[:3])

for m in range(3, 9):
    run(m)

# integer bound (5) and family bound
from fractions import Fraction as Fr
from math import ceil
for m in range(3, 9):
    R = 2 ** m; a = Fr(m - 1, 3 * m - 1); b = Fr(m - 2, 3 * m - 4)
    D = 4 + 2 * a + 2 * b + Fr(16, 7)
    fam = 3 * D * R / (2 * (1 + D))
    def rhs(q): return 4 * q + 2 * ceil(a * q) + 2 * ceil(b * q) + ceil(Fr(16, 7) * q)
    best = next(r for r in range(0, 3 * R // 2 + 1) if (3 * R // 2 - r) <= 0 or rhs(3 * R // 2 - r) <= r)
    print(f'm={m}: family bound {float(fam):.3f} -> ceil {ceil(fam)}; integer (5) gives {best}; old 2^m+1={R+1}; upper {3*R//2}')
