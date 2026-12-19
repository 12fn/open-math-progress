#!/usr/bin/env python3
"""Independent solve of the basis expansions in proof.md, at the cusp infinity.

(a) Exact check of identity (16) at infinity: UG = (1/8) sum 7^a c_{a,i} B_{a,i}, coefficient by
    coefficient against directly computed overpartition counts, far beyond the Sturm-type bound 80.
(b) Independent 7-adic solve of the coefficients of UG in the basis (does it reproduce c_{a,i}?).
(c) Transition matrices U B_{a,i} = sum u_{b,j} B_{b,j} for a = 0,1,2 (all i), checking
    (10), (13), the b < 9+7a improvement, and the key inequality (15): 2 v(u_{b,j}) >= b-a+1.
(d) Expansion of U^2 G in the basis B_{b,j}, b <= 88, from counts, checking (17) at k = 2.
(e) Rank mod 7 of the J principal-part matrices (orders 9..14+6h) for h up to 88.
"""
import sys, json, time
from fractions import Fraction
from counts import product_exact, product_mod, v7
from modular import eta_prod_exact, mul_trunc

D = [1, 2, 4, 8, 7, 14, 28, 56]
rZ = [-4, 2, 0, 0, 4, -2, 0, 0]
rows = [[-5, 2, 0, 0, -1, 4, 0, 0], [-7, 4, 1, -1, 1, 0, -1, 3], [-7, 5, -2, 1, 1, -3, 8, -3],
        [-9, 8, -2, 0, 3, -2, 2, 0], [-8, 3, 4, -2, 0, 3, -2, 2], [-10, 8, -1, 0, 2, -2, 3, 0]]
es = [3, 5, 4, 3, 5, 5]
A8 = [2, 6, 1, 2, 4, 3]   # order at infinity of [r_i], from my Ligozat computation (modular.txt)
C1 = [-9, -11, -11, -12, -13, -14]
LOG = []
def say(*x):
    s = " ".join(str(y) for y in x)
    print(s); LOG.append(s); sys.stdout.flush()

K = 30
M = 7 ** K

def mulmod(a, b, L, mod):
    if mod is None:
        return mul_trunc(a, b, L)
    from counts import kmul
    aa = [x % mod for x in a[:L + 1]] + [0] * max(0, L + 1 - len(a))
    bb = [x % mod for x in b[:L + 1]] + [0] * max(0, L + 1 - len(b))
    return kmul(aa, bb, L, mod)

def basis_series(hmax, L, mod=None):
    """dict (a,i) -> coefficient list c[0..L] of B_{a,i} at infinity."""
    Zs = eta_prod_exact(list(zip(D, rZ)), L)   # Z has q-shift 0
    out = {}
    for i, r in enumerate(rows):
        ser = eta_prod_exact(list(zip(D, r)), L)
        b = [0] * (L + 1)
        for n in range(L + 1 - A8[i]):
            b[n + A8[i]] = (2 ** es[i]) * ser[n]
        if mod: b = [x % mod for x in b]
        out[(0, i)] = b
        for a in range(1, hmax + 1):
            b = mulmod(b, Zs, L, mod)
            out[(a, i)] = b
    return out

def solve_padic(cols, target, rows_idx, mod=M, p=7):
    """Solve sum x_j cols[j][n] = target[n] (n in rows_idx) over Z/mod, with unit pivots.
    Returns (x, consistent, fullrank_mod_p)."""
    ncol = len(cols)
    mat = [[cols[j][n] % mod for j in range(ncol)] + [target[n] % mod] for n in rows_idx]
    piv_rows = []
    r0 = 0
    where = [-1] * ncol
    for c in range(ncol):
        pr = None
        for r in range(r0, len(mat)):
            if mat[r][c] % p:
                pr = r; break
        if pr is None:
            return None, False, False
        mat[r0], mat[pr] = mat[pr], mat[r0]
        inv = pow(mat[r0][c], -1, mod)
        rowp = [(v * inv) % mod for v in mat[r0]]
        mat[r0] = rowp
        for r in range(len(mat)):
            if r != r0:
                f = mat[r][c]
                if f:
                    rr = mat[r]
                    mat[r] = [(u - f * w) % mod for u, w in zip(rr, rowp)]
        where[c] = r0
        r0 += 1
    consistent = all(mat[r][-1] % mod == 0 for r in range(r0, len(mat)))
    x = [mat[where[c]][-1] for c in range(ncol)]
    return x, consistent, True

def v7m(x, cap=K):
    x %= M
    if x == 0: return cap
    return v7(x)

def main():
    t0 = time.time()
    cert = [[-42, -10458, 3486, 13944, 6972, 0], [-27580, 13790, 13790, 0, 0, 0],
            [73794, 849711, -283237, -1132948, -566474, 0], [314010, -157005, -157005, 0, 0, 0],
            [-519744, -1974519, 658173, 2632692, 1316346, 0], [-144618, 72309, 72309, 0, 0, 0],
            [356022, 589353, -196451, -785804, -392902, 0], [-16184, 8092, 8092, 0, 0, 0],
            [-37632, -25935, 8645, 34580, 17290, 0], [1552, -776, -776, 0, 0, 0],
            [422, 72, -24, -96, -48, 0], [-2, 1, 1, 0, 0, 0]]
    # cross-check that I typed the witness as in certificate.json (read-only)
    cj = json.load(open("../certificate.json"))
    assert cj["twice"] == cert, "witness transcription differs"
    # ---------- (a) exact check of (16) at infinity ----------
    S = 294
    P = product_exact(28 * S)
    UG = [0] + [P[28 * s - 1] for s in range(1, S + 1)]
    Bx = basis_series(11, S)
    rhs = [Fraction(0)] * (S + 1)
    for a in range(12):
        for i in range(6):
            c = cert[a][i]
            if c:
                for n in range(S + 1):
                    rhs[n] += Fraction(7 ** a * c, 8) * Bx[(a, i)][n]
    mism = [n for n in range(S + 1) if rhs[n] != UG[n]]
    say(f"[a] (16) at infinity, exact, q^0..q^{S}: mismatches {mism}")

    # ---------- (b) independent 7-adic solve for UG in V(80) basis ----------
    h = 11; Lr = 14 + 6 * h + 20
    Bm = basis_series(h, Lr, M)
    cols = [Bm[(a, i)] for a in range(h + 1) for i in range(6)]
    x, cons, fr = solve_padic(cols, [u % M for u in UG[:Lr + 1]], range(1, Lr + 1))
    say(f"[b] UG solved in basis B_(a,i), a<=11, from q^1..q^{Lr}: consistent={cons}, unit pivots={fr}")
    inv8 = pow(8, -1, M)
    ok = all((x[6 * a + i] - 7 ** a * cert[a][i] * inv8) % M == 0 for a in range(12) for i in range(6))
    say(f"    reproduces 7^a c_(a,i)/8 of the certificate mod 7^{K}: {ok}")
    d1v = [[v7m(x[6 * a + i]) for i in range(6)] for a in range(12)]
    say(f"    v7(d^(1)_(a,i)) by block: {d1v}")
    say(f"    (17) at k=1 [2v >= 2+a]: {all(2*d1v[a][i] >= 2 + a for a in range(12) for i in range(6))}")

    # ---------- (c) transitions ----------
    worst = {}
    for a in range(0, 3):
        h = 14 + 7 * a
        Lr = 14 + 6 * h + 15
        Bm = basis_series(h, 7 * Lr, M)
        cols = [[Bm[(b, j)][n] for n in range(Lr + 1)] for b in range(h + 1) for j in range(6)]
        for i in range(6):
            src = Bm[(a, i)]
            tgt = [src[7 * n] for n in range(Lr + 1)]
            x, cons, fr = solve_padic(cols, tgt, range(1, Lr + 1))
            assert fr and cons, (a, i, cons, fr)
            viol15 = []; viol10 = []; viol_imp = []
            minslack = 99
            for b in range(h + 1):
                for j in range(6):
                    v = v7m(x[6 * b + j])
                    if 2 * v < b - a + 1: viol15.append((b, j + 1, v))
                    if b >= a and v < 1: viol10.append((b, j + 1, v))
                    if b < 9 + 7 * a and v < b - a: viol_imp.append((b, j + 1, v))
                    if v < K: minslack = min(minslack, 2 * v - (b - a + 1))
                    worst.setdefault((a, b), []).append(v)
            say(f"[c] U B_({a},{i+1}) in blocks 0..{h}: consistent={cons}; (15) violations {viol15}; "
                f"(10) violations {viol10}; v>=b-a (b<9+7a) violations {viol_imp}; min slack 2v-(b-a+1) = {minslack}")
        mins = [min(worst[(a, b)]) for b in range(h + 1)]
        say(f"    a={a}: min_j,i v7(u_b) for b=0..{h}: {mins}")
        say(f"           bound ceil((b-a+1)/2):          {[max(0, -(-(b - a + 1) // 2)) for b in range(h + 1)]}")

    # ---------- (e) J principal-part matrices mod 7 ----------
    for h in (11, 28, 88):
        Mx = 14 + 6 * h
        colsJ = []
        for b in range(h + 1):
            for i in range(6):
                ra = [u + b * z for u, z in zip(rows[i], rZ)][::-1]
                m = -C1[i] + 6 * b
                ser = eta_prod_exact(list(zip(D, ra)), m - 9)
                # coefficient of q^{-o} is ser[m-o], o = 9..Mx
                colsJ.append([ser[m - o] % 7 if 0 <= m - o <= m - 9 else 0 for o in range(9, Mx + 1)])
        n = len(colsJ)
        # rank mod 7
        mat = [[colsJ[c][r] for c in range(n)] for r in range(Mx - 8)]
        rank = 0
        for c in range(n):
            pr = next((r for r in range(rank, len(mat)) if mat[r][c] % 7), None)
            if pr is None: continue
            mat[rank], mat[pr] = mat[pr], mat[rank]
            inv = pow(mat[rank][c], -1, 7)
            mat[rank] = [(v * inv) % 7 for v in mat[rank]]
            for r in range(len(mat)):
                if r != rank and mat[r][c]:
                    f = mat[r][c]; mat[r] = [(u - f * w) % 7 for u, w in zip(mat[r], mat[rank])]
            rank += 1
        say(f"[e] J principal-part matrix orders 9..{Mx}, blocks 0..{h}: size {Mx-8}x{n}, rank mod 7 = {rank}")

    # ---------- (d) U^2 G expansion ----------
    h = 88; Lr = 14 + 6 * h + 15
    Nn = 196 * Lr
    t = time.time()
    Pm = product_mod(Nn, M)
    say(f"[d] overpartition counts mod 7^{K} to N={Nn} ({time.time()-t:.0f}s)")
    U2 = [0] + [Pm[196 * s - 1] for s in range(1, Lr + 1)]
    Bm = basis_series(h, Lr, M)
    cols = [Bm[(b, j)] for b in range(h + 1) for j in range(6)]
    t = time.time()
    x, cons, fr = solve_padic(cols, U2, range(1, Lr + 1))
    say(f"    U^2 G in blocks 0..{h} from q^1..q^{Lr}: consistent={cons} unit pivots={fr} ({time.time()-t:.0f}s)")
    viol = []; capped = []
    vb = []
    for b in range(h + 1):
        vs = [v7m(x[6 * b + j]) for j in range(6)]
        vb.append(min(vs))
        for j, v in enumerate(vs):
            if 2 * v < 3 + b:
                if v == K: capped.append((b, j + 1))
                else: viol.append((b, j + 1, v))
    say(f"    (17) at k=2 [2v >= 3+b]: genuine violations {viol}; undecidable at precision 7^{K}: {len(capped)} coeffs")
    say(f"    min_j v7(d^(2)_b), b=0..{h}: {vb}")
    say(f"    elapsed {time.time()-t0:.0f}s")

if __name__ == "__main__":
    main()
    open("solve.txt", "w").write("\n".join(LOG) + "\n")
