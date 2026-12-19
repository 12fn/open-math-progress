#!/usr/bin/env python3
"""Independent checks of the modular-forms data and of the key inequalities of proof.md.

Written from scratch; imports nothing from the audited directory (only counts.py from audit-opus).
"""
import sys, json, time
from math import gcd
from fractions import Fraction
from counts import product_exact, product_mod, kmul, v7

D = [1, 2, 4, 8, 7, 14, 28, 56]
LOG = []
def say(*x):
    s = " ".join(str(y) for y in x)
    print(s); LOG.append(s); sys.stdout.flush()

# ---------------- eta-quotient theory ----------------
def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def ligozat(N, r, ds, c):
    """order at a cusp with denominator c | N, in the local parameter of width N/gcd(c^2,N)."""
    w = N // gcd(c * c, N)
    t = Fraction(0)
    for d, e in zip(ds, r):
        t += Fraction(w * gcd(c, d) ** 2 * e, d)
    return t / 24

def kron_char_num(r, ds, wt):
    s = Fraction((-1) ** wt)
    for d, e in zip(ds, r):
        s *= Fraction(d) ** e
    # squarefree part
    num, den = s.numerator, s.denominator
    val = num * den  # same square class
    sign = -1 if val < 0 else 1
    val = abs(val)
    sf = 1
    p = 2
    while p * p <= val:
        while val % (p * p) == 0:
            val //= p * p
        if val % p == 0:
            sf *= p; val //= p
        p += 1
    sf *= val
    return sign * sf

def eta_check(N, r, ds, name, expect_char=None, expect_wt=0):
    wt2 = sum(r)
    assert wt2 == 2 * expect_wt, (name, "weight")
    a = sum(d * e for d, e in zip(ds, r))
    b = sum((N // d) * e for d, e in zip(ds, r))
    ok = a % 24 == 0 and b % 24 == 0
    ch = kron_char_num(r, ds, expect_wt)
    return ok, ch, a, b

# ---------------- q-series ----------------
def eta_prod_exact(pairs, L):
    """coefficients 0..L of prod f_d^{e}, exact, via log-derivative recurrence."""
    s = [0] * (L + 1)
    for d, e in pairs:
        if e == 0: continue
        for m in range(d, L + 1, d):
            sig = 0
            # sum over multiples: coefficient of q^m in -e * sum_j d*j q^{dj}/(1-q^{dj})
        # direct: sum_{n>=1} q^{dn} * d * sigma(n)
        for n in range(1, L // d + 1):
            sig = sum(t for t in range(1, n + 1) if n % t == 0)
            s[d * n] -= e * d * sig
    v = [1] + [0] * L
    for n in range(1, L + 1):
        t = 0
        for h in range(1, n + 1):
            if s[h]:
                t += s[h] * v[n - h]
        assert t % n == 0
        v[n] = t // n
    return v

def mul_trunc(a, b, L):
    c = [0] * (L + 1)
    for i, x in enumerate(a[:L + 1]):
        if x:
            for j, y in enumerate(b[:L + 1 - i]):
                c[i + j] += x * y
    return c

def inv_series(a, L):
    assert a[0] in (1, -1)
    b = [0] * (L + 1)
    b[0] = a[0]
    for n in range(1, L + 1):
        t = 0
        for k in range(1, n + 1):
            if k < len(a) and a[k]:
                t += a[k] * b[n - k]
        b[n] = -t * a[0]
    return b

# ======================================================================
def main():
    t0 = time.time()
    # ---- 1. generating function: derive and compare ----
    # prod_{7!|j} 1/(1-q^j) = f7/f1;  prod_{4!|j,7!|j}(1+q^j) = [f2/f1 / (f8/f4)] / [f14/f7 / (f56/f28)]
    # => f2 f4 f7^2 f56 / (f1^2 f8 f14 f28)
    rF = [-2, 1, 1, -1, 2, -1, -1, 1]
    L0 = 300
    gf = eta_prod_exact(list(zip(D, rF)), L0)
    ex = product_exact(L0)
    assert gf == ex
    say("[1] derived eta quotient f2 f4 f7^2 f56/(f1^2 f8 f14 f28) = combinatorial product to q^%d" % L0)
    say("    q-shift sum(d r_d)/24 =", Fraction(sum(d * e for d, e in zip(D, rF)), 24))

    # ---- 2. eta criteria + Ligozat for F at level 224, Z, r_i, T_j ----
    for N in (56, 112, 224):
        ok, ch, a, b = eta_check(N, rF, D, "F")
        say(f"[2] F at level {N}: Newman sums {a},{b} -> modular={ok}; char numerator {ch}")
    cs224 = [1, 2, 4, 8, 16, 32, 7, 14, 28, 56, 112, 224]
    say("    F orders at level 224:", [str(ligozat(224, rF, D, c)) for c in cs224])
    rZ = [-4, 2, 0, 0, 4, -2, 0, 0]
    rows = [[-5, 2, 0, 0, -1, 4, 0, 0], [-7, 4, 1, -1, 1, 0, -1, 3], [-7, 5, -2, 1, 1, -3, 8, -3],
            [-9, 8, -2, 0, 3, -2, 2, 0], [-8, 3, 4, -2, 0, 3, -2, 2], [-10, 8, -1, 0, 2, -2, 3, 0]]
    es = [3, 5, 4, 3, 5, 5]
    ok, ch, a, b = eta_check(56, rZ, D, "Z")
    say(f"    Z: modular={ok} char num {ch} orders {[str(ligozat(56, rZ, D, c)) for c in D]}")
    Atab, Ctab = [], []
    for i, r in enumerate(rows):
        ok, ch, a, b = eta_check(56, r, D, f"r{i+1}")
        ords = [ligozat(56, r, D, c) for c in D]
        o2 = sum(e * {1: 0, 2: 1, 4: 2, 8: 3, 7: 0, 14: 1, 28: 2, 56: 3}[d] for d, e in zip(D, r))
        o7 = sum(e * (1 if d % 7 == 0 else 0) for d, e in zip(D, r))
        say(f"    r{i+1}: modular={ok} char num {ch} orders(1,2,4,8|7,14,28,56)={[str(x) for x in ords]} "
            f"sum ord2*r={o2} (2e={2*es[i]}) sum ord7*r={o7}")
        assert all(x.denominator == 1 for x in ords)
        Ctab.append([int(x) for x in ords[:4]]); Atab.append([int(x) for x in ords[4:]])
    # character as a function on (Z/56)^*: (7/d) vs computed; also check -1
    Trows = [[4, -2, 0, 0], [-4, 10, -4, 0], [0, -4, 10, -4], [0, 0, -2, 4]]
    for j, r in enumerate(Trows):
        ok, ch, a, b = eta_check(8, r, D[:4], f"T{j}", expect_wt=1)
        say(f"    T_{[1,2,4,8][j]}: modular(level 8)={ok} char num {ch} orders "
            f"{[str(ligozat(8, r, D[:4], c)) for c in (1, 2, 4, 8)]}")
    # Riemann-Roch data for X0(56)
    cus = sum(sum(1 for x in range(gcd(c, 56 // c)) if gcd(x, gcd(c, 56 // c)) == 1) for c in divisors(56))
    say(f"    X0(56): #cusps={cus}, index=96, genus = 1+96/12-{cus}/2 = {1+8-cus//2}")

    # ---- 3. level 8 identities over Z ----
    L = 400
    def eta_series_q(r, ds, L):  # returns (shift, coeffs) where shift is integer exponent
        sh = Fraction(sum(d * e for d, e in zip(ds, r)), 24)
        return sh, eta_prod_exact([(d, e) for d, e in zip(ds, r)], L)
    Ts = [eta_series_q(r, D[:4], L) for r in Trows]
    for (sh, _) in Ts:
        pass
    say("[3] q-shifts of T1,T2,T4,T8:", [str(s) for s, _ in Ts])
    T = Ts[0][1]; Tinv = inv_series(T, L)
    x = [0] + mul_trunc(Ts[3][1], Tinv, L - 1)  # x = q * f-part(L)/f-part(T)
    x = x[:L + 1]
    t2 = mul_trunc(Ts[1][1], Tinv, L); t4 = mul_trunc(Ts[2][1], Tinv, L)
    assert t2 == [1] + [8 * c for c in x[1:]] and t4 == [1] + [4 * c for c in x[1:]]
    say(f"    T2/T = 1+8x and T4/T = 1+4x verified exactly to q^{L}")
    Dx = [n * c for n, c in enumerate(x)]
    x2 = mul_trunc(x, x, L); x3 = mul_trunc(x2, x, L)
    S = [x[n] + 12 * x2[n] + 32 * x3[n] for n in range(L + 1)]
    rhs = mul_trunc(mul_trunc(T, T, L), S, L)
    assert rhs == Dx
    say(f"    Dx = T^2 x(1+8x)(1+4x) verified exactly to q^{L}")
    # E6/T^6 as polynomial in x, exact
    def sigma(n, k): return sum(d ** k for d in range(1, n + 1) if n % d == 0)
    E6 = [1] + [-504 * sigma(n, 5) for n in range(1, L + 1)]
    T6 = [1] + [0] * L
    for _ in range(6): T6 = mul_trunc(T6, T, L)
    lhs = mul_trunc(E6, inv_series(T6, L), L)
    # express lhs as sum_{k} c_k x^k: triangular solve
    xp = [[1] + [0] * L]
    for k in range(1, 8): xp.append(mul_trunc(xp[-1], x, L))
    resid = lhs[:]; coeffs = []
    for k in range(0, 8):
        c = resid[k]; coeffs.append(c)
        resid = [resid[n] - c * xp[k][n] for n in range(L + 1)]
    assert all(v == 0 for v in resid), "E6/T^6 not a polynomial of degree <=7 in x"
    say(f"    E6/T^6 = poly in x (exact, to q^{L}): coeffs {coeffs}")
    say(f"    mod 7: {[c % 7 for c in coeffs]}  (proof (7) claims [1,3,6,0,4,1,6])")
    Ecoef = [c % 7 for c in coeffs][:7]
    assert Ecoef == [1, 3, 6, 0, 4, 1, 6]

    # ---- 4. reductions (8) mod 7 and J reversal ----
    Lm = 300
    def poly_eval_x(poly, L):  # poly in x -> series
        out = [0] * (L + 1)
        for k, c in enumerate(poly):
            if c:
                for n in range(L + 1): out[n] += c * xp_big[k][n]
        return out
    xp_big = [[1] + [0] * Lm]
    for k in range(1, 40): xp_big.append(mul_trunc(xp_big[-1], x[:Lm + 1], Lm))
    Tm = T[:Lm + 1]
    Einv = inv_series([c % 7 for c in poly_eval_x(Ecoef, Lm)], Lm)
    def polymul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q): r[i + j] += a * b
        return r
    def ppow(p, n):
        r = [1]
        for _ in range(n): r = polymul(r, p)
        return r
    T9 = [1] + [0] * Lm
    for _ in range(9): T9 = mul_trunc(T9, Tm, Lm)
    Sx = poly_eval_x([0, 1, 12, 32], Lm)
    basis_red_ok = True
    Bser = {}
    for i, r in enumerate(rows):
        A = Atab[i]; C = Ctab[i]
        P = polymul(polymul(ppow([1, 8], A[1] - 1), ppow([1, 4], A[2] - 1)), [0] * (A[3] - 1) + [1])
        for a in range(0, 3):
            ra = [u + a * z for u, z in zip(r, rZ)]
            sh = Fraction(sum(d * e for d, e in zip(D, ra)), 24)
            ser = eta_prod_exact(list(zip(D, ra)), Lm)
            full = [0] * (Lm + 1)
            for n in range(Lm + 1 - int(sh)): full[n + int(sh)] = (2 ** es[i]) * ser[n]
            red = mul_trunc(mul_trunc(T9, Sx, Lm), poly_eval_x(P, Lm), Lm)
            for _ in range(a): red = mul_trunc(red, Einv, Lm)
            red = [(2 ** es[i]) * c for c in red]
            if any((u - w) % 7 for u, w in zip(full, red)):
                basis_red_ok = False
                say("    MISMATCH (8) for B", a, i + 1)
    say(f"[4] (8) first line, B_(a,i) mod 7 == 2^e T^9 S(x) P_i(x) E(x)^(-a), a=0..2, to q^{Lm}: {basis_red_ok}")
    # J: reversed exponents, as Laurent series, compare with L^-9 Q_i(y) R(y)^a mod 7.
    # Work with q^m * J: L^{-9} y^d -> series; y = 1/x.
    Lt = Ts[3][1][:Lm + 1]  # L = q * Lt
    yser = inv_series(mul_trunc(Ts[3][1], Tinv, Lm), Lm)  # q*y = 1/(x/q)
    Rpoly = [0] * 7
    for k in range(7): Rpoly[6 - k] = Ecoef[k]  # R(Y)=Y^6 E(1/Y)
    J_ok = True
    for i, r in enumerate(rows):
        C = Ctab[i]
        Q = polymul(polymul(ppow([4, 1], C[1]), ppow([8, 1], C[2])), ppow([0, 1], C[3]))
        for a in range(0, 3):
            ra = [u + a * z for u, z in zip(r, rZ)][::-1]
            sh = Fraction(sum(d * e for d, e in zip(D, ra)), 24)
            ser = eta_prod_exact(list(zip(D, ra)), Lm)  # J = q^sh * ser
            poly = polymul(Q, ppow(Rpoly, a))
            deg = len(poly) - 1
            # L^-9 y^d = q^{-9-d} * Lt^-9 * (q y)^d
            Ltinv9 = inv_series(Lt, Lm)
            tmp = [1] + [0] * Lm
            for _ in range(9): tmp = mul_trunc(tmp, Ltinv9, Lm)
            # build series in q^{-9-deg} units
            tot = [0] * (Lm + 1)
            qy = [1] + [0] * Lm; qys = []
            for dd in range(deg + 1):
                qys.append(qy); qy = mul_trunc(qy, yser, Lm)
            for dd, c in enumerate(poly):
                if c % 7 == 0: continue
                term = mul_trunc(tmp, qys[dd], Lm)
                off = deg - dd  # q^{-9-dd} = q^{-9-deg} q^{deg-dd}
                for n in range(Lm + 1 - off): tot[n + off] += c * term[n]
            # compare: J q^{9+deg} should equal tot
            if sh != -9 - deg:
                J_ok = False; say("    J leading exponent mismatch", i + 1, a, sh, -9 - deg)
            if any((u - w) % 7 for u, w in zip(ser, tot)):
                J_ok = False; say("    J MISMATCH", i + 1, a)
    say(f"    (8) second line, J_(a,i) mod 7 == L^-9 Q_i(y) R(y)^a, a=0..2: {J_ok}")
    json.dump({"A": Atab, "C": Ctab}, open("tables.json", "w"))
    say(f"    elapsed {time.time()-t0:.0f}s")

if __name__ == "__main__":
    main()
    open("modular.txt", "w").write("\n".join(LOG) + "\n")
