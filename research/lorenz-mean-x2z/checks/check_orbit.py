"""Rigorous checker (ball arithmetic, python-flint) for the symmetric periodic orbit.

Usage: python3 check_orbit.py orbit.json EPS_MAX
Scaled system with eps = 1/sqrt(r-1), x = a/eps, y = b/eps^2, z = c/eps^2, time = eps*tau:
   a' = 10(b - eps a),  b' = (1+eps^2)a - eps b - a c,  c' = a b - (8/3) eps c.
Fourier series exp(i k w tau), a and b with odd k, c with even k.  Unknown u = (w, l1, l2, a, b, c).
Zero problem (m = mean, l1 and l2 are dummy parameters, proved to be zero in proof.md):
   P  = i(a_1 - a_{-1}),  R1 = m(a^2) - (8/3)c_0,  R2 = m(b^2) + (8/3)m(c^2) - (8/3)(1+eps^2)c_0,
   F1 = i w k a - 10(b - eps a),  F2 = i w k b - (1+eps^2)a + (eps+l1) b + a*c,
   F3 = i w k c - a*b + (8/3)eps c + l2 delta_{k,0}.
For each box eps = mid + rad*s, |s|<=1, the approximate solution is a polynomial in s.  The program
verifies a Newton-Kantorovich inequality uniformly in s in the l^1 norm, and N > 1 on the whole box.
Floating point (numpy) is used only to propose the matrix A; every inequality is checked in balls.
"""
import sys, json
from fractions import Fraction
import numpy as np
from flint import arb, acb, acb_mat, acb_poly, arb_poly, fmpq, ctx
ctx.prec = 128
SIG = 10
def ball(q): q = Fraction(q); return arb(fmpq(q.numerator, q.denominator))
BETA = ball("8/3")
I1 = acb(0, 1)
def up(x): return x.abs_upper() if isinstance(x, (arb, acb)) else arb(x)
def total(it):
    s = arb(0)
    for x in it: s += x
    return s

def derivative_test(e, w, a, b, c, ext, cols):
    """F is quadratic, so F(u+h) - F(u-h) = 2 DF(u)h exactly.  F is written out again here from the text above,
    with l1 and l2, and compared with the columns of DF for one h with nonzero integer entries in every mode."""
    zero = acb_poly([]); one = acb_poly([1]); be = acb(BETA)
    def conv(u, v):
        R = {}
        for i, x in u.items():
            for j, y in v.items(): R[i + j] = R.get(i + j, zero) + x * y
        return R
    def F(w, l1, l2, a, b, c):
        mean = lambda u: sum((u[k] * u[-k] for k in u if -k in u), zero)
        ac, ab = conv(a, c), conv(a, b)
        G = {("w", 0): I1 * (a[1] - a[-1]), ("l1", 0): mean(a) - be * c[0],
             ("l2", 0): mean(b) + be * mean(c) - be * (one + e * e) * c[0]}
        for k in ac:
            x, y = a.get(k, zero), b.get(k, zero)
            G["a", k] = I1 * k * w * x - 10 * (y - e * x)
            G["b", k] = I1 * k * w * y - (one + e * e) * x + (e + l1) * y + ac[k]
        for k in ab:
            z = c.get(k, zero)
            G["c", k] = I1 * k * w * z - ab[k] + be * e * z + (l2 if k == 0 else zero)
        return G
    h = {x: acb_poly([acb((7 * i) % 11 - 5 or 6, (5 * i) % 13 - 6 or 7)]) for i, x in enumerate(ext)}
    def shifted(s):
        S = {q: {k: (u.get(k, zero) + s * h[q, k]) for p, k in ext if p == q} for q, u in (("a", a), ("b", b), ("c", c))}
        return F(w + s * h["w", 0], s * h["l1", 0], s * h["l2", 0], S["a"], S["b"], S["c"])
    plus, minus, lin = shifted(1), shifted(-1), {}
    for x, D in zip(ext, cols):
        for y, p in D.items(): lin[y] = lin.get(y, zero) + p * h[x]
    for y in set(plus) | set(lin):
        for z in (plus.get(y, zero) - minus.get(y, zero) - 2 * lin.get(y, zero)).coeffs():
            assert abs(z).abs_upper() < 1e-20, "derivative formula does not match F at %s" % (y,)

def run_box(bx, K):
    mid, rad = Fraction(bx["eps_mid"]), Fraction(bx["eps_rad"])
    assert rad > 0 and mid - rad >= 0
    e = acb_poly([acb(ball(mid)), acb(ball(rad))])
    co = bx["coeffs"]; d = len(co) - 1
    def series(name, par):
        S = {}
        tab = [dict((int(k), (float(x), float(y))) for k, x, y in c[name]) for c in co]
        for k in range(par, K + 1, 2):
            v = [t[k] for t in tab]
            if k == 0: assert all(y == 0 for _, y in v)
            S[k] = acb_poly([acb(arb(x), arb(y)) for x, y in v])
            if k: S[-k] = acb_poly([acb(arb(x), -arb(y)) for x, y in v])      # real-valued function
        return S
    a, b, c = series("a", 1), series("b", 1), series("c", 0)
    w = acb_poly([acb(arb(float(t["w"]))) for t in co]); w0 = arb(float(co[0]["w"])); assert w0 > 0
    zero = acb_poly([]); one = acb_poly([1])
    def conv(u, v):
        R = {}
        for i, x in u.items():
            for j, y in v.items(): R[i + j] = R.get(i + j, zero) + x * y
        return R
    mean2 = lambda u: sum((u[k] * u[-k] for k in u), zero)
    ac, ab = conv(a, c), conv(a, b)
    ks = {"a": 1, "b": 1, "c": 0}
    def modes(n): return [(q, k) for q in "abc" for k in range(-n, n + 1) if (k - ks[q]) % 2 == 0]
    par = [("w", 0), ("l1", 0), ("l2", 0)]
    fin = par + modes(K); n = len(fin); ext = par + modes(2 * K)
    pos = {x: i for i, x in enumerate(fin)}
    e2 = one + e * e
    g = lambda S, k: S.get(k, zero)
    # residual F(ubar) ; equation labels reuse the component names: w<->P, l1<->R1, l2<->R2, a<->F1, b<->F2, c<->F3
    F = {("w", 0): I1 * a[1] - I1 * a[-1], ("l1", 0): mean2(a) - acb(BETA) * c[0],
         ("l2", 0): mean2(b) + acb(BETA) * mean2(c) - acb(BETA) * e2 * c[0]}
    for q, k in modes(2 * K):
        if q == "a": F[q, k] = I1 * k * w * g(a, k) - SIG * (g(b, k) - e * g(a, k))
        if q == "b": F[q, k] = I1 * k * w * g(b, k) - e2 * g(a, k) + e * g(b, k) + g(ac, k)
        if q == "c": F[q, k] = I1 * k * w * g(c, k) - g(ab, k) + acb(BETA) * e * g(c, k)
    # derivative entries D[row][col] as polynomials in s (l1 = l2 = 0 in the approximation)
    def column(q, k):
        D = {}
        if q == "w":
            for p, S in (("a", a), ("b", b), ("c", c)):
                for j in S: D[p, j] = I1 * j * S[j]
        elif q == "l1":
            for j in b: D["b", j] = b[j]
        elif q == "l2": D["c", 0] = one
        elif q == "a":
            if k == 1: D["w", 0] = I1 * one
            if k == -1: D["w", 0] = -I1 * one
            if -k in a: D["l1", 0] = 2 * a[-k]
            D["a", k] = I1 * k * w + SIG * e
            for j in c: D["b", k + j] = c[j]
            D["b", k] = D["b", k] - e2
            for j in b: D["c", k + j] = -b[j]
        elif q == "b":
            if -k in b: D["l2", 0] = 2 * b[-k]
            D["a", k] = acb_poly([-SIG]); D["b", k] = I1 * k * w + e
            for j in a: D["c", k + j] = -a[j]
        elif q == "c":
            D["l1", 0] = acb_poly([-acb(BETA)]) if k == 0 else zero
            D["l2", 0] = (2 * acb(BETA) * c[-k] if -k in c else zero) - (acb(BETA) * e2 if k == 0 else zero)
            D["c", k] = I1 * k * w + acb(BETA) * e
            for j in a: D["b", k + j] = a[j]
        return D
    cols = [column(q, k) for q, k in ext]
    derivative_test(e, w, a, b, c, ext, cols)
    # proposed inverse
    J = np.zeros((n, n), complex)
    for j, x in enumerate(ext):
        if x in pos:
            for y, p in cols[j].items():
                if y in pos and len(p.coeffs()): z = p[0]; J[pos[y], pos[x]] = complex(float(z.real.mid()), float(z.imag.mid()))
    Af = np.linalg.inv(J)
    A = acb_mat([[acb(float(z.real), float(z.imag)) for z in r] for r in Af])
    colnorm = [total(up(A[i, j]) for i in range(n)) for j in range(n)]
    def tail(k): return 1 / (w0 * abs(k))
    # Y : sum over powers of s of || A F_j ||
    deg = max(len(p.coeffs()) for p in F.values()); Y = arb(0)
    M = acb_mat([[F[x][j] for j in range(deg)] for x in fin]); AF = A * M
    Y += total(up(AF[i, j]) for i in range(n) for j in range(deg))
    Y += total(tail(k) * total(up(z) for z in F[q, k].coeffs()) for q, k in modes(2 * K) if abs(k) > K)
    # Z : sup over columns with |k| <= 2K, explicit
    dj = max(len(p.coeffs()) for cc in cols for p in cc.values()); m = len(ext)
    Zc = [arb(0)] * m
    for j in range(dj):
        B = [[acb(0)] * m for _ in range(n)]
        for cidx, cc in enumerate(cols):
            for y, p in cc.items():
                if y in pos and j < len(p.coeffs()): B[pos[y]][cidx] = p[j]
        AB = A * acb_mat(B)
        for cidx, x in enumerate(ext):
            t = arb(0)
            for i in range(n):
                z = AB[i, cidx]
                if j == 0 and fin[i] == x: z = z - 1
                t += up(z)
            for y, p in cols[cidx].items():
                if y not in pos and j < len(p.coeffs()):
                    z = p[j] / (I1 * w0 * y[1])
                    if j == 0 and y == x: z = z - 1
                    t += up(z)
            Zc[cidx] = Zc[cidx] + t
    Zfin = arb(max(float(z.abs_upper()) for z in Zc) * (1 + 1e-9))       # candidate, verified on the next line
    for z in Zc: assert z <= Zfin
    nrm = lambda S: total(up(z) for p in S.values() for z in p.coeffs())
    na, nb, nc = nrm(a), nrm(b), nrm(c); eh = ball(mid + rad)
    dw = total(up(z) for z in w.coeffs()[1:]) / w0; den = w0 * (K + 1)
    Zt = [(SIG * eh + 1 + eh * eh + nc + nb) / den + dw, (SIG + eh + na) / den + dw, (na + BETA * eh) / den + dw]
    Z = arb(max(float(z.abs_upper()) for z in [Zfin] + Zt) * (1 + 1e-9))
    for z in [Zfin] + Zt: assert z <= Z
    # L : bound for the constant second derivative of A F
    def sup(it):
        it = list(it); m = arb(max(float(v.abs_upper()) for v in it) * (1 + 1e-9))
        for v in it: assert v <= m
        return m
    aK = sup([colnorm[pos[x]] * abs(x[1]) for x in fin[3:]] + [1 / w0])
    a2 = sup([colnorm[pos[x]] for x in fin if x[0] == "b"] + [1 / den]); a3 = sup([colnorm[pos[x]] for x in fin if x[0] == "c"] + [1 / den])
    L = sup([aK, a2, a3, 2 * colnorm[pos["l1", 0]], 2 * BETA * colnorm[pos["l2", 0]]])
    # radius
    assert Z < 1
    R = arb(float((2 * Y / (1 - Z)).abs_upper()) + 1e-25)
    assert Y + Z * R + L * R * R / 2 < R and Z + L * R < 1
    wlow = w0 - total(up(z) for z in w.coeffs()[1:]) - R; assert wlow > 0
    b1 = b[1].coeffs()
    b1low = b1[0].abs_lower() - total(up(z) for z in b1[1:]) - R; assert b1low > 0     # b is not zero
    # N - 1 = 11 c_0 - 10 m(c^2) - 1
    P = 11 * c[0] - 10 * mean2(c) - one
    Pr = arb_poly([z.real for z in P.coeffs()]); err = 11 * R + 10 * (2 * nc * R + R * R)
    low = None; H = 200
    for i in range(H):
        s = arb(Fraction(2 * i + 1 - H, H).numerator) / Fraction(2 * i + 1 - H, H).denominator + arb(0, 1.0000001 / H)
        v = Pr(s) - err; assert v > 0
        lo = v.abs_lower(); low = lo if low is None or lo < low else low
    print("eps in [%s, %s]: K=%d  Y=%.2e  Z=%.4f  L=%.1f  radius=%.2e  N-1 > %.3e" % (mid - rad, mid + rad, K, float(Y), float(Z), float(L), float(R), float(low) * (1 - 1e-12)), flush=True)
    return mid - rad, mid + rad

if __name__ == "__main__":
    cert = json.load(open(sys.argv[1])); emax = Fraction(sys.argv[2]); K = cert["K"]; assert K % 2 == 0 and K >= 2
    iv = sorted(run_box(b, K) for b in cert["boxes"])
    assert iv[0][0] <= 0
    hi = iv[0][1]
    for lo, h in iv[1:]:
        assert lo <= hi, "gap"
        hi = max(hi, h)
    assert hi >= emax, "range too short"
    print("ALL OK: periodic orbit with mean(x^2 z) > beta (r-1)^2 for every eps in (0, %s], i.e. every r >= %s = %.6f" % (emax, 1 + 1 / emax**2, float(1 + 1 / emax**2)))
