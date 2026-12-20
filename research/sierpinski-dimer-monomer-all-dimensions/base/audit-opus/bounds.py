"""Compute both sides of (6.1) for given d, m=1..M, in high-precision decimal
(normalized rows), and exact integer checks for small m."""
import sys, time
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb
from recur import step, clique_row

def run(d, M, prec, exact_upto):
    getcontext().prec = prec
    N = d + 1
    # exact stage 1 (and beyond for exact checks)
    v = clique_row(N)
    exact = []
    for n in range(1, exact_upto + 1):
        v, _ = step(v, N); exact.append(v)
    # decimal pipeline from stage 1
    v1 = exact[0]
    w = [Decimal(x) / Decimal(v1[0]) for x in v1]
    logf = Decimal(v1[0]).ln()
    rows = []
    for m in range(1, M + 1):
        if m > 1:
            w2, _ = step(w, N, zero=Decimal(0))
            logf = N * logf + w2[0].ln()
            w = [x / w2[0] for x in w2]
        a = w[1] / w[0]; g = w[N] / w[N - 1]
        den = Decimal(N) ** (m + 1)
        L = (2 * logf + N * (1 + 2 * g).ln()) / den
        U = (2 * logf + N * (1 + 2 * a).ln()) / den
        lc = min(w[k + 1] ** 2 - w[k] * w[k + 2] for k in range(N - 1))
        lc_rel = min((w[k + 1] ** 2 - w[k] * w[k + 2]) / (w[k+1]**2) for k in range(N - 1))
        rows.append(dict(m=m, L=L, U=U, a=a, g=g, lc_rel=lc_rel, pos=all(x > 0 for x in w)))
        print(f"  progress d={d} m={m} gap={U-L:.3e} minLCrel={lc_rel:.3e}", flush=True)
    # exact checks
    ex = []
    for i, row in enumerate(exact):
        m = i + 1
        strictlc = all(row[k + 1] ** 2 > row[k] * row[k + 2] for k in range(N - 1))
        ex.append((m, strictlc, all(x > 0 for x in row)))
    # exact L_m < L_{m+1}, U_{m+1} < U_m via exponentiated integer comparison
    exmono = []
    for i in range(len(exact) - 1):
        r0, r1 = exact[i], exact[i + 1]
        f0, f1 = r0[0], r1[0]
        g0 = Fraction(r0[N], r0[N - 1]); g1 = Fraction(r1[N], r1[N - 1])
        a0 = Fraction(r0[1], r0[0]); a1 = Fraction(r1[1], r1[0])
        # L_m < L_{m+1}  <=>  f0^(2N) (1+2g0)^(N^2) < f1^2 (1+2g1)^N
        lhs = Fraction(f0) ** (2 * N) * (1 + 2 * g0) ** (N * N)
        rhs = Fraction(f1) ** 2 * (1 + 2 * g1) ** N
        lo = lhs < rhs
        lhs = Fraction(f0) ** (2 * N) * (1 + 2 * a0) ** (N * N)
        rhs = Fraction(f1) ** 2 * (1 + 2 * a1) ** N
        hi = rhs < lhs
        exmono.append((i + 1, lo, hi))
    return rows, ex, exmono

if __name__ == "__main__":
    d = int(sys.argv[1]); M = int(sys.argv[2]); prec = int(sys.argv[3]); E = int(sys.argv[4])
    t = time.time()
    rows, ex, exmono = run(d, M, prec, E)
    N = d + 1
    print(f"## d={d} prec={prec} time={time.time()-t:.1f}s")
    ok = True
    for i, r in enumerate(rows):
        m = r["m"]
        bound = Decimal(4) / (Decimal(d) * Decimal(N) ** m) * Decimal(0.25) ** (2 ** (m - 1))
        gap = r["U"] - r["L"]
        c = [r["L"] < r["U"], r["pos"], r["lc_rel"] > 0, gap <= bound]
        if i + 1 < len(rows):
            c += [r["L"] < rows[i + 1]["L"], rows[i + 1]["U"] < r["U"]]
        ok &= all(c)
        print(f"m={m} L={str(r['L'])[:24]} U={str(r['U'])[:24]} gap={gap:.3e} "
              f"bound={bound:.3e} minLCrel={r['lc_rel']:.3e} "
              f"dL={(rows[i+1]['L']-r['L']) if i+1<len(rows) else Decimal('NaN'):.3e} checks={c}")
    print("exact strict LC/positivity:", ex)
    print("exact monotonicity (m, L_m<L_m+1, U_m+1<U_m):", exmono)
    print("ALL_OK" if ok and all(a and b for _, a, b in ex) and all(a and b for _, a, b in exmono) else "FAIL")
