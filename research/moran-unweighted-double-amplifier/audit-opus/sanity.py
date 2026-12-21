#!/usr/bin/env python3
"""Sanity values at r = 1+1e-6, 1+1e-7 (and the claimed endpoint 1+1/330000).
K_128: exact 1-D birth-death chain in 60-digit arithmetic.
G: rigorous lower bound from the certificate (m_cert, B=65), and an
   (estimate-grade) two-sided enclosure from the exact derivative rho'_G
   (my pair solve) with row bounds ~ those of the certificate tables."""
import json
from mpmath import mp, mpf
mp.dps = 60
n = 128
res = json.load(open("run128.json"))
mcert = {"Bd": mpf(30514697174953) / 61440000000000, "dB": mpf(8130208519609) / 16512000000000}
Brow = {"Bd": mpf("64.1163"), "dB": mpf("63.1542")}

def rhoK(rule, r):
    tot, prod = mpf(1), mpf(1)
    for k in range(1, n):
        if rule == "Bd":
            g = 1 / r
        else:
            tp = mpf(n - k) / n * (r * k) / (r * k + (n - k - 1))
            tm = mpf(k) / n * (n - k) / (r * (k - 1) + (n - k))
            g = tm / tp
        prod *= g; tot += prod
    return 1 / tot

for s in (mpf(10) ** -6, mpf(10) ** -7, mpf(1) / 330000):
    r = 1 + s
    print(f"s = {mp.nstr(s, 6)}")
    for rule in ("Bd", "dB"):
        K = rhoK(rule, r)
        b = mpf(n - (1 if rule == "Bd" else 2)) / (2 * n)
        Kup = mpf(1) / n + s * b / (1 - 64 * s)
        Glo = mpf(1) / n + s * mcert[rule] / (1 + 66 * s)       # rigorous
        d = mpf(res[rule]["dG"]); B = Brow[rule]
        Glo_e = mpf(1) / n + s * d / (1 + (B + 1) * s)
        Ghi_e = mpf(1) / n + s * d / (1 - B * s)
        print(f"  {rule}: rho_K exact = {mp.nstr(K, 16)}   (K upper bnd {mp.nstr(Kup, 16)})")
        print(f"       rho_G in [{mp.nstr(Glo_e, 16)}, {mp.nstr(Ghi_e, 16)}] (est.)  rigorous rho_G >= {mp.nstr(Glo, 16)}")
        print(f"       rigorous margin rho_G - rho_K >= {mp.nstr(Glo - K, 6)};  est. advantage in [{mp.nstr(Glo_e-K,6)}, {mp.nstr(Ghi_e-K,6)}];  1st-order s*adv = {mp.nstr(s*res[rule]['adv'],6)}")
