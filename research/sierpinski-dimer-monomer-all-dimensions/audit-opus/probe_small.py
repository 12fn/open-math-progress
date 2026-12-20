"""Falsification probe: run the paper's interval chain (uniform.cpp, instrumented) at the exact a
for integer N = 13..19 (outside the certified range) and test its conclusions against the TRUE
integer rows. If the chain were mis-normalised, the true ratios/gaps would escape its bounds."""
import json, subprocess
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as F
getcontext().prec = 50
cert = json.load(open("../certificate.json"))
U = 2**48
def a_of(N, delta):
    c = (-1 + (1 + 8 * (Dm(N) - 1 + Dm(delta))).sqrt()) / 4
    return 1 / (1 + 2 * c)
for N in range(13, 20):
    row = cert[str(N - 1)]; ms = N - 2
    for second, delta in ((0, "-0.25"), (1, "0.85")):
        a = a_of(N, delta)
        lo_, hi_ = int(a * U) - 2, int(a * U) + 2
        r = subprocess.run(["./probe", str(lo_), str(hi_), str(second), "3"], capture_output=True, text=True)
        if r.returncode:
            print(N, second, "probe assertion failed:", r.stderr.strip()[-120:]); continue
        d = {}
        for line in r.stdout.split("\n"):
            p = line.split()
            if len(p) == 3: d[p[0]] = (float(p[1]), float(p[2]))
        af = float(a)
        ks = [k for k in range(N - 1) if (k <= ms / 2) == (second == 0)]
        rr = d["ar"]; ell = d["ell"]; T0 = d["tmax"][1]; G = d["gap"][1]
        rlo = (rr[0] - af * af * ell[1] * T0) / af; rhi = (rr[1] + af * af * ell[1] * T0) / af
        bad = []
        for k in ks:
            ratio = row[k + 1] / row[k]
            gap = N * N * (1 - F(row[k] * row[k + 2], row[k + 1] ** 2))
            if not (rlo <= ratio <= rhi) or float(gap) > G: bad.append(k)
        tr = [row[k + 1] / row[k] for k in ks]
        tg = [float(N * N * (1 - F(row[k] * row[k + 2], row[k + 1] ** 2))) for k in ks]
        print(f"N={N} half={second} a={af:.5f} ratio-window [{rlo:.4f},{rhi:.4f}] true ratios [{min(tr):.4f},{max(tr):.4f}]"
              f" gapbound {G:.4f} true max {max(tg):.4f} margin {d['margin'][0]:.3f} -> {'VIOLATION ' + str(bad) if bad else 'consistent'}")
