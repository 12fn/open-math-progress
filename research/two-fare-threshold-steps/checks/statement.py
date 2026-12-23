"""The printed statements against computed step widths. Tests, not proofs.

usage: statement.py            check the statements of README.md
       statement.py NAME       check an altered statement; exit code 3 and a line "REJECTED" are expected
NAME: swapped-rates    two fares, step log(1+lam1/lam2)/lam2
      shifted-limit    two fares, step moved by 1e-3
      offset-factor    offset formula without the factor 2
      skipped-fare     several fares, step log(1+lam_j/lam_1)/lam_j

Two fares: gauge_dp (long double; path in the variable GAUGE_DP, or a file next to this one) up to n = 800; T_n for n <= 60 is compared with dp_exact.py.
Several fares: ../audit/other-machine/dp.py (fixed point) up to n = 200.
A limit cannot be read off finitely many steps. The test asks that the distance to the claimed limit
is small at the largest n, and falls to less than half when n doubles. The offset formula converges
more slowly: the bound proved for it falls like n^(-1/2). There the distance must fall by a fifth at each doubling."""
import os, subprocess, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as F
from math import log
here = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [here, os.path.join(here, "..", "audit", "other-machine")]
import dp_exact
from dp import DP

NAMES = ("swapped-rates", "shifted-limit", "offset-factor", "skipped-fare")
alt = sys.argv[1] if len(sys.argv) > 1 else ""
if len(sys.argv) > 2 or (alt and alt not in NAMES):
    sys.exit("usage: statement.py [" + " | ".join(NAMES) + "]")

def fail(text):
    if alt:
        print("REJECTED (%s): %s" % (alt, text)); sys.exit(3)
    sys.exit("FAILED: " + text)

def two_fares(l1, l2, p1, p2, N=800):
    raw = (l1, l2, p1, p2)
    out = subprocess.run([os.environ.get("GAUGE_DP", os.path.join(here, "gauge_dp")), *[repr(float(F(z))) for z in raw], str(N)],
                         capture_output=True, text=True, check=True).stdout
    rows = [list(map(float, s.split())) for s in out.split("\n") if s]
    assert len(rows) == N
    exact, _ = dp_exact.run(*raw, 60)
    assert all(abs(exact[n] / dp_exact.ONE - rows[n - 1][1]) < 1e-12 for n in range(1, 61)), "the two programs disagree"
    l1, l2 = float(F(l1)), float(F(l2)); L = l1 + l2
    step = log(1 + l2 / l1) / l2
    claim = log(1 + l1 / l2) / l2 if alt == "swapped-rates" else step + 1e-3 if alt == "shifted-limit" else step
    width = {n: rows[n - 1][3] for n in (200, 400, 800)}
    err = {n: abs(w - claim) for n, w in width.items()}
    print("rates %g, %g prices %s, %s: step at n=800 %.6f, claimed limit %.6f, distance at n=200, 400, 800: %.1e %.1e %.1e"
          % (l1, l2, p1, p2, width[800], claim, err[200], err[400], err[800]))
    if not (err[800] < 5e-4 and err[400] < err[200] / 2 and err[800] < err[400] / 2):
        fail("the steps do not approach the claimed limit")
    # offset: the formula with the moments at T_n, against T_n - delta n extrapolated in 1/n
    a = 1 / step
    direct = 2 * rows[799][2] - rows[399][2]
    factor = 1 if alt == "offset-factor" else 2
    val = [log(l2 * L * rows[n - 1][4] / (factor * a * (L - a) * rows[n - 1][5])) / l2 for n in (200, 400, 800)]
    d = [abs(v - direct) for v in val]
    print("    offset: extrapolated %.4f, from the formula at n=200, 400, 800: %.4f %.4f %.4f" % (direct, *val))
    if not (d[1] < 0.8 * d[0] and d[2] < 0.8 * d[1]):
        fail("the offset formula does not approach the extrapolated offset")
    return direct

def several_fares(lam, p, N=200):
    s = DP(lam, p, N, 300).run()
    for j in range(1, len(p)):
        low, high = float(sum(lam[:j])), float(sum(lam[:j + 1])); l = float(lam[j])
        claim = log(1 + l / float(lam[0])) / l if alt == "skipped-fare" else log(high / low) / l
        T = [s.f(v) for v in s.T[j]]
        err = {n: abs(T[n] - T[n - 1] - claim) for n in (50, 200)}
        print("rates %s prices %s fare %d: step at n=200 %.6f, claimed limit %.6f, distance at n=50, 200: %.1e %.1e"
              % (",".join(map(str, lam)), ",".join(map(str, p)), j + 1, T[N] - T[N - 1], claim, err[50], err[200]))
        if not (err[200] < 1e-2 and err[200] < err[50]):
            fail("the steps of fare %d do not approach the claimed limit" % (j + 1))

if alt != "skipped-fare":
    same = [two_fares("1", "3", r, "1") for r in ("2", "5", "50")]
    assert same[0] > same[1] > same[2], "the offset must fall when p1/p2 grows"
    two_fares("1", "1", "2", "1")
    two_fares("2", "1", "5", "1")
if alt in ("", "skipped-fare"):
    several_fares((1, 1, 1), (4, 2, 1))
    several_fares((F(1, 2), 1, F(3, 10), 2), (10, 5, 4, 1))
if not alt:
    # nearly equal fares: the step of the merged fare comes first
    s = DP((1, 2, 2), (4, 2 + F(1, 10**12), 2), 50, 400).run()
    w = [s.f(s.T[j][50] - s.T[j][49]) for j in (1, 2)]
    print("rates 1,2,2 prices 4, 2+1e-12, 2: steps at n=50 are %.5f and %.5f; merged fare log(5)/4 = %.5f" % (*w, log(5) / 4))
    assert all(abs(z - log(5) / 4) < 5e-4 for z in w)
if alt:
    print("the altered statement was NOT rejected"); sys.exit(1)
print("STATEMENTS AGREE WITH THE COMPUTED STEPS")
