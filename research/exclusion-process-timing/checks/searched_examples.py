"""Larger gains that were found by search. The schedules come from hill climbing in floating point (not published); nothing
shows that they are the best. For each one the gain is enclosed here with rigorous bounds (nonneg_bounds.py) and the exact
current at the averaged rates. The table in CONJECTURES.md has these numbers, cut off (not rounded) to three digits; for five sites and all rates it has a
larger gain found later, see pulses_ball.py."""
import sys
from fractions import Fraction as F
if not __debug__: raise SystemExit("do not run with -O: it switches the checks off")
if len(sys.argv) > 1: raise SystemExit("unknown argument")
from nonneg_bounds import protocol, current_bounds, steady_current, means

# (sites, which rates vary, gain in units of 1e-5 cut off, schedule "duration: entry, hops, exit")
CASES = [
    (3, "entry and exit", 40, ["0.0469: 0.0039 7.33e4 121 3.42", "0.00303: 2.3 7.33e4 121 1.65",
                                "0.0121: 10 7.33e4 121 0.00849", "0.00254: 0.0551 7.33e4 121 0.023"]),
    (4, "entry and exit", 97, ["0.0739: 1e-9 2e7 48.6 2e7 4.01", "0.0739: 4.01 2e7 48.6 2e7 1e-9"]),
    (5, "entry and exit", 104, ["0.1374: 1e-9 1.36e8 49.47 48.39 9.158e7 2.728", "0.1365: 2.742 1.36e8 49.47 48.39 9.158e7 1e-9"]),
    (3, "all", 113, ["3.352e-4: 1e-9 5357 544 1112", "5.593e-8: 1e-9 9.292e6 0.3426 3915",
                     "2.169e-4: 790.8 1.693e4 1e-9 795.9", "5.254e-8: 1e-9 9.909e6 2285 1e-9"]),
    (4, "all", 230, ["0.9229: 0.0001234 0.007366 5.233 0.4126 1.069", "0.00182: 0.001234 531 587.1 0.1541 3.163",
                     "0.6481: 0.4737 12.25 1.873 0.0002167 0.1749", "0.01321: 0.002971 73.25 80.78 0.008612 0.01493"]),
    (5, "all", 263, ["0.0004293: 0.1388 21.95 4489 3699 0.1279 0.01159", "0.007715: 0.01156 132.1 0.004603 840.2 67.87 140.8",
                     "0.0004051: 0.002424 0.01762 4746 3918 0.2548 0.0317", "0.006476: 54.16 8103 508.5 0.0005486 0.02092 12.12"]),
]
done = 0
for L, what, printed, rows in CASES:
    ph = protocol(*rows); assert all(len(r) == L + 1 for r, _ in ph)
    varies = {k for k in range(L + 1) if len({r[k] for r, _ in ph}) > 1}
    if what == "entry and exit": assert varies == {0, L}, "only entry and exit vary"
    lo, hi = current_bounds(ph); Jav = steady_current(means(ph)); g, G = lo / Jav - 1, hi / Jav - 1
    assert hi - lo < F(1, 10**15) * Jav, "width"
    print(f"L={L}, {what} varying, {len(ph)} phases: gain between {float(g):.6e} and {float(G):.6e}, cut off 0.{printed:03d} %")
    assert int(g * 10**5) == int(G * 10**5) == printed, "gain found by search"
    done += 1
assert done == len(CASES) == 6
print("CHECK PASSED")
