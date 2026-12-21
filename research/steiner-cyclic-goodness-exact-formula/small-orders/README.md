# Small orders 7 ≤ v ≤ 33 (computer-checked, not in Lean)

For every admissible v from 7 to 33, L_c(v) = ⌊(5v+19)/18⌋ as well, so the formula holds for **every admissible v ≥ 7**. The orders v ≥ 37 are proved on paper and in Lean; the orders 7–33 are checked by computer only:

- **Lower bound.** An explicit STS(v) whose natural cyclic order is ⌊(5v+19)/18⌋-good, found by `small.cpp` and re-verified from scratch by `small_check.py`. New here are v = 25 (k = 8: all shifts of {0,1,14} {0,4,20} {0,3,10} {0,2,19}) and v = 33 (k = 10: shifts by 3 of the 16 base blocks listed in `small.log`). Both witnesses were also re-checked with separate code on our other machine.
- **Upper bound.** Exact rational weights on pair distances, found by linear programming and then checked in exact arithmetic, exclude k = U+1 for every STS(v). This is the same weighting method as the general proof.

The values for v = 7–19 agree with Erskine–Griggs and Stinson–Veitch. Reproduce with `g++ -O2 -o small small.cpp && python3 small_check.py` (needs scipy).
