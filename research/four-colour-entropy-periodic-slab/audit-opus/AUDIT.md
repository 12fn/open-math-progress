# Adversarial audit: 1.7915007 < W(S_3P, 4) < 1.7936482 (four-colour-entropy-c3)

Auditor: Opus (referee pass), 2026-12-20. Independent code: `audit-opus/mine/slab.cpp` (written from scratch; shares no code with the submission). The submission's own checkers were run in a copy at `audit-opus/repl`. Logs are in `audit-opus/their_verify.log` and `audit-opus/mine/`.

## Verdict: **SOUND WITH GAPS**

The mathematics of both bounds is correct. I re-derived it. Their exact-integer checkers pass, and every quantity I could recompute independently agrees with theirs. The gaps are about independence and novelty, not correctness. The two load-bearing big certificates (the width-7/width-9 weighted strips and the 24^7 diagonal vector) were checked only by the submitter's own code. I reproduced the same method at smaller widths. The "improvement over the published bound" is also real but cheap: the textbook unweighted Calkin–Wilf/Friedland ratio at width 5/3 already beats Shrock–Xu.

## 1. Method check

**Model.** A site is a triangle coloured by an injective triple ("tile", 24 of them). Adjacent sites are compatible iff they differ in every layer, which gives degree 11. Correct for Z^2 x C_3: each fibre is K_3, and layer i connects to layer i only. My brute force over raw vertex colourings matches the tile transfer exactly: 1x1 24, 1x2 264, 1x3 2,904, 2x2 16,488, 2x3 1,030,536, 3x3 368,654,424, with both transfer orientations equal.

**Lower bound (Section 2).** f_n is positive, T_n is symmetric and nonnegative, and ||T_n||_2 = rho(T_n). So f^T T^8 f = ||T^4 f||^2 <= rho^2 ||T^3 f||^2. Reading the (2k+1) x n box column-wise gives 1^T A_{2k+1}^{n-1} 1, with weights only on the first and last tiles of each column. A_j is symmetric (w is symmetric) and nonnegative, so the growth rate is rho(A_j). Hence W^6 >= alpha_9 / alpha_7. The bounds alpha_7 <= max(Av/v), from the Collatz–Wielandt bound with the Perron vector, and alpha_9 >= the Rayleigh quotient (symmetric A_9) are valid. I checked that the weight rule is symmetric and colour-invariant: e = t^{-1}u, and both "e(3)=3" and "e^2=1" are inversion-invariant. Their **validity does not depend on the weights being optimal**. Correct.

**Upper bound (Section 3).** I re-derived the following:
* the diamond tiling in (u,v) = (x+y, x-y) coordinates, which gives W^{6mn} <= H(m,n) by the negligible-remainder argument;
* the alternating B_n, B_n^T row transfer (I checked the neighbour indices v = 2i, 2i+2 and the reverse step);
* W^{6n} <= rho(R_n), with R_n = B B^T PSD, so rho^7 <= tr R^7;
* the 14-row cylinder read along v as 1^T (D D^T)^{n-1} D 1 with D(y,x) = prod [y_i~x_i][y_i~x_{i+1}].

The **symmetry needed** is D^T z <= b z. With the shift y'_i = y_{i-1} one gets (D^T z)(x) = sum_{y'} D(x,y') z(shift y'), so D^T z = D z whenever z is rotation-invariant. Their checker builds z by orbit expansion under rotations, reflections and layer permutations, with an explicit overlap check, so z is invariant and positive on all 24^7 words. D-words have no internal constraints, and checking only outputs with y_0 = 012 is enough by colour invariance. Then W^21 <= b. Correct.

**Matching the source normalisation.** (rho(T_2)/11)^{1/3}: my bracket 62.50529247 <= rho(T_2) <= 62.50529249 gives 1.78446500. This matches Shrock–Xu Table I's 1.78 and the submission's 1.7844650 < W_l < 1.7844651, which supports the claim that W is per vertex (the exponent 3mn).

## 2. Independent numbers (exact integer Collatz–Wielandt brackets, my code)

| Transfer | My rigorous bracket | Theirs |
|---|---|---|
| T_2 (free, unweighted) | [62.5052924701, 62.5052924810] | [62.50529247, 62.50529249] |
| A_5 (weighted 5/2/1) | [49660.8359405, 49660.8361222] | [49660.835, 49660.837] |
| T_3, T_5 (unweighted) | 358.0867798–358.0867802; 11815.38619–11815.38622 | n/a |
| A_3 (weighted) | <= 1504.4380207 | n/a |
| C_4, C_6 (cyclic columns, square orientation) | rho(C_4) <= 1391.6957364; rho(C_6) <= 40687.2423412 | n/a |
| A_7 (float power iteration, **non-rigorous**) | about 1641615.25 (float32, resolution 0.125; consistent) | <= 1641615.23 |

The A_5 match validates their weight and transfer implementation at width 5. Their width-7 checker uses the same code path.

**My coarser rigorous enclosure** (exact rationals, then a 6th root by Fraction bisection; for the upper bound a float root on an exact rational, with a margin far above rounding):

* unweighted W^6 >= rho(T_5)/rho(T_3) gives **W >= 1.790921**;
* weighted W^6 >= alpha_5/alpha_3 gives **W >= 1.791045**;
* the even-trace square-cylinder bound W <= rho(C_6)^{1/18} gives **W <= 1.803355** (C_4 gives 1.827941).

So **1.791045 <= W <= 1.803355** independently. Their interval [1.7915007, 1.7936482] sits inside mine, and the bounds keep the correct ordering. Their NOTES report C_8^{1/24} of about 1.79618, which fits my C_4 → C_6 trend.

## 3. Their checkers

`./verify.sh` (in the copy): F2, W5, W7 and the three W9 moment steps verified; D7 verified on all 191,102,976 normalized rows (Dv <= 213050.4 v); the rational endpoint checks passed; all 5 mutations rejected at the intended check. EXIT 0. The endpoint arithmetic in `check_numbers.py` uses exact Fractions. I recomputed (54271688/1641615.23)^{1/6} = 1.79150074 and 213050.4^{1/21} = 1.79364815, both on the correct side of the stated decimals.

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| G1 | README.md "Verification and trust"; check_free.cpp / exact9.cpp; check_diag.cpp | Medium | **No independent-party check of the load-bearing certificates.** alpha_7 <= 1641615.23, alpha_9 > 54271688 and D z <= 213050.4 z are verified only by the submitter's code. exact9.cpp is a second implementation by the same author, and the "independent" check is self-independence. I reproduced the method at widths 2/3/5, and my A_5 matches to 7 digits. My float estimate of alpha_7 (1641615.25) agrees with their bracket, but I did not rigorously re-check widths 7, 9 or the D7 diagonal in my own code (24^6 normalized states: feasible, but beyond this audit's time box). Before publication, have a third-party script check D7 and W7 at least. |
| G2 | README.md "improves the source's published lower bound" | Low (novelty framing) | The improvement over Shrock–Xu's 1.7845 is real, but the standard unweighted strip ratio rho(T_5)/rho(T_3) already gives 1.7909. The value is in the tight two-sided enclosure (width 0.0021) and the diagonal upper bound, not in beating 1.78. The framing should lead with the enclosure. Priority is self-reported as unconfirmed (OpenAlex/dissertation unavailable), and I could not search either (no network). |
| G3 | proof.md Section 1 "Boundary conditions" | Low | The odd-length and periodic-limit argument (cycling layers gives a 3-step closed walk) is correct but terse. The claim that the free, cyclic and iterated limits all coincide is standard and fine. |
| G4 | lean/ | Info | Lean covers only abstract inequalities and small numerics, and faithfulness.md says so honestly. I did not replay it. |

No fake passes found: the mutation suite actually perturbs certificate values, and the checkers test every normalized component rather than representatives.

## Reproduce my checks

```
cd audit-opus/mine && g++ -std=c++17 -O2 -o slab slab.cpp
./slab brute
./slab free 2 0 80; ./slab free 3 0 80; ./slab free 5 0 120
./slab free 3 1 80; ./slab free 5 1 120
./slab cyc 4 0 80;  ./slab cyc 6 0 120
g++ -O2 -DREAL=float -o slab_est slab_est.cpp && ESTONLY=1 ./slab_est free 7 1 30   # ~3.2 GB
```
(binaries and the repl copy were deleted after the audit)
