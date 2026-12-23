SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics needs no repair. The fixes are wording: one overclaim, one missing source caveat, one false-but-harmless remark.
Read: proof.md and RESULT.md, drafts of 23 December 2026.

## Status per claim
| Claim | Status |
|---|---|
| (W) theta(t)/t -> a, with bounded error | proved (Section 2; elementary) |
| (S) T_{n+1} - T_n -> log(1+lam2/lam1)/lam2, all lam1, lam2 > 0, p1 > p2 > 0 | proved |
| (I) the limit does not depend on the prices | proved |
| Theorem 2 (T_n - delta n converges, formula) | proved |
| Theorem 3 (continuous, strictly decreasing, onto R) | proved |
No gap that I had to close.

## Required fixes
**Fix 1 (RESULT.md)** (the constant is not fully explicit: sigma0 is an infimum over all m, proved positive but only sampled)
Old: `|T_n - delta n| <= C with an explicit C;`
New: `|T_n - delta n| <= C, with C explicit except for one constant (sigma0 of Lemma 2.3), which is proved positive but computed only over sampled m;`

**Fix 2 (RESULT.md)** (nobody here read Hodge's thesis)
Old: `1. **(S), the conjecture as printed:**`
New: `1. **(S), the conjecture as quoted by Banerjee, Erera and Toriello (arXiv:2403.11443v2, p. 2; Hodge's 2008 thesis itself was not read), for two fares, constant arrival rates, one unit per customer and no salvage value:**`

**Fix 3 (proof.md, proof of Prop. 2.4)** (at k = l, t = 0, n >= 1 the mean is 0 and D^l_n = 0, not > 0; never used)
Old: `By (0.2) it is > 0 for at < n + l, = 0 at at = n + l, < 0 after;`
New: `By (0.2), wherever its mean at+k-l is positive, it is > 0 for at < n + l, = 0 at at = n + l, < 0 after;`

## Optional
- RESULT.md, table note: the entries at n = 1600 of rows 2 and 3 are no longer from program A only. My program gives n^2(width - delta) = -93.390 and -356.576, and T_1600 = 1105.039046979761289, 1097.224332507219790, equal to program A in all printed digits. The n = 6400 column and (1,3,2,1) at n = 1600 remain program A only.
- CONJECTURES.md C1: say that the approach is slow when lam2/lam1 is small (rho near 1). For (5,1/2,4,3), n^2(width - delta) is 1407 at n = 2000 and 2338 at n = 4000, so it has not settled there. This does not contradict C1; the evidence quoted for C1 is from lam2/lam1 >= 1 in the table. (Correction, 23 December 2026: the value at n = 4000 is 2335, not 2338, by program A and by another referee's program.)
- CONJECTURES.md C2 is proved in several-fares.md (unrefereed at the time of this report).

## What was checked, in the order of the brief
1. **Model.** Rederived: V_n' = lam1(p1-V_n+V_{n-1})^+ + lam2(p2-V_n+V_{n-1})^+; u_0 = p2-p1 is the value with psi(u_0) = 0, so the n = 1 equation has the common form. u_n > -d, strict decrease in t, concavity in n, limit -d, one zero T_n, T_n < T_{n+1}: all right. Source (fetched, pdf of v2): t is the time LEFT until the end; a low fare is accepted "if (and only if) the inventory remaining exceeds theta(t)", theta non-decreasing in t. That is the proof's theta(t) = #{n >= 1: T_n < t}, including at t = T_n (tie: accept). The step at level n >= 0 is (T_n, T_{n+1}], T_0 = 0, so its width is exactly T_{n+1} - T_n. The question in the source is the one settled. The stronger conjecture (p. 18-19: the constant depends on lam1, lam2 but not on p1, p2) is settled as well. The source reports step sizes "approximately 0.69" for lam1 = lam2 = 1; the theorem gives log 2.
 Other readings: with time elapsed over a horizon T the widths are the same intervals in reverse order; "as t -> infinity" then only makes sense in time to go. Nothing is shown for time-varying rates, group bookings or salvage values.
2. **Section 2.** Gauge equations (2.1)-(2.3), E_n, (2.4), Lemmas 2.1, 2.2 (generalised Poisson mass), 2.3 (every S_m > 0 and liminf > 0 give inf > 0 over ALL m) recomputed by hand. Props 2.4, 2.5: cell inequality with exact constants, initial data for all n (including n <= l), boundary n = 0, all right. The comparison principle needs only continuity and piecewise C^1, so the kinks are harmless; it is an induction on n, so nothing is needed for n = 0 except the boundary inequality. T_n is within delta l of delta n, l independent of n. Corollary 2.6 and (2.7) right (fourth central moment mu + 3mu^2).
3. **Lemma 3.1.** S is closed under locally uniform limits: points where the limit is 0 are forced into |zeta| <= l by the two strict-sign conditions, where P = H = 0 satisfies the bounds. The constants C, c survive because N^{3/2}(N+at)^{-3/2} -> 1.
4. **Lemma 4.2, Prop. 5.1.** The stopped process stays where the linear equation holds for both neighbours; the constants depend only on S, B; no n or t enters, as S is defined in zeta alone. In Prop. 5.1 the comparison is of U with its own shift W = S_1 U, so S having many elements (multiples, time shifts) is no problem; a multiple W = const * U is excluded by the far-field ratio tending to 1. The contact point cannot escape (|zeta_i| <= Z, Z independent of i because c_i > c*/2), recentring by S_{j_i} keeps everything in S, and the backward-in-time propagation of D_0 = 0 is right (e^{Lt}D_0 nondecreasing). Step 3 is symmetric. Zeros: Lemma 5.2 gives a single zero, T_N - delta N is bounded, so no zero escapes and locally uniform convergence suffices; a nonzero derivative is not needed.
5. **Theorem 2.** (6.1), the renewal argument for psi, D, (6.2), and (6.3) (summation by parts, including the n = 0 term a lam1 t H_0) recomputed. Q+, Q- > 0. Lemma 6.1(b): passage to killed Brownian motion right, near-boundary mass controlled by the linear bound; (c) right: K_s(v,w)/w -> G_c(v,s) as w -> 0, and the first moment concentrates at 0 by (2.7). Lemma 6.2: exit probabilities, exit time bound and the order of limits (N first, then eps, for fixed zeta0, then zeta0 -> infinity) right. For H, reaching n = 0 is harmless.
6. **Theorem 3.** (7.1), strictness, both limits (p1/p2 -> 1 gives +infinity, p1/p2 -> infinity gives -infinity), local uniformity of the constants in d: right.
7. **Own dynamic programme** (C++/MPFR, V_n from its definition, Taylor steps, Newton/bisection for T_n, 275 to 2600 bits, written before reading dp_exact.py or gauge_dp.cpp; second program, written after reading theirs, in long double RK4 on V_n - V_{n-1}). Intercepts: direct = Richardson extrapolation of T_n - delta n in powers of 1/n; moments = Theorem 2 formula with Q+(T_n), Q-(T_n), extrapolated in powers of n^{-1/2}. The last digits are extrapolation noise.

| lam1, lam2, p1, p2 | n max | T_n - delta n at n max | n^2(width-delta) | x_inf direct | x_inf from Theorem 2 |
|---|---|---|---|---|---|
| 1, 1, 2, 1 | 406 | 0.188922 | 8.923 | 0.2136 | 0.2139 |
| 1, 1, 10, 1 | 1600 | -3.996442 | -93.39 | -4.056 | -4.056 |
| 1, 1, 1001, 1 | 1600 | -11.811156 | -356.6 | -12.04 | -12.0 to -12.06 |
| 1, 3, 2, 1 | 400 | 0.121900 | 1.744 | 0.12641 | 0.12641 |
| 1, 20, 3, 1 | 200 | -0.032114 | 0.02406 | -0.031992 | -0.031992 |

 (Extrapolations use n <= 423.) All table entries of RESULT.md up to n = 400 that I recomputed (rows 1-4) agree in every printed digit.
 Slow cases (rho within 0.01 of 1), long double, n = 4000, unextrapolated T_n - delta n and Theorem 2 value: (8,2,25,20) 1.323, 1.253; (8,2,25,1) -2.823, -2.659; (5,1/2,4,3) 3.513, 3.446. Both columns still move, slowly and in the same direction; consistent with one limit, not a sharp test. (1,1/20,1.01,1): T_n - delta n = 40.8 at n = 400, far from its limit; no test of the theorem.
 In my MPFR runs the high fare was never refused and u_n changed sign in the right order at each T_n. My first runs stopped on a strict concavity test when u_1 - u_2 fell below the working precision; with a rounding allowance no violation was found.
8. **RESULT.md.** Apart from Fixes 1 and 2 it separates proof, numbers and single-program numbers correctly. The count of sets where an explicit solution was not evaluated (one of two in four, both in two, neither in three) agrees with data/check_proof.txt.

## Not checked
Hodge's thesis (not available to me); prior work (excluded by the brief); the n = 6400 values; the author's several-fares scripts were read, not rerun; check_proof.py and check_limits.py were read, not rerun (their stored outputs were read). There are no Lean files.

## Weakest remaining step
None that I consider doubtful. The most delicate is the matching in Lemmas 6.1(b) and 6.2, which only Theorems 2 and 3 use. (S) rests on Lemma 4.2 and Prop. 5.1, which I consider complete.

Last look 2026-12-23: proof.md, RESULT.md and CONJECTURES.md unchanged since I read them. My programs in this folder: ref_dp2.cpp, mf2.cpp, ana.py.
