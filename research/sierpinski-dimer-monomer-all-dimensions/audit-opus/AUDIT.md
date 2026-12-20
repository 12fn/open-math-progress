# Referee audit (Opus): Chang–Chen (6.1) for every d ≥ 2

**Verdict: SOUND WITH GAPS.** None of the gaps is a mathematical error that I could find. They are formalization and exposition gaps that the authors disclose, plus some reproducibility hygiene.

I tried to break the uniform-in-d step in five ways:

1. I read §§3–6 and the code line by line.
2. I recomputed the rows from the definition with my own code.
3. I recomputed the one-site integrals independently with mpmath.
4. I ran the paper's own interval chain *outside* its certified range, at N = 16..19, against the true integer rows, to see whether it ever claims something false.
5. I ran `./verify`.

All five came back clean. The analytic chain is consistent with the truth wherever I could test it. The finite range (N = 3..19) and the interval range (N ≥ 20, i.e. a ∈ (0, 0.151] / (0, 0.147]) meet with no hole. The interval arithmetic is pure integer arithmetic with outward rounding, so there are no floating-point rounding-mode issues.

## What I checked, and how

| Check | Method (files in this folder) | Result |
|---|---|---|
| v_1(k) from the raw graph definition | `brute.py`: explicit SG_d(1) (corners + C(N,2) junctions, N cliques), with vertex and edge counts asserted. Memoised matching count with specified covered corners. | N = 3..6 equal `certificate.json` (`brute_out.txt`) |
| Gaussian representation (3) | `wick.py`: symbolic expansion of ∏(1+X_i+X_j)∏_T X_i with X^s → (s−1)!! | N = 3..6 equal the certificate |
| v_1(k) by an independent DP | `rows.py`: allocation formula (11) for a *specific* marked set T, two-type load states (it differs from enumerate.cpp's generating polynomial and bitsets) | N = 3..13 equal the certificate. N = 14 was still running at the time limit (`rows_out.txt`) |
| Exact finite inequalities | `certcheck_out.txt`: exact integers / Fractions over all rows N = 3..19 | Strict LC holds for all of them. (1) holds for all, with equality at N = 3 (q_1 = 1/4 exactly, d = 2, already in base). (2) holds for N = 7..19 |
| Crossover | a(N) = 1/(1+2c), with c(1+2c) = N−1+δ, decreasing in N. a(20) = 0.15051 (δ = −1/4) and 0.14660 (δ = 17/20) | These lie inside boxes 150 and 146. All N ≥ 20 are covered, so there is no gap between N = 19 and the boxes |
| One-site integrals vs code enclosures | `internals.py`: mpmath quadrature from the *definitions* (raw g = e^{−ch−h²/2}(1+ah)^{N−1}, not the code's 𝓛 formula or integration-by-parts form) of z_0, h̄, ℓ, P_0, P_1, both rest means and Δ, at a = 0.146, 0.1, 0.05, 0.03, 0.021, 0.01, for both δ | Every true value lies inside the code's interval, and Δ is below the code's bound (`internals_out.txt`) |
| Falsification of the analytic chain | `probe.cpp` (an instrumented copy of uniform.cpp with n_0 = N allowed) at the exact a for N = 13..19, comparing its window r ± λT_0 and its bound 𝒢 with the TRUE rows | N = 16..19: the true ratios b_{k+1}/b_k always lie inside the window, and the true N²-gap is always below 𝒢 (`probe_small_out.txt`). At N = 19 (first half), 𝒢 = 0.837 against a true value of 0.445. N ≤ 15 trips the w′ ≤ 1/2 assertion, as expected, because a > 0.17 there |
| Box table | bands.txt | 298 boxes (151 + 147). Minimum margin 0.1760 > 1/6, maximum 𝒢 0.9412 < 19/20 (box 146, δ = 17/20, i.e. N = 20). Matches the claims. The limit-end bound 𝒢 ≈ 0.453 is above the asymptotic value 1/3, which is consistent |
| `./verify` | Run from a copy in `run/` under `MemoryMax=6G`, cores 0–3 | Counts and the interval replay pass, and the bands match byte for byte (22 s). The Lean step failed at first only because `lean` was not on my PATH. With `~/.elan/bin` added, `lean/check` passes in 29 s, with axioms ⊆ {propext, Classical.choice, Quot.sound} and no sorry |

## Line-by-line notes on §§2–6 (all verified)

* **§2 change of variables.** I re-derived the plus/plus factor (1+ah_i)(1+ah_j)(1−t_it_j)/a, the opposite-sign factor (t_i−t_j)/(1−t_it_j), the minus density ratio e^{−y}, and the marked extraction values x and −x_−. I also checked (4): b_{k+1}/b_k = r+λθ, using E_νF = 0 and E_νFt = 1.
* **(6).** The product inequalities 1−z² ≤ (1−z)e^z ≤ 1 and Jensen in S² are correct, and so is ΣΣ s_is_j ≤ V²/2.
* **Norm table.** I checked all 12 entries against the orthogonal expansion in t_i − m_i. The `max(M²/2, P)`, rather than a sum, is correct: the two error terms have opposite signs, since e^{−tM}(1−t²P) ≤ ∏ ≤ e^{−tM} and 1−tM ≤ e^{−tM}. The |I| ≥ 2 tail is e^{2U}(e^V−1−V)d_2².
* **J, V half-ranges.** Σm_i is affine in k/m_*, and the code takes the correct endpoints ((mean0+mean1)/2 together with mean0 or mean1, depending on the half).
* **§4 sign patterns.** I checked:
  - the κ bound, via 1/(1−z)² ≥ 1+2z for z ≤ 3/2 and |E T′³| ≤ E T′²;
  - q/q_b = e^{−25(ρ−1)} ≤ ρ^{−8};
  - the ρ bookkeeping (ρ^{−7} or ρ^{−14} against ρ^j and m_* ≤ mρ²);
  - the pair overcount, ≤ ½(2I+YmJ)²;
  - the two branches of L_2;
  - p_* ≥ N−4 ≥ n_0−4.

  All are correct.
* **§5.** I checked the identity Z(θ²−H_2/Z) = E W[(B−θE)² − (A−θC)²] + errors, and that n_0 ≤ N makes 𝒢 an upper bound. The Lean statement `of_norms` matches the paper.
* **§6 numerics.**
  - Interval endpoints are integers × 2^−48.
  - Multiplication floors and ceils via arithmetic shifts on __int128 products, with no overflow (< 2^126).
  - Division endpoints are chosen correctly by sign, with floor-correct rounding.
  - exp uses Taylor of degree 12 at x/1024 with a ±1 ulp remainder (true remainder ≤ 3e−18 < 2^−48).
  - The atanh series identity for 𝓛 is re-derived and correct, with a [0, 2]·w^48 residual.
  - The R_g integration by parts is re-derived, including (N−1)a − c = −δa.
  - Cells crossing h = −1/(2a) are hulled with 0, the exponent of q_b is clipped, and the boundary term for a < 1/25 is below 2^−48.
  - Tails: |δ|a ≤ 0.1284 < 0.13, the logarithmic derivative is ≤ −10, and 2f(12)/10 ≈ 1.7e−18 < 2^−48.
  - The small-a end is handled by the cap b = 1/50: no 1/a appears except in bd for a ≥ 1/25, and m = 1250 ≥ 1/(2b²).
* **Reduction (2) ⇒ (1).** The ratio drops sum to r_{N−1} > (1−1/N)r_0, which is (1). This is checked in Lean as `start_uniform`.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §§2–6, CHECKS.md | Gap (disclosed) | The whole analytic layer is a paper proof. This covers the Gaussian representation, the norm table, the sign-pattern sum (7), the code-to-math correspondence and the tail allowances. Lean only checks the algebra afterwards (`of_norms`, `local_drop`), and nothing mechanically links the C++ output to the hypotheses of `of_norms`. I re-derived all of it and found no error, but this is the trust boundary. |
| 2 | asymptotic.md | Minor (not load-bearing) | This is a sketch, not a proof. The Lindeberg replacement, the "W − e^{−1/36}e^{−S²/2} → 0 in L²" step and "all these bounds vanish" are asserted at sketch level. The limit 1/3 is consistent with the data: the true N²-gap is 0.44–0.49 at N = 19 and decreasing, and the interval bound at a → 0 is 0.453 > 1/3. RESULT.md says this document "proves" the limit, which overstates it, but the theorem does not use it. |
| 3 | intervals.h `root` | Cosmetic | The binary search caps at 256, so an argument ≥ 65536 would give a wrong upper endpoint silently. It is harmless here, because every root result is then forced below 1 by `assert(W0.l > C.h ...)`, and a capped value of about 256 would trip that assertion. An explicit range assertion would be cleaner. |
| 4 | §6 / box 146 (δ = 17/20, N = 20) | Note | The tightest box has 𝒢 = 0.9412 against a threshold of 0.95, and the finer 1/800 mesh improves it. The margin is thin but rigorous. |
| 5 | verify / lean/run | Hygiene | `lean/run` invokes a bare `lean`. If elan is not on PATH, bash reports "exec: lean: cannot execute: Is a directory", because it resolves to the local `lean/` dir. `verify` also writes `build.*` and `lean/*.olean` into the source tree. Neither affects correctness. |
| 6 | RESULT.md (6.1) at d = 2 | Note | (1) holds with equality at N = 3 (q_1 = 1/4). Strictness of (6.1) comes from strict log-concavity, which holds, so this is fine and was already covered by the base result. |

## Residue

`run/`, the venv and the probe binary were deleted after the checks. The outputs listed above, the scripts and `probe.cpp` remain.
