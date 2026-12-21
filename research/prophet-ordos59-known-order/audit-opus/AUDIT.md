# Hostile referee audit: weighted Bernoullis are extremal (r_k = ρ_k, all k)

Auditor: Opus. Date: 2026-12-21. I wrote all the code here myself from the text. None of it is imported from the grind, except where I re-ran their own checkers, and the log says which those are.
Targets: `../proof.md` §§1–10, `../README.md`, `../verify.py`, `../crosscheck.py`, `../lean/Barrier.lean`.

## Verdict: SOUND WITH GAPS

I tried hard to break it and couldn't. The argument isn't a "Bernoulli splitting" argument, and that is exactly why the k = 4 splitting obstruction doesn't kill it. For k ≥ 4 it works directly on general multi-atom rows, one threshold at a time, using a potential. Every step I traced holds. The single nontrivial inequality that carries the whole thing is the per-trial bound (16). I confirmed it numerically and independently on dense grids for k = 3, 4, 5, 6, 8, 12. It fails numerically at k = 2, which the proof never claims, so the test can actually detect a failure. The constants check is exact and reproduces. Adversarial searches over general laws (k = 2) and over general multi-atom rows (k = 3, 4, 5) never got below ρ_k. The gaps are rigor and exposition: compressed regularity arguments, a paper proof with partial Lean, and no external review. None of them is a hole I could turn into a counterexample.

## 1. The old warning (0.597 / 0.614 / 0.618)

**Source.** `../prophet-one-poisson-all-k/audit-opus/AUDIT.md` §1, "Control". In the block (T-)formula of the Bernoulli problem, the referee replaced each block's count increment by an *arbitrary capped law on {0..k}*. The minimizers were bimodal, for example mass only at 0 and at k.

**Why these laws aren't realizable by any independent reward sequence.** Fix a threshold x. Each offer, whatever its law (multi-atom, heavy-tailed, mutually exclusive levels), contributes exactly one indicator 1{X_i ≥ x} to the count at x, and offers are independent. So the count at every fixed threshold is a Poisson-binomial. That makes it ultra-log-concave, with interval support. A mass-{0,k} law, or any non-log-concave law, can't be the count at any threshold. A single offer can't produce more than one unit at a threshold, so general laws can't create non-log-concave count behaviour.

**What general laws *can* do beyond Bernoullis** is couple the thresholds inside one offer (mutually exclusive levels), which changes the online marginals differently than independent splitting does. The proof's (1,1/2,1/4,0) example shows this is real at k = 4. But the prophet side depends only on the per-threshold count marginals: D = 1 + ∫ E min(k, Y(x)) dx, linear in each threshold's law. The proof bounds each threshold separately, through the Poisson-binomial Stein bound (3), and handles the online side exactly through the rank-interval promotion of §2. So the relaxation that produced 0.597 sits strictly outside the model, and the proof never uses or needs it. Reconciled.

**Tried to realize anyway (k = 2, exact).** `general.py` runs a direct general-law evaluator. The online value comes from backward induction. P = E[top-2] comes from the exact piecewise threshold integral, validated against brute-force enumeration in exact rationals. The search covered 2–5 offers with 2–4 support points each. Log-values were drawn from N(0, 3²), so huge and tiny values both appear. Logits were drawn from N(0, 3²), so rare atoms appear. 30% of starts were seeded with increasing scale plus a rare large terminal prize. Each start ran Nelder–Mead and then L-BFGS-B, with many random starts, and the best instance was re-evaluated in exact rationals. **Result: the best exact rational V/P is 0.6665354625 (4 offers, 4 atoms each, including rare atoms near 2480 and 1047). That is about 2/3, which is the scale small lists can reach. Nothing came near ρ_2 = 0.62690.** That is expected: small instances can't even reach the Bernoulli infimum, which needs a Poisson limit. For k = 2 the reduction is also an exact identity (§3 below), so no k = 2 counterexample can exist.

## 2. The proof, line by line

| § | Claim | Status | Notes |
|---|---|---|---|
| 1 | Normalize; cap at u_{i+1}; P ≤ D = 1 + P(capped); terminal prize J w.p. 1/J keeps V exactly and P → D | ✓ | Same as general-laws §3, re-derived. Capped Bellman values shift by exactly −u_i, the prize adds +1, so the net shift at i = 1 is 0. |
| 1 | Raise below a_k to a_k; round between consecutive marginals preserving conditional mean | ✓ | Bellman increments E(X−a_j)^+ and E min(a_{j−1}, max(a_j, X)) are affine between consecutive marginals, so V is unchanged exactly. Top-k sum is convex and nondecreasing in each coordinate, so with independent fresh coins P only increases. Earlier offers see unchanged marginals. **This is a genuine reduction to rows (multi-atom offers on the current marginals), not to Bernoullis.** Cross-validated numerically: my row evaluator and my direct-law evaluator agree (V exactly, P within 1/J). |
| 2 | D − CA = k+1−Ck+∫[Cm(x) − E(k−Y(x))^+]dx; initial value 1−C; promotion = bottom fraction q_j of each rank interval | ✓ | Re-derived. The new trial at x ∈ (a_{j+1}, a_j) has probability q_j, and a'_{j+1} = a_{j+1} + q_j(a_j − a_{j+1}) promotes exactly (a_{j+1}, a'_{j+1}). |
| 2/5 | Replace integrand by U_m(t(x), b(x)), with t = Σp_i(x), b = λΣp_i(x)²; U_m ≥ Cm − E(k−Y)^+ (m > 0), U_0 = 0 | ✓ | Needs (3) and v_m ≥ 0. Here t(x) and b(x) are both nonincreasing in x, so bottom (promoted) points have the largest (t, b). |
| 4 | Stein bound (3): E(k−S)^+ ≥ d(t) − λΣp_i², with λ_k = 4^{k−1}/(k·C(2k,k)), 0.217 (k=4), 0.192 (k=5) | ✓ (identity re-derived; constants checked numerically at 80 digits) | sup_t L(t) = 0.21633 (k=4) < 0.217; 0.19026 (k=5) < 0.192; 0.17178 < λ_6; 0.14675 < λ_8; 0.11822 < λ_12; 0.09060 < λ_20. The direct max drop of the Stein solution equals L(t), confirming "largest drop at n = k". Random Poisson-binomials: slack ≥ −2e−16. The analytic proof of max_b c(a,b) = c(a,a) (Cauchy–Schwarz step) was read but **not independently re-derived in full**. Numerics support it. |
| 5 | v_m monotone, deadlines θ_m nested, (9) identities, (10) first-arrival form; promotion cost U_m − U_{m−1} nondecreasing in t and in b | ✓ (re-derived (9), (10) for H_m; numerics) | min ∂_t cost and min Δ_b cost ≥ −2e−15 on grids, k = 3..8. |
| 5 | Root and Bernoulli realization ⇒ r_k ≤ ρ_k ≤ 1/C | ✓ | Same mechanism as the refereed one-Poisson proof. My root of 1 − C + v_{k−1}(0,0) = 0 gives 1/C = 0.6269013, 0.6852354, 0.7215744, 0.7472630 at k = 2..5, matching the refereed ρ_k to grid error (4e−9). Block means from my deadlines match general-laws' witnesses (k=4: 1.166, 1.099, 1.476). |
| 6 | (12) R_m ≥ r(v_m; a, F) via ∂_F r ≤ 1 and (13) | ✓ | Re-derived the ∂_F r formula and the bound z/(2−z). Re-derived the reversed-time ODE Ṙ_m = R_{m−1} + π − R_m and the interpolation step. Numerics: (13) excess ≤ −1.9e−8 over 2e5 random (a, F, x), so it is tight near z → 0 but valid. max ∂_F r = 0.983 ≤ 1. |
| 6 | (14) R_{m−1}(θ_m) ≥ 2λ; (15) R_{m−1} − R_m ≥ 2λH_m on continuation | ✓ | Checked the equivalence y(2λ) ≤ a ⇔ λ/a + 2λ/F ≤ 1 by hand, and the "t ≤ L" argument. (15) by subtraction of (10) up to θ_m. Numerically the (15) slack is positive at k = 3..8 (min 1.1e−5 at k = 8) and **negative at k = 2 (−0.015)**, consistent with the proof excluding k = 2. |
| 7 | (16): (1−p)U_m(t+p, b+λp²) + pU_{m−1}(·) ≤ U_m(t,b) for all t, b ≥ 0, p ∈ [0,1], 1 ≤ m < k | ✓ (every case re-derived) + **independent numerics** | W′ bound re-derived. δ ≤ 0 from (15). δ > 0, m = 1: C − v_0 monotone. m > 1: (18) exact; case a ≥ 2λ by chord; case (i) by y(λ) ≤ 3λ/8 using (7); case (ii) by the √ ODE bound, then ∫e^{−s}[(z+p−s)²−1]^+ = [(z+p−1)^+]² and the (1−p)(1−z)² identity. All checked by hand. Numerics in §4. |
| 7 | Rank-interval integration (bottom fraction pays ≥ average promotion cost) | ✓ | Elementary rearrangement, also Lean `rank_interval`. |
| 8 | λ ≤ .445/√k (k ≥ 64); F(T) ≥ f_* = 1/(1+8√k/9); (7) via convexity in F; two-time witness ε ≥ .45/√k for k ≥ 1e5 | ✓ | Walked through each bound. Numerically evaluated the exact expected reward of the two-time strategy: k = 1e5: 147.3 vs needed 141.3; k = 4e5: 295.2 vs 283.6; k = 2e6: 660.7 vs 635.4. Each value also exceeds the paper's own lower estimate. |
| 9 | Certified grids for 4 ≤ k < 1e5; small-k cutoff L for k ≤ 8 | ✓ (re-ran; logic read) | `verify.py`: "Passed capacities 4 through 99999 using 174 stopping grids" (6 s). `crosscheck.py`: 108 rational histories plus all 174 grids, min margin 5.33e−6. The logic is sound: lower masses, upper d, zero on omitted states, root monotone in C, and all conditions monotone in ε and λ. I did not audit the base-2^96 packing bit-by-bit; crosscheck's independent float summation agrees. |
| 10 | k = 1, 2, 3 by exact Bernoulli splitting of rows + refereed ρ_k | ✓ | Re-derived the k = 3 split (trials b, a, 1 with probabilities 1, (q_2−q_1)/(1−q_1), q_1): all marginals and all E(X−a_j)^+ increments match, and the prophet weakly gains. Same construction as general-laws §4, so this is **consistent with general-laws' k ≤ 3 equality proof**. The new paper uses it for k ≤ 3 and the potential only for k ≥ 4. |

**Is "the infimum is approached by Bernoulli instances" proved or asserted?** Proved, and in both directions. Upper: §5 gives an explicit Bernoulli block family, with finite trials and a terminal prize, whose ratios tend to 1/C. Lower: §§1–2 + 4–7 prove D − CA ≤ 0 for *every* row array, hence for every general-law instance. No splitting of general offers into Bernoullis is used for k ≥ 4, and none is claimed.

### Issues found

| # | Severity | Location | Issue |
|---|---|---|---|
| 1 | Minor (rigor) | §5 regularity | Differentiability of v_m in b, continuity of derivatives at deadlines, and the derivation of (10) for ∂_tU_m are compressed into a few sentences ("dominated convergence", "differentiate (9) again"). I believe them, and the numerics agree, but they need writing out. |
| 2 | Minor (rigor) | §4, max_b c(a,b) | The Cauchy–Schwarz/quadratic argument for c(a,b) ≤ c(a,a) is terse. I checked the conclusion (sup L ≤ λ) numerically but not every algebraic line. For k = 4, 5 the proof uses the computer bound (5) anyway. |
| 3 | Minor (scope) | §§9, 8 | The finite range rests on an exact-arithmetic program (`verify.py`). The verifier is short and reproducible, but it is part of the proof and has had no independent line-by-line code review beyond mine. |
| 4 | Minor (presentation) | §2 "first comparison" and §3 | These are dead ends or alternatives inside the proof file. They are labelled as such, but they make the main line harder to follow. §3's claimed equivalence is not used and was not audited. |
| 5 | Info | (16) at k = 2 | My numerics show (16) fails at k = 2 (W(p)−W(0) ≈ +7.6e−7 at b = 0, p = 0.03, t = 1.2) and (15) fails there. This is harmless because k ≤ 3 goes through splitting, but it shows the margins are genuinely thin, and why (7) needs λ ≤ 1/4. |
| 6 | Info | External | No external referee. Lean covers only algebraic and ODE-comparison kernels, with the analytic inputs as hypotheses (see §5). The prior-work screen was limited (OpenAlex 429, removed Zenodo record). |

## 3. k = 3 base case consistency

The paper's §10 k = 3 argument is word-for-word the splitting from `../prophet-general-laws/proof.md` §4 ("Comparison with the special cases"), and I re-verified the marginal algebra by hand. My numerics show (16) also holds at k = 3 with λ_3 (not claimed). So the potential method would independently cover k = 3 if (7)/(8) were checked there, and there is no tension between the two routes. The k = 4 obstruction (fourth marginal 1/4 vs 3/8) defeats splitting only, which the k ≥ 4 proof never uses.

## 4. Independent numerics of the key lemma (16)

My code is `lemmas.py` and `dense16.py`. It computes v_m(t,b) = e^t∫_t^∞ e^{−s}[v_{m−1} − a]^+ ds on a t-grid with step 2e−4, at the sharp root C, and evaluates W(p) − W(0) over all grid t ∈ [0, 2k+4].

- Structured grid (10 b-values in [0, 2] × 16 p-values in [4e−4, 1]): max W(p)−W(0) < 0 for every m at k = 3, 4, 5, 6, 8. Worst values are −1e−11..−9e−9, all at tiny p.
- Dense random (b log-uniform in [1e−5, 2] plus b = 0; p uniform and small-biased), normalized by p² to expose the second-order margin. See `dense16.log`. At k = 4: max (W(p)−W(0))/p² = −6.3e−4 (m = 1), −1.5e−2 (m = 2), −5.2e−2 (m = 3). k = 5: −2.3e−4 … −5.5e−2. k = 6: −5.5e−5 … −4.8e−2. k = 12: −2.8e−7 (m = 1) … −4.0e−2. Every m is negative. The m = 1 margin shrinks with k, as expected, since the proof's slack ~ F(T) − 2λ thins out.
- Controls: k = 2 fails (+7.6e−7), so the check is sensitive.

## 5. Lean

I rebuilt a copy in `audit-opus/lean/` against FC Mathlib (Lean 4.33.1, 6G cap, 19 s). It passed. The five `#print axioms` (segment, endpoint_sign, stop_square, trial_bound, rank_interval) show only propext, Classical.choice and Quot.sound. There is no sorry, admit or native_decide.

| Proved in Lean | Hypotheses / paper only |
|---|---|
| ODE comparison for (12) in polynomial form (`segment`), given the derivative identities | The derivative identities, positivity and the induction across states |
| The chord step for (17); the final squared-positive-part inequality | Case analysis (i)/(ii), (7), (8) |
| (16) from the derivative data (`trial_bound`) | (15), (17) as hypotheses; (9), (10) |
| Rank-interval weighted inequality | Probability model, Bellman reduction, Stein bound, Poisson identities, constants, Bernoulli realization |

So Lean checks the algebraic skeleton, not the analysis. The README says exactly this, and it doesn't overclaim.

## 6. Adversarial searches: best V/P found

| k | Search | Best V/P (or A/D) | ρ_k | Gap |
|---|---|---|---|---|
| 2 | general laws, 2–5 offers × 2–4 atoms, 40 completed multistarts (seed 7; a 250-start run was stopped at the time limit), exact rational recheck (`general.py`, `gen_k2_c.log`) | 0.666535462 (exact rational, 4 offers × 4 atoms incl. rare values ~2.5e3) | 0.626901281247 | +3.96e−2 |
| 3 | general rows from Poisson-block start + perturbations, R = 63 (`near.py`) | 0.686320935 | 0.685235373 | +1.09e−3 |
| 4 | general rows, random and block starts, R ≤ 40 (`rows.py`) | 0.725235014 | 0.721574382 | +3.7e−3 |
| 4 | general rows from Poisson-block start, R = 79 (`near.py`) | 0.723318293 | 0.721574382 | +1.74e−3 |
| 5 | general rows, R ≤ 40 (`rows.py`) | 0.753484203 | 0.747263006 | +6.2e−3 |

Optimizers started from multi-atom perturbations consistently relaxed back to Bernoulli-like rows (0 rows with ≥ 3 atoms at the optimum). The positive gaps are the finite-R Poisson approximation error, which shrinks with R. No instance went below ρ_k.

## Verified vs unverified

**Verified (independently, by me):**
- Reductions §1–2.
- (9), (10) for H_m.
- §6 calculus: ∂_F r, (13), the ODE comparison, (14), (15).
- Every case of §7.
- The k = 3 split.
- §8 bounds, including the two-time witness evaluated exactly at three large k.
- Stein constants sup L < λ.
- Roots = ρ_k at k = 2..5.
- (16), (15) and monotonicity numerically at k = 3..8 (and 12).
- Their verify/crosscheck re-run and passing.
- Lean rebuilt.

**Unverified / taken on trust:**
- Full algebra of the c(a,b) maximization in §4 (numerically supported).
- The regularity/dominated-convergence details in §5.
- Bit-level correctness of `verify.py`'s packed convolution (supported by crosscheck's independent float summation).
- §3 (unused).
- Bibliographic novelty.
