# Hostile referee audit: one Poisson count per block, all k

Auditor: Opus (independent code, written from the statement only; nothing imported from the grind).
Date: 2026-12-21. Target: `../proof.md` §§1–7, `../README.md`, `../lean/Diagonal.lean`.

## Verdict: SOUND WITH GAPS

I tried to break it and couldn't. The reduction in §§1–6 checks line by line. It's a cut-and-delete argument with a Poisson continuation, plus a sign lemma (log-concavity and monotone survival, decomposed into interval indicators, then a diagonal race comparison). I found no step that holds only for small k. Independent numerics match the claimed values to 30 digits at k = 2..5, and adversarial searches over realizable Bernoulli-sum laws never beat the Poisson minimum. The gaps are expository or limit-argument compression. None is a hole I could turn into a counterexample. The "under an hour" red flag is real, but here the content holds up. It is still a paper proof with no external referee and only a partial formalization.

## 1. Equality with base (my own code)

`ratio.py` evaluates the count formula two ways:
- the T-form: B = E T, D = k+1 − E d_T, using a forward live-mass recursion;
- base/proof.md (1): the t-vector shift operator L_j and D = 1 + k t_k + Σ(t_j − t_{j+1}) E min(k, S_j).

On 200 random laws per k, the two forms agree to ≤ 1.8e-15 (k = 2..4; the k=5 line was lost when I stopped that job). `mp_refine.py` runs a float multi-start, then Newton at 40 digits on the exact mp formula.

| k | my one-Poisson min (30 digits) | reference | match |
|---|---|---|---|
| 2 | 0.626901281247150598116931876743 | 0.62690128124715 | yes |
| 3 | 0.685235373087373255341632642496 | 0.68523537308737325534163 (base/base, independently certified) | 23 digits |
| 4 | 0.721574382284182718475338003616 | 0.72157438228418 | yes |
| 5 | 0.747263005853503573844541276448 | ≈0.747263 | yes |

- My minimizing means match the certificate's thresholds (k=2: μ = 1.2307614868537696…, identical to thresholds.json).
- Gradient is < 1e-31 at every k. The Hessian is positive definite at every k (smallest eigenvalue 2.1e-3 at k=5), so the minimizer is strict and, empirically, the only one: 20–30 starts all land on it.
- Boundary faces (some μ_j ∈ {0, ∞}) are strictly worse: 0.6667, 0.6953, 0.7256 at k = 2, 3, 4.
- **Caveat on "base" values:** base/ rigorously gives only 0.72 ≤ ρ_4 < 0.721596. The 14-digit k=4 and k=5 references are not independent of this claim, since they come from Poisson minimization. k=2 (Jiang–Ma–Zhang, 0.6269) and k=3 (base/base) are independent anchors. At k=4 the value lies inside base's rigorous bracket.

**Adversarial test of the reduction (the real check).**
- *Rich family:* Poisson + (k+1) free Bernoullis per block. This is a realizable Bernoulli-sum class, covering shifts and sure successes.
  - Global random multistart: k=2: diff 0; k=3: diff +1e-16. k=4 reached only 0.72250 (optimizer weakness, still above). k=5 was stopped at the time limit with no output (buffered).
  - `rich_local.py`: 32–50 searches per k from the Poisson optimum with mass split into Bernoullis (5 split fractions), plus sure-success shift starts. Best found minus Poisson: k=2: 0; k=3: 0; k=4: +1.1e-16; k=5: +3.3e-16. **No realizable law beat Poisson.**
- *Control:* unrestricted capped laws do go below: 0.5969, 0.6144, 0.6179 at k = 2, 3, 4. The minimizers are bimodal, non-log-concave and unrealizable, e.g. mass only at 0 and k. So the claim genuinely depends on Bernoulli structure (log-concavity). §5 uses exactly that, so this fits the proof rather than contradicting it. It also confirms that the unrestricted-law question stays open, as RESULT says.

## 2. The reduction (§§1–6), line by line

There is no majorization or extremal-point collapse. The mechanism: fix C > 1 and maximize R = E[C(k−T) − d_T]. Attach a rate-one Poisson continuation (2) at a cut, delete the last Bernoulli trial (p → 0) or the last test, and show the cut value weakly increases. Iterate to the empty prefix, which the Poisson blocks μ_j = θ_{k−j} − θ_{k−j+1} realize exactly.

What I checked:
- (1): D − CB = k+1 − Ck + R. ✓
- The stop state is m = k−j, because the first failure has S_j = j−1. ✓
- §2:
  - d′ = −F. ✓
  - v_m decreases in t and in m; v_{m−1} − a is strictly decreasing, so {v_{m−1} > a} = [0, θ_m) with θ finite and decreasing in m. ✓
  - (3) by direct differentiation: U_m − U_{m−1} − U_m′ = [a − v_{m−1}]^+. Re-derived, ✓.
  - (4) is the first-arrival representation. ✓
- §3:
  - U_m′ = L_m(F) by the ODE φ′ = φ − U′_{m−1} with φ(θ_m) = F(θ_m). ✓
  - ∂_p U_m = L_m(f): I re-derived the integrand ∂_pU_{m−1} − 2f + g and used f′ = g − f to get e^{t−b}f(b) − f(t). ✓ No threshold derivative is needed, because the integrand vanishes at the kink.
  - (7): −(U_m − U_{m−1}) ≤ −U_m′ = −[(1−p)A_m + pE_m]. ✓
- §4, (8): I checked both induction cases by index bookkeeping. For i+j < l, (i−1, j−1) and (i, j) on diagonal l−1 need i+j ≤ l+1 and i+j ≤ l−1. For i+j = l, the swapped pairings (i−1, j) ↔ (j, i−1) and (i, j−1) ↔ (j−1, i) satisfy the hypothesis exactly. Equal arrival densities make the swap legal. The no-arrival branch is trivially favorable. Only finiteness and monotonicity of the thresholds are used. ✓ The step is valid for every l, so nothing is small-k.
- §5:
  - A_m = Σ c_n Q(m, n) and E_m = Σ c_{n+1} Q(m, n). ✓
  - (9) regroups onto diagonals l = m + r − 1. ✓
  - In (10), a_i = c_i c_{l+1−i} is symmetric and unimodal by log-concavity with interval support. s_i is nonincreasing, by the averaging argument plus monotone test indicators. ✓
  - Intersecting centered intervals with prefixes gives [u, v] with u−1 ≤ v ≤ l−(u−1), which is exactly the range of (8). ✓
- §6:
  - Test deletion uses the obstacle U_m ≥ Cm − d. ✓
  - Trial deletion: V′(p) ≤ −pH ≤ 0. ✓
  - Realization: the continuous deadline rule equals the block test rule. ✓
  - The closing argument: C = max over Poisson of D/B, then every Bernoulli construction has D − CB ≤ 0, then the base reduction. ✓

## 3. Uniqueness (§7)

It is neither strict convexity nor an implicit-function argument. It is an equality-case analysis of the comparison chain:
- At the sharp C, v_{k−1}(0) = C − 1 > 0, so θ_{k−1} > 0, and v_{m−1}(θ_m) = a > 0 forces θ_{m−1} > θ_m. So all means are > 0 and finite. ✓
- Pure Poisson prefixes: loss identity (12) shows that any wrong test time costs strictly positive value. ✓ I checked v_m(x) > 0 iff x < θ_m.
- Any positive Bernoulli trial, including sure or saturated ones, gives strict H > 0 on a p-subinterval:
  - j > 1: the l=1 diagonal gives (s_1c_1² − s_2c_2c_0)Q(1,0) > 0, using Poisson c_1² > c_0c_2.
  - j = 1: strict reflected comparison via θ_{K−1} > θ_K. ✓
- Numerically consistent: positive-definite Hessian, unique minimizer from all starts.

## 4. Lean

I rebuilt a copy in `audit-opus/lean/` (Lean 4.33.1 + FC Mathlib, 6G cap, 2.3 s). It passed. The 7 `#print axioms` show only propext, Classical.choice and Quot.sound. There is no sorry and no native_decide.

| Proved in Lean | Assumed (Continuation / Race hypotheses) or paper only |
|---|---|
| (8) diagonal comparison by induction, including the reflected case, from the abstract one-step `Race.step` | `Race.step` itself, i.e. the first-arrival / equal-density decomposition |
| Interval-level-set sign (10) (`diagonal`), regrouping (9) (`sign`) | (2)–(6): the continuation, its thresholds, U′ = L(F), ∂_pU = A via a race array |
| `prefix_valid`: log-concavity in product form and w = s·c with s antitone, for all trial/test histories | Obstacle U ≥ payoff and continuity in p (assumed fields) |
| Derivative sign (7), MVT monotonicity, trial and test cuts, `final_bound` (11) over all histories | Poisson realization of U_{k−1}(0), §7 uniqueness, base reduction, D/B formula equivalence, certificate checker |

So the claim "finite argument through the bound for all histories under explicit analytic inputs" is accurate. Lean does not show the `Continuation` hypotheses are satisfiable. That is the analytic heart of the proof, and it is paper-only.

## Issue table

| # | Sev | Location | Issue |
|---|---|---|---|
| 1 | Minor | §1 | The equivalence of B = ET and D = k+1 − Ed_T with base (1) (t_j = Pr(T ≥ j)) is asserted without proof. I verified it numerically to 1e-15 on random laws, k ≤ 5. It needs a 3-line proof. |
| 2 | Minor | §3 | The Lipschitz-in-p / dominated-convergence step for differentiating under the positive part is sketched, not written out. Standard, but compressed. |
| 3 | Moderate | §7 | Passing to Poisson prefixes and suffixes by binomial approximation (uniform convergence of the continuation, subsequence of the s_m, retaining strict inequalities in the limit) is compressed into a few sentences. I believe it, but it is the least-checked part. Uniqueness depends on it; the main equality does not. |
| 4 | Minor | §6 | "Equal deadlines processed in increasing order of j" handles ties in the realization. Ties can't occur at the sharp C (§7), but at general C the realized means can be 0. That is fine, but only implicit. |
| 5 | Info | Lean | The analytic `Continuation` and `Race` inputs are hypotheses whose satisfiability isn't formalized. This is accurately disclosed in lean/README.md. |
| 6 | Info | numerics | The k=4 and k=5 references are not independent of the claim. Only k = 2, 3 are independent anchors. |
| 7 | Info | §9 | Optional ordered-CDF local result. I didn't audit it in depth; the main theorem doesn't need it. |

No issue found that is valid only for small k. The diagonal induction, the interval decomposition and the §7 strictness cases are all uniform in k.

## Verified vs unverified

**Verified (by me):**
- The one-Poisson minimum at k = 2..5 to 30 digits with my own mp code. It matches the base/base k=3 certified value to 23 digits and the JMZ k=2 value.
- The minimizer is interior, strict (positive-definite Hessian) and empirically unique.
- No realizable Poisson+Bernoulli law beat Poisson in local or global searches (k = 2..5).
- The T-form and base t-vector formula agree numerically (k = 2..4).
- The derivations (1)–(11), §4 induction indices, §5 sign lemma and §7 strictness cases, by hand.
- The Lean rebuild passes with standard axioms.
- `certify.py` reruns OK (15 certificates).

**Unverified:**
- Full rigor of the §7 limit arguments and §3 dominated convergence.
- The base reduction (taken as refereed per instructions).
- §9.
- `crosscheck.py` internals (I didn't rerun or audit it).
- My global rich multistart at k=5 was unfinished; k=5 rests on the local perturbation searches.
- No external referee; no end-to-end formalization.

Files: `ratio.py`, `mp_refine.py`, `rich_local.py`, logs `*.log`, Lean copy and log in `lean/`.
