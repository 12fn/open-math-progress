# Hostile referee audit: prophet-general-laws

Auditor: Opus (fork), 2026-12-21. Scope: README.md, proof.md §§1–6, solver.py outputs and lean/. I wrote my own exact DP in this folder (`mydp.py`, `t_*.py`). I did not reuse their solver or verify code for any check, except where noted that I re-evaluated their output.

## Verdict: **SOUND WITH GAPS**

The mathematics holds up. I read every step of §§2–5 and found no error, and every inequality I could test exactly was confirmed. The gaps concern scope and presentation, not correctness:

1. The result is a computability theorem, not a formula. No sharp number is produced for k ≥ 2 at a useful ε.
2. Lean covers 16 isolated lemmas. The infimum theorem as a whole is a paper proof.
3. Equality with the weighted-Bernoulli ρ_k is proved only for k ≤ 3, as a corollary. It is open for k ≥ 4, and the authors say so.

The "produced quickly from the TARGET sketch" red flag does not show up as an error. The final proof departs from the sketch in sensible ways: δ = ε/4 instead of ε/8, a terminal-prize compensation instead of Carathéodory and quantifier elimination, and probability-only rounding. Each departure is justified in the proof.

## B.1 What is actually claimed

* **Claimed and proved:** an *effective approximation scheme*. For rational 0<ε≤1 it gives 0 ≤ r_{k,B,max(k,2)} − r_k ≤ 3ε/8, with B = 1+⌊16(k+m)/ε⌋. The target's H-bound with ε follows because H ≥ B and k+2 ≥ max(k,2). The algorithm is a finite rational grid search returning an enclosure of width ≤ 7ε/8 together with a finite rational witness at the upper endpoint.
* **An exact compact formula, but only at a fixed horizon.** Eq. (9) gives r_{k,h} = min over q of A(q)/D(q), a minimum over (h−1) rows of k−1 cumulative probabilities. There is **no closed form for r_k**.
* **Relation to ρ_k (base):** the proof shows r_k = ρ_k **only for k ≤ 3**, in the §4 splitting remark. For k=4 the splitting argument provably fails: the 1/4 vs 3/8 control reproduces exactly in my code. The proof does **not** show ρ_k = r_k for k ≥ 4, and neither does any other file. README.md and CONJECTURES.md say this honestly.
* **Also proved:** r_{k,h} = 1 for h ≤ k, r_{k,k+1} = k/(k+1), and non-attainment by finite lists for h > k and in the unrestricted problem.

## B.2 Line-by-line review of the reduction

| Step | Status | Notes |
|---|---|---|
| (2) Bellman marginal update | OK | v'_j = v_j + E(X−a_j)^+. The clamp formula needs a_j ≤ a_{j−1}, which holds. |
| §2 cutting: existence of t | OK | Right continuity and the left limit of a finite measure. The ν({t}) = 0 case is consistent, since equality is then forced. |
| §2 cutting: online monotone, V_Y ≤ V | OK | Y_i ≤ X_i pointwise implies stochastic domination, and Bellman is monotone. |
| §2 Chernoff-type bound q ≤ 2^{k−1}E2^{−N} ≤ 2^{k−1}e^{−(k+m)} ≤ 2^{−m−1} ≤ ε/16 | OK | It uses 2^{k+m} ≤ e^{k+m}. Proved, not assumed. Lean: `lower_tail`. |
| §2 loss ≤ kt only on N<k; P ≥ kt(1−q) | OK | Every discarded value is ≤ t. On N ≥ k the top k are unchanged, including ties at t. Relative loss ≤ q/(1−q) ≤ ε/8. Lean: `cut_loss`, arithmetic only. |
| Unbounded tails | OK | Only finiteness of ν and of first moments is used. There is no truncation at a fixed level. The excess goes into the terminal prize by (6). |
| Atoms | OK | Ties at t are handled by independent thinning to an exact expected count R. Ties in the ranking are broken by index. |
| §2 blocks: count b ≤ B | OK | It uses (b−1)δ < 2R. The integer case gives b ≤ B−1. |
| §2 first positive per block, V_Z ≤ V_Y | OK | An online simulation. Lean: `first_positive`, at the level of integral recursions. |
| §2 collision: C_i nonincreasing in earlier Y_j | OK | Ties go to the earlier index. C_i(0) is independent of Y_j, which gives E[C_i 1{Y_j>0}] ≤ p_j E C_i. A union bound then gives δ. Lean `one_loss` and `collision` take these as hypotheses, so the ranking facts are paper-only. |
| (4) ratio transfer, budget ε/8 + δ = 3ε/8 | OK | It needs V_Z ≤ V, P_Z ≤ P and V_Z ≤ P_Z, all justified. Lean: `shorten_ratio`. |
| R ≤ L, B ≤ H with natural log | OK | m ≤ 1 + 2ln(8/ε) holds since ln 2 ≥ 1/2. |
| (5) P ≤ 1 + P_k(W) | OK | Telescoping excess. Lean: `prophet`. |
| (6) compensation identity | OK | This is the key step. It uses max(a, min(X,u)) = max(a,X) − (X−u)^+ for a ≤ u, together with a_j ≤ u_{i+1}. Lean: `compensate` and `initial`. |
| (7) terminal prize formula | OK | It uses J ≥ 1 ≥ the ordinary values. |
| §4 threshold rounding preserves increments and raises P_k | OK | Positive parts are affine between thresholds. The top-k sum is convex and nondecreasing in one coordinate. Lean: `endpoints` and `offline_endpoints` (pieces). |
| (8) row update | OK | Checked by hand and exactly in code. |
| (9) inf chain and compactness | OK (paper) | It relies on D ≥ 1, continuity and a compact product of simplices. |
| §5 rounding: marginal error ≤ d/M; D(q̄) ≥ D(q) via a common uniform | OK | Lean: `online` and `label` (pieces). |
| (10)–(12) enclosure, width ≤ kn/M + 1/J + 3ε/8 ≤ 7ε/8 | OK | Lean: `grid_bound`, `finite_bound` and `enclosure` (arithmetic). |
| §6 universal lower bound 1/2 | OK | The standard threshold P/(2k) argument. |
| Non-attainment for h > k | OK | Strict (5) holds on a positive-probability event where k earlier offers and the last offer are all positive. |
| k ≤ 3 Bernoulli splitting gives r_k = ρ_k | OK | Online values are equal and the prophet is weakly larger. The length grows, which is fine for an unrestricted infimum. |

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Scope (major for "sharp" framing) | This is an effective scheme, not a formula. For k ≥ 2 and small ε the grid has C(M+k−1,k−1)^{B−1} arrays, for example B = 1921 and M = 384000 at k=5, ε=1/10. In `--eps` mode, solver.py only ever returns the shortcut enclosure [1/2, trial]. That enclosure passes only for large ε: [1/2, 0.788] at k=4, ε=1/3, which is barely under 7ε/8 = 0.2917. "Sharp" means sharp in principle. RESULT discloses this. |
| 2 | Gap (verification) | No end-to-end Lean proof. The 16 Lean results are isolated lemmas. `bell` is an integral recursion on one joint space. Its equivalence with the optimal online value, the independence of first-positive laws, the ranking monotonicity behind `one_loss`, the existence of the threshold, block construction, compactness and every infimum transfer are paper-only. README is honest about this. |
| 3 | Open, not a flaw | r_k = ρ_k is proved only for k ≤ 3. For k ≥ 4 neither equality nor separation is shown. |
| 4 | Minor | §5 states A(q̄) ≤ A(q) + kn/M. The true bound is (k−1)n/M, because a_1 = 1 is fixed. This is conservative and harmless. |
| 5 | Minor (wording) | The target sketched δ = ε/8. The proof uses δ = ε/4, and the 3ε/8 budget and B formula are consistent with ε/4. A reader comparing against TARGET could be confused. |
| 6 | Minor | Lean check.sh sets TMPDIR to the lean/ folder. It writes no build artifacts, but it is not hermetic. I ran it with TMPDIR redirected. |

No fake passes found. Their `verify.py` exercises real negative controls, and my independent code reproduces their numbers exactly.

## Verified (by me, independently)

* **T1 random general laws** (`t_random.py`): 500 lists, k=2,3, length 2–6, 3–5 support points, 30% of offers with a rare large atom (up to 10^5, probability down to 10^−4). All have V/P ≥ 1/2. The minimum observed was 0.826 at k=2 and 0.921 at k=3, both above ρ_2 ≈ 0.6269 and ρ_3 ≈ 0.68524. Random lists are far from extremal, which is why T3 exists. Brute-force enumeration and a top-k state DP agree exactly.
* **T2 own projection of §§3–4**, exact fractions, same 500 lists. Every list satisfies (5), satisfies (6) for all capacities 1..k with J=7, and gives A(q) = V and D(q) ≥ P after threshold rounding.
* **T3 adversarial search** (float hill climbing over general 4-point laws, against my own float minimization of (9)):

  | k | h | General-law min | (9) min |
  |---|---|---|---|
  | 2 | 3 | 0.6685 | 0.6667 = 2/3 |
  | 2 | 4 | 0.6565 | 0.6457 |
  | 2 | 5 | 0.6674 | 0.6362 |
  | 3 | 3 | 1 | 1 |
  | 3 | 4 | 0.7547 | 0.75 = 3/4 |
  | 3 | 5 | 0.7278 | 0.7216 |

  No general list beat (9). The search did not get close at larger h, because it never found the large terminal prize.
* **(9) minimum versus horizon:** k=2 gives 0.6326, 0.6301, 0.6292, 0.6286 at h = 6, 8, 10, 12, decreasing toward ρ_2 ≈ 0.62693. k=3 gives 0.7107, 0.7055, 0.6999 at h = 6, 7, 8, heading toward ρ_3 ≈ 0.68524. These are consistent with r_k = ρ_k for k ≤ 3.
* **T4 own implementation of the §2 cut and blocks:** 40 lists with k ≤ 3 and ε ∈ {1, 3/4, 1/2}, 18 of them actually cut. In every list V_Z ≤ V_Y ≤ V, P_Y ≥ (1−ε/8)P, P_Z ≥ (1−δ)P_Y, b ≤ B, and the ratio gain is ≤ 3ε/8. The largest gain used 2.4% of the budget.
* **T6 k=3 splitting:** 30 random row arrays. Online values are identical and the prophet is weakly larger. The k=4 control gives 1/4 versus 3/8, as claimed.
* **T7 grid rounding:** 60 arrays with k ≤ 4. Every marginal error is in [0, n/M], D(q̄) ≥ D(q), and the (10) quotient bound holds.
* **Their witnesses re-evaluated with my DP**, all exact matches:

  | Case | Ratio |
  |---|---|
  | k=1, ε=1/100 | 400/799 |
  | k=4, ε=1/3, 13 offers | 3001344/3807905 |
  | `--grid 4 3 100`, k=3 | 100/133 |
  | `--grid 5 4 50`, k=2 | 1400/2187 |

  The grid minimum 7/11 sits just above my float r_{2,5} ≈ 0.63616.
* **Their verify.py** ran under the 6G cap and passed all four suites.
* **Lean:** I rebuilt Terminal.lean, Shorten.lean and Grid.lean with Lean 4.33.1 and the prebuilt Mathlib, under a 6G cap with no artifacts kept. All 16 `#print axioms` lines show only propext, Classical.choice and Quot.sound. No sorry, admit or native_decide. I spot-read the statements of `compensate`, `prophet`, `initial`, `first_positive`, `lower_tail`, `cut_loss` and `shorten_ratio`. They match the claimed lemmas, but with the ranking, independence and policy hypotheses supplied as assumptions.

## Unverified

* The end-to-end theorem in Lean, as explained in issue 2.
* Any high-precision value of r_k for k ≥ 2, because the grid is infeasible.
* r_k versus ρ_k for k ≥ 4.
* Measure-theoretic details beyond discrete laws. My tests use finite-support laws only, and unbounded tails were tested only through large rare atoms. The paper argument for general integrable laws reads correctly, but I did not test it numerically.
* The prior-work and novelty claims (PRIOR.md), which were out of scope.
