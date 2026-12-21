# Hostile referee audit: steiner-linear-density (Blackburn–Etzion Question 4)

Auditor: Opus (independent re-derivation and re-computation), 2026-12-21.
Scope: TARGET.md, README.md, proof.md, series.py, check.py, audit.py, replay.sh, digits.txt, lower.txt, upper.txt, lean/.

## Verdict: **SOUND WITH GAPS**

The math is better than the 27-minute timestamp suggests. It splits cleanly into three layers, each with a different status.

| Layer | Claim | Status |
|---|---|---|
| A. Continuous constant | α := sup of the a.s. lower bound on the range of three pairwise-independent U[0,1] variables satisfies 0.29439 < α < 0.29448. Also α = lim a_m/m, with the dyadic digits 0,1,0,1,−1,1,(0). | **Verified** (independent LP, independent certificate re-check, proof read line by line) |
| B. Upper transfer | limsup L(v)/v ≤ α < 0.29448 | **Verified.** The argument is elementary and correct. This part alone improves B–E's 1/3 upper bound. |
| C. Lower transfer | liminf L(v)/v ≥ α over all v ≡ 1,3 (mod 6), so the limit exists | **Plausible, not verified.** It rests entirely on the hypotheses of Keevash, *Existence of designs II*, Thm 7.8, which I could not read (no network). |

Unconditionally, from A, B and the refereed cyclic base: 5/18 ≤ liminf L(v)/v ≤ limsup L(v)/v < 0.29448. "Question 4 answered" (the limit exists and equals α) holds only conditional on C. Do not publish it as unconditional until someone has checked Thm 7.8's exact statement against Section 3.

## 1. The question

* I could not open the PDF (network ban). I relied on the TARGET quote: "What is lim_{n→∞} L(n)/n?", B–E Q4, p. 36, where L(n) is the largest ℓ such that *some* STS(n) has an ℓ-good sequencing. TARGET and PRIOR_WORK say B–E proved the 1/4 and 1/3 bounds and that Q5 is the cyclic version.
* The claim answers that question: existence of the limit plus a value, given as a computable real with explicit error 2^{-r}, not a closed form. Whether a computable series with no closed form counts as "determining" the limit is a presentation question. I think it is acceptable, but a referee may push back. Say plainly that no closed form is known.
* Consistency: 1/4 < 5/18 ≈ 0.2778 < α ≈ 0.2944 < 1/3. Linear ≥ cyclic holds trivially, because cyclic ℓ-good implies linear ℓ-good.
* The definition matches: ℓ-good means no block inside ℓ consecutive points, which is the same as max B − min B ≥ ℓ, and that is what proof.md uses.
* **Novelty:** not checked by me (no network). PRIOR_WORK admits that the OpenAlex citing-works queries were rate-limited. Per the novelty-gate memory, a re-audit before publication is mandatory.

## 2. Upper bound: checked, correct

* **Reduction.** Take a uniform random block in uniformly random point order. Every ordered pair of slots is uniform on ordered pairs of *distinct* points, because each pair lies in exactly one block. This uses "every pair exactly once" in full, and the proof uses it correctly. Scale to [0,1] and take a weak subsequential limit. Pair marginals converge to U⊗U. The event {range ≥ c} is closed, so the limit law has range ≥ limsup L/v almost surely. This is right for a **linear** order: the range max − min is the linear span, with no wrap-around.
* **Binning to m labels** (Section 1). A block of span > (a+1)v/m + εv has label span ≥ a+1. The finite label laws converge to b/m² (the diagonal deficit is O(1/v)), so F(m,a+1) = 1, a contradiction. The rounding and boundary losses (cuts at ⌊iv/m⌋) are O(1) per bin and are absorbed by ε. The coefficient condition l − i ≥ k on sorted labels is the right linear (non-cyclic) condition.
* **Dyadic recursion.** Refining gives a_{2m} ≥ 2a_m − 1, and merging gives a_m ≥ ⌊a_{2m}/2⌋. Hence e_r ∈ {−1,0,1}. Monotonicity in k makes two F tests per level sufficient. The error |α − q_r/2^r| ≤ 2^{-r} follows from (a_m−1)/m ≤ α ≤ (a_m+1)/m. Both inequalities hold for the *continuous* α without Keevash: filling bins with independent uniforms gives the lower one, and binning gives the upper one.
* **Offset refinement (Section 6).** I re-derived the legality rule: for the smaller-offset point in bin i, distance ≥ c iff j − i ≥ k or i − j > k, using period k and c = the sum of any k consecutive widths. The upper certificate argument is valid with a non-symmetric w. The ordered label pair of a pair ordered by offset has law p⊗p/P², because labels are independent of offsets. I also checked the lower-certificate law (independent order statistics, then a random permutation of slots): the outputs are pairwise independent uniforms.

## 3. Lower bound (construction): the gap

The pipeline (Sections 2–4) is: (i) refine and smooth into a solution positive on **every** allowed type at (M,K); (ii) round the global triangle counts t_T into the column lattice; (iii) round per-point counts t_{u,T}; (iv) randomly colour the edges by type, then repair exact colour counts and degrees by token swaps through common neighbours while keeping typicality; (v) decompose each colour class G_T into partite triangles of shape (1,1,1) or (2,1) using Keevash II Thm 7.8.

I checked (i)–(iv) by hand.
* **(i) Smoothing.** Refining s-fold gives span ≥ s(k−1)+1, and ±1 smoothing loses at most 2, giving K = s(k−1) − 1. The annihilator argument is correct and is also formalised (`smooth_span`). The perturbation by a small ε on missing columns is fine. The bound 2K ≤ M − 1 follows from k ≤ m/2 (a central diagonal pair needs a far third label).
* **(ii) Global lattice.** The quotient has E_ij = g + h_i + h_j with 3g = 2h_i = 0 (formalised as `pair_classes`). The class of B is C(v,2)·g + Σ n_i(v−n_i)·h_i, which vanishes exactly under 3 | C(v,2) and 2 | v−1. The proof writes n_i(v−1); this differs by an even multiple of h_i and is harmless. The rounding lemma is standard.
* **(iii) Local counts.** The M_i lattice is the even-sum vectors (far-pair edge vectors, connected non-bipartite far graph). The target sum v−1 is even. The kernel-basis redistribution is fine. I checked the identity M_i y = (n_j − δ_ij) by hand for the types (i,j,l), (i,i,j) and (i,j,j).
* **(iv) Colouring.** The Hoeffding counts with v^{3h} tests against exp(−Ω(v^{1/3})) failure are fine because h is a fixed constant. In the swap gadget, the helper z keeps its colour degrees. The overuse accounting (O(v^{2/3}) per token owner, O(v^{5/6}) per helper, o(v) perturbation of every common-neighbourhood test) checks out.
* **(v) Not verified.** The divisibility conditions they list for the (1,1,1) and (2,1) shapes are the right necessary ones: equal degrees to both other parts, an even cross degree at the singleton part, and edge counts in ratio 1:1:1 or 1:2. What I could not check is that Keevash II Thm 7.8, as actually stated, covers:
  1. host partitions in which H has **two vertices in one part** (index vector (2,1)), i.e. that it is a general "index/shape" theorem and not one-vertex-per-part;
  2. typicality in exactly the extension-count form they verify (Defs 7.5, 7.7, 2.8–2.9), including the dependence of the tolerance on d and h;
  3. no extra lattice or divisibility condition beyond the 0-, 1- and 2-set conditions they check.

  The reduction is the standard "fractional ⇒ integral on a typical host" pattern, and results of this type exist: Keevash's coloured/partite design theorems, and possibly Glock–Kühn–Lo–Osthus supercomplexes. So I rate (v) **likely fine but uncited-in-detail**. It remains the single point of failure for "the limit exists".
* **Honesty note.** The construction is pure existence with astronomically large thresholds (h = 2^{1350}). README.md says so explicitly. Good.

## 4. Independent computation

| Check | Result |
|---|---|
| Own HiGHS phase-1 LP for F(m,k), m = 2..64 (`lp_F.py`, `lp_F.log`) | a_m = 0,1,2,5,9,19, so digits 0,1,0,1,−1,1. **Reproduced.** Margins are clean: infeasibility at a_m+1 is ≥ 3.0 L1 units, and exactly 0 at a_m. |
| m = 128 (`lp_F128.log`) | k = 38 **feasible** by my own LP (~27 min). k = 39 was not run to completion (time budget), so infeasibility at 39 rests only on their exact certificate in digits.txt, which series.py checked. The r = 7 digit 0 is consistent but only half-verified by me. |
| Upper certificate (`indep_cert.py`): own numpy code, legality decided **geometrically** at three different offset triples (all agree) | c = 3681/12500, 1,990,656 legal words, min legal sum 1 ≥ 0, weighted sum −1652436080103720 < 0. **Reproduced exactly.** |
| Lower certificate: own exact residual computation (object ints) | 6,718,464 legal words; L1 residual 551890560025058048, which matches check.py. Residual / (F·b²) = 0.0044, so even the crude 77R bound leaves a ×3 margin. One-slot marginals are consistent (needed for the correction formula). check.py's final step is self-certifying: it re-verifies legality, positivity and **all** 124,848 projection entries exactly. |
| Random-offset legality cross-check (200k random words and offsets) | 0 mismatches with the combinatorial rule |
| c_low − 5/18 | 14951/900000, as claimed |
| Small v, exact cover by CP-SAT (`small_L.py`, `small_L.log`), with each found solution re-verified | L(7)=3, L(9)=3, L(13)=4, L(15)=5 (upper side proved infeasible); L(19)≥6, L(21)≥7, L(25)≥8, L(27)≥8 (l+1 timed out at 150 s) |

The small-v sanity check: the small orders have L(v)/v ≈ 0.30–0.33, above α ≈ 0.2944. This is expected rather than contradictory. The claimed finite upper bound only applies for v ≥ 256 and carries an O(√v) additive term (e.g. +~40 at v = 259), so small v say nothing against α. They also do not support α beyond "same ballpark". I could not compare these against published Stinson–Veitch / Erskine–Griggs tables (no network).

## 5. Their scripts

`series.py`, `check.py` and `audit.py` all pass (`replay_py.log`), each in under 8 s and under 45 MB. `Local.lean` compiles under Lean 4.33.1 + Mathlib with warnings as errors, and the axioms are only propext, Classical.choice and Quot.sound (`lean.log`). The Lean covers only two algebraic lemmas, and README.md says so honestly. The certificates are exact integer checks, not tolerance-based.

## Issue table

| # | Severity | Location | Issue |
|---|---|---|---|
| 1 | **Major (gap)** | proof.md §3, "Applying the decomposition theorem" | The existence of the limit depends on Keevash II Thm 7.8 applying to (2,1)-shaped partite triangles, with exactly the typicality and divisibility notions they verify. This is not checked here (source unavailable offline). It needs a human or networked referee to match the hypotheses line by line, or a switch to a more transparent citation (e.g. Keevash's coloured-designs theorem, or a GKLO-type partite result). |
| 2 | Minor (error) | proof.md §5, eq. (3); README.md | "Each has moved at most max p_i" is false. A point at the right end of bin i sent to output interval [s_{i−1}, s_i] moves p_i + p_{i−1}/2, about 1.5·max p. `sec5_check.py` gives a displacement of 30 positions at v=259 against a bin size of 20. The range loss is therefore up to ~3·max p, and (3) should read roughly L(v) ≤ αv + 3⌈v/m⌉ (+O(1)). The pair-independence and sign-nonnegativity parts of §5 are correct: I checked them in exact arithmetic for v = 259, 289, 301, 403 and 1003. This does not affect the main theorem. |
| 3 | Minor (presentation) | §2, global counts | It writes Σ n_i(v−1)·h_i for Σ n_i(v−n_i)·h_i. The difference is an even multiple of h_i, so the result is unchanged, but it should be stated. |
| 4 | Minor (scope) | README.md "Proved" | The headline should separate the unconditional part (α interval, limsup < 0.29448, a new upper bound) from the part that depends on the design theorem (liminf ≥ α). |
| 5 | Process | PRIOR_WORK.md | The novelty screen was rate-limited and incomplete. The Q4 page text and the B–E definitions were not re-read by this auditor. A re-audit before publishing is required. |
| 6 | Cosmetic | §5 | n ≥ √v + 2 relies on ⌊√v⌋ − 3 ≥ 13; this is fine for v ≥ 256 but should be stated. |

## Verified vs unverified

**Verified (by me, independently):**
- The upper reduction STS ⇒ pairwise-independent uniform triple, and the binning bound limsup ≤ (a_m+1)/m.
- The dyadic recursion and the error bound; digits 0,1,0,1,−1,1 by my own LP (m ≤ 64).
- The validity of the offset-refined upper and lower certificate arguments; both certificates re-checked by my own code with geometric legality.
- 0.29439 < α < 0.29448 for the continuous constant α.
- The global and local lattice computations, and the smoothing/positivity argument (also in Lean).
- The randomised colouring and degree-repair argument, at referee level.
- Their replay scripts and Lean pass.

**Unverified:**
- Keevash II Thm 7.8's exact hypotheses versus the (2,1)/(1,1,1) per-colour application. **This is the gap**, and the existence of the limit depends on it.
- The exact wording of B–E Q4 and the definition of L(n) (I worked from the TARGET quote).
- Novelty and prior work.
- Infeasibility at m = 128, k = 39 by my own LP. I killed the run for time; only their exact certificate covers it. I did reproduce feasibility at k = 38.
- Published small-v values (no network). My values are listed above.
