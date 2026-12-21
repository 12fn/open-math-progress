# Audit: ordinal makespan at every m (hostile referee, Opus)

**Verdict: SOUND.** It's correct as stated, but it's a modest result with no practical use at computable sizes.

I went through every line of the paper proof (Sections 1–4 and 6, plus the existence argument in Section 5) and couldn't break it. The Lean files rebuild cleanly in my own copy (`audit-opus/lb/`) with only the standard axioms, and the Lean statements faithfully encode the paper's definitions. My independent brute force (MILP over sorted packable sizes, written from scratch, no grind code) reproduces R_2 = 4/3 and R_3 = 7/5. It matches the grind's finite optimizer and agrees with the refereed base values for m = 4 and 5. Every constructed schedule I tested stays under its advertised bound. The "20-minute" red flag holds up as speed, not sloppiness: the core argument is short and elementary.

## 1. Definitions and the gap

- **R_{m,H}** is the minimum over length-H label words of the supremum, over nonzero sorted inputs of length at most H, of max load / OPT. Padding with zeros reduces this to length exactly H with OPT ≤ 1.
- **R_m** is the infimum over infinite words of the supremum over all finite inputs. The infimum is attained (Section 5; Lean `optimum`).
- **R_{m,H} ≤ R_m** is obvious: restricting an infinite word to its first H letters keeps its guarantee on inputs of length ≤ H. Monotonicity in H follows the same way.

### Step 2 (residual padding), line by line

The proof does **not** use the TARGET sketch of inserting δ-jobs and re-sorting. That sketch has a real hole: if an original prefix job p_j < δ, re-sorting moves synthetic jobs ahead of it, the word then assigns the original jobs to different machines, and the "first K order statistics only rise" claim no longer controls the original prefix loads A_i. The grind saw this (CHECKPOINT, first bullet) and replaced the sketch with a clean test:

- Put d = D/(H+m−1), where D = m − P. The test is q_j = max(p_j, d) for j ≤ K and q_j = d for K < j ≤ H.
- **Sorted by construction.** max(·, d) of a decreasing sequence is decreasing and at least d, so no re-sorting is needed and ranks keep their meaning. Ties between raised prefix jobs and tail d-jobs don't matter, because the word assigns by position.
- **Packable.** Keep the original bins for the ℓ jobs with p_j > d, then insert H − ℓ jobs of size d greedily. Before each insertion the total load is at most P + (H−1)d = m − md, so some bin has load ≤ 1 − d. I checked the algebra (H+m−1)d = D. Also d ≤ m/(H+m−1) ≤ 1. Lean `test_pack` proves this by induction.
- **The inequality.** q ≥ p on the prefix gives A_i + N f_i d ≤ r. Rewriting gives (3): A_i + f_i D ≤ r + f_i (K+m−1) d.
- **Edge cases.** Zero residual gives d = 0, so the test is the prefix plus zeros and (3) holds trivially. With ℓ = 0 or ℓ = K the argument is unchanged. An empty or all-zero input is vacuous.
- **Direct numerical check.** I maximized max_p [A_i + f_i D − f_i (K+m−1) D/(H+m−1)] over all packable sorted prefixes with my own MILP. Using the grind's optimal words for (m,H,K) ∈ {(2,6,2), (2,7,3), (2,8,4), (3,6,2), (3,7,3), (3,7,4)}, every value is ≤ r = 4/3. One case is exactly tight (m=2, H=8, K=4, machine 1: 1.3333), so (3) has no slack to spare there. Log: first run of `sched_test.py`, recorded in `sched_test.txt`.

### Step 3 (period and summation by parts), line by line

- **Cap greedy.** At step j, pick the least i with c_i < ⌈j f_i⌉. Such an i exists because the caps sum to at least j while the counts sum to j−1. The caps are monotone in j, so counts never exceed them.
- **Integrality.** At j = N the caps N f_i are integers. In the finite plan f_i = (count)/N; in the fluid plan N is the lcm of the share denominators; the rounded plan rebuilds the block for g with denominator L. So every cap is attained, the block contains exactly N f_i copies of each label, and repetition gives C_i(t) ≤ ⌈t f_i⌉ ≤ t f_i + 1. Without integral caps repetition would break; the grind flags this correctly.
- **Abel summation.** Tail load = Σ_t C_i(t)(x_t − x_{t+1}) ≤ f_i T + x_1, because every difference is ≥ 0 and the input has finite support.
- **Bounds on T and x_1.** T ≤ D follows from total volume ≤ m. x_1 = p_{K+1} ≤ m/(K+1) follows from sorting plus volume.
- **Short inputs.** For n ≤ K the tail is empty and the bound is A_i ≤ r.
- The second entry of the min is correct: H uniform jobs of size 1/⌈H/m⌉ pack by round robin, which gives N f_i ≤ r⌈H/m⌉ ≤ r(H+m−1)/m.
- The final relaxation to the TARGET's form is correct: m(K+m−1)/(H+m−1) ≤ m(K+m)/(H−K+m) because K ≥ 1.

### Section 4 rate and Section 6 (fluid B_{m,K})

- **Rate.** K = ⌈2m/ε⌉ and N = ⌈4(K+m−1)/ε⌉ give a width ≤ ε, using R_{m,H} ≤ 2, and H ≤ 16m/ε². I re-derived both; Lean `effective` also checks them.
- **Fluid chain.** R_{m,K} ≤ B_{m,K} ≤ R_m ≤ B_{m,K} + m/(K+1) holds. The middle inequality comes from (3) with H → ∞; the right one from the Section 3 tail with rational optimal shares.
- **Rounded plan.** g_i < f_i + 1/L gives a loss of at most m/L. Checked.

## 2. My own computations (independent code: `brute.py`)

V(S) = max Σ_{j∈S} p_j over sorted packable p, solved as an exact-assignment MILP with HiGHS. A word's exact worst ratio is max_i V(class_i).

| m | H = 1..10, R_{m,H} (audit brute force) |
|---|---|
| 2 | 1, 1, 1, 4/3, 4/3, … , 4/3 (H ≥ 4). Optimal word 1,2,2,1,2,2,… This equals R_2 = 4/3. |
| 3 | 1, 1, 1, 1, 4/3, 4/3, 4/3, 4/3, **7/5, 7/5** (H = 9, 10). This reaches the known R_3 = 7/5. |
| 4 | H = 5..8: 1, 4/3, 4/3, 4/3, all ≤ 49/34 |
| 5 | H = 6, 7: 1, 4/3, all ≤ 73/50 |

The grind's `optimum` agrees with these at (2,6), (2,8), (3,6) and (3,8), all 4/3. Its examples.json value at m=3, H=7 is 4/3, which matches too.

**Base consistency.** The grind's fluid lower bounds are B_{4,4..6} = 11/8, 10/7, 10/7, all ≤ 49/34, and B_{5,5..7} = 125/89, 155/107, 155/107, all ≤ 73/50. B_{5,6} = 155/107 is exactly the previously published m=5 lower bound, which is a nice sanity anchor. Nothing contradicts R_4 = 49/34 or R_5 = 73/50.

**Numerical check of the inequality.** It holds for every (K,H) I tried, but **this check is vacuous at brute-forceable sizes**. With R_m known (4/3, 7/5) and R_{m,H} from the table, R_m − R_{m,H} ≤ 1/15. Meanwhile the right-hand side is at least m/(K+1) + …, which exceeds 1/3 for every K < H ≤ 10. So no small-H computation can falsify (2). The real content is the proof, which I checked by hand and which Lean checks.

## 3. The constructed schedules (`sched_test.py`, logs `sched_test2.txt`)

For each plan I computed the **exact** worst ratio over **all** inputs of length n ≤ 13 (m=3) or n ≤ 15 (m=2), using my MILP per machine. I also ran 200 random and adversarial inputs (uniform, exponential, Pareto, few-big-plus-dust, integer ties, plateaus) with n from 5 to 40, against exact OPT. On a MILP timeout I used a valid lower bound on OPT, which keeps the check conservative.

| Plan | Lower | Advertised upper | Exact worst, short n | Random worst |
|---|---|---|---|---|
| finite m=2 H=6 K=2 | 4/3 | 37/14 ≈ 2.64 | 1.5 (n ≤ 15) | (first run hit a MILP timeout; replaced) |
| finite m=2 H=8 K=4 | 4/3 | 77/30 ≈ 2.57 | 1.5 | 1.377 |
| finite m=3 H=7 K=3 | 4/3 | 35/12 ≈ 2.92 | 1.625 | 1.471 |
| fluid m=2 K=4 | 4/3 | 26/15 ≈ 1.73 | 1.5 | 1.287 |
| fluid m=3 K=6 (`approximate(3,"1/2")`) | 7/5 | 64/35 ≈ 1.83 | 1.667 | 1.404 |
| rounded m=3 K=4 L=5 | 7/5 | 13/5 = 2.6 | 1.5 | not run (wall-clock timeout) |

Every plan stayed under its advertised upper bound. Two caveats:

1. **Most advertised uppers are vacuous.** They exceed the trivial bound of about 2 − 1/m that round robin already achieves, so these runs exercise the implementation but can't stress-test the theorem.
2. **The finite check is not an infinite proof.** The exact check covers n ≤ 13 or 15 only; inputs of unbounded length rest on the Section 3 proof. The print label in `sched_test.py` says "300 inputs, n 5..60" but the actual run was 200 inputs with n from 5 to 40.

## 4. Lean

- **Rebuild.** I copied the sources into `audit-opus/lb/` and rebuilt them there, because the grind's `check.sh` writes .olean files into `lean/`. The build is Lean 4.33.1 with FC Mathlib; all 10 files compiled with exit code 0 (`lean_build.log`). All eight `#print axioms` reports list only propext, Classical.choice and Quot.sound. A grep finds no sorry, admit, native_decide or axiom.
- **Faithfulness.**
  - `competitive` (from the refereed base) is the correct ratio definition: loads ≤ R·M whenever some assignment fits in capacity M.
  - `horizon` is the unit-capacity finite test.
  - `finiteRatio` and `ratio` are sInf over achievable factors.
  - `strong_bound` states (2) with `loss` = m(K+m−1)/(K+N+m−1).
  - `target` states the TARGET's inequality.
  - `effective` covers the explicit K and N, H ≤ 16m/ε², a width ≤ ε, and a witness word with a repeating tail.
  - `fluid_bound` gives the B chain, and `short_word` gives prefix = period = ⌈2m/ε⌉.
  - `optimum` gives attainment.
- **Not in Lean.**
  - The explicit cap greedy order. Lean only proves existence via `capped` and `block`.
  - Rationality and attainment of the optimal shares, i.e. that min over f of B_{m,K} is attained by a rational f. Lean uses an inf over real shares, which suffices for the theorems as stated.
  - The vertex enumeration and the Python search, i.e. that `schedule.py` really computes R_{m,H} and B_{m,K}. These are paper-justified and cross-checked by my independent MILP on small cases.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Minor (fixed by grind) | The TARGET step-2 sketch (insert, re-sort, "first K order statistics only rise") is unsound as written, because re-sorting reassigns original jobs. The proof replaces it with the max(p_j, d) test, which is correct. |
| 2 | Minor | The bound proved is sharper than the TARGET's, and the TARGET's form follows as a corollary. Also, H = O(m/ε²) is claimed rather than O(m²/ε²); that's correct. |
| 3 | Cosmetic | Computability is real but purely theoretical. The `finite` method enumerates m^H words with H ≤ 16m/ε², e.g. H = 192 for m=3, ε=1/2. RESULT says "can be expensive", which understates "infeasible except for toys". |
| 4 | Cosmetic | For every example in examples.json the advertised upper bound is at or above round robin's trivial bound, except the fluid ones near 1.7–1.8, so the examples demonstrate mechanics, not useful brackets. |
| 5 | Gap (paper-only) | Rational attainment of the optimal shares, correctness of the vertex enumeration in `schedule.py`, and the termination argument for `optimize_shares` are paper proofs, not formal ones. They are plausible, and my brute force agrees on small cases. The main theorem doesn't depend on them. |
| 6 | Nit | The PRIOR check is title-level only, like the base. Novelty is unconfirmed beyond "no hit". |

No issue affects correctness of the main claim.

## Verified versus unverified

**Verified by me:**

- Every step of Sections 2–4 by hand, plus the Section 6 inequalities and the rounding.
- The Lean rebuild, the axioms and the faithfulness of the statements.
- Exact R_{2,H} for H ≤ 10 and R_{3,H} for H ≤ 10, independently. They agree with known R_2 and R_3 and with the grind's optimizer.
- Lemma (3) on 6 configurations.
- B_{4,K} and R_{4,H} ≤ 49/34, and B_{5,K} and R_{5,H} ≤ 73/50.
- Six constructed plans under their bounds, exactly for short n and on random inputs for longer n.

**Unverified:**

- `schedule.py` at large H. The `finite` method beyond tiny sizes was not run.
- The vertex-enumeration completeness proof beyond small cross-checks.
- Novelty.
- Any claim about tightness of the rate. None is made.

## Is it useful?

It's an honest but small theorem, neither near-trivial nor important.

**What's genuine:**

- R_m is now *effectively* approximable, with an explicit rate, for every m.
- Additive-ε-optimal **eventually periodic** rank-only schedules exist with prefix and period O(m/ε).
- The infimum is attained.

To my knowledge, and per the title-level prior check, no explicit modulus was published. The key trick is the raised threshold test plus integral ceiling caps. It's clean but it's about a page of elementary argument, the kind of lemma that would sit as a section in a paper rather than be a paper.

**What it doesn't do:**

- It doesn't touch the actual open question, an exactly optimal generic algorithm.
- It doesn't improve any known numerical bracket. The m/(K+1) term needs K ≫ m before the bound beats round robin, and the searches needed to make ε small (m^K or m^H words) are infeasible in exactly the regime where the bound would say something new, e.g. m ≥ 6 with ε ≈ 0.02.

As a computability or structure statement it's publishable as a remark or short note. As a tool for computing ratios it's worthless.
