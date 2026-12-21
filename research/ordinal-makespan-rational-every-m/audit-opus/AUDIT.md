# Referee audit: ordinal-six-machines ("exact R_m for every m")

Auditor: Opus 5.5 (hostile referee), 2026-12-21. Scope: TARGET.md, README.md, proof.md, CHECKPOINT.md,
exact.py, verify.py, examples.*, lean/*.lean, plus the supplied base/ results (R_4 = 49/34, R_5 = 73/50,
"effectively approximable" all-m note).

## Verdict: SOUND WITH GAPS

The mathematics is right. I tried hard to break the gap/pigeonhole lemma, the strict-improvement lemma
and the termination argument, and couldn't. The stabilization theorem (B_{m,H} = R_m for all large H),
rationality of R_m, and existence of a finite checked certificate for an optimal eventually periodic
word all compile in Lean 4.33.1 with no `sorry`. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`, and the definitions of `competitive` and `ratio` match the real problem. The algorithm
provably halts for every m. It's a total unbounded search, not a semi-decision procedure.

The gaps are about effectiveness and practice, not truth:

- No bound on the stopping horizon is known, not even a computable one.
- The link from the Lean statements to the executable finite checks is paper-only.
- The implementation stalls at m = 4. It can't reproduce R_4 = 49/34, R_5 = 73/50, or give R_6.

"Computes R_m" holds in the computability sense only.

The 26-minute red flag is mostly explained: the work reuses the refereed base infrastructure (vertex
enumeration, fluid bound B_{m,K}, Lean `Jobs`/`Ratio`/`Fluid`/`Attain`). The new ideas are two short
arguments, and both are machine-checked.

## 1. The crux, line by line

Notation as in proof.md §2: y_k ≥ 0 are size drops, P = Σ k y_k, D = m − P, A_i = Σ C_i(k) y_k.

**(2) Asymptotic frequency bound.** Take a partial test with endpoint h and append k−h jobs of size
t = D/(k−h+m). Before each insertion the free volume is at least D − (k−h−1)t = (m+1)t ≥ mt, so some
bin has room. Order is preserved once t ≤ p_h, which holds for large k. Dividing by kt → D gives
limsup C_i(k)/k ≤ (r−A_i)/D. Summing gives Σ u_i ≥ 1. **Correct.**

**B_H ≤ R.** Take any word with guarantee r. Its shares f_i = u_i/Σu ≤ u_i satisfy (1), because D ≥ 0.
**Correct.**

**Gap lemma (pigeonhole), the crux.** Suppose U_H > u for all H. The construction picks
H_0 = 0 < H_1 < … < H_{m+1} and v_s = (U_{H_s}+u)/2, so that C(k) ≤ v_s k for k > H_{s+1}. This step is
valid because v_s > u ≥ limsup C/k, and the choice is made sequentially, so there's no circularity.

- *Vertex sparsity.* At a vertex of {y ≥ 0, N y ≤ 1} (one polytope per offline assignment, m bin
  rows), at least H − m sign constraints are tight, so at most m drops are positive. **Correct.**
- *Pigeonhole.* There are m+1 disjoint intervals (H_s, H_{s+1}] and at most m positive drops, so one
  interval is empty. The low part (drops at k ≤ H_s) is pointwise smaller in sizes, so it packs and is a
  test through H_s. That gives A_0 + v_s(m−P_0) ≤ r, using v_s < U_{H_s} and m−P_0 ≥ 0. The high part
  gives A_1 ≤ v_s P_1 from C(k) ≤ v_s k past H_{s+1}. Since m−P_0 = D + P_1, adding yields A + v_s D ≤ r,
  and then A + vD ≤ r. The edge case s = 0 is covered: U_0 = r/m.
- This covers every vertex at every horizon, so by the affine-on-vertices rule it covers every test.
  Then U_H ≥ v > u for all H, a contradiction.

There is no limit exchange. The only limit used is limsup C/k, and only through a strict inequality
v_s > u, which gives a finite H_{s+1}. **This is a real proof.** Lean does the same thing in
`Gap.lean`/`finiteTop` without vertex theory (via `Sparse.lean`, shortening to ≤ m+2 jumps).

**Exact count bound (3) and envelope (4).** The tight test has A + uD = r. Appending tiny equal jobs and
re-applying (1) at the same u, then subtracting, gives C(k) ≤ C(h) + u(k−h). For (4), telescoping gives
Σ E y = (load of the first h jobs) + u·(volume beyond h). The first h jobs form a test with residual at
least that volume. **Correct**, for any cut and any slope satisfying (1) through the cut.

**Strict improvement.** Define V_i = (1−θ)E_i + θ C_i(min(k,K)). The ΣV − m ≥ k slack is enough for
floors. Greedy keeps C' ≤ ⌊V⌋ by monotonicity, and the starting condition C_i(K) ≤ ⌊V_i(K)⌋ holds
because counts are integers. The load bound is (1−θ)r + θ r_K. Here r_K is the maximum over the finitely
many vertices through K, so it is strictly below r. That makes the new guarantee strictly below r.
**Correct.**

**Stabilization.** Assume B_H < R for all H. König/diagonal gives a word w whose every prefix inherits
shares at some bound < R, so w has guarantee exactly R and its finite worst loads are strictly below R.
At its tight tests, A_i + f_iD ≤ r^K < R = A_i + u_iD with D > 0, so f_i < u_i and Σu_i > 1. Strict
improvement then contradicts inf = R. **Correct.**

**Rationality.** B_H is the optimum of a finite LP with rational data (finitely many prefixes ×
finitely many rational vertices), so it is rational. B_H = R for some H, so R is rational. **Correct.**
Lean's `Rational.lean` gives an independent second route.

## 2. Termination

The proof is a real termination proof, not halt-if-success.

1. An optimal word w* exists (diagonal argument, Lean `optimum`).
2. The gap lemma gives finite cuts h_i with U_{i,h_i}(R) = u_i, and (3) holds on w* forever.
3. Stabilization gives H_0 with B_H = R for all H ≥ H_0.
4. At H ≥ max(H_0, h_i), the prefix of w* with those cuts passes every check. The floor coverage check
   passes because the integer counts of w* themselves satisfy C* ≤ ⌊E⌋ and sum to k.
5. Soundness is separate: any accepted candidate certifies guarantee B_H ≤ R, so it is optimal. A stage
   with B_H < R can never accept.

The q-step coverage check is valid because ⌊E_i(k+q)⌋ = ⌊E_i(k)⌋ + q u_i past the cuts, and Σu_i ≥ 1.
Period extraction uses Dickson's lemma on spare-count vectors at phases H+nq. That terminates, and the
copy invariant holds; I checked spare_t ≥ spare(a) inside each copy.

For the implementation (§7 reductions): w*'s prefix is among the retained tied minimizers once
B_H = R (ties are kept, and the unused-label symmetry is harmless). Taking slopes at horizon H with cut
at any minimizing vertex endpoint is globally tight once U_{i,H} has reached u_i. exact.py's
`ArithmeticError` branches are unreachable by the argument. **exact.py terminates for every m in
principle.**

**What's missing:** the proof gives no bound on the halting stage, explicit or even computable. H_0 and
the cuts come from a proof by contradiction. So you can't predict when the run finishes, and nothing is
known about its complexity class. That is a legitimate algorithm, but it is the weakest kind of
"computes".

## 3. Runs

All runs used `systemd-run --user --scope -p MemoryMax=6G` and at most 4 cores. Logs are in this folder
(`trace4/5/6.log`, `lean-build.log`).

| m | Their code | B_H trajectory (rigorous lower bounds) | Base / literature | Status |
|---|---|---|---|---|
| 1 | halts H=1, 0.07 s | 1 | 1 | ✔ reproduced |
| 2 | halts H=1, 0.08 s, word 1(221)^ω | 4/3 | 4/3 (LSvV) | ✔ reproduced |
| 3 | halts H=4, 0.08 s, word 1233(21233)^ω | 7/5 | 7/5 (LSvV) | ✔ reproduced |
| 4 | **did not halt** (600 s plain run; traced run below) | 16/13, 11/8 (H=2–4), 10/7 (H=5–10) | 49/34 ≈ 1.4412 | ✘ not reproduced |
| 5 | **did not halt** | …, 125/89, 155/107 ≈ 1.4486 (H=6–10) | 73/50 = 1.46 | ✘ not reproduced |
| 6 | **did not halt** | …, 161/111, 191/131 ≈ 1.4580 (H=8–10) | unknown | ✘ no value |

Each traced run was stopped by me at about 24 minutes. Stage times for the last stage (the `lower` search):

| m | Last stage | Vertices | Time |
|---|---|---|---|
| 4 | H=10 | 856 | 143 s |
| 5 | H=10 | 1045 | 355 s |
| 6 | H=10 | 1120 | 488 s |

The next stage would take about 15–60 min. At m = 4, B_H has sat at 10/7 for H = 5..10, with no success and still 0.0126 below 49/34.

The flat runs are a warning sign in their own right. RESULT/CHECKPOINT correctly say equal consecutive B_H values prove nothing. This shows why: a 6-stage plateau below the true value.

Each stage costs about 6–8× the previous one: exhaustive prefix enumeration over m^H/m! words, with
vertex counts roughly doubling. Crossing from 10/7 to 49/34 at m = 4 needs a horizon well beyond reach.
The base m = 4 lower-bound instances use up to millions of tiny jobs, and the ordering certificates
there have long structure, so H in the dozens is plausible. That would put the run at decades or more
with this code.

**Bottom line:** "computes R_m" means computability, not "you can run it". The code reproduces only the
already-known m ≤ 3. Nothing here independently confirms the base's 49/34 or 73/50, and there is no
R_6. The trajectory is at least consistent with them: every B_H is ≤ the base value, as the theorem
requires. As a side result, B_{6,9} = 191/131 ≈ 1.4580 is a rigorous lower bound R_6 ≥ 191/131, since
B_H ≤ R is kernel-checked as `share_lower`. It is not a significant one.

Other checks:

- `examples.py | cmp examples.json` reproduced the 8 certificates byte for byte.
- `verify.py` passed all 8 and rejected 7 mutations. It uses independent determinant vertices and
  checks lower bounds for all labeled prefixes, but only for m ≤ 4 with prescribed starts, so in
  practice m ≤ 3.
- **Lean, rebuilt by me** in an isolated copy (audit-opus/rebuild, deleted afterwards): `check.sh`
  exited 0. There are 23 axiom reports, all `[propext, Classical.choice, Quot.sound]`, with no `sorry`,
  `admit`, `axiom` or `native_decide`. I inspected `stabilization`, `rational_ratio`, `exact_data`,
  `accepted_optimal`, and the base definitions `competitive` (all n, all nonnegative nonincreasing p,
  all offline assignments, M > 0) and `ratio` (sInf). They are faithful.
- **My own independent fuzz** (`fuzz.py`, no import of their code): 4000 random lists each for m = 2, 3
  with exact brute-force OPT, using the words above. No violation. The worst ratio found was exactly
  4/3 and 7/5, so the bounds are tight.

## 4. Does RESULT overclaim?

Mostly no. It is unusually candid: "no practical complexity guarantee", "no suggested small stopping
horizon", and it says explicitly that R_6 was not computed. Specific problems:

| # | Severity | Issue |
|---|---|---|
| 1 | Major (framing) | "One algorithm computes R_m" and the title "exactly optimal schedule for every machine count" read stronger than what you can deliver. The halting stage is unbounded and non-constructive, and the code stalls at m = 4. RESULT should say "computable (total unbounded search; no bound on halting time; implementation reproduces m ≤ 3 only)" up front, not under Implementation. |
| 2 | Major (verification gap) | The implementation has never confirmed the base m = 4 and m = 5 values. RESULT's verification bullets cover m ≤ 3 only, and the m = 4 example is the trivial prescribed start (2,2,2,2) with ratio 4. That is fine, but readers may assume the "general" claim was exercised on 4 and 5. It wasn't, and it can't be with this code. |
| 3 | Minor | The Lean–executable link is paper-only. The correctness of vertex enumeration and of the rational share optimizer is inherited from base §7 and base crosscheck (m ≤ 4, h ≤ 6). The Lean theorems are about real infima, and the finite test sets are given by equations. RESULT states this honestly. |
| 4 | Minor | The prescribed-prefix and decision-procedure claims are paper-only, not Lean. The argument is the same with L > 0 and I found no issue. One step needs the restricted optimum to be attained, which the diagonal argument gives. |
| 5 | Minor | TARGET's partial-credit route (explicit R_6 with tail proof) was not done. RESULT says so. Whether "DONE under the general success rule" is accepted depends on whether the success rule's "terminating algorithm" counts unbounded-but-total searches. Literally it does. |
| 6 | Minor | Novelty: the prior-work check had OpenAlex 429s on citing-work queries and leaned on the previous day's screening. Per the novelty gate, re-audit before publishing. Note that Epstein and Feige–Huang are adjacent. |
| 7 | Cosmetic / repro | `base/lean/run.sh` does `exec lean`, which fails unless `~/.elan/bin` is on PATH ("lean: cannot execute: Is a directory"). `check.sh` writes `.olean` files into the repo's `lean/`. |
| 8 | Cosmetic | `exact.py` raises `ArithmeticError` on "impossible" branches instead of asserting. That's harmless, and I proved the branches unreachable. |

## 5. Verified vs unverified

**Verified by me:**

- Gap lemma, (2), (3), (4), strict improvement, stabilization and rationality, by hand line by line.
- Termination of the abstract search and of exact.py's reduced search, and the period-extraction
  invariant.
- The Lean build passes clean with standard axioms. The key statements and core definitions are faithful.
- R_1 = 1, R_2 = 4/3, R_3 = 7/5 with their optimal periodic words. These were checked by their code,
  their independent verifier, and my independent brute-force fuzz.
- The B_H lower-bound trajectories for m = 4, 5, 6 through the horizons reached. They are monotone and
  stay below the base values.

**Unverified:**

- R_4 = 49/34 and R_5 = 73/50 via this algorithm. These still rest on the base audit only.
- Any value of R_6.
- The halting horizon for any m ≥ 4.
- Any complexity bound.
- Correctness of base vertex enumeration beyond the base crosscheck range.
- Prior-work novelty, which needs a fresh check.

## 6. Significance

This does upgrade the earlier note. Before: R_m was effectively approximable (B_{m,K} ≤ R_m ≤
B_{m,K} + m/(K+1)), with no way to decide exact values or optimal extensions. Now:

- R_m is **rational for every m**.
- An **eventually periodic word attains it exactly**.
- The fluid lower bound **stabilizes at a finite horizon**.
- R_m, an optimal word and optimal extendibility of prefixes are **computable by a provably total
  algorithm**.

That is a real qualitative result. As far as the folder's prior-work check goes, it is the first answer
in the computability sense to Liu–Sidney–van Vliet's request for a generic optimal algorithm, and the
pigeonhole-on-vertex-sparsity trick is genuinely neat.

Be honest about what it is not:

- It is not an explicit or closed-form generic algorithm.
- It gives no runtime bound, not even a computable one.
- It produces no new numerical value: it can't currently reach m = 4.
- It says nothing about the structure of optimal words.

An LSvV-style reader would probably call it "exactly computable and rational, in principle". So:
**"exactly computable and rational", with "in principle, no complexity bound" attached in the same
sentence.** The obvious follow-up that would make it land is a computable bound on the stabilization
horizon, or a smarter search that actually reproduces 49/34 and gets R_6.
