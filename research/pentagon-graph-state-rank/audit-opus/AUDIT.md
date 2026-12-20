# Adversarial audit: CP rank of the 5-qubit ring graph state |R_5>

Auditor: Opus (referee fork), 2026-12-20. Scope: RESULT.md, proof.md, certificate.json, check.py, make_certificate.py, lean/*.

## Verdict: SOUND

The claim is that the ordinary complex CP rank of 2^{-5/2} sum (-1)^{ab+bc+cd+de+ea} |abcde> is exactly 6. Both bounds hold. I tried to break the proof and couldn't.

## What I independently re-derived

All of this is in `indep_check.py` and `als_rank5.py` in this folder. Neither script imports project code.

1. **State identity.** I simulated CZ on the edges (0,1),(1,2),(2,3),(3,4),(4,0) applied to |+>^5 in exact integer arithmetic. It equals 2^{-5/2} T with T_{abcde} = (-1)^{ab+bc+cd+de+ea}, and the norm squared is exactly 1. That makes it the C5 ring graph state. Rank is invariant under nonzero scaling, so the normalization doesn't matter.
2. **Upper bound (6 terms).** I checked the four `X_u Z_u X_{u^v} Z_v X_{1-v}` terms plus `2 Z_0 X_w Z_w X_{1-w} Z_1` in exact integers on all 32 entries. Every entry matches.
3. **Lower bound, line by line.**
   - L identity: sum_{b'} (-1)^{bb'} T_{ab'cde} = 2[b=a⊕c](-1)^{cd+de+ea}. Verified on all 32 cases.
   - Decoder M: M p_j = e_j and M q_j = 0. Verified exactly with Fractions. So M: C^5 → C^4 is onto, ker M has dimension 1, and q_j = λ_j v.
   - Antipodal product: p_j(i) q_j(i) equals the product of both entries of A_i, H B_i and C_i, so it is independent of j. This is correct by inspection and is also proved in Lean (`antipodes`).
   - Columns in I = {v=0} have no odd support. The support is a product of nonempty local supports (H is invertible, so H B_i ≠ 0), so a free bit would create an odd point. Each such column therefore covers exactly one even row, and at most N rows are covered. This is correct.
   - Uncovered j ≠ k give λ_j p_j = λ_k p_k. On I both sides are zero, and off I they cancel v(i) ≠ 0. Applying M gives λ_j = λ_k = 0. For N ≤ 2, at least 2 of the 4 rows are uncovered, so at most N of the λ's are nonzero. That bounds the nonzero odd entries per column outside I by N. This is correct, and there's no hidden division by zero.
   - Score lemmas (0 odd ⇒ score 4 and a single even point; ≤1 odd ⇒ ≥2; ≤2 odd ⇒ ≥1). I brute-forced all 27 support patterns with my own code.
   - Demand table: [20, 12, 11, 12, 16, 20], minimum 11. Recomputed.
   - Cyclic invariance of T, so each of the 5 consecutive triples needs at least 11. Correct: rotating a decomposition gives a decomposition of the same T.
   - Capacity: each (term, site) factor is an endpoint in 2 triples and the middle of 1. A nonzero v can't have both v and Hv singleton-supported, so each factor contributes at most 2, and 25·2 = 50 < 55. Verified.
   - Zero factors: padding with weight-0 terms is valid, so assuming nonzero factors loses no generality.
4. **Lean.** I rebuilt all 5 modules from a scratch copy against ~/lean/formal-conjectures with Lean 4.33.1 and warnings as errors. `Pentagon.rank_R5` depends only on [propext, Classical.choice, Quot.sound], with no sorry and no native_decide. The 3 mutation tests are rejected. I read the definitions for faithfulness:
   - `Exact T n` is "has an n-term representation" plus "n ≤ m for every m-term representation".
   - `Term.eval` is w·A(a)B(b)C(c)D(d)E(e) with complex entries.
   - `R5` is (1/√2)^5 · ring5.

   That is exactly ordinary complex CP rank, with all 5 sites separate. It is not symmetric rank, real rank or border rank.
5. **Their checkers.** `check.py` passes, and `make_certificate.py` regenerates certificate.json byte for byte. These only confirm the finite tables; the actual weight rests on items 3 and 4.
6. **Numerical break attempt.** I ran pure-Python complex ALS with damping. The 6-term control converges to residual about 1e-15 in 3 of 3 starts. Rank 5 gives 40 of 40 random starts stuck at residual 2.000 (‖T‖ = √32 ≈ 5.66) with bounded factor norms (≤ 7.5). That matches the exact result. Residuals don't creep toward 0 while norms diverge, which weakly suggests border rank > 5 as well, but **this is not proven and not claimed**.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Exact question", quote of arXiv:2209.06320 §IV | Minor | They say the paper's conjecture text reads 3·2^n, which conflicts with its own Eq. (15) upper bound 3·2^{n-1}. I had no network access, so I couldn't check the quote or the Theorem II.1 bounds 5 ≤ rank ≤ 6. The math is self-contained and doesn't depend on the quote. Only the framing ("settles an open gap") does. |
| 2 | RESULT.md "Prior work"; PRIOR_WORK.md | Minor, novelty only | Priority is unconfirmed (they admit this). An older table (Hein–Eisert–Briegel-style) apparently gives Schmidt measure 3 for C5, but my exact check of the 6-term decomposition gives E_S ≤ log2 6 < 3. So if that reading is right, the older value is wrong or is a bound, and this result doesn't contradict it. Somebody should verify this against the source before any public claim. |
| 3 | proof.md last line | Informational | The result is about exact rank only. Border rank isn't addressed; my ALS evidence hints it is also 6, but nothing here proves it. The scope is stated correctly. |
| 4 | proof.md "How many even rows are covered?" | Cosmetic | "each such column consists of a single even vertex in its support" is terse. The step relies on H being invertible, so H B_i ≠ 0. That's stated earlier and proved in Lean (`H_ne`), but it's worth one more clause here. |

No mathematical gaps were found. The proof is short, elementary, kernel-checked, and I re-derived every finite step with my own code.
