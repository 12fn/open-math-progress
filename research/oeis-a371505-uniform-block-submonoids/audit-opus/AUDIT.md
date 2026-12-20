# Adversarial audit: A371505 at k = 15, 16

**Verdict: SOUND.** I tried to break it and couldn't. n_15 = 296,674,841,799 and n_16 = 160,648,537,149,776 are reproduced by my own code, with nothing shared with the submission. That covers partition generation, the order test and the counting recurrence. I also checked the reduction to antichains from the definition itself, by real diagram multiplication.

Audited 2026-12-20 by Opus (adversarial referee). All files are in this folder. I did not run or rely on the submission's `count.cpp`, `check.py` or Lean.

## What I did independently

| Check | Tool | Result |
|---|---|---|
| n_k **from the definition**, k ≤ 7. Build all of U_k (sizes 1, 3, 16, 131, 1496, 22482, 426833, matching A023998). Find the S_k×S_k orbits by BFS, which does *not* assume orbit = type. Compute orbit products by actually multiplying diagrams x·ρ·y for every ρ ∈ S_k. Brute-force every union of orbits that contains S_k and test closure. | `diagrams.py` | 1, 2, 3, 6, 10, 31, 63. Matches the certificates and the claimed prefix. Orbits are in bijection with integer partitions, as claimed. |
| Product rule "type(x·y) = type(P∨Q)" against real multiplication, k ≤ 7 | `joincheck.py` | 0 mismatches over every orbit pair |
| Closure structure from set-partition joins, k ≤ 12. Fix P = intervals of type b and enumerate every set partition Q. That gives the product-type sets T(b,c). Derive cl({b}) and check T(b,c) ⊆ cl(b) ∪ cl(c), the union property that makes closed sets exactly the downsets. Compare cl with my own coding of the weak order of Thm 3.4. | `audit.cpp join 12` | Union property holds and there are **0 order mismatches** for every k ≤ 12. The strict-inequality reading (Thm 1.1 v1 typo) differs on 1, 3, 10, …, 681 pairs, so it is falsified by the definition. The weak reading is right. |
| Antichain count of the weak order for k = 1..16. My own pack test is backtracking with exact sums. The counter uses a different recurrence, independent sets A(T) = A(T−x) + A(T−N[x]) with max-degree pivot, connected-component splitting and a 256-bit memo. It has u128 arithmetic and runtime antisymmetry and transitivity checks. | `audit.cpp count 16` | 1, 2, 3, 6, 10, 31, 63, 287, 1099, 8640, 62658, 1546891, 29789119, **2525655957** (published k=14 endpoint), **296674841799**, **160648537149776**. Vertex counts 175 and 230 match. Took 10 s total. |

Replay, from this folder:
`g++ -O2 -std=c++17 -o aud audit.cpp && ./aud count 16 && ./aud join 12` and `python3 diagrams.py 7 d.json && python3 joincheck.py d.json`. I deleted the binary afterwards.

## Line-by-line check of proof.md §1–2

* §1 transitivity of S_k×S_k on a type: correct, and confirmed for k ≤ 7 by BFS. Product type = type(P∨Q): correct, confirmed for k ≤ 7.
* §2 move 1, swapping one point of B (|B|≥2) with one point of C: B' = (B−x)+y meets B, because |B|≥2, and also meets C. So the join merges exactly B∪C, and Q has the same type. Correct.
* §2 move 2, trading an s-block for s singletons: the join keeps both s-blocks. Correct.
* §2 converse construction: all-ones groups are processed first, so an original s(b) part is still present when op 2 fires. Correct.
* §2 closure: every nonsingleton join block contains a nonsingleton input block, so s(a) ≥ min(s(b), s(c)). Correct, and it is exactly the union property I verified numerically to k = 12.
* §2 downsets ↔ antichains, including the empty antichain (M = S_k): standard and correct. The endpoints are counted as the definition requires: k=2 gives 2 = {S_2, U_2}.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Evidence", Lean bullet | Low | I did not rebuild the Lean proofs. The verdict does not depend on them, because an independent recomputation agrees exactly. Lean's coverage stops at antichain counting, as faithfulness.md admits. The monoid ↔ antichain step is on paper only. My diagram brute force (k ≤ 7) and join check (k ≤ 12) are additional computational evidence for that step, but not a proof for k = 15, 16. The paper proof in §2 is general and I found no hole in it. |
| 2 | RESULT.md / PRIOR.md, the published prefix | Low | With no network, I could only check the published values at k = 13, 14 (quoted in the scout) and k ≤ 7 (my own brute force). I could not check terms 8–12 against the OEIS/paper text. My values agree with the certificates at every k. |
| 3 | proof.md §2, "a ⪯ b" notation | Cosmetic | "a ⪯ b" means a is *coarser*, so the downsets are in the coarse direction. That is consistent throughout, but easy to misread. The weak-vs-strict discussion is correct and matters. Under the strict reading the order differs from k = 4 on, and the definition-level brute force rules it out. |
| 4 | RESULT.md "Prior work" | Info | Novelty and priority are unverified (no network here). The scout already knew the k=15 value locally. |

No correctness issues found.
