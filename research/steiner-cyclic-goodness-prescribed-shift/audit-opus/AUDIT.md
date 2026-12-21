# Hostile audit: exact price of a prescribed shift (steiner-cyclic-symmetry-price)

Auditor: Opus 5.5 (independent referee pass), 2026-12-21. Everything here was run from `audit-opus/` and wrote nothing outside it.

## Verdict: SOUND WITH GAPS (minor gaps, none of them in the mathematics)

I couldn't break it. The upper-bound side (the short-orbit weight test) is a correct, simple counting argument. I re-derived it and checked it numerically. The constructions check out end to end with my own code: for every admissible v from 37 to 420, at every divisor, and on a spread of large v up to 2067 (712 (v,s) pairs in total), the output is an STS, it is shift-s invariant, and it has no block in any cyclic window of length L(v,s). Independent exhaustive SAT confirms the losses where it is feasible. The signed-boundary gluing step is correct, and I re-implemented it from the prose alone. The remaining gaps are about how the result was verified and presented, not about whether it is true. See the issue table.

## Setting (item 1)

From TARGET.md: points are Z/v in the natural cyclic order 0..v-1. A "window" is K cyclically consecutive points. The system must be invariant under x -> x+s for a positive divisor s of v. Extra symmetry is allowed, and s = v means no constraint. A block {a<b<c} with circular gaps g1,g2,g3 lies in some K-window iff v - max(g) + 1 <= K. So "K-good" means max gap <= v-K. That is exactly the test the authors use, and my checker implements it from scratch.

## Upper bound (item 1)

* L <= U for every s is inherited from the refereed base theorem, since invariant systems are a subset. I took it as given and did not re-referee it.
* Loss at s=1 (r=9,15) and at s=5 (r=15). The stabiliser of a block under the subgroup of order m=v/s has order 1 or 3. The order-3 case is exactly the cosets of {0,q,2q} with q=v/3, and s|q because 3∤s. Counting orbits gives b ≡ s(v-1)/2 ≡ s (mod 3), so b >= s mod 3. I re-derived this. Every U-good block has nonnegative weight, and each short orbit contributes 3w(q)·(m/3). Summing pair weights gives b·m·w(q) <= v·S, i.e. b/s <= S/w(q).
  * `weight_check.py` uses exact Fractions for t = 2..399 in both residues. It confirms C>=0, w(q)>0 and (S,w(q)) = (10t+8,16t+14) and (4t+8,16t+26). It brute-forces every gap triple (a,b,c) with a+b>=U for t<=8 and finds no negative-weight good block. For **every** divisor s of q prime to 3, it confirms that the test (s mod 3)/s > S/w(q) fires **exactly** at s=1 (both residues) and at s=5 (r=15), with no mismatches. This matters: it shows no other divisor (7, 11, 25, 35, ...) is obstructed by this test. Their sufficiency then comes from the constructions.
* **Independent exhaustive confirmation (SAT).** `sat_model.py` is a complete model that does not use the weight argument. Its variables are all orbits under <s> of blocks that are safe at K. Its constraints are "each pair-orbit (distance, shorter-arc start mod s) covered exactly once", solved with CaDiCaL. Orbit types that would double-cover a pair-orbit are forbidden. Every SAT answer is developed and re-checked as a genuine STS.

| v | r | s | K | result |
|---|---|---|---|---|
| 45 | 9 | 1 | 13 = U | **UNSAT** (0.3 s) |
| 45 | 9 | 1 | 12 | SAT, verified |
| 51 | 15 | 1 | 15 = U | **UNSAT** (1 s) |
| 51 | 15 | 1 | 14 | SAT, verified |
| 63 | 9 | 1 | 18 = U | **UNSAT** (72 s) |
| 69 | 15 | 1 | 20 = U | **UNSAT** (158 s) |
| 81 | 9 | 1 | 23 = U | undecided (CaDiCaL timeout 900 s) |
| 105 | 15 | 5 | 30 = U | undecided (CaDiCaL timeout 1500 s; HiGHS ILP time limit 1500 s, 6865 orbit columns) |
| 55 | 1 | 1 | 16 = U | SAT (control, non-exceptional) |
| 57 | 3 | 1 | 16 = U | SAT (control) |

  Note that v=51 with s=5 is impossible because 5 ∤ 51. The smallest exceptional s=5 case is v=105.

## Constructions (item 2)

`indep_check.py` treats `design.blocks(v,s)` as a black box. It recomputes L(v,s) from the claimed formula and checks the following from scratch, using a bitmask per point:
- exactly v(v-1)/6 distinct blocks and every pair covered exactly once;
- the block set is closed under +s;
- every block has max gap <= v-L, i.e. it is not inside any L-window.

Results:
- **All admissible v in 37..420, all divisors: 559 pairs, all pass.** This covers t <= 22 in every residue. That includes all the finite-exception regimes (t <= 14 in r=9 and t <= 15 in r=15), the s=5,7,11,17 separate lists, the s=25 case (375), s=35 (105, 315) and mode e=1 (s=11).
- **Large spread: 153 pairs, all pass.** The 28 orders are 429, 519, 663, 675, 765, 789, 855, 909, 997, 1003, 1095, 1101, 1149, 1215, 1233, 1257, 1395, 1557, 1575, 1689, 1737, 1743, 1791, 1833, 1851, 2025, 2049 and 2067. For v > 450 the divisors tested were 1, 3, 5, 7, 9, 15 and v, plus every divisor prime to 3 in the exceptional residues. That includes long glued chains such as s = 683, 689, 617, 563, 419 and 365 = 5·73, and composites such as 25, 35, 85, 95, 155 and 175. All t mod 4 classes occur in both exceptional residues.
- The short-orbit counts in the output always equal (s mod 3)·q/s blocks. `subgroup_check.py` computes the full translation group of every generated system for r ∈ {9,15}, 3∤s, v<400 (93 pairs). In every case it is exactly <s>, so the "exact translation subgroup" corollary holds on that range.
- The authors' own `verify.py`, `check9.py` and `check15.py` also re-run clean in about 1 s.

Caveat: I verified the **generator's output**, not a from-scratch re-derivation of the ordinary-row (middle and endpoint) affine families. Those rest on the authors' symbolic two-coefficient checks, which I read but did not re-implement. My large-v spot checks are evidence for those families, not a proof of them.

## Signed boundary identity and gluing (item 3)

`glue_check.py` re-implements, from the proof.md prose only and with the P,Q table transcribed by hand from proof.md, the following:
- the decoding of the distance codes (residue 9: k=floor((d+150)/300), e=d-300k, o=4e-k; residue 15: d=600k+c, o=6c-5k);
- the normalized keys (i,c), (j,c+o_i+m_i-m_j) and (l, c+m_i-m_l-[fold]o_l).

Checks:
- All six single lists are exact covers mod p, with holes only at q. The counts are 5→2, 11→2 (r=9); 7→1, 11→2, 17→2 (r=15); and 5→2 for the U-1 shift-5 list. That is s mod 3 holes each.
- Identity (1), T_p + P + τ_pQ = I_p + Q + τ_pP, holds **exactly over Z** for p=3,7 (r=9) and p=3,10 (r=15), with the singleton included.
- The algebra is sound. Concatenation telescopes to I_s + τ_sB − B, and reducing mod s kills the boundary. I also brute-forced the conclusion directly, without the lemma, for every ordered concatenation of total length <= 60: 510 sequences in r=9 and 465 in r=15. Every one is an exact cover mod s.
- Normalized to actual colour p -> λ(p+m_i) is a bijection per distance because λ is a unit mod s (3∤s, s odd). I checked the integer identities 4D_i = k(2t+1)+(1+2h)o_i and 6D_i = k(6t+5)+o_i. Every row satisfies D_i+D_j = D_l or D_i+D_j+D_l = v identically (affine, two points plus a far point), with D_l >= U (or >= U-1 for the shift-5 list), and the D_i are distinct and <= H. This holds from the stated thresholds: r=9 needs t>=6 even and t>=15 odd; r=15 needs t>=8 (mode 0) and t>=12 (mode 1). Below those thresholds distinctness really does fail, e.g. r=9 at t=7. So the thresholds are load-bearing and correctly stated, and those t are handled by direct certificates, which my checker passes.
- Decomposition coverage: r=9 needs s ∈ 7+3N or 14+3N, with 5 and 11 handled separately. r=15 needs s ∈ 10+3N or 20+3N, with 7, 11 and 17 handled separately (and 5 being the loss case). Since s is odd and 3∤s, that covers every s. Checked.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Minor (verification) | The ordinary-row middle and endpoint families (`cyclic.py`, `nine.py`, `fifteen.py`, `complete*.json`, `end9.json`) are proved only by the authors' own symbolic coefficient checker. I did not independently re-derive them. End-to-end output checks cover t <= 22 exhaustively and 28 larger orders. The gap to a full independent proof is a re-implementation of those affine multiset identities. |
| 2 | Minor (presentation) | The Lean check covers only the normalized colour-key counts and the gluing. It does not cover the STS assembly, the safety inequalities or the ordinary rows. README.md says this, but "Proved ... Lean" headlines could be over-read. |
| 3 | Minor (exposition) | proof.md is very dense and compressed. Key definitions (fold indicator by codes at t=600, packing at P=50/60/300, the M-mode rotations) live partly in code. A referee needs the code to follow it. It isn't wrong, but it isn't human-checkable as written. |
| 4 | Minor | The upper bound L <= U and the r ∉ {9,15} / 3|s cases depend entirely on the base theorem. I treated that as refereed and only checked the outputs. |
| 4b | Minor (evidence) | No exhaustive confirmation of the s=5 loss (v=105 at K=30). SAT and ILP both timed out at 25 min. The paper argument is short and I re-checked it, so this is a gap in corroboration, not a doubt about the proof. |
| 5 | Note | "v=51, s=5" in the audit brief is vacuous (5 ∤ 51). The first s=5 loss case is v=105. |
| 6 | Note | The prior-work screen was rate-limited (OpenAlex 429/403s), so novelty isn't strongly established. No priority claim is made, which is appropriate. |

No mathematical error found.

## Verified vs unverified

**Verified independently (my code):**
- short-orbit congruence b ≡ s (mod 3), and the weight values S and w(q) in closed form for t <= 399;
- nonnegativity of good-block weights (brute force, t <= 8);
- the obstruction fires exactly at s=1 and at s=5 (r=15) among all divisors prime to 3;
- exhaustive SAT: no cyclic U-good STS at v = 45, 51, 63, 69;
- generated systems are valid, s-invariant and L-good for 712 (v,s) pairs (v <= 420 complete, plus 28 large orders up to 2067);
- the exact translation group is <s> for 93 pairs;
- all colour lists: exact cover mod p, signed boundary identity (1) over Z, gluing brute force up to s=60, row affine equations, safety and distinctness from the stated thresholds.

**Not independently verified:**
- the general-t ordinary-row affine families (issue 1);
- the base theorem (assumed refereed);
- the Lean files (not run);
- the authors' `check.py` sweep to 3597 (not re-run; mine overlaps it with different code);
- **the s=5 loss at v=105 and the s=1 loss at v=81 by brute force.** Both solvers timed out, so the s=5 loss rests only on the weight and orbit argument. I re-derived that argument and found it correct, but it has no independent computational confirmation. A SAT timeout is not evidence either way.

## Significance (honest)

This is a clean, correct but niche refinement of the base 5/18 theorem. It tells you exactly what cyclic (or partial-cyclic) symmetry costs for good cyclic orderings of STS: one unit, in exactly three arithmetic cases. The obstruction is a short and nice orbit-counting argument layered on the base weight function. The bulk of the work is certificate engineering, a bounded set of colour lists glued by a signed-boundary trick, and that is the reusable idea. It's publishable as a short note or a section of a paper on the base result. It isn't a standalone headline. It depends on the base theorem, and its interest is limited to people working on Blackburn–Etzion-style sequencing problems.
