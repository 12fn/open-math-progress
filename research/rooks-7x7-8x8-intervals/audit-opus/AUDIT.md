# Adversarial audit: Friedman Nov 2011, rooks with I = [0,b]

**Verdict: SOUND.** I checked every step of the paper proof line by line and found no error. My own SAT encoding confirms all seven impossibilities and the 8×8 [0,2] minimum of 16. It shares no lemmas, line-count reductions or symmetry assumptions with the submission.

Audited 2026-12-20 by Opus (adversarial referee). I did not rebuild the Lean proof.

## Independent SAT check (`sat_rooks.py`, CaDiCaL 1.5.3 via python-sat)

The variables are one rook bit per square. For each square and direction, the ray bit is ⇔ OR of the squares on that ray. The attack count of a vacancy is the number of true ray bits. That is exactly nearest-rook-with-blocking, because rooks attacked on each ray are irrelevant. Exact-count indicators y[s,i] are defined by a full 16-row truth table. The constraints are Σ y[·,i] = t for 0 ≤ i ≤ b and y[·,i] = 0 for i > b. Then #rooks = n² − (b+1)t, and I solved **every** t from 1 to ⌊n²/(b+1)⌋. There is no symmetry breaking. Every SAT model is re-checked by an independent ray tracer.

| Cell | SAT result |
|---|---|
| 7×7 [0,1], [0,2], [0,3], [0,4] | UNSAT for every t: **impossible** |
| 8×8 [0,1], [0,3], [0,4] | UNSAT for every t: **impossible** |
| 8×8 [0,2] | SAT **only** at t = 16, i.e. 16 rooks. Every t ≠ 16 is UNSAT, so 15 rooks (or any count other than 16) is impossible. The minimum is 16. |
| GS witness (rooks on rows and columns {2,3,6,7}, one-based) | Ray-traced histogram is [16,16,16,0,0] with 16 rooks. **Valid.** |

Runtime: 3 minutes on 1 core. Replay with `python3 sat_rooks.py` (needs `pip install python-sat`).

**Blocking convention.** Without blocking, the GS witness has histogram [16,0,0,0,32]. That is a 4-count on 32 squares, outside [0,2]. So the drawing Friedman credits for this cell only works under blocking, which supports the convention for rooks specifically. Caveat: I had no network, so I am relying on PRIOR.md's decoding of the image filenames (r0/r1/s0/s1) and did not see the page myself. As a robustness check I also solved the non-blocking convention (`--noblock`): under it, 7×7 [0,1]–[0,4], 8×8 [0,1] and **8×8 [0,2]** are all UNSAT. The run timed out (25 min cap) during 8×8 [0,3], so [0,3] and [0,4] are unchecked under that convention. Friedman displays a valid 8×8 [0,2] board, but the non-blocking convention admits none. So the page **cannot** be using non-blocking for rooks, and blocking is confirmed independently of the filename decoding. Of the seven target cells, five (all of 7×7, plus 8×8 [0,1]) were checked and are impossible under both conventions.

## Line-by-line check of proof.md

* N₀ = rc: a vacancy has 0 attacks iff its row and column are both rook-free. Correct.
* Mixed squares (one active line) are vacant with 1 or 2 attacks. Rectangle vacancies have ≥ 2. So singles are mixed only and triples are in the rectangle only. The inequalities in (1) follow. Correct.
* No four equal: M = n(r+c) − 2rc ≤ 2t gives n(r+c) ≤ 4rc ≤ (r+c)², hence u ≤ c and v ≤ r. Then uv ≤ t, and k + N₃ ≤ uv ≤ N₃ forces k ≤ 0, but N₁ > 0 needs a rook. Correct. This covers b = 3, 4.
* b = 1: n/r + n/c = 3 with 1 < n/c ≤ n/r. At n = 7, r = 4 gives c = 28/5. At n = 8, r = 5 gives c = 40/7. Correct, and c < n holds because some rook exists.
* b = 2, n = 7: r ∈ {3,4}. For r = 4, k ≤ 1 < u. For r = 3, c = 5, k = 4, u = 4, and (3) gives N₁ ≥ 5·4 = 20 > 15. I re-derived (3): a single-rook active row gives exactly 1 attack on each of its c empty-column squares, and the row-type and column-type mixed squares are disjoint. Correct.
* b = 2, n = 8, k < 16: rc ∈ (16, 21]. The case (4,5) gives N₁ ≥ 28 > 20. The case (3,7) has k = 1 < u. The case (3,6) has a full 5×2 rectangle, so N₂ = 5x + 2y = 18 with y ≤ 3, which has no solution. The case split over r ≤ c is exhaustive. Correct.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Exact question", positive frequency | Low | The result needs t > 0. With t = 0 allowed, the full board is a trivial "solution" in every cell, as the submission itself notes. The convention is reasonable and consistent with the source's other "none" entries, but it is an interpretation and should be stated on any submission to Friedman. |
| 2 | Blocking convention | Low | The convention is supported by the GS witness, which is only valid with blocking (see above). It is now also forced independently, because non-blocking makes 8×8 [0,2] infeasible, contradicting the page's shown solution. Residual: this still assumes the page really displays an 8×8 [0,2] rook solution, which PRIOR.md reports and I could not see offline. |
| 3 | RESULT.md "Lean" bullet | Info | I did not rebuild Lean. The verdict rests on the hand proof, which I checked, plus my independent SAT run. |
| 4 | RESULT.md, extra result | Info (strengthening) | SAT shows that 16 is the *only* feasible rook count for 8×8 [0,2], not just the minimum. It is worth stating. |
| 5 | Novelty | Info | Not checkable offline. PRIOR.md reports that the seven "?" marks were still open on the live page. |

The submission's own `check.py certificate.txt` also prints PASS on this host.
