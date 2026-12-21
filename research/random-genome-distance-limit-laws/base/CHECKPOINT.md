# Checkpoint, 21 December 2026

**DONE.** The general target is proved. No remaining gap is known in the paper argument. Work started here with no earlier top-level checkpoint. The supplied [base](base/README.md) was read and reused without modification. See [README.md](README.md) for reproduction commands and [PRIOR_WORK.md](PRIOR_WORK.md) for the initial search. OpenAlex rate-limited the citation list. The fallback search found no prior solution to the joint bit bound, with no priority claim.

## State of the proof

* [proof.md](proof.md) §§1–3 extend the matching double count and contraction to all chromosome counts, with \(J\) as the gene pairing. Weight the gray-neighbor choice by \(u\) and keep the black-neighbor exclusion for total size above one. The operator adds \(u\sum_i\partial_i\) and the functional starts at \(-u[z]\). Equation (10) is the joint integer formula.
* §§4–5 prove multi-break duality for at most \(k\) edges, a bounded group packing recurrence, periodic series shifts and the \(n^{O(k)}\) bit bound. The full chromosome axis is computed together. The algorithm also supplies every residue vector for a fixed modulus. Large \(k\ge n\) needs only the chromosome marginal for distances.
* §6 derives the same count by gene insertion. §7 gives whole-cycle aggregation (15) and its backward version (17). §§8–9 document verification and pitfalls.
* [Lean notes](lean/README.md) describe the new coefficientwise and aggregation theorems. Lean 4.33.1 passed with only `propext`, `Classical.choice` and `Quot.sound` on the printed axiom lists. The Lean result assumes the elementary matching identities established on paper. The graph arguments, distance theorem, bit complexity and executable code have no claim of full formalization.

## Work tried and checks

Simply retaining both connectivity tests cannot distinguish \(h>1\). Adding a derivative but forgetting the initial \(u\) loses one chromosome. A factor \(2j\) per root doubles the contraction. The partition oracle is exact but its state space is too large for the target. The proof uses weight \(j\), allows a gray component to close, and sums over types before extracting coefficients. Direct convolutions would suffice, but (14) avoids their quadratic dependence on the mark box. See [CONJECTURES.md](CONJECTURES.md) for proofs and evidence.

* [distances.py](distances.py) and both sample command lines passed. [verify.py](verify.py) passed the complete run, including BFS through seven, all insertion and distance tables through 20 for \(2\le k\le n+1\), selected supplied rows through 64, and replay of [rows.tsv](certificates/rows.tsv).
* [audit.py](audit.py) independently checked all 31,744 saved cells using direct quotient sums, whole-cycle aggregation, and unpruned packing on retained residue counts. The certificate contains 64 tables, 1,216 rows, 7,464 nonzero cells. Structural support, the unique reference, and the last row were checked as well.
* No test result is used to extend the theorem to untested \(n\) or \(k\).

## Next steps

No further work is necessary for the success rule. For an independent review, check the two directions of the splice in §1, the pooling case in the lower bound in §4, and the scaling in (14), then rerun the commands in [README.md](README.md). Optional further formalization could model the matching bijection and prove the three combinatorial premises of `joint_count` inside Lean. This would improve formal coverage without changing the paper result.
