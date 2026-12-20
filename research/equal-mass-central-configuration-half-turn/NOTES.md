# Work log, 2026-12-20 (UTC)

17:34. Read Ferrario math/0204198 pp. 1–2, 9 and Montaldi 1408.5854
§§1, 3.1 directly. Target is a set of 14 unit masses, Newtonian, in
the plane with full stabilizer {I,−I}. The larger existence question
does not specify 14. Read scout shortlist and novelty item 1. No probe
files or candidate here. No NumPy in system Python. Will use a small
C++ search and independent exact checkers. The specified Mathlib
dependency appears prebuilt. No certified result yet.

17:36. The newly written damped Newton search (search.cpp, run under the
specified scope) found an apparent solution on trial 16. Refined using
Decimal and an additive gauge term y0 in the y0 equation. check.py
passes the integer inequalities, including a near inverse and radial
separation. These data are inputs to a proof, not by themselves an
existence verification. Plan a separate interval Newton computation and
a kernel proof of the inequalities and analytic argument.

17:44. Both independent Python checks pass, including mutation tests.
B uses only the 13 free center coordinates and a fresh preconditioner.
A now also has a complete Lean proof. The explicit sums and scaled
polynomial expressions in Model.lean let the kernel evaluate the tests
quickly. AC simplification of the 14-term sum timed out, replaced by
expansion and ring. A scalar mean-value estimate avoids interval
differentiation in Lean. Edge.lean bounds each pair's secant error,
Fixed.lean proves the contraction result, Physics.lean restores the
missing physics by torque, and Geometry.lean uses distances to exclude
even non-origin-preserving isometries. Main.lean compiled with just the
three permitted axioms. Best result is a complete formal existence
proof, still to be clean-rebuilt, documented, and checked for overlap.

17:50. Clean Lean builds and the corrupted-matrix kernel test pass. The
first version of the mutation harness expected the name testMat in the
error, but Lean unfolds that definition before reporting the false
proposition. Now the harness checks the actual defect test and the
false-decision message. Added Half.located for the concrete point and
rechecked both axiom lists. Reproduced the seed and both certificates
byte-for-byte in a temporary directory.

Reviewed later versions, citing titles and relevant papers, catalogues
and AI problem indexes. The OpenAlex reverse lookup rate-limited, so I
also queried Semantic Scholar and OpenCitations. OEIS and Hexagon direct
queries were blocked. Site searches did not surface a prior answer.
The closest overlaps I found do not give the requested group. Wrote
proof.md and the Lean faithfulness map. Best result is the full theorem
with two exact verification routes. No smaller-size exclusion attempted.

17:52. Finished RESULT.md, PRIOR.md, CONJECTURES.md and ESCALATION.md.
Repeated the two standalone Python checks and the mutation suite, checked
the Lean data transcription, local document links and file sizes. All
passed. Final status DONE for the stated existence question. No claim
of priority or minimality.
