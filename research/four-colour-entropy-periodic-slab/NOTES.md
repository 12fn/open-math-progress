# Work log (UTC)

## 2026-12-21 02:32

Read the supplied item 6 notes (only the two Markdown files are present) and Shrock–Xu arXiv:1001.1958, in particular (2.1), (2.14), §VI and Table I. The target is a stronger bound, not an exact evaluation proposed by the authors. Will re-evaluate the width-two / width-one ratio, use longer strips, and check the periodic limit including odd lengths by cycling all three layers. No new numerical bound yet. Confirmed the requested systemd scope works.

## 02:39

Double power search on free and cyclic rows. Stored edge differences, contracting a two-edge gap by its product. Reproduces the scout estimates, suggests F7/F5 to the 1/6 gives 1.79139234 and C8 to the 1/24 gives 1.79618283. Tried a 45-degree cut for the upper bound. Seven unconstrained triangle columns per diagonal, paired diagonal transfer and adjoint for the trace. Much better candidate 1.7936482 at D7. Need an integer verification independent of both searches. Also trying local weights on the free boundary links. Newton extrapolation for these weights appears unstable. No numerical result certified yet.

## 02:46

The D7 bound 213050.4 passed the integer checker on all normalized rows. Unweighted width nine gave a weaker lower bound than the weighted version. Replaced unstable weight extrapolation with a short grid (tune.py). Took weights 5,2,1 by type of change of the endpoint triples and formed a positive width-nine vector from two width-seven vectors divided by the overlap width-five vector. Two floored power steps suffice. Increased slack on W7 to cover integer rounding after a failed overly tight test. Independent total-product sweep (exact9.cpp) and relative next-tile sweep (check_free.cpp) agree exactly on all three pairs of moments. Candidate final 1.7915007 < W < 1.7936482. Started a clean run with mutations. Planning Lean checks for the analytic inequalities and numerical implications. Full reduction of the large transfers in Lean looks infeasible.

## 02:57

The integer rerun and all five mutations passed, including an off-by-one error in the first Rayleigh numerator. Bound now proved on paper and by the standalone programs. Lean has checked the general matrix and limit inequalities under stated hypotheses, the alphabet, the last integer comparison and the rational implications. Trying a direct kernel check of the entire two-slice comparison. Replaying vector search into a separate directory. Read the original paper, the relevant Lundow–Markström tables and the two Hernandez versions and screened the Hernandez archive, the citation records, OEIS, MathOverflow and public AI catalogues. No comparable odd-period result found. OpenAlex reverse and the Xu dissertation PDF were unavailable. See PRIOR_WORK.md for the search record.

## Final verification

Direct Lean kernel test of the width-two vector succeeded. A new search in a separate directory reproduced every certificate byte for byte. Re-ran both standalone checkers with the file-entry counts enforced, the endpoint and storage comparisons, the five mutations, and Lean. All passed. Final result 1.7915007 < W < 1.7936482. Wrote the proof, source and prior-work notes, verification guide and assessment. No conjecture retained.
