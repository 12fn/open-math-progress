# Work log

Times are UTC on 2026-12-21 (local start 2026-12-20 19:03 MST).

## 02:04
Read both supplied entries and arXiv:2004.13861v1, especially the p. 2 remark
and §2.1. Target is a lower bound of 16, with Scheucher's earlier 15
credited via the paper. Only two markdown files are in scout, so I will
implement fresh code from the permutation in SHORTLIST. Plan to verify
both by direct intersection of coordinate traces and by explicit witnesses
for each labeling, then kernel-check a bit-parallel version in Lean 4.33.1.
The specified toolchain and prebuilt Mathlib dependencies are available.
No computation relied on yet.

## 02:06
The direct interval checker gives 242, 5598, 38506, 65536. A separate
negative-run construction now produces cert/boxes.hex and the second
checker has verified all rows by modular distance. Both reject meaningful
mutations. The lower bound is established computationally. Lean plan is
to transpose the endpoint bits to columns and prove a bitwise comparator,
so a handful of large Nat operations suffice to test all rows at once.

## 02:09
Lean 4.33.1 now proves Periodic.sixteen about actual sets of points in
[0,1)^4. First compilation of Boxes.lean failed because real division is
noncomputable and a rewrite for subtype order did not match at default
transparency. Marked the four real definitions noncomputable and made
the comparison of quotients explicit. The kernel checks for matching,
cuts, traces and the final proof now pass. Only propext, Classical.choice,
Quot.sound in the axiom report. Next test Lean against damaged input,
then check literature and document scope.

## 02:14
Lean negative test now passes. The kernel rejected the wrong second
box on the first attempt too, but that script had a cleanup error after
changing directory. I fixed it with a subshell, removed only my test
artifacts and reran successfully. Prior-work pass found the one-circle
result on Left to Solve, Scheucher's software entry and the original
asymptotic work, no matching 16. OpenAlex listed ten but rate-limited its
citing list. Checked Semantic Scholar's seven, the extra flat-tori paper,
public catalogues (including the armchair sweep) and indexed OEIS hits.
Direct OEIS search was blocked. Detailed scope to go in PRIOR_WORK.md.
Next add the extended-natural VC corollary and run a clean replay.

## 02:19
Done. Added Periodic.lower_bound in the extended naturals. A clean
rebuild proved both theorems and confirmed exactly the three permitted
axioms for each. Regeneration produced identical SHA-256 digests for
cert/boxes.hex and lean/Data.lean. The final replay from scratch passed,
including both Python checkers, three Python mutations and the deliberate
Lean rejection of a valid box on the wrong row. Removed local compiled
modules after testing. No file reaches 5 MB. The proof and priority
limitations are in proof.md, README.md and PRIOR_WORK.md. No 17-point
claim, optimality claim or further conjecture.
