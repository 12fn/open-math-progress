# Research log (UTC)

## 2026-12-20 05:59

Read AHS v3, introduction and §4.1, Table 1, and de Laat et al. v3,
Table 6.2. They give a gap in tables, with no numbered existence question.
The requested decision is existence of a pair. The local scout folder
contains only Markdown files, so I cannot check its proposed triple
directly. No result yet. Looking for a structured construction via ternary
codes or blocks, then an explicit independent check and Lean verification.

## 06:00

Read Tonchev §2 on the Pless code of length 36. Its regular matrices
suggest packing disjoint frames within the non-Paley part. Generated
signs (x,Cx mod 3) from the order-18 conference matrix C and searched
the orthogonality graph. A trial using all affine permutations without
sign corrections gave illegal rows for nonsquare slopes. Restricting to
square slopes works and produced an eight-frame candidate. Building
the independent verifier next. I make no use of the reported
classification or any search count for the existence proof.

## 06:04

The deterministic square-slope construction in construct.py now produces
family.txt. Direct integer Gram checks (check.py) and corruptions
(mutate.py) pass. With the specified FC's Mathlib and Lean 4.33.1,
lean/Main.lean proves Eight.eight_exist and Eight.pair_exists by
kernel evaluation of binary distances and a proof of the actual matrix
predicates. Both report just propext, Classical.choice, Quot.sound.
The original target is settled affirmatively. Exploring whether there
is also a short bound on family size. The existence result is independent
of any such bound.

## 06:09

Additional bound. Extend the ternary span to a self-dual code C via
a fixed self-dual D, taking U + (D intersect U-perp). Orthogonality
excludes weight 3. Zero-coordinate moments through degree eight give
A36 = 888 + 18 A6 - A9. Each weight-six line is aligned with exactly
six rows in each frame, by the norm identity. Flipping each alignment
gives an unused full word, which can have at most six selected neighbors
at distance six by disjointness of mismatch sets. This forces f < 18.
It does not decide the maximum. I considered lowering the six-neighbor
cap, but even disjoint blocks can tile 36, so that would need a further
structural argument. Preparing a check of the moment coefficients.

## 06:16

A more precise conditional result succeeded. The first matrix has
ternary rank 18. An independent C++ checker reduces it, enumerates the
408 even sign lines in its span, lists 272 orthogonal bases by pivoting
and rules out nine disjoint ones. Thus the largest family containing
this first matrix has size eight. A different replay uses a transitive
line orbit and clique counts through one line, then affine images and
a packing search. It agrees. An earlier greedy coloring trial on the
unused rows alone did not produce a bound below 36, and would only
have tested extension of the whole family.

Rechecked arXiv versions and related literature, including Tonchev's
enumeration of individual bases, citation results, tracker and forum
searches. The public armchair-mathematics results and Open Math Agents
statement/data archives were scanned as streams. No public settlement
located. Some endpoints rate-limited or denied direct access.

## 06:22

The first draft of the compact column-map list used indices in the
sorted square list as multipliers. Adding an independent inverse-map
check exposed the transcription error. Corrected the displayed
multipliers and retested. The sign certificate and Lean data were
unaffected. Added direct checks of all per-line basis counts in C++
and of the degree-eight polynomial identity in the moment checker.
A first complete run of verify.sh passed before these extra checks.
Running the whole suite again with them included.

## 06:23

Final full run, FC set to the supplied formal-conjectures checkout,
exited zero. The two Lean theorems printed exactly the allowed axioms.
The independent sign, moment and fixed-block checks, their mutation
tests, the Lean mutation test, byte comparisons and the symmetry replay
all passed. Reviewed the local links and source quotations. Final
results are existence of eight, exact optimum eight with the first
matrix fixed, and the unrestricted upper bound 17. The unrestricted
maximum is undetermined. No priority claim.
