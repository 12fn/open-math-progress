# Investigation log

Times UTC, starting 2026-12-21 00:33 (Dec 20 in Denver).

## 00:35
Read the supplied shortlist and audit. Only those two files were present in scout.
Checked arXiv:2406.13451v1, especially §§2, 3, 7 and the colored table on p. 12.
The question is about the quadrant including the axes, with positive rates and
dynamic equivalence as equality of families of vector fields. The ten positive
examples are already in Banaji–Boros–Hofbauer (BBH). Wilhelm's example is included.
A possible reduction of a nonzero axis sink plus interior is that four arrows are
already forced, leaving a linear nullcline test. Working on an elementary
origin test. A positive-rate grid as in the scout cannot exclude exceptional rates.

## 00:38 UTC (approx.)
An exploratory exact cone scan (explore.py) showed why screening on the
linear determinant alone is weak. Repeated sources and nilpotent cases can
pass. Searching the determinant polynomial in the two flux rays suggested
a one-turn bound, but a paper argument now avoids all dependence on this
scan. Homogenize with a slack species. Four source supports yield a
quadratic eliminant or one special cubic. In the alternating cubic case
the middle coefficient product cannot exceed the outer product, contradicting
three positive roots. Axis coexistence forces four reactions and fails a
determinant test. For origin coexistence, choose the positive component of
the linear part at the positive equilibrium. Weight the first derivative
to cancel the other linear column. A slope wedge forces strict coefficient
signs in the singular case. In the invertible case two distinct quadratic
sources and the two linear ones are forced. Candidate list matches BBH.
Plan to verify all steps, give exact rate witnesses, write independent
enumerations and kernel-check the central algebra in Lean.

## 00:40
Independent verifier caught two generator errors. The 2X -> 2Y reaction
changes x+2y by two units, so its rate needed a factor 1/2. The singular
family also has a ray variant 2Y -> X+Y for 2Y -> 2X. Both fixed.
The verifier initially skipped checking Y -> X when enforcing the linear
directions in the invertible case. That arrow fails the weighted increase
test, now checked explicitly. Revisited the axis proof to include negative
interaction and zero transverse rate. The independent all-subsets verification
now accepts 50 labelled realizations in the ten classes and rejects ten
corrupted inputs (including a saddle at the prescribed positive equilibrium).

## 00:46
Drafted the paper proof including rational witnesses in a uniform
parameterization. Checked the factor of two for the conversion arrow
again. Algebra.lean checks the cubic, axis and determinant inequalities
and the singular slope signs. Tables.lean now checks all residual product
choices and the rate witnesses with decide +kernel. The first attempt at
a list comprehension lacked the List monad instance for the small import.
Replaced it with explicit flatMap. No issue with the kernel time bound.
Planning a Lean check of the analytic wedge obstruction in addition to the
paper proof, then the required prior-work sweep.

## 00:50
Lean proved the first-hit barrier and wedge claims using the slope and
weight derivatives on arbitrarily small paths. This suggested simplifying
the paper wedge too. One upper ray suffices. The prior-work recheck found
only v1, no answer in the records and sites screened, and an OpenAlex 429.
Semantic Scholar, Europe PMC and OpenCitations supplied alternative lists.
The Stack Exchange API was throttled, so I used MathOverflow's web search.
Next I will connect the Lean wedge directly to the sign conclusion, audit
the proofs and rerun all checks.

## 00:56 UTC (Dec 20, 17:56 Denver)
The singularRestriction theorem now connects the path argument and
determinant test directly to the required three signs. The invertible
case is shorter after ordering the two quadratic monomials by Y-degree.
The determinant forces weight gain at the lower degree and total loss
at the higher one. This is also checked in Lean. The abandoned flux
exploration was removed and contributes no finite claim.

Final replay (command in README.md) succeeded. Both certificate files
regenerated exactly, all ten corruptions failed for the intended reasons,
Lean checked both files with the required axiom limits, and the proof
now has hand counts of both the rank filter and the 50 labelled survivors.
Checked internal links, file-size limit and Lean source restrictions.
PRIOR_WORK.md records the independent recheck and coverage limitations.
No unresolved mathematical case in the requested classification is known
to me. The proof bridges between the ODE and the formalized implications
are on paper. Outcome DONE.
