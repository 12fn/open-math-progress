# Checkpoint — DONE

First session, 20 December 2026 in America/Denver. There was no previous checkpoint. The requested all-$`n`$ result has been obtained, checked and recorded well before the time limit. [README.md](README.md) gives the statement and file map. [ESCALATION.md](ESCALATION.md) records the success decision.

## State

* The limited [prior-work screen](PRIOR_WORK.md) came first. It recovered all seven OpenAlex citing titles and found no exact generic signed degree. Existing finiteness results are acknowledged. No claim of priority is made.
* [proof.md](proof.md) establishes the degree with multiplicity throughout (2), generic simplicity and the separate correction for a center at the origin. [continuation.md](continuation.md) supplies a second all-size proof of the generic result. Neither uses the experimental values as a premise.
* [CONJECTURES.md](CONJECTURES.md) separates theorems and counterexamples from the real conjecture. [checks/README.md](checks/README.md) and [lean/README.md](lean/README.md) describe the computational trust boundary.
* The final clean verification command was `FC="$HOME/lean/formal-conjectures" ./verify.sh` (the same FC path is the default). Both Python checks passed. The six saturated lengths were $6,38,164,20,128,116$. Cubic norms verified the three determinants and four deliberately changed certificates were rejected. Lean 4.33.1 checked all ten reported declarations using only subsets of `propext`, `Classical.choice` and `Quot.sound`. No build products are needed. Heavy verification ran in the requested 8G scope on CPUs 0–3.

## Key decisions and failed approaches

1. Independent coefficients in the supplied calculation can separate directions at infinity. Physical distance quadrics share the two isotropic directions, so that independent-coefficient count cannot simply be specialized. The two projective curves separate the square roots instead. Both force sections feature the same $T^3S^3$.
2. A separate finiteness input proved unnecessary. All possible boundary intersections are isolated when (2) holds, ruling out a projective component in the remaining affine chart. For a central source the coefficient used to get $(q,t^3)$ loses its unit residue. Using a different, noncentral branch fiber proves properness there. Factoring the local difference gives lengths $12+e_P$, sometimes strictly larger than twelve.
3. The first version of the Cartesian saturation test assumed the factors $y$ and $L$ in the second force gave disjoint solution sets. The exceptional example with masses $(2,1,2)$ failed the gcd test at $x=2$. The corrected argument proves that multiplication by $y$ is injective modulo the first force and uses a short exact sequence. It counts scheme lengths correctly even at overlap. The gcd degrees remain as diagnostics.
4. Lean checks local dimensions on the actual product-and-sum equations, the square-root algebra rank and the numerical identities. Smoothness and chart identifications, the global geometry, deformation argument and exceptional-source calculation remain on paper.

## Next steps and assessment

The target is complete for every positive integer. No further search or additional finite cases are required for this task. If a future session is devoted to review, rerun `./verify.sh`, check (5)–(6) against the local chart hypotheses in `lean/Charts.lean`, and compare the independent scaling argument with §4. Full formalization of the projective geometry would be a separate substantial project. A bound linear in $n$ for the real maximum is outside the target and is not close to following from this degree.
