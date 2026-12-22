SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since, and the referee has not read the corrected text. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *Notes in square brackets were added for publication. `EXTENSION.md` is now split into [second-proof.md](../second-proof.md) (part A) and [larger-sizes.md](../larger-sizes.md) (part B). `mutate.py` is now `mutation_test.py`, `search.py` is now `make_certificate.py`, and `rerun.sh` is now `verify.sh`. The certificates are in `certificates/`, and `verify_fiber.py` is in the main folder.*

The theorem is correct: 162,432 = 4!·3!·1128. I found no mathematical gap. A second route that shares no code or argument with the certificate gives the same lower bound (EXTENSION.md, part A). The fixes concern credit, wording and one missing sentence on zero coordinates.

## Required fixes

**1. State that no non-torus solution is lost.** The paper's Theorem 1.1 speaks of "complex solutions" and Definition 2.4 requires nonzero entries. The proof counts torus solutions and never says these agree. In proof.md, after the paragraph beginning "Every solution determines its assignment uniquely", add:

> Allowing zero coordinates adds nothing. We have $`A_{40}=\prod_i g_i`$, $`A_{03}=\prod_j h_j`$ and $`A_{43}=\prod_i g_i\prod_j h_j\prod_{i,j}w_{ij}`$. These are nonzero for generic coefficients, so every complex solution of the coefficient equations already lies in the torus. This matches Definition 2.4 of the paper, where all energies are nonzero.

In RESULT.md, replace "Fixing one ordering of the single-site constants gives that many torus solutions, each of multiplicity one." with:

> Fixing one ordering of the single-site constants gives that many complex solutions, all with nonzero coordinates and each of multiplicity one. Counting all orderings gives $`144\cdot162432=23390208`$ labeled solutions.

**2. Credit the route to the authors.** Section 5.2 of the paper says that Newton-nondegeneracy criteria would guarantee equality, and that they "were infeasible to verify for the cases of interest such as (4, 3)". This work carries out that check. No file says so. Section 5.3 also settles (3,3) by a Gröbner basis. In RESULT.md, replace "The authors already gave the mixed-volume prediction and reported 156,966 numerical roots. The new step is proving that the special coefficient relations permit the full count." with:

> The authors computed the mixed volume 162,432, found 156,966 roots numerically, proved the $`(n,2)`$ case and confirmed $`(3,3)`$ with a Gröbner basis. They also noted (§5.2) that a Newton-nondegeneracy criterion would give equality, but that it was infeasible to verify for $`(4,3)`$. The new step is that verification, made feasible by fixing the margins of the interaction matrix, which reduces twelve variables to six.

In PRIOR_WORK.md, say the same. [The report gives replacement text here, on sections 5.2 and 5.3 of the paper. Applied in PRIOR_WORK.md.]

**3. Remove internal words.** [The report lists three phrases that refer to working files and gives plainer replacements. It also asks that working notes be left out of any public copy. Both done.]

## What I checked

**Source.** I read arXiv v1 and the journal text (PMC6510845, via the NCBI text service). The question, the figure 162432 and the 156,966 roots are the same in both. Decoupled means that interactions inside a type equal 1 and all energies are nonzero. Section 5.1 fixes the binding energies to remove the $`S_{n_1}\times S_{n_2}`$ action, exactly as here. The proof is right that equation (1) has misprints: the sums must include empty subsets, and the interaction runs over $`T_i\in I`$, $`S_j\in J`$. The example in §5.1 confirms this reading.

**Proof, line by line.**

* *144 assignments.* The three edges other than the constant-term corner fix $`u_i=g_ir_i`$ and $`v_j=h_jc_j`$ as unordered roots. The shared corner is equivalent to $`\prod r=\prod c`$ and holds for every ordering, so all 144 are allowed. They are disjoint because $`u`$ and $`v`$ are read off the solution.
* *Six equations.* The chart, the zero-sum relation, the complement pairing and all supports are correct. Points within a support are distinct, so no coefficients combine.
* *Bernstein.* The theorem is applied to the constrained family with the boundary condition checked, as it must be. Targets sit at an interior point and never enter a face system.
* *Small components.* Two paired equations with at most two terms and independent coefficient columns force a monomial to vanish. Correct.
* *Specialization.* Emptiness at one parameter value would not prove generic emptiness, because roots can escape to infinity. The proof avoids this. It derives a nonvanishing determinant over the function field and uses the sample only to show the determinant is not identically zero.
* *Symmetry.* Permuting $`g,h,w`$ and returning to the chart is a translation times a lattice automorphism, so the opens transfer. Correct.
* *Volume recursion, ridge criterion, simplicity and descent.* All correct. Dimensions are 19 and 19, and the translated opens handle all assignments at once.

**My own computations** (programs here; none imports the author's code).

| Check | Method | Result |
|---|---|---|
| Mixed volume | inclusion–exclusion over qhull volumes | 1128 |
| Mixed volume | gfan, reduced system | 1128 |
| Mixed volume | gfan, original 12-variable system | 162432 |
| Facets of $`P+N+Q`$ | qhull, then exact integer check | 1218, same set as the certificate |
| Whole face lattice | intersection closure | f-vector 936, 5868, 13746, 14856, 7260, 1218; Euler relation holds |
| Faces with at least three terms everywhere | same | 192, same set as the certificate |
| Face systems without torus roots | Gröbner basis at a random point modulo a 30-bit prime, no use of symmetry | 1314 of 1314 (the 192 and all facets); positive control has roots |
| 285 column minors | my own random point | none zero |
| Degree, one assignment of (4,3) | msolve, three random instances, two primes | 1128, 1128, 1128 |
| Same method on (2,2), (3,2), (4,2), (3,3) | Singular | 2, 6, 24, 54, matching 8, 72, 1152, 1944 |
| Original system for (2,2), (3,2), (3,3) | Singular, Singular, msolve | 8, 72, 1944 |

The face test at a random point is strong evidence, not proof, for the reason given above. The degree check does yield a proof of the lower bound; see EXTENSION.md.

**Tools.** The machine had only gcc, Python, numpy, scipy and sympy. I unpacked the Ubuntu packages of Singular 4.3.2, msolve 0.6.5 and gfan 0.6.2 into a scratch directory without installing them.

**Author's programs.** On a scratch copy, `rerun.sh` (which runs check.py, mutate.py and the Lean files) passed in 44 s, with output identical to verification.txt. I ran 23 of my own edits of the certificate (plant_errors.py). Every harmful edit, 20 in all, was rejected. The three harmless ones were accepted: doubling a normal, reordering facets, and negating a normal whose negative lies in the same orbit.

**Lean.** Obstruction.lean proves the three-term ratio lemma and the general statement that a nonsingular shifted matrix rules out a torus point. Cases.lean checks the 285 minors, the five sets of exponent identities and five nonzero integer determinants. Nothing in Lean covers the geometry, the volume, Bernstein's theorem, the link between the concrete lists and the abstract lemma, or the count. RESULT.md and faithfulness.md say this plainly, so the prose does not overclaim.

## Optional remarks

* The five face types are three up to one more symmetry. Setting $`g_i\mapsto g_i^{-1}`$, $`h_j\mapsto h_jc_j`$, $`w\mapsto w^{-1}`$ sends degree $`(a,b)`$ to $`(4-a,b)`$ up to a constant. It swaps rows 1 and 2 of the table, swaps rows 4 and 5, and fixes row 3.
* EXTENSION.md, part A, gives a second proof of the lower bound with a 12-second checker. Including it would raise confidence more than further Lean work on the determinants.
* check.py and search.py use the same sample point and the same row format. "Independent of the search" is fair for the code, but the two are not independent designs.
* The entry for (6,3) in the paper's Figure 8 cannot be right; see EXTENSION.md, part B.

## Not checked

* The publisher's PDF was blocked. I read the journal wording through NCBI's text version, which drops the table.
* Priority. The citation services were rate-limited and web search was unavailable to me, so I did not repeat the literature search beyond the two papers and the authors' MathRepo page, whose summary shows no proof for (4,3).
* I did not check Bernstein's paper against the quoted theorem number.
* I did not run a degree computation for (5,3) or (4,4).
