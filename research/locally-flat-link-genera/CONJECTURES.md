# Evidence beyond the proved statements

## Unproved here • Feller–Lewark Question A

For every oriented link \(L\subset S^3\) with a positive number of components, is
\[
                         g_{\mathbb Z}(L)=g_{\rm alg}(L)\ ?
\]
I favor equality. This is [Feller and Lewark's conjecture](https://arxiv.org/pdf/1611.02679v3#page=1). [Their later work](https://arxiv.org/abs/1905.08305) covers knots and [Feller, Park and Powell](https://arxiv.org/abs/2012.14367) cover boundary links. I found no general solution in the recheck. The direction still needed in general is the algebraic upper bound from a cyclic surface.

**Evidence.** Equality holds in every one of the 485 interval rows of the pinned 4,188-row workbook. The crossing numbers in the selection run from 6 to 11. The numbers of rows with 2, 3, 4, 5 components are 140, 200, 114, 31 respectively. The common genus runs through 0, 1, 2, 3, 4 with frequencies 28, 405, 39, 12, 1. All attain the bound on the given diagram surface. Even the two smooth annuli with an obstructed cyclic annulus have exact equality at one. There is also the infinite realization result in the proof, with nonzero linking numbers and arbitrary excess of cyclic over ordinary genus. The evidence is especially interesting because of these non-boundary examples. The finite sample is selected for ambiguous database entries and is not a random sample of links.

Run `bash verify.sh` for the deterministic checks and `bash search/rebuild.sh` for the optional witness search with its dependencies. The certificate rows in the chosen PD bases are small. For 109 empty blocks and 376 nonempty blocks the maximum absolute coefficients are distributed as follows.

| Maximum, empty taken as zero | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Number | 109 | 341 | 27 | 4 | 4 |

These are observed heights of the witnesses given here. We did not minimize them or infer a uniform bound. Nor do I infer from these diagrams that an arbitrary Seifert matrix realizes the link minimum without stabilization.

**Where the approaches stop.** The hyperplane and recursive searches construct integral blocks on a given matrix. Their coefficient limits and branch limits prevent a general nonexistence test. Integral Seifert reductions compare two presentations, but the comparison does not produce the optimal block from a four-dimensional surface. The signature, Gauss sum and local discriminant arguments operate on selected specializations and give lower bounds. They do not produce a matrix over the Laurent polynomial ring or a primitive integral subgroup with determinant identity at all parameters. The realization proof builds special surfaces with the desired blocks already present.

## No prediction for the two ordinary genera

For L11a192{0} and L11n118{1} the gap is between ordinary and cyclic genus. The prime exponents are even. The proof forces the rank-one forms [2] and [−8] for hypothetical annuli and does not exclude them. The searches for ribbon movies with restricted dual paths and Reidemeister budgets gave no certificate. Failure there has no implication for arbitrary locally flat embeddings. The tentative twisted-signature approach neither certified a violation of a genus bound nor justified ignoring the possible increase in order of an extending character. I see insufficient evidence for either endpoint. In particular, L10a69{1} and L10a79{0} rule out the tempting inference from the cyclic obstruction alone. The twelve remaining smooth intervals likewise have no claimed endpoint.
