# Scope of the Lean checks

**Lean checks component statements only. It is neither a formal disproof of the printed equalities nor a formal proof of the inequalities.** There is no construction of the mating model in Lean. The bound assumed for the first step and the two-locus coefficients are not derived from the model, and the five files are not linked to each other. Nothing of [two-loci.md](../two-loci.md) or [genotypes-two-loci.md](../genotypes-two-loci.md) is in Lean.

We used Lean 4.33.1 with a built Mathlib from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures). Run `bash lean/check.sh` from the main folder. The variable `FC` names the place of the formal-conjectures checkout, by default `~/lean/formal-conjectures`. The script compiles the five files and compares the axioms they print. Section numbers refer to [proof.md](../proof.md), except in the last two sections.

These are component proofs. The connection between the paper's random process and the Lean inputs is described below and proved on paper in [proof.md](../proof.md). There is no end-to-end formal construction of a stationary Wright–Fisher population.

## Counts

`Counts.lean` checks the positive rows of Section 3 of the proof in their first-locus weighted form. Under unconstrained mating, fix the successful first-locus transmission to the first slot by independently permuting slots. The first names are then 0,0 for h. For g they are 0,i,0,i with i equal to 0 or 1 and with the distinct case counted twice for the two possible relative orders. Each spare slot can use any old name or the next unused name, which is precisely what `more` and `nextK` encode. The functions `h` and `g` enumerate the four and sixteen bit strings. `good` implements the union of the straight and crossed pairings in §5.2, including an intersection only once. The histogram keys are (number of names, number of successful words). The equalities scale the histograms by 4 or 16 and the table by c, avoiding any integer division. `monogamy` checks the three canonical positive cases of M, whose completeness follows from disjointness on paper. These finite checks use kernel reduction. Symmetry under slot permutations, completeness of canonical naming, and the falling-factorial weighting are paper arguments.

## Limits

In `Limits.lean`, `Step` describes events conditional on no sampled-copy mutation. Use I equal to locus × position within one group, J equal to locus × parental gamete label, and Ω the possible transmissions and parental states. The map `allowed` accepts exactly permutations preserving the locus. The type of an allele can include the locus in its natural-number code. The fields `left` and `right` select parental copies. `old` means no mutation when that parental copy was formed. A shared type on distinct copies forces both to be old, and any fixed distinct pair is old with probability at most q², the fields `fresh` and `cost`. The events `immediate` and `observed` are label and allele match respectively. Their probability parameters A and R are the immediate coefficient and the observed probability divided by the probability of no mutation. These identifications, independence, and the coefficient values are justified in Sections 1–4 of the proof.

`reduce` and `modelBound` prove a finite union bound from that interface. They use the looser list of all ordered parental copy pairs, giving a valid finite constant for each fixed N. The paper uses just the possible cross-group comparisons. `squeeze` and `ratio` then give a left-sided real limit from the resulting bounds. `h_limit` and `g_limit` take such bounds as hypotheses for two loci. They use d = 2N, s = 4 or 8, and the first-step coefficients of Section 4. `kernel_eq` expands the unordered genotype calculation. `witnesses` checks both exact fractions. The Lean proofs do not derive the distribution of the two-locus transmission kernel from a random-bit model.

## All lengths

In `Moments.lean`, t = L−1 and d = 2N. H and G are the U sums H_t and G_t of Sections 7 and 8, obtained by multiplying each positive row by c/4 or c/16, then by the falling factorial and c^t. HM and GM give the M moments scaled by H at t=0 and G at t=0, respectively. Thus HM/H and GM/G are exactly (3). The transcription from the rows and this normalization are checked by the paper derivation. The Lean algebra starts with these explicit expressions. `one` verifies equality of numerators and denominators at one locus. The strict comparisons hold even for real d in the indicated ranges. The formal proof of `g_lower` groups terms at fixed k and bounds powers with base at least 2 from below. This replaces the spare-slot argument in Section 5. Sections 6–8 use paper proofs, with the extra finite sign calculations checked in Python.

## The haplotype bound at every mutation rate

[all-rates/Algebra.lean](all-rates/Algebra.lean) goes with the proof in [all-rates.md](../all-rates.md). Equation and section numbers refer to that page.

* `quadratic` proves (8) by induction. The constant term is $`x^n`$, the linear coefficient is $`nx^{n-1}`$, and the quadratic coefficient is the remaining value at $`z=1`$. This equals $`Q_n`$ by the binomial theorem.
* `moment_bound` takes a finite system with one distinguished index for the empty graph. Use $`v=m`$, $`b`$ as in §6, $`s_i=r^{k_i}`$ for a row $`i`$ of order $`k_i`$, and $`R`$ from (10) after dropping the zero moment of a single edge. The conclusion bounds the absolute value of $`m_i`$ by $`r^{k_i}b_i`$. The hypothesis on the row sums is (11). **Python checks it, with the certificate. The matrix is not imported into Lean.**
* `sums` compares the two sums of (6) and (9) for every $`L\ge2`$.
* `finish` applies this to the two sides of (3), with the estimates of §§3–4 as hypotheses. It needs $`N\ge2`$. The case $`N=1`$ is the short separate argument in §1.

## Low mutation rates

[all-rates/Scaling.lean](all-rates/Scaling.lean) goes with [fixed-theta.md](../fixed-theta.md).

* `drift` turns the two conditional bounds into the decrease of the potential.
* `cumulative` sums the resulting inequalities up to any finite time.
* `initial` checks the factor in $`\epsilon`$, `discount` the step that uses Bernoulli's inequality, and `ratio` the last step to the quotient.

These proofs check algebra and inequalities under the stated hypotheses. They do not formalize the probability spaces, the derivation of the equations from the sampling rules, or the construction of the coupling.

All printed dependencies are empty or contained in propext, Classical.choice and Quot.sound.
