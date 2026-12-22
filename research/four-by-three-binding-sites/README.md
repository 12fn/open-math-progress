# How many decoupled molecules share a binding polynomial: four and three sites

> **Checking status (22 December 2026):** AI-generated, read by one AI referee, no human review. This is a computer-assisted proof. It was written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the mathematics and asked for corrections to credit and wording. They have been applied since, and the referee has not read the corrected text. The referee also wrote a second proof of the lower bound, which nobody else has reviewed. Lean checks only part of the algebra. Not yet re-checked on our other machine.

**A generic complex binding polynomial for a molecule with four sites of one type and three of another belongs to exactly 162,432 decoupled molecules, up to relabeling the sites.** Ren, Martini and Torres conjectured this number in 2017. We prove it.

**This is a count over the complex numbers, for generic coefficients. It says nothing about how many of these molecules have real positive constants, as actual molecules do.**

**Links:** [proof](proof.md) · [second proof of the lower bound](second-proof.md) · [larger numbers of sites](larger-sizes.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean checks](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Many proteins work by catching small particles, called *ligands*. Hemoglobin catches oxygen, for example. The places where a ligand can attach are the *binding sites*. Some molecules have sites for two different kinds of ligand, such as four sites for one kind and three for another.

In an experiment one often measures only *how many* ligands are attached on average, not *which* sites are occupied. This information is contained in the *binding polynomial*. Its coefficients say how strongly the molecule favors having one ligand attached, two ligands, and so on. With two kinds of ligand there is one coefficient for each pair of numbers.

Can we work backwards, from the polynomial to the individual sites? With one kind of ligand there is a neat answer. Suppose a molecule has two sites and the polynomial is

```math
1+5x+6x^2=(1+2x)(1+3x).
```

The same polynomial belongs to a molecule whose two sites ignore each other, with binding constants 2 and 3. A molecule whose sites of the same kind do not influence each other is called *decoupled*. With one kind of ligand there is exactly one decoupled molecule for each polynomial, up to the names of the sites. It can be an imaginary one. The polynomial $`1+2x+2x^2`$ gives the constants $`1+i`$ and $`1-i`$, which are complex numbers and not the constants of any actual molecule.

With two kinds of ligand, a site of the first kind may still influence a site of the second kind in a decoupled molecule. Then several decoupled molecules can have the same polynomial. How many? For four and three sites the answer is 162,432 for almost every choice of the coefficients, if complex constants are allowed.

## Exact statement

A decoupled molecule with four and three sites is given by nonzero complex numbers $`g_1,\dots,g_4`$ and $`h_1,h_2,h_3`$ for the single sites and $`w_{ij}`$ for the twelve pairs of sites of different kinds. Its binding polynomial is $`\sum A_{ab}X^aY^b`$ with

```math
A_{ab}=\sum_{|I|=a,\ |J|=b}\ \prod_{i\in I}g_i\ \prod_{j\in J}h_j\prod_{i\in I,\,j\in J}w_{ij},
```

where $`I`$ and $`J`$ run over sets of sites of the first and second kind. So $`A_{00}=1`$. There are 19 further coefficients and 19 unknowns.

**Theorem.** For all choices of the 19 coefficients outside the zero set of some nonzero polynomial, there are exactly 162,432 decoupled molecules with this binding polynomial, up to permuting the sites of each kind.

Fixing one ordering of the single-site constants gives that many complex solutions, all with nonzero coordinates and each of multiplicity one. Counting all orderings gives $`144\cdot162432=23390208`$ labeled solutions.

The source is Ren, Martini and Torres, [*Decoupled molecules with binding polynomials of bidegree (n, 2)*](https://doi.org/10.1007/s00285-018-1295-x), *Journal of Mathematical Biology* 78 (2019), also [arXiv:1711.06865](https://arxiv.org/abs/1711.06865). Question 6.1 says:

> The smallest interesting example is the case (4, 3) for which we conjecture that the number equals 162432.

This settles the conjecture for (4,3). The [companion page](../binding-polynomials-every-size/README.md) gives a separate proof for every $`(n,3)`$ and shows that mixed volume overcounts whenever both sizes are multiples of five at least 240. The general counting question remains open.

## Why it works

**Split into 144 cases.** Look at the coefficients in which all sites of one kind are occupied. They determine the products of the interactions $`w_{ij}`$ along each row and each column, up to order. There are $`4!\cdot3!=144`$ ways to match these products to the sites. In each case six unknowns and six equations remain.

**An upper bound.** A theorem of Bernstein bounds the number of solutions by a volume computed from the exponents in the equations, the *mixed volume*. For the six equations it is 1128, and $`144\cdot1128=162432`$.

**The bound is reached.** Solutions could be missing, because the coefficients of the six equations are not independent of each other. Bernstein's theorem says when none is missing: certain smaller systems, one for each face of a six-dimensional polytope, must have no solutions. Up to symmetry only five types of face need work, and for each one an exact determinant shows that there is no solution.

**A second way to reach it.** The referee's [second proof](second-proof.md) lists 1128 different solutions of one case modulo a prime number and lifts them to complex solutions. It does not look at faces.

## Credit and related results

Ren, Martini and Torres computed the mixed volume 162,432, found 156,966 solutions numerically and conjectured the exact count. They gave the count for $`n`$ and 2 sites in Theorem 4.4 and confirmed the one for 3 and 3 sites with a Gröbner basis. The four-by-three result uses neither that theorem nor the numerical computation.

The authors explained in Section 5.2 how Newton nondegeneracy would give equality and why checking it for four and three sites presented a difficulty. Matching edge products up to permutation goes back to [Martini, Schlather and Ullmann](https://doi.org/10.1007/s10910-012-0108-5) and to Martini's dissertation. Here fixing row and column products reduces twelve unknowns to six, making the face check feasible. See [prior work](PRIOR_WORK.md).

**One entry in Figure 8.** For six and three sites the printed mixed volume is 1,349,713,408. The [general formula](../binding-polynomials-every-size/proof.md) gives 5,682,700,800 for both the generic count and the mixed volume, agreeing with the referee's gfan calculation in [larger-sizes.md](larger-sizes.md). The cause of the difference is unknown. The paper's theorems do not use the entry.

## Checking it

From this folder, run `bash verify.sh`. It takes less than a minute and writes nothing into the folder. The Python programs need Python 3.10 or newer and only the standard library. The Lean step needs `lean` on the `PATH` and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 check.py` | The first proof, in exact arithmetic: the list of 1,218 facets is complete, the mixed volume is 1128, and the systems on all faces have no solutions. |
| `python3 mutation_test.py` | That `check.py` rejects seven damaged certificates. |
| `python3 make_certificate.py FILE` | Searches for the facets again and writes the certificate to `FILE`. |
| `python3 verify_fiber.py` | The second proof: 1128 different nondegenerate solutions modulo a prime. |
| `python3 verify_fiber.py certificates/fiber_certificate_33.json` | The same for three and three sites, with 54 solutions. |
| `python3 check_table.py` | The divisions for Figure 8. |
| `bash lean/check.sh` | Compiles both Lean files, prints the axioms used and tests that two damaged files are rejected. |
| `bash verify.sh` | All of the above. It also compares the new certificate with the published one. |

The search and `check.py` use the same sample point and file format, so they are not independent designs. The checker does not trust the search. The second proof shares no code with either.

The referee's programs in `audit-opus/` are not part of `verify.sh`. The output of each is in the `.out` file of the same name.

* `geometry_audit.py` recomputes the polytope with numpy and scipy. Given a file name, it also writes a Singular script that tests the face systems. The last two lines of its output come from Singular.
* `gb_degree.py` writes the equations for Singular and msolve, and `make_fiber_certificate.py` turns msolve's output into the certificate of the second proof.
* `mv_gfan.py` writes the input for gfan's mixed volume.
* `plant_errors.py DIR` damages the certificates in 27 ways, using the folder `DIR` for temporary files. Three of the changes are harmless and must be accepted.

## Limits

* **Complex numbers only.** The theorem counts complex solutions. It gives no number, and no bound better than 162,432, for real positive molecules. The authors ask about these separately (Question 6.2).
* **Generic coefficients only.** Special polynomials may have a different number of decoupled molecules. For one given polynomial, such as one from a measurement, the theorem does not tell whether it is special.
* **It counts and does not construct.** There is no practical method here for finding the molecules of a given polynomial.
* **Lean covers little.** It checks two algebraic lemmas, 285 small determinants and the five large ones. The polytope, the mixed volume, Bernstein's theorem and the count itself are not formalized. The link between the Lean statements and the proof is on paper. See [lean/faithfulness.md](lean/faithfulness.md).
* **The proof uses published theorems**, above all Bernstein's. For the isolation and face criteria see Theorems A and B(a) in the [1975 original](https://www.mathnet.ru/eng/faa2258), as checked in the [companion report](../binding-polynomials-every-size/audit/AUDIT-n-by-three.md).
