# What Lean proves

Run `bash lean/check.sh` from the page folder. The wrapper uses a local Lean toolchain (tested with 4.33.1) and the compiled Mathlib packages of the formal-conjectures checkout (environment variable FC). It builds nothing in that checkout. There is no finite search in Lean. The kernel checks the real-number proofs, and the seven axiom reports should list only propext, Classical.choice and Quot.sound.

| Definition or theorem in namespace Enzyme | Mathematical meaning |
|---|---|
| Vec | A column of five real quantities indexed by the transient states in §1 of the proof. Absorption has remaining time zero. |
| M | Action of the negative transient generator of §3. For example the A row is the sum of the switching difference A minus B and x times the capture difference A minus U. U and W retain the product exit terms. |
| Moments | The two backward equations for first and second raw moments. These specify solutions without division or implicit assumptions about invertibility. |
| first, second, solution | Explicit vectors of §3 and verification for every positive real x. |
| injective, unique | Equality of images under M forces equality of vectors. It follows that every solution of Moments has the asserted values. |
| randomness, scaled | The squared coefficient of variation from A and identity (2) for the graph. |
| curve, eliminate, family | Equation (2) for the two switching rates and two variances. The four hypotheses on moments are the two free rows for each moment after substituting the branch means 1 and raw second moments $`1+v`$ and $`1+w`$. The algebra even allows arbitrary real v and w. |
| Quadratic, criterion | A single triple of real coefficients must work on all positive reals. After clearing the denominator, the residual cubic vanishes identically by interpolation at $`1,2,3,4`$. Evaluation of this polynomial at minus the sum of switching rates gives equality of variances. No negative concentration is used in the hypothesis. |
| counterexample | Existence for every positive x, the mean for all solutions and impossibility of any fixed quadratic for the scaled noise. This rules out the larger class containing every Eq. 23 numerator. |

The formalization starts at the backward equations. The probabilistic construction, the derivation of those equations, the translation from the review, the derivative calculation and the general finite-chain criterion are proved or explained in the paper. The independent Python checker also verifies the derivative and four-point data. Neither the formalization nor the mathematical conclusion depends on the literature search.

## Parallel-pathway supplement

In namespace Enzyme.Parallel, Rows records the two free components of each of the two moment equations for twice the negative generator in the Kumar, Maity and Dua calculation in [parallel.md](../parallel.md). Substitution of the two bound means $`(1,2)`$ and raw second moments $`(2,8)`$ explains the constants on the right. The definitions mA, mB, uA and uB are the four printed free components. Theorems rows and unique prove these are exactly the solutions on positive concentrations. Theorem obstruction refutes the quadratic fit at concentrations 1 through 4 by exact arithmetic on the raw-moment formulas. The paper and Python also give a polynomial divisibility proof. The identification with the published transient system and the choice of a regenerative continuation are outside Lean.

Lean does not cover the Kou substitution, the pooled example or any [further results](../further-results.md).
