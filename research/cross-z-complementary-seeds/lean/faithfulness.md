# Mapping the Lean statements to the paper

The reference is the [v2 PDF](https://arxiv.org/pdf/2109.04934v2), pp. 3–5 and 11. The source theorem for the eight requested cells is **Seeds.targets** in [Spectrum.lean](Spectrum.lean). Its parameter is $n=M/2$. It rules out arbitrary binary blocks in that order.

| Reference | Lean object | Interpretation |
|---|---|---|
| Binary convention, p. 3 | Word, Signs | Natural indices start at zero. The integer condition $x_i^2=1$ gives exactly the two signs. A finite word extends by $+1$ outside its interval. No correlation uses an out-of-range entry. |
| Definition 1 | corr, ac | At lag $k\ge0$ the indices run from 0 to $L-k-1$. Truncated natural subtraction gives the empty sum when $k\ge L$. Negative lags interchange the words by the second line of Definition 1. |
| Definition 3 | CZCP | Both sums are unchanged when the lag changes sign. Checking positive magnitudes suffices. C1 includes both endpoints of each interval, C2 the tail interval alone. Parameters used here satisfy $M=2n$, $Z=n-1$, $n\ge3$. |
| Display on p. 11 | join, negWord, Seed | Join at cut $n-1$, so index $n-2$ is still shared and index $n-1$ is already negated. The correlation length $2n$ leaves exactly $n+1$ entries in the second block. Both blocks have Signs, which implies binary entries of the concatenations. |
| Existence | HasSeed | Existential quantification over the two blocks. Any displayed pair determines the two blocks of its first word. Conversely the two joins realize exactly the display. |
| Optimality and Golay exclusion | Handled in [proof.md](../proof.md) | These restrictions are dropped in the Lean nonexistence theorem. Even without them no such pair exists at the targets. On the positive side the formal theorem asserts width $n-1$ in the sense of Definition 3. The paper proof removes Golay numbers and rules out width $n$ at the six remaining lengths. |

## Proof structure

* [Seeds.lean](Seeds.lean) proves reduction from Seed to Blocks in both directions, the mirror laws, the theorem no_odd_seed for $n\ge5$ odd, and even_search. The signs of the mirrored products follow from products over all lag terms. The odd proof uses equality of low coefficients of the two squares and comparison at two reflected interior indices.
* [Linear.lean](Linear.lean) deduces the normalized half-rows and their parity equations from an assumed seed. It uses separate signs for both index parities in each block, which preserve all the even lags and mirror constraints used in the deduction. The last coordinate is a constant minus sign. The theorem finite_check turns two Boolean certificates into an exclusion.
* [Table.lean](Table.lean) proves fits_sound, bad_false and refute. An equation mask acts by taking a product of signs. Exclusive OR of masks multiplies their values. Selected coordinates give simultaneous truth tables and every hypothetical seed occurs in a bit position. At such a position the negative count in each row has to equal half its length, so the three low bits must agree. The veto test proves the union of the rejected positions is the full table. See [proof.md §4](../proof.md) for the precise arithmetic.
* Each M file provides the selected coordinates and a recipe per variable. The kernel recomputes both the linear identities and the veto using **decide +kernel**. The Python Gaussian eliminator only proposes data. No independence or rank claim about the selected columns is assumed. The largest truth table has $2^{23}$ positions at $M=100$.
* [Spectrum.lean](Spectrum.lean) uses sign bits with the first sign in the least significant bit to check witnesses. It combines the exclusions and the witnesses into targets and spectrum100. The latter theorem covers $3\le n\le50$, including Golay lengths.

## Reproduction and limits

From the workspace root run the following with the prebuilt Mathlib packages in the specified checkout.

~~~bash
FC=~/lean/formal-conjectures ./scope lean/check.sh
~~~

The script builds every local module in dependency order with Lean 4.33.1. It prints the axiom lists. The only entries observed for targets, spectrum100, even_search and no_odd_seed were propext, Classical.choice and Quot.sound. The formalization does not depend on either C++ program or a persistent table of evaluated results. The extension at multiples of four through 164, the counts of normalized words, the general central-magnitude equivalence and the argument about maximality are outside this Lean development.
