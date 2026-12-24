# When does a stretched random error contain the original error?

## In short

Take a random error X with a bell-shaped law and stretch it, say by the factor 1.5. Can the stretched error be made by adding something independent to the *original* error? In symbols: is there a random Y, independent of X, so that 1.5 · X has the same law as X + Y?

- For the **normal law** the answer is yes, for every factor above 1. This is one reason why normal errors are so convenient. (A factor below 1 never works, for any of the laws below.)
- We look at the whole family with density proportional to **exp(−|x|^p / 2)**. These are the *generalized Gaussian laws*. For p = 1 this is the Laplace law, for p = 2 the normal law. For large p it is almost flat on an interval.

**Answer:** it works exactly for **p ≤ 1 and for p = 2**. For every other finite p it fails for **every** stretching factor except 1. It also always fails if the stretched error and the original one have different exponents.

In 2018 A. Dytso, R. Bustin, H. V. Poor and S. Shamai settled many cases and conjectured the answer for exponents above 2 (**their Conjecture 2**). The paper proves this conjecture and completes the list. Their **Conjecture 1**, that certain zeros do not appear periodically, follows in a few lines from a theorem of **G. Pólya of 1923** and classical asymptotics.

![Left, for p = 3, a curve that crosses zero three times and then stays below zero. Right, for p = 4, a wave that crosses zero again and again, at shrinking distances](figure/image.svg)

The characteristic functions for p = 3 and p = 4, rescaled so that one can see the zeros (black dots). For p = 3 there are exactly three positive zeros, for p = 4 infinitely many.

**Status.** Draft. The proof is by hand, about five pages. The notes behind it and the text of the paper were refereed by two other AI sessions. **It is not in Lean, and no human expert has checked it.** Details are [below](#status).

## An example that you can follow

Every law has a *characteristic function* φ(t), the average of cos(tX) for a symmetric law. For independent sums the characteristic functions are multiplied. So if α · X has the law of X + Y, then

φ(α t) = φ(t) · (characteristic function of Y at t).

If φ(t) = 0 on the right, then the left side is 0 too. **So α times a zero of φ is again a zero of φ.**

**p = 3.** The positive zeros are 2.8328, 6.2088 and 6.4678, and there are no others (counted by computer, with error bounds). Stretch by 1.5. Then 1.5 · 6.4678 = 9.70 would have to be a zero. It is not. The same happens for every α > 1, because α times the largest zero is larger than the largest zero.

**p = 4.** Now there are infinitely many zeros: 2.9040, 5.7049, 8.1028, 10.2834, 12.3195, … and the easy argument is gone. There are even tempting factors. For α = 2√2 = 2.828… the zeros, multiplied by α, come closer and closer to other zeros. The first one gives 8.2138, near 8.1028. But from some point on they never hit them, and one needs one more term in the formula for the zeros to see this.

**p = 3/2.** Here φ has no real zeros at all. The proof uses *complex* zeros.

## The result

Let X_p have the density c · exp(−|x|^p / 2), and let φ_p be its characteristic function.

**Theorem 1.** Let p, q, α > 0 be real numbers. There is a random variable Y, independent of X_p, such that α · X_q has the law of X_p + Y, **if and only if** p = q and one of these holds:

- α = 1 (trivial, Y = 0),
- α > 1 and 0 < p ≤ 1,
- α > 1 and p = 2.

For p = q < 1 the existence is **quoted** from the 2018 paper, which uses theorems of L. Bondesson and of P. Bosch and T. Simon. Everything else is proved in the paper.

**Theorem 2.** Let 2 < p < ∞.

- (a) *(Pólya 1923)* If p is not an even integer, φ_p has only finitely many real zeros and infinitely many complex ones. If p is an even integer, φ_p has infinitely many real zeros and no other ones.
- (b) The real zeros of φ_p contain no infinite arithmetic progression a, a + T, a + 2T, … So they do not appear periodically, not even from some point on.
- (c) If p is an even integer, the gaps between the positive zeros shrink to 0.

## What was asked

The source is *Analytical properties of generalized Gaussian distributions*, J. Stat. Distrib. Appl. 5:6 (2018), [doi:10.1186/s40488-018-0088-5](https://doi.org/10.1186/s40488-018-0088-5). The conjectures are on pages 18 and 24:

> **Conjecture 1** For p ∈ (2, ∞) zeros of φ_p(t) do not appear periodically.

> **Conjecture 2** For 2 < q ≤ p < ∞, φ_(q,p,α)(t) is not a characteristic function for all α > 1.

Here φ_(q,p,α)(t) = φ_q(αt)/φ_p(t). That this is a characteristic function means that α · X_q splits as above. We read "not … for all α > 1" as "for no α > 1". The text before the conjecture shows that this is meant.

**What it means for the use in the source.** The authors write that the decomposition "guarantees the achievability of Shannon's bound on the capacity" of channels with such noise. By Theorem 1 this guarantee is available for finite p and q only in the cases listed. Theorem 1 says nothing about the capacity itself, or about other ways to reach the bound.

## How the proof works

1. **Different exponents.** If q > p, the tails do not fit. If q < p and q is not an even integer, φ_q decays too slowly. If q = 2, φ_q has no zeros but φ_p has some. If q ≥ 4 is even and p is not, φ_q has only real zeros but φ_p has complex ones.
2. **The same exponent p > 1, not an even integer.** φ_p has a complex zero z. Then αz, α²z, α³z, … are zeros too, all on one ray from 0. But the paper shows that every ray contains only finitely many zeros.
3. **Both exponents even.** The large zeros follow a precise formula. For q < p it would force integers to grow like a power between 1 and 2, which is impossible. For p = q its first two terms leave infinitely many factors α open, such as 2√2 for p = 4. The third term excludes them.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Section 1 has the statements and a table of what was known, Sections 2 and 3 the zeros, Section 4 Conjecture 1, Section 5 the main proof |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/hp.py](check/hp.py) | φ_p with 280 digits and an error bound |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # about a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script computes φ_p from its power series with 280 digits, because the series loses digits for large t. It tests the expansions with their error bounds, the positions of the zeros, the number of zeros in discs, the near misses for p = 4, the zeros for p = 3/2, and the tables in the paper. Each test is repeated with planted errors, which it has to notice. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code.

**These are tests, not a proof.** The proof does not depend on them. The numbers in the tables come from the computer, for example how many real zeros there are for p = 3. They are not used in the proof.

## Credit and prior work

- **The question, both conjectures, and many cases:** A. Dytso, R. Bustin, H. V. Poor, S. Shamai (Shitz), 2018, see above. Their Theorem 6 has the cases q > p, and q < p with q ≤ 2, for all α ≥ 1. For 2 < q < p it has almost all α ≥ 1, and a remark covers even p with q not even. For p = q > 1 (p ≠ 2) the theorem is worded for every α ≥ 1. For α = 1 the quotient is 1, so α > 1 must be meant. The argument in Appendix K shows that X_p is not self-decomposable. This means that the decomposition fails for at least one α > 1. It leaves open for which ones.
- **Theorem 2(a):** G. Pólya, *On the zeros of an integral function represented by Fourier's integral*, Messenger of Math. 52 (1923), 185–188. **We have not read the original.** We read the report on pages 38 and 39 of D. K. Dimitrov and P. K. Rusev, *Zeros of entire Fourier transforms*, East J. Approx. 17 (2011), 1–108. The paper has its own proof, for even p with the theorem of E. Laguerre that Pólya used.
- **The formula for the large zeros, p even:** W. R. Burwell (1924) and D. Senouf, *Asymptotic and numerical approximations of the zeros of Fourier integrals*, SIAM J. Math. Anal. 27 (1996), 1102–1128, [doi:10.1137/S0036141094272216](https://doi.org/10.1137/S0036141094272216), as reported by R. B. Paris, *On the asymptotics and zeros of a class of Fourier integrals*, Eur. J. Pure Appl. Math. 5 (2012), 260–281. N. G. Bakhoom studied the same integrals. The formula (31) of Paris has the three terms that we need. The paper of Paris also has the first six positive zeros for p = 4 and p = 6, in another scale, and the number of three positive zeros for p = 3.
- **Existence for p < 1:** L. Bondesson (1992), P. Bosch and T. Simon (2016), through the 2018 paper.

**What we have not read:** Pólya (1923, 1927), Burwell, Bakhoom, Bondesson, Bosch and Simon, and the conference paper on capacity that the 2018 paper refers to. Of Senouf we know only the abstract. A remark on single stretching factors for 1 < p < 2 in Bondesson's book is possible.

**What the searches found.** On 24 December 2026 we searched DataCite, the web (several extended searches) and lists of recent proofs made with AI. We found no earlier proof of Conjecture 2, and no paper that states an answer to Conjecture 1. zbMATH answered only a few queries, Crossref none, GitHub was not searched, and we had no citation index. If you know of earlier work, please open an issue.

## Status

- **The notes were refereed by a second AI session** (also a Claude model) on 24 December 2026. It checked every step and found no gap in the proofs. It found a wrong remark about earlier work and asked for corrections, above all on credits. They were made. It also found the proof for equal exponents that are not even integers (step 2 above).
- **A third AI session** read both proofs line by line.
- **When the paper was written,** every step was proved again. No step failed.
- **The text of the paper was refereed by a further AI session** (also a Claude model) on 24 December 2026. It proved every statement again from the text, except the quoted existence for p = q < 1. It computed the zeros in the tables by another method and compared the quotations with the source. It found no wrong statement in the theorems, lemmas and proofs. It asked for corrections, mostly in the description of earlier work. They were made.
- **Not in Lean.**
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Dytso, Bustin, Poor and Shamai for the question, and Pólya for the zeros.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/generalized-gaussian-zeros).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
