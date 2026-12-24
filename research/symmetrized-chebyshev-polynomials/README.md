# When do symmetrized Chebyshev polynomials have only nonnegative coefficients?

**In short.** The Chebyshev polynomial T_n is the polynomial that turns cos α into cos nα. Put c times the mean of k cosines into it, or into its relative U_n, and write the result as a sum of waves. For which c are all weights of the waves nonnegative? I. Rivin studied this in a paper of 2005. A review of the paper reports the conjecture that c = O(k^ε) is enough for any ε. In words: c need not grow faster than a power of k, and the exponent ε of this power may be as small as we like. The exact answer is a square root:

- **First kind, T_n:** all weights are nonnegative for all n exactly if **c ≥ √k**.
- **Second kind, U_n:** for k ≥ 2 exactly if **c ≥ √(k/2)**. For k = 1 the bound is 1.
- So the conjecture, as the review reports it, is **false**: a power k^ε with ε < 1/2 is not enough, whatever constant stands before it. From ε = 1/2 on it is true.

**Status (24 December 2026).** Settled: the exact bounds are √k and √(k/2), and the conjecture, as the review reports it, is false for every ε < 1/2. The whole theorem is proved by hand in [PROOF.md](PROOF.md) (about three pages) and also in **Lean 4** ([lean/](lean/)). It was found by AI sessions. A further AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proof, compared the Lean statements with the paper, and confirmed the bounds with its own exact program for up to 5 variables. It corrected some statements of this page about the preprint and about the tests. No human expert has checked the proof. We know the journal version only from its review, so the exact words of the conjecture may differ. We found no earlier answer in the places searched, see [prior work](#prior-work).

## An example by hand

Take two variables and T_2(z) = 2z² − 1. With x = e^(iα) and y = e^(iβ) the cosines are (x + 1/x)/2 and (y + 1/y)/2. So c times their mean is

z = (c/4) (x + 1/x + y + 1/y).

Square the bracket. The products x · (1/x) and y · (1/y) appear twice each, so the constant term is 4. The other terms are x², 1/x², y², 1/y² and twice each of xy, x/y, y/x, 1/(xy). So

T_2(z) = (c²/8) (x² + 1/x² + y² + 1/y² + 2xy + 2x/y + 2y/x + 2/(xy)) + (c²/2 − 1).

Everything is nonnegative except perhaps the last number, c²/2 − 1. It is nonnegative exactly if c ≥ √2 = 1.414…. For c = 1.2, for example, it is −0.28.

With k variables the same step gives c²/k − 1, so c ≥ √k is necessary. For U_2(z) = 4z² − 1 it gives 2c²/k − 1. The theorem says that nothing worse happens later: for k ≥ 2 and c > 0, if the second polynomial has no negative coefficient, then no polynomial of the sequence has one.

| k | first kind: c ≥ √k | second kind |
|---|---|---|
| 1 | 1 | 1 |
| 2 | 1.4142 | 1 |
| 3 | 1.7321 | 1.2247 |
| 4 | 2 | 1.4142 |
| 10 | 3.1623 | 2.2361 |
| 100 | 10 | 7.0711 |

## What was asked

**Igor Rivin**, *Symmetrized Chebyshev polynomials*, Proceedings of the American Mathematical Society 133 (2005), 1299–1305, [doi:10.1090/S0002-9939-04-07664-6](https://doi.org/10.1090/S0002-9939-04-07664-6). The polynomials are

R_n(c; x₁, …, x_k) = T_n(c Σ(x_i + 1/x_i)/(2k)), S_n(c; x₁, …, x_k) = U_n(c Σ(x_i + 1/x_i)/(2k)).

They come from counting words in free groups. There the coefficients count something, so it is natural to ask when they are nonnegative. A note in the preprint of 2003 says that the results first appeared in a preprint of 1998, *Growth in free groups (and other stories)* ([arXiv:math/9911076](https://arxiv.org/abs/math/9911076)).

We could not read the journal version. The review by Anne Siegel (zbMATH 2140113) says:

> "The author proves that the coefficients of R_n(c, x₁, …, x_k) and S_n(c, x₁, …, x_k) are non-negative as soon as c ≥ k. In the univariate case (k = 1), the condition x ≥ 1 seems to be quite optimal. In the multivariate case, the author conjectures that it is enough to assume that c = O(k^ε) for any ε."

We read the conjecture in this way: for every ε > 0 there is a constant A such that c ≥ A k^ε is enough for all k. For ε ≥ 1/2 this is true with A = 1, and for ε < 1/2 it is false for every A. One can also read it as a statement about the smallest good c: it is O(k^ε) for every ε > 0. The answer is the same, because the smallest good c is √k or √(k/2).

The preprint of 2003 ([arXiv:math/0301241](https://arxiv.org/abs/math/0301241)) has a stronger statement: its Theorem 2.2 gives c > 1 for every number of variables. This is also Theorem 4.2 of the preprint of 1998. The same statement stands in a paper of the same author that appeared after the journal version (*Growth in free groups (and other stories) – twelve years later*, Illinois J. Math. 54 (2010), 327–370, [doi:10.1215/ijm/1299679752](https://doi.org/10.1215/ijm/1299679752)). It is Theorem 4.2 in the text that we read, version 1 of [arXiv:1106.5947](https://arxiv.org/abs/1106.5947). For one variable this is right for both kinds, and for two variables it is right for the second kind. In the other cases it needs a larger c, as the example above shows for the first kind and two variables. According to the review, the condition in the journal version is c ≥ k, which is always enough.

## The idea of the proof

Collect all polynomials in one series in t. Up to positive factors, the U_n are the coefficients of 1/(1 − S t + w t²), where S = Σ(x_i + 1/x_i) and w = (k/c)². A larger c means a smaller w. So the question is how large w may be.

1. **Pieces can be glued.** If w₁ works for one group of variables and w₂ for another group, then w₁ + w₂ works for both together. The proof takes two lines with geometric series. In group theory the same formula is known for free products.
2. **First kind.** One variable works with w = 1, because 1 − (x + 1/x) t + t² = (1 − xt)(1 − t/x). So k variables work with w = k, and that is c = √k.
3. **Second kind, two variables, w = 4.** The coefficients can be written down. They are squares of whole numbers times quotients of binomial coefficients.
4. **Second kind, three variables, w = 6.** This is the hard step. The third variable is split off with the help of a quadratic equation. The solution is a series in t with exactly one negative coefficient, −1. A step-by-step argument (an induction) shows that the other terms always make up for it.
5. Every k ≥ 2 is a sum of twos and threes.

## A remark on words in free groups

A word in r letters and their inverses is cyclically reduced if no letter stands next to its inverse, also around the end. The preprint counts such words of length n with given exponent sums: the numbers are the coefficients of

2(2r − 1)^(n/2) R_n(c; x₁, …, x_r) + (r − 1)(1 + (−1)ⁿ) with c = r/√(2r − 1).

For r ≥ 2 this c is below √r. So the first part alone must have a negative coefficient somewhere, although the sum counts words. In fact there is exactly one, for all n together: the constant coefficient for n = 2, which is −2(r − 1). The second part lifts it to 0, and indeed no cyclically reduced word of length 2 has exponent sums 0. So the correction term is needed, but only there. The proof is at the end of [PROOF.md](PROOF.md).

## What is known and what is added

- **From the paper:** the polynomials, the question, the connection with free groups, the case of one variable, and (by the review) the bound c ≥ k.
- **Known tools:** gluing is the free product formula. The bound for the first kind also follows from the theory of partially commutative monoids of P. Cartier and D. Foata (1969). The numbers in step 3 are Krawtchouk numbers. For the second kind, counting reduced words in a free group gives at once that c ≥ k/√(2k − 1) is enough. This is only a little more than √(k/2).
- **Not found elsewhere:** the exact bounds √k and √(k/2).
- **Not answered:** for c below the bound, which n and which coefficients are negative. We looked only at the value of c from the free group.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- the preprint, its short companion [arXiv:math/0301210](https://arxiv.org/abs/math/0301210), which has the same theorems for the coefficients, and the later paper of the same author on growth in free groups ([arXiv:1106.5947](https://arxiv.org/abs/1106.5947)), the published form of the preprint of 1998, which repeats the statements of the preprint of 2003;
- OpenCitations: four records that cite the paper. Two are this later paper, as a preprint and in the journal. The other two are, by their titles, on the scattering of electromagnetic waves (Chinese Physics Letters, 2013) and on the Internet of Things (a journal of 2017); we have not read them;
- DataCite: the newest 40 of 96 records under the author's name since 2004, by title; records that name the paper as related (none); searches for Chebyshev polynomials with nonnegative coefficients, Laurent polynomials, free groups, cyclically reduced words and Krawtchouk numbers, by title;
- zbMATH: five searches for words in titles, and a search for papers whose reference list names the source (one hit, the later paper of the same author);
- one extended web search for the question and for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub and Crossref. **Not read:** the journal version, and the preprint of 1998.

## Checking

```sh
sh check.sh                              # about a second, needs Python 3.9
cd lean && FC=/path/to/project ./check.sh   # Lean 4.33.1 with Mathlib, less than a minute
```

[check.py](check.py) works with whole numbers and fractions ([check.out](check.out)). It checks the example, the coefficients at the bound for up to 5 variables, the failure just below the bound, the identities of the proof up to a fixed power of t, and the counts of reduced and cyclically reduced words by listing them. At the end, four false statements must be recognised as false ("planted errors" in the output). The program does not prove anything for all n; the proof and Lean do.

The Lean file proves (a), (b) and (c) of the theorem for all k and n, and that no bound A k^ε with ε < 1/2 is enough for the first kind. The remark on free groups is not in Lean.

## Use of AI

The theorem, the proofs, the Lean file, the program, the search, the referee report and the text of this page were made by Claude models (Anthropic). One session found the bounds for the first kind and for even k. A second one checked them, found the proof for odd k, and wrote the Lean file and this page. A third one was the referee. The work was directed by Finnegan Norris. Please cite Igor Rivin for the polynomials and the question.
