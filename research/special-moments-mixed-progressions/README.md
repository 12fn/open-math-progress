# Imitating the uniform law with a few digits: mixed digit sizes work too

**In short.** Add up n independent "digits" with suitable weights. Each digit takes p equally likely, evenly spaced values. G. Kuperberg (2005) proved that the weights can be chosen so that the sum has the same first 2n moments as the uniform law on [−1, 1], if all digits have the same p. The paper conjectures the same for digits with different sizes p_1, …, p_n. **This is true.**

The k-th *moment* of a random number is the mean of its k-th power. The *uniform law* on [−1, 1] means: all places between −1 and 1 are equally likely.

- **There is exactly one choice for each order of the digits.** In all there are n! solutions with positive weights. Negative or complex weights give nothing more, except that the sign of each weight can be changed.
- **The weights are close to the usual place values** 1/(p_1⋯p_j). The conjectured bound for the distance holds with 0.45 in place of 1.
- **The sizes need not be whole numbers.** The equations for the weights still make sense then, and the answer is the same for all real p_j ≥ 2. Below 2 it can fail: for p = (√2, √6) there are two solutions in the same order, and for p = (1.7, 1.7) there is no real one.

![Three rows of six points on the interval from −1 to 1: the centres of six equal parts, the points for p = (2, 3), and the points for p = (3, 2). Only in the last two rows the mean square is 1/3 and the mean fourth power is 1/5.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is true. The proof is by hand, up to a few constants that a short program computes with exact fractions ([PROOF.md](PROOF.md)). The whole conjecture, with the ruler property, is also **proved in Lean 4** ([lean/](lean/)), by another and simpler way ([in words](lean/SIMPLER.md)). So a computer has checked every step of a proof; the directing session compared the statement in Lean with the paper. The proof by hand was found by one AI session, which also wrote the programs and this page. Another one wrote the proof in Lean. A scouting session had tested the conjecture with floating-point numbers and proposed the polynomial identity. A further AI session (also a Claude model) refereed the proof, the program and this page on 24 December 2026. It derived every step again and found no error in the proof. It corrected some statements of this page about earlier work and about the tests. Its own programs found exactly n! solutions, all real and positive, in 13 examples with n ≤ 4. No human expert has checked the proof. We found no earlier answer in the places searched, see [prior work](#prior-work).

## An example by hand

This example is in the paper, with the same weights. Take p = (2, 3). The first digit X_1 is −1 or 1. The second digit X_2 is −2, 0 or 2. We look for weights a_1 and a_2 such that Z = a_1X_1 + a_2X_2 has the same mean square and the same mean fourth power as a uniform number in [−1, 1]. These are 1/3 and 1/5. The odd moments are 0 by symmetry.

With x_1 = a_1² and x_2 = a_2², the two conditions become

3x_1 + 8x_2 = 1 and 15x_1² + 80x_2² = 1.

The numbers are p² − 1 = 3, 8 and p⁴ − 1 = 15, 80. Put s = 3x_1, so 8x_2 = 1 − s. The second equation becomes 35s² − 30s + 3 = 0, and s = (15 ± 2√30)/35. So there are two solutions:

| | a_1 (two values) | a_2 (three values) | the six values of Z |
|---|---|---|---|
| first digit has the larger weight | 0.4972 | 0.1797 | ±0.1377, ±0.4972, ±0.8567 |
| second digit has the larger weight | 0.1963 | 0.3325 | ±0.1963, ±0.4687, ±0.8613 |

Two digits have two orders, and each order has one solution. The place values are 1/2 and 1/6 in the first row. The weights 0.4972 and 0.1797 are near to them.

Compare this with six evenly spaced points ±1/6, ±1/2, ±5/6. They have the mean square 0.3241 and the mean fourth power 0.1818. So a small shift of the points repairs both moments. Each point stays in its own sixth of the interval (the grey lines in the picture).

A remark for readers of the paper: in the list of the six values, the arXiv version prints ±0.497177 ± 0.179737 and ±0.332493 ± 0.196288. The digit with three values is −2, 0 or 2. So 0.179737 in the first list and 0.332493 in the second list have to be doubled, which gives ±0.497177 ± 0.359475 and ±0.664986 ± 0.196288. This is only a slip in printing the lists. The weights in the paper agree with ours, and its Figure 2 shows the right points.

**Why is this useful?** An integral over a cube can be replaced by a mean over finitely many points. If all points have the same weight, one can combine such digits with error-correcting codes. The source names this application, and a companion paper of the same author carries it out with digits of two values.

## What was asked

**Greg Kuperberg**, *Special moments*, Advances in Applied Mathematics 34 (2005), 853–870, [doi:10.1016/j.aam.2004.11.005](https://doi.org/10.1016/j.aam.2004.11.005), [arXiv:math/0408360](https://arxiv.org/abs/math/0408360).

Theorem 1 of the paper is the case p_1 = … = p_n = p. The question is Conjecture 6 on page 7 of the arXiv version 2 (12 November 2004):

> "Finally we conjecture that Theorem 1 together with its geometric interpretation has a broad generalization to the mixed-base case:
>
> Conjecture 6. Let p_1, p_2, …, p_n ≥ 2 be a sequence of integers. Let X_1, X_2, …, X_n be independent random variables such that X_k is uniformly distributed on the set {p_k − 1, p_k − 3, p_k − 5, …, 1 − p_k}. Then there are unique constants a_1 > a_2 > ⋯ > a_n > 0 such that the first 2n moments of X̃ = a_1X_1 + a_2X_2 + ⋯ + a_nX_n agree with the first 2n moments of a random variable Y which is uniform on [−1, 1]. Moreover Σ_{j=1}^n (p_j − 1) |a_j − ∏_{k=1}^j p_k^{−1}| < ∏_{k=1}^n p_k^{−1}."

The *geometric interpretation* is a ruler. Cut [−1, 1] into p_1⋯p_n equal parts. Then each part contains exactly one value of the sum, and the digits X_1, …, X_n tell which part it is.

The paper confirms the conjecture for n = 2 with (p_1, p_2) = (2, 3) and (3, 2). We have not read the journal version itself.

## The answer

Let p_1, …, p_n ≥ 2 be integers and Π = p_1⋯p_n. Let X_j be uniform on p_j − 1, p_j − 3, …, 1 − p_j, all independent.

**Theorem.** There are unique a_1 > a_2 > … > a_n > 0 such that a_1X_1 + … + a_nX_n has the same first 2n moments as the uniform law on [−1, 1]. Without the condition on the order there are exactly n! solutions with positive a_j, one for each order of the indices. For the solution with a_1 > … > a_n,

Σ_j (p_j − 1) |a_j − 1/(p_1⋯p_j)| < 0.45 / (p_1⋯p_n).

The geometric interpretation follows: each of the p_1⋯p_n equal parts of [−1, 1] contains exactly one value of the sum, and the values are ordered like the words (X_1, …, X_n) in a dictionary.

**The idea of the proof.**

1. *One polynomial identity.* Put x_j = a_j² and P_j = p_j². The conditions say that the lists (P_1x_1, …, P_nx_n, 0) and (1, x_1, …, x_n) have the same power sums up to the order n. So the polynomials with these roots differ only by a constant.
2. *Existence.* Take guesses x_j with roughly the right ratios. Add the constant to the polynomial with the roots 1, x_1, …, x_n. Then the roots move only a little. Dividing the shifted roots by the P_j gives new guesses. This map is continuous and sends a certain box of guesses into itself. By a theorem of Brouwer it then leaves some guess unchanged, and this guess is a solution. The estimate behind it is that (1 − 1/2)(1 − 1/4)(1 − 1/16)(1 − 1/32)(1 − 1/128)(1 − 1/256)⋯ = 0.33603… is just above 1/3.
3. *Uniqueness.* In the unknowns x_j the equations have the degrees 1, 2, …, n. A theorem of Bézout then says that there are at most 1 · 2 ⋯ n = n! solutions, also among the complex numbers. (One has to check that there is no solution at infinity.) Step 2 gives one for each order of the digits, and these are n! different ones. So there is no room for another one.
4. *The distance.* The shift of each root is known from the identity. A short calculation gives 0.45.

## Some solutions

"Distance" is Σ (p_j − 1)|a_j − 1/(p_1⋯p_j)| times p_1⋯p_n. The conjecture says that it is below 1.

| p | weights a_1, …, a_n | distance |
|---|---|---|
| (2) | 0.577350 | 0.1547 |
| (2, 2) | 0.491123, 0.303531 | 0.2496 |
| (2, 3) | 0.497177, 0.179737 | 0.1738 |
| (3, 2) | 0.332493, 0.196288 | 0.1878 |
| (2, 3, 4) | 0.500004, 0.166563, 0.043236 | 0.1180 |
| (4, 3, 2) | 0.250000, 0.083109, 0.049134 | 0.1900 |
| (2, 50, 2) | 0.500000, 0.010000, 0.005774 | 0.1548 |
| (2, 2, 2, 2) | 0.499999, 0.250085, 0.121749, 0.077256 | 0.2895 |
| (2, …, 2), n = 9 | 0.500000, 0.250000, 0.125000, 0.062500, … | 0.2924 |

**The best constant is not proved.** In all tests the distance was largest if all p_j are 2, and there it seems to tend to 0.29237 for growing n. So the best constant is at least 0.29236 and at most 0.45.

## What is known and what is added

- **From the paper:** the theorem for equal p_j, the conjecture for mixed p_j, the example with 2 and 3, and the step from moments to power sums. For equal p_j the theorem says 1 in place of 0.45, and the last line of its proof gives 2p/(p² + p + 1). This is 4/7 for p = 2 and 6/13 for p = 3, and for p ≥ 4 it is smaller than our 0.45. The lemmas behind it are stated for all real p² ≥ 4. They also show that for equal p_j there is only one solution up to the order.
- **Added here:** the proof for mixed p_j, with the number n! of all solutions, the constant 0.45 and all real p_j ≥ 2, and the examples below 2.
- **Not answered:** the best constant, and what exactly happens for real p_j between 1 and 2 if n ≥ 3. For equal p_j something is known. O. M. Katkova, T. Lobova-Eisner and A. M. Vishnyakova (*On entire functions having Taylor sections with only real zeros*, Mat. Fiz. Anal. Geom. 11 (2004), 449–469) study when the partial sums of a power series have only real zeros. Applied to the series in the source, their result says: if p² is below a constant near 3.23, that is p below about 1.797, then real solutions exist only for finitely many n. We know this paper only from its review in zbMATH. Kuperberg's paper also conjectures that the moments of most other laws with a density cannot be matched by sums of weighted coin flips. We did not work on this.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: the review of the paper, the later papers of the same author on cubature, the eight papers listed as citing it, and title searches for cubature with equal weights and for Chebyshev-type quadrature;
- OpenCitations: the papers listed as citing the paper and its two companions on cubature. We had only the identifiers for most of the papers that cite the companions;
- DataCite: records of G. Kuperberg, and records on special moments, matching moments, Chebyshev-type quadrature and truncated q-exponential series;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

Among the citing papers we read only the relevant passage of Z. Xiang, *Explicit spherical designs* (2022). It describes the construction of the source and does not mention the conjecture. We searched the arXiv texts of two more: H. Matsumura, *Quadrature formulas for Bessel polynomials*, [arXiv:2205.00464](https://arxiv.org/abs/2205.00464), quotes Theorem 1 of the source, and F. Dai and H. Feng, *Chebyshev-type cubature formulas for doubling weights on spheres, balls and simplexes*, [arXiv:1705.04864](https://arxiv.org/abs/1705.04864), only name the paper. Neither mentions the conjecture. The others are on spherical designs and cubature. We judged them by their titles.

**Not searched:** GitHub, Crossref and Google Scholar. One zbMATH title query (moments, uniform) got no answer.

## Checking

```sh
sh check.sh        # about ten seconds, needs Python 3.9
```

[check.py](check.py) tests the example exactly. It solves the equations with 60 digits for all p with entries 2, 3, 4, 7, 50 and n ≤ 4, for 150 random tuples of real numbers, and for some longer ones. It tests every bound of the proof on these solutions. For products up to 400 it lists all values of the sum and compares the moments directly, and it checks that each part of the ruler contains one value. The constants of the proof are computed with exact fractions. At the end, six false statements must be recognised as false ([check.out](check.out)). [lean/](lean/) has a proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only: the conjecture for all n and all integers p_j ≥ 2, one solution for each order of the digits, and the ruler. The inequality has the constant 4/5 there; the 0.45 of this page, the statement on complex solutions and the remarks on values below 2 are not in Lean. [lean/README.md](lean/README.md) explains the statements, and [lean/SIMPLER.md](lean/SIMPLER.md) tells the proof in words. It needs neither Brouwer's fixed point theorem nor a count of complex solutions. [picture.py](picture.py) draws the picture.

## Use of AI

The proof, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite G. Kuperberg for the question.
