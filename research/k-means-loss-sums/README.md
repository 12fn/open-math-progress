# The loss of k-means for a sum of two independent variables: can it be smaller than the two losses together?

**In short.** Replace a random number X by the nearest of k fixed points, and choose the points as well as possible. The average squared error that remains is called the k-variance D_k(X). It is the loss that k-means tries to make small. For k = 1 it is the usual variance, and variances of independent variables add up. K. Pärna and J. Lember (1995) conjectured that for every k the loss of a sum is at least the sum of the losses: D_k(X + Y) ≥ D_k(X) + D_k(Y) for independent X and Y. **This is false for every k ≥ 2.**

- **Three values are enough.** Let X and Y take −1, 0, 1 with the chances 1/6, 4/6, 1/6, and let k = 2. The two losses together are 4/15 = 0.2667, but the loss of X + Y is 62/243 = 0.2551.
- **It also fails for smooth laws.** For example, for k = 2 a normal and a Laplace variable give at most 0.847 instead of at least 0.926.
- **A weaker inequality is true.** The loss of the sum is always more than half of the two losses together, as soon as both sides are not zero. We give a better factor that depends on the share of the variance that is left.

![Top: the law of X with the best two points, loss 2/15, and the law of X+Y with the best two points, loss 62/243. Bottom: the ratio of the two sides for the chances p, 1-2p, p. It is below 1 for p up to about 0.226.](picture.svg)

> **Status (24 December 2026):** the conjecture is refuted for every k ≥ 2 ([PROOF.md](PROOF.md)). This, the weaker inequality that is always true, and the bounds for the best constant are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof; the directing session compared the definitions and the statement with the conjecture. An AI session found an example for k = 2, and the directing session confirmed that example with its own program. Another AI session found the examples and the proofs on this page and wrote it. A further AI session (also a Claude model) refereed the proofs and this page on 24 December 2026. It proved every step again. It corrected one wrong number in a side case of the small example, which does not change the result. It also replaced a quoted theorem by a direct proof, and it found the smaller laws behind the two upper bounds below. Its own programs agree with every number in the tables. No human expert has checked the proofs. The example above can be checked by hand. We could read only the authors' summary of the 1995 paper, not the paper itself. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The example by hand

**One variable.** X takes −1, 0, 1 with the chances 1/6, 4/6, 1/6. We may use two points. One point is put at 1, and the other one has to serve −1 and 0. Its best place is their mean −1/5. The loss is

(1/6)·(4/5)² + (4/6)·(1/5)² = 16/150 + 4/150 = 2/15.

The mirror image is equally good, and nothing is better. Y has the same law, so the two losses together are 4/15 = 0.2667.

**The sum.** X + Y takes −2, −1, 0, 1, 2 with the chances 1/36, 8/36, 18/36, 8/36, 1/36. One point serves 1 and 2, and its best place is 10/9. The other one serves −2, −1 and 0, and its best place is −10/27. The loss is

(8/9 + 224/27)/36 = 62/243 = 0.2551.

This is less than 0.2667.

**Why does it happen?** With one variable, the second point is used for the single value 1, and this helps only a little. The sum is spread more evenly. There the second point has more to do: it takes care of 1 and 2 together. The variance of the sum is twice as large, but two points remove a larger share of it.

## What was asked

**K. Pärna and J. Lember**, *On some properties of k-variance*, in: E.-M. Tiit et al. (eds.), New Trends in Probability and Statistics, Vol. 3: Multivariate Statistics and Matrices in Statistics (Proceedings of the 5th Tartu Conference, 1994), VSP, Utrecht, and TEV, Vilnius, 1995, pp. 267–278, [Zbl 0925.62187](https://zbmath.org/0925.62187). From the authors' summary in zbMATH:

> "The k-variance shares several basic properties with classical variance DX, but it is not additive with respect to independent summands X and Y, except some special cases. Instead, the relationship D_k(X + Y) ≥ D_k(X) + D_k(Y) is conjectured, and several closely related inequalities are obtained."

The same summary defines D_k(X) as the minimum value of the quadratic loss function for k points. This is the definition used here.

We have not seen the paper. So we do not know whether it restricts the conjecture to some class of laws, and which inequalities it proves. The examples below include two equal laws, symmetric and log-concave laws, and laws with a density. The lower bound in part 3 below may overlap with the inequalities of the authors.

A different quantity has the same name: the "k-variance" of J. Solomon, K. Greenewald and H. Nagaraja (2022). It is not meant here.

## The answer

**1. Small examples.** X and Y have the same symmetric law on whole numbers. The table lists the weights at 0, 1, 2, …; the same weights stand on the negative side.

| k | weights at 0, 1, 2, … | D_k(X) + D_k(Y) | D_k(X + Y) | ratio |
|---|---|---|---|---|
| 2 | 4, 1 | 0.26667 | 0.25514 | 0.957 |
| 3 | 3, 2, 0, 1 | 0.85926 | 0.81352 | 0.947 |
| 3 | 4, 4, 1, 0, 1 | 1.41667 | 1.15927 | 0.818 |
| 4 | 9, 4, 1, 1 | 0.35897 | 0.35102 | 0.978 |
| 5 | 6, 8, 6, 0, 1 | 0.38095 | 0.36728 | 0.964 |

From an example for k one gets an example for k + 1: give both variables one more value, very far away and very unlikely. So there are such examples for every k ≥ 2.

**2. Near the normal law.** Let X be normal, and let Y be a small variable whose law is a mixture of centred normal laws with different variances, for instance a small Laplace variable. Then the inequality fails for every k ≥ 2. This also holds in every dimension, for suitable mixtures. *The idea:* X + Y is then nearly normal, up to terms of fourth order. The normal law loses more of its variance through k points than such a mixture does, because one set of points cannot fit two different widths.

**3. What remains true.** Let V be the sum of the two variances, and let κ = (D_k(X) + D_k(Y))/V be the share that is left. Then always

D_k(X + Y) ≥ (D_k(X) + D_k(Y)) / (1 + √(1 − κ)).

The factor is between 1/2 and 1. For k = 1 it is 1, and the bound is the addition of variances. For two normal variables and k = 2 it is 0.556, but there the true ratio is 1. So the bound is far from sharp.

**4. The best constant.** Let C_k be the largest number with D_k(X + Y) ≥ C_k (D_k(X) + D_k(Y)) for all independent X and Y. Then C_1 = 1, the numbers C_k never increase with k, and

1/2 ≤ C_2 < 0.81, and 1/2 ≤ C_k < 0.777 for all k ≥ 3.

The upper bounds come from laws with at most eight values. They were found by a computer search and are checked with exact fractions. [PROOF.md](PROOF.md), Section 5, lists them. We do not know the exact values.

**Where the conjecture is true:** for k = 1, for two normal variables (with equality), and if one of the variables has at most k values. It is not enough that both laws are symmetric and log-concave, since the first example has these properties.

## What is known and what is added

- **From the paper:** the notion of k-variance, the question, and "several closely related inequalities", which we have not seen.
- **Classical:** that the best points are the means of the values they serve; that the normal law has only one best set of k points (P. E. Fleischer 1964, A. V. Trushkin 1982); the behaviour for large k (P. F. Panter and W. Dite 1951, P. L. Zador 1982). The full references are in [PROOF.md](PROOF.md).
- **Related:** for large k, the conjecture is close to an entropy power inequality for the Rényi entropy of order 1/3. J. Li, A. Marsiglietti and J. Melbourne ([arXiv:1901.10616](https://arxiv.org/abs/1901.10616), 2019) showed that inequalities of this type fail in general for orders below 1. We know this from their summary.
- **Not found elsewhere:** the counterexamples, the lower bound with κ, and the bounds for C_k. The lower bound, or a similar one, may be in the 1995 paper.
- **Not answered:** the value of C_k, already for k = 2, and natural classes of laws for which the conjecture is true.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: the entry of the source; the lists of papers of K. Pärna (20 found) and J. Lember (more than 50), by title; the papers with "k-variance" in the title; and searches for principal points with "independent" and for quantization error with "convolution";
- DataCite: records by the two authors; records that name them together with k-means or quantization; and records on quantization error, principal points or k-means together with "superadditive" or "subadditive";
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, Crossref and arXiv. We have not read the later papers of the two authors on k-centres. A list of papers that cite the source was not available, since we found no DOI for it.

## Checking

```sh
sh check.sh             # about one second, needs Python 3.9
```

[lean/](lean/) has a proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only: for every k ≥ 2 the conjecture is false, even for two variables with the same law and finitely many values; the lower bound; and all of Theorem 4 of PROOF.md. Theorem 3 (laws near the normal law) and the Laplace example are not in Lean. [lean/README.md](lean/README.md) explains the statements.

[check.py](check.py) works with exact fractions. It computes the k-variance by going through all cuts of the ordered values. For the small laws it also goes through all ways to group the values. It checks the table, the laws behind the bounds 0.81 and 0.777, and the step from k to k + 1. It tests the lower bound on 1500 random pairs. Only the example with the Laplace law uses floating-point numbers. At the end, four false statements must be recognised as false. The output is in [check.out](check.out). [picture.py](picture.py) draws the picture. The search program for the bounds is not included.

## Use of AI

The examples, the proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Pärna and Lember for the question.
