# A small Hurwitz matrix block outside the Hadamard core (a short note)

**In plain English.** To each polynomial one can attach a square table of its coefficients, the Hurwitz matrix, which tells whether the polynomial is stable. Alsaafin, Al-Saafin and Garloff asked whether the upper left 4 × 4 block of this table always belongs to a well-behaved class called the Hadamard core. They wrote that they had not yet found an example where it does not. Here is one with small numbers: s⁵ + s⁴ + 5s³ + 4s² + 5s + 2. We also write down one inequality that decides the question for every stable polynomial of degree five, and note that degree five is the smallest possible.

This is a short note that answers a remark. Most of it follows easily from earlier work, as explained below. The main inequality of their paper is not affected.

> **Checking status (22 December 2026):** hand proof, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude) that wrote its own programs. The referee found no error and asked for three changes in wording, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): mostly known by easy application.** Kudra printed a stable quintic in May 2026 that also works, without mentioning the Hadamard core. The criterion follows from Wu's test of December 2026 after a short simplification. Not found stated: the small example, the simplified inequality, and that degree five is the smallest. For the last point, both halves were already available. The search of citing papers is incomplete: two papers that cite the source could not be identified, because OpenAlex's quota ran out.

## Exact statement

Source: F. Alsaafin, D. Al-Saafin and J. Garloff, [*A Study of the Validity of Oppenheim's Inequality for Hurwitz Matrices Associated with Hurwitz Polynomials*](https://doi.org/10.13001/ela.2024.8371), Electronic Journal of Linear Algebra 40 (2024), 574–584, §3.2, p. 583:

> However, we have not yet found an example in which H[1, 2, 3, 4] is not in the Hadamard core.

A matrix is *totally nonnegative* (TN) if all its minors are nonnegative. A TN matrix A is in the *Hadamard core* if the entrywise product of A with every TN matrix of the same size is again TN. A polynomial is stable (Hurwitz) if all its zeros have negative real part.

**Example.** The polynomial s⁵ + s⁴ + 5s³ + 4s² + 5s + 2 is stable. Its leading determinants are 1, 1, 1, 1, 2. The leading 4 × 4 block of its Hurwitz matrix is not in the Hadamard core, and neither is the leading 3 × 3 block. Multiplying entrywise by one TN matrix of zeros and ones makes the leading 3 × 3 determinant −1 and the 4 × 4 determinant −5.

**Criterion.** Let s⁵ + as⁴ + bs³ + cs² + ds + e be stable with positive coefficients. Its leading 4 × 4 block is outside the Hadamard core exactly when

```math
(ab-c)(cd-be)<a^2d^2 .
```

**Smallest case.** No such failure happens for degree four or less, and no TN matrix of order two is outside the core. In every degree from five on there are examples.

**How often it happens** depends on how the polynomials are chosen, so each number here belongs to its rule.

- Among the 1,364 stable polynomials with a, b, c, d, e all integers from 1 to 8, the criterion fails for 594, and 37 of these fail already at order three.
- For fixed a, b > 0, put x = c/(ab), z = be/(cd) and y = ad/(bc), and let U be the largest y for which the polynomial is stable. If x, z and y/U are drawn independently and uniformly from the interval from 0 to 1, the probability of failure is 7/18.

## What was already known

- **Kudra**, *The idealizer of the semigroup of stable polynomials* ([arXiv:2605.07628](https://arxiv.org/abs/2605.07628), §7, Example 1, May 2026), prints the stable quintic 100x⁵ + 230x⁴ + 80x³ + 164x² + 8x + 16. Its blocks of orders three and four are outside the core as well, as [witnesses.py](witnesses.py) checks. That paper studies another product and does not mention the Hadamard core.
- **Crans, Fallat and Johnson** ([2001](https://doi.org/10.1016/S0024-3795%2800%2900337-2)) introduced the core and the test matrices that we use, settled order three, and conjectured the test for order four.
- **Wu** ([Zenodo 25370232](https://doi.org/10.5281/zenodo.25370232), December 2026, Theorem 1(c) and Corollary 2) proves a finite test for order four. Our criterion follows from it with a short simplification. **Koide** ([doi:10.6084/m9.figshare.34828269.v2](https://doi.org/10.6084/m9.figshare.34828269.v2)) has a similar test with nine matrices. Neither paper treats Hurwitz matrices.
- **Alsaafin, Al-Saafin and Garloff** explain why the blocks are harmless up to degree four.

**New as far as we found:** the example with small coefficients, the inequality in this simple form, and the explicit statement that degree five is the smallest.

**What stands in the paper.** The sentence quoted above is a report on a search, and it was true. The paper's inequality for two Hurwitz matrices is not affected by our example, because the second factor here is not a Hurwitz matrix.

## Why it is true

Deleting the two entries of the 4 × 4 block that lie outside its three central diagonals is an entrywise product with a TN matrix. The determinant then becomes (ab − c)(cd − be) − a²d², so the condition is necessary. For the other direction, all small determinants of any product are bounded below by an expression in three ratios, and the inequality keeps that expression nonnegative. The full proof in [PROOF.md](PROOF.md) is direct and does not use the general tests.

## Check it yourself

```sh
sh check.sh        # under a minute
sh check.sh all    # also the referee's programs
```

The first form needs Python 3.8 or later. The second also needs NumPy and SymPy.

| Program | What it does |
|---|---|
| [check.py](check.py) | The example, the count over the box, and all 2,011 zero-one TN matrices of order four against selected cases ([check.out](check.out)) |
| [witnesses.py](witnesses.py) | The small example and Kudra's quintic side by side ([witnesses.out](witnesses.out)) |
| [audit/core_test.py](audit/core_test.py), [audit/big_test.py](audit/big_test.py) (written by the referee) | The criterion against a direct test for all 1,364 polynomials in the box, 3,000 random ones and 1,500 near equality, with no disagreement ([core_test.out](audit/core_test.out), [big_test.out](audit/big_test.out)) |
| [audit/symbolic.py](audit/symbolic.py) (written by the referee) | The algebra of the proof, and a numerical search near equality ([symbolic.out](audit/symbolic.out)) |

The proof does not use these programs. All were rerun from this folder on 22 December 2026.

**Referee fixes applied.** The original theorem that stable polynomials give TN matrices is named (Asner; Kemperman). The proof says that the criterion can also be derived from Wu's test. Every frequency is given with its sampling rule.

## Prior-work search, 22 December 2026

Two audits covered DataCite, Zenodo, arXiv, zbMATH Open, Crossref, Semantic Scholar, OpenCitations, MathDB, Left to Solve, public code repositories and the open web. The first one missed Kudra's quintic.

**Gaps.** OpenAlex lists five papers that cite the source. Three were identified and read. Two could not be identified, because OpenAlex's quota ran out. We rely on the papers of Wu and Koide only for credit, and have not checked their proofs. We make no claim of priority beyond "not found stated".

## What is open or not covered

- A simple criterion for larger leading blocks in degree six and above.
- A Lean proof.

## Use of AI

The proof and `check.py` were written by an AI system (OpenAI's GPT-6.3 Astra). `witnesses.py`, the programs in `audit/` and this page were written by another (Anthropic's Claude), which also applied the referee's fixes. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Alsaafin, Al-Saafin and Garloff for the question, and Crans, Fallat and Johnson, Wu, and Kudra for the earlier work.
