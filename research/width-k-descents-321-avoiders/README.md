# Descents at distance k in permutations without a falling triple

**In plain English.** Take the orderings of 1 to n in which no three entries, from left to right, go strictly down. They are called 321-avoiding. For each one, count the places where an entry is larger than the entry exactly k steps later. How are these counts distributed? For n = 3 and k = 2 there are five such orderings, 123, 132, 213, 231 and 312. Only 231 and 312 begin with something larger than they end with, so three orderings have count 0 and two have count 1. We write this as 3 + 2q.

Robert Davis asked in 2017 for "a closed formula or simple recursion" for these polynomials. We prove:

- **For every fixed distance k, the generating function is algebraic and not rational.** This means that it solves a polynomial equation, but it is not a quotient of two polynomials.
- **For k = 2 there is a closed formula:**

```math
F_2(z,q)=\sum_{n\ge0}f_{n,2}(q)\,z^n=\frac{2}{\sqrt{1-4z-4(q-1)z^2}+\sqrt{1+4(q-1)z^2}}.
```

We do not give a closed formula for general k.

> **Checking status (22 December 2026):** hand proofs, with exact computations as a cross-check. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which found no mathematical error and tested the results with its own programs. It asked for changes in wording, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** A recursion for every fixed k already follows from a 2014 paper by Andrew Baxter. The audit found no earlier statement of the algebraicity theorem or of the k = 2 formula. The search has gaps, and we make no claim of priority.

## The source

Robert Davis, [*Width-k Generalizations of Classical Permutation Statistics*](https://cs.uwaterloo.ca/journals/JIS/VOL20/Davis/davis6.pdf#page=10), Journal of Integer Sequences 20 (2017), Article 17.6.3, Question 15, p. 10. It asks for "a closed formula or simple recursion" for the descent polynomials of the 321-avoiders, or equivalently of the 123-avoiders. (In the arXiv version it is Question 3.5.)

**What stands.** Everything in the paper that we used: the description of 321-avoiders by their record values, and the symmetry that turns the 321 row into the 123 row. The question was open in the paper, so nothing there is contradicted.

## What is proved

Let $`f_{n,k}(q)`$ be the polynomial in which the coefficient of $`q^d`$ counts the 321-avoiding permutations of length n with d descents at distance k, and let $`F_k(z,q)=\sum_n f_{n,k}(q)z^n`$.

1. **Algebraic, not rational.** For every fixed k ≥ 1, $`F_k`$ is algebraic over $`\mathbb Q(q,z)`$ and not rational. Here q is an indeterminate. For particular numbers it can be rational: at q = 0 and k = 1 only the identity is counted, and the series is $`1/(1-z)`$.
2. **The formula for k = 2** above.
3. **Smaller cases and an implicit formula.** For k = 1 the method gives the known law of ordinary descents, $`F_1=2/(1+\sqrt{1-4z-4(q-1)z^2})`$. For k = 3 it gives a formula with one unknown 4 × 4 matrix that solves a quadratic equation.
4. **A compact recursion.** Read a permutation from right to left and remember one number (a height) and k bits. Up to length n this takes on the order of $`2^kn^2`$ polynomial operations. It is a recursion on these refined polynomials, not on the $`f_{n,k}`$ alone. Whether it is "simple" for large k is a matter of taste.
5. **All distances at once.** The algebraicity and the recursion also hold for the joint distribution of the distances 1, 2, …, k.

| n | descents at distance 2: number of permutations with 0, 1, 2, … |
|---|---|
| 3 | 3, 2 |
| 4 | 6, 6, 2 |
| 8 | 70, 370, 780, 196, 14 |
| 12 | 924, 11116, 62300, 87164, 42020, 4356, 132 |

**How the proof works.** In a 321-avoider each entry is either a new record or the smallest value not yet used. So a permutation is a walk whose height counts the unused values below the current record. Whether a record is larger than the entry k steps later can be read off from the height and the next k steps. This gives the recursion. Above a certain height the rule no longer depends on the height, and that turns the infinite system into finitely many polynomial equations.

## What is ours and what is not

- **Robert Davis:** the statistic, the question, the record description and the symmetry.
- **Andrew Baxter,** [*Refining enumeration schemes to count according to permutation statistics*](https://arxiv.org/abs/1401.0337) (2014), Theorems 7, 11 and 15: a general method that specializes to a finite recursion for every fixed k. A descent at distance k is a block of k + 1 neighbouring entries that starts higher than it ends, and Baxter's method counts such blocks. The paper does not name this statistic.
- **Known special cases.** k = 1 is OEIS [A091156](https://oeis.org/A091156). The sequence Davis cites, [A166073](https://oeis.org/A166073), lists the 123-avoiders, whose rows are the same numbers in reverse order. For k = 2, the constant terms 1, 1, 2, 3, 6, 10, 20, … are the middle binomial coefficients. They count the faro permutations of [Baril, Burstein and Kirgizov](https://arxiv.org/abs/2010.06270).
- **Yufeng Liu's** [formula](https://doi.org/10.5281/zenodo.24734342) (December 2026) answers a different question of Davis (Question 10), about all permutations.
- **Ours, as far as we found:** the algebraicity theorem, the k = 2 and k = 3 formulas, and the recursion in this small form.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs only Python 3.10
sh check.sh all    # also the referee's programs, needs SymPy, uses g++ if present
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [recursion.py](recursion.py) | The recursion, with rows for k = 1 to 5 up to n = 20 ([recursion.out](recursion.out)) |
| [brute.py](brute.py) | Compares it with all permutations up to n = 8 ([brute.out](brute.out)) |
| [series.py](series.py) | Expands the equations and the k = 2 formula and compares, up to n = 16 for k = 2 ([series.out](series.out)) |
| [audit/brute.cpp](audit/brute.cpp) (written by the referee, like all programs in `audit/`) | All permutations up to n = 10, k = 1 to 7 ([brute.out](audit/brute.out)) |
| [audit/check.py](audit/check.py) | A separate recursion, the equations for k = 1 to 5, both formulas up to n = 13 and the determinant used for k = 2 ([check.out](audit/check.out)) |
| [audit/extra.py](audit/extra.py), [audit/joint.py](audit/joint.py) | The k = 1 equation and the constant terms for k = 2 up to n = 16, and the joint counts up to n = 8 ([extra.out](audit/extra.out), [joint.out](audit/joint.out)) |

**Referee fixes applied.** The role of q as an indeterminate is stated. The answer to Davis's question is described more narrowly. The k = 1 formula is added, and the direction of A166073 is corrected. The credit to Baxter comes from the prior-work audit.

## Not checked

- Which special values of q give a rational series for k ≥ 3, apart from q = 1, where the series is the Catalan series and is not rational.
- Minimal polynomials for k ≥ 3.
- The specialization of Baxter's theorems was worked out in the prior-work audit. We did not run Baxter's software.
- Counting by brute force stops at n = 10, and the equations were not expanded for k ≥ 6.
- The credit paragraphs were added after the referee's report.

## Use of AI

The proofs and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite Davis for the question and Baxter for the earlier recursion.
