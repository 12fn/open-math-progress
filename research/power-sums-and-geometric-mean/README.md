# Power sums and the geometric mean: the exact range of an inequality

**In short.** In 2022 S. Khalid, J. Pečarić and I. Perić studied a family of means H_p of n positive numbers, made from the sum of the numbers and the sum of their p-th powers. They asked for which exponents p the geometric mean G is below H_p, and conjectured which condition on n and p decides it. The conjecture is worded loosely. **As we read it, it is false.** For n ≥ 3 the exact answer is:

- G ≤ H_p for all numbers exactly if **p ≥ n/(n − 1)**,
- G ≥ H_p for all numbers exactly if **p < 0**,
- for all p in between (p ≠ 1) both G < H_p and G > H_p occur.

![H_p divided by the geometric mean as a function of p, for three triples of numbers. All curves are below 1 for p below 0 and above 1 for p from 3/2 on. In between each curve crosses the level 1 at a different place.](picture.svg)

> **Status (24 December 2026):** proved by hand ([PROOF.md](PROOF.md)) and in [Lean 4](lean/README.md). Two other AI sessions refereed it, the first one an earlier version. No human expert has checked it. We found no earlier answer in the places searched. The search was limited, and one obvious source was not read. More: [prior work](#prior-work), [checking](#checking).

## An example with numbers

Take a box with the sides 1, 1 and 8.

- Its volume is 8. A cube with the same volume has the side 2. This is the geometric mean: G = 2.
- Its surface is 2(1 + 8 + 8) = 34. A cube with the same surface has the side √(34/6) = 2.38. This is H₂.

So the cube with the same surface is larger. In other words: among all boxes with the same volume the cube has the smallest surface. This is the inequality G ≤ H₂ for three numbers. It is classical.

H_p is the same idea with another exponent. For three numbers a, b, c

H_p = ( ((a + b + c)^p − a^p − b^p − c^p) / (3^p − 3) )^(1/p).

If a = b = c, then H_p is the same number a. For the box 1 × 1 × 8:

| p | −1 | 1/2 | 5/4 | 3/2 | 2 | 3 |
|---|---|---|---|---|---|---|
| H_p | 1.317 | 1.727 | 2.052 | 2.165 | 2.381 | 2.726 |

For this box H_p is already above G = 2 at p = 5/4. But for the numbers 1, 0.01, 0.01 the same exponent gives H_p = 0.0433 and G = 0.0464. So p = 5/4 is too small to be safe. The theorem says that for three numbers the safe exponents are those from 3/2 on.

## The statement

Let t₁, …, t_n > 0, G = (t₁⋯t_n)^(1/n), and for p ≠ 0, 1

H_p(t) = ( ((Σ t_i)^p − Σ t_i^p) / (n^p − n) )^(1/p).

**Theorem.** Let n ≥ 3.
1. G ≤ H_p(t) for all t if and only if p ≥ n/(n − 1).
2. G ≥ H_p(t) for all t if and only if p < 0.
3. For 0 < p < n/(n − 1), p ≠ 1, neither inequality holds for all t.

In 1 and 2 there is equality only if all t_i are equal.

**Two numbers.** For n = 2 there is no gap: G ≥ H_p for p ≤ 2 and G ≤ H_p for p ≥ 2, with equality for p = 2. (At p = 0 and p = 1 take limits.) This is in the paper.

## The conjecture

The paper (page 338) starts from an inequality for functions f, with the number (21):

Σ f(t_i) − n·f(G) ≤ f(Σ t_i) − f(n·G).

For f(x) = x^p it says: "Rearranging (21), we get for p > 1 or p < 0:"

> (∏ t_i^(1/n)) ≤ ( ((Σ t_i)^p − Σ t_i^p) / (n^p − n) )^(1/p) = H_p(t₁, …, t_n)  (23)

"and the reverse inequality for 0 < p < 1." This only rewrites (21). The paper does not say that (23) is true for all these p. Then:

> Our conjecture is that the inequality (23) depends on the inequality n^(p−1) ≥ p (using multi-variable calculus and the Sylvester criteria for local extrema), which for n ≥ 3 holds for p ≥ 1 and p < p₀, where p₀ < 1 is the non-trivial solution of the equation n^(p−1) = p.

**How we read it.** "Depends on" is not a precise claim. We read it like this: (23), or its reverse for 0 < p < 1, holds for all t exactly if n^(p−1) ≥ p. So (23) would hold for all p > 1 and all p < 0, and the reverse for 0 < p < p₀. For n = 3, p₀ = 0.826….

There is a weaker reading: the condition is only *necessary*. This is true for n ≥ 3. By the theorem, n^(p−1) ≥ p holds for every p for which one of the two inequalities holds for all t. But the condition is not sufficient.

**What is true for n ≥ 3.**

| p | conjecture, read as above | true for all t |
|---|---|---|
| p < 0 | G ≤ H_p | the reverse, G ≥ H_p |
| 0 < p < p₀ | G ≥ H_p | neither |
| p₀ < p < 1 | G ≥ H_p fails for some t | neither |
| 1 < p < n/(n − 1) | G ≤ H_p | neither |
| p ≥ n/(n − 1) | G ≤ H_p | G ≤ H_p |

- The outer exponent 1/p matters. For p < 0 it turns the inequality around. As a form of (21), the inequality (23) is printed the right way round for p < 0 too. But then it is false for every p < 0. For n = 2 the paper itself says (page 333) that the reverse holds for every p ≤ 1. So the authors may have meant the reverse for p < 0. Even with the reverse for p < 0 the conjecture fails, for 0 < p < p₀ and for 1 < p < n/(n − 1).
- The condition n^(p−1) ≥ p decides what happens when the numbers are *nearly equal*. There it is the right one. The counterexamples have numbers that are very different.
- For whole numbers p ≥ 2 the paper already derives G ≤ H_p from the inequality of the means.

Simple counterexamples for n = 3:

| p | numbers | G | H_p |
|---|---|---|---|
| 5/4 | 1, 0.01, 0.01 | 0.0464 | 0.0433 |
| 1/2 | 1, 1, 0.0001 | 0.0464 | 0.2208 |
| −1 | 1, 1, 2 | 1.2599 | 1.1852 |

## The idea of the proof

1. **Two values are enough.** Keep the sum and the product of the numbers fixed, and make the sum of the p-th powers extremal. At the extremal point the numbers have at most two different values, by Lagrange's rule.
2. **One variable.** Let the ratio of the two values be x. The difference of the two sides is 0 for x = 1. Its derivative has one sign. For p < 0 this is clear at once. For p ≥ n/(n − 1) it follows from the concavity or convexity of a power.
3. **The border.** For the numbers 1, ε, …, ε with small ε, G^p is ε^(p(n−1)/n). The other terms are of the order ε for p > 1, and of the order ε^p for p < 1. The exponent p(n − 1)/n is less than 1 exactly for p < n/(n − 1). This is where the bound comes from.

The [complete proof](PROOF.md) takes about a page and a half.

## Prior work

- **The means H_p and the conjecture:** S. Khalid, J. Pečarić, I. Perić, *On an inequality for 3-convex functions and related results*, J. Math. Inequal. 16 (2022), 327–343, [doi 10.7153/jmi-2022-16-23](https://doi.org/10.7153/jmi-2022-16-23). The case n = 2 and the case of whole numbers p ≥ 2 are there.
- **The method** of step 1 is known. A general form is the "equal variable method" of V. Cirtoaje, *The equal variable method*, J. Inequal. Pure Appl. Math. 8 (2007). **We could not open this paper.** We read chapter 5 of a later book by the same author, *Mathematical Inequalities*, Volume 4 (2021), which presents the method. Its Corollary 5 (case 2 with k = 0, pages 328–329) contains step 1 in a stronger form: at the extremal point n − 1 of the numbers are equal, and the last one is not smaller. So step 1 is not ours. Our inequality is not among the 103 applications in that chapter. The paper of 2007 may still contain it, or something close to it.

**The search (24 December 2026).** We found no earlier answer in the places searched:
- zbMATH: one query on 3-convex functions and the geometric mean gave nothing that belongs here, another one got no answer;
- DataCite, three web searches on the inequality, and public lists of results by other AI-assisted projects: nothing.

**Not read, and it could matter:** the paper of 2007 and most of the books of V. Cirtoaje; other problem collections on inequalities; later papers of the three authors, and papers that cite the source. Crossref did not answer. arXiv and GitHub were not searched.

## Checking

One AI session found the theorem with a longer proof. A second AI session refereed it, and noticed the role of the outer exponent 1/p. A third one proved every step again, replaced two steps by shorter ones, and wrote the Lean proof and this page. A fourth one refereed this page, the proof and the Lean statements. There has been no peer review.

```sh
sh check.sh        # some seconds, needs Python 3.9
```

[check.py](check.py) tests the theorem at random points with 60 or more decimal digits, the counterexamples, each step of the proof, the case n = 2 and the limits ([check.out](check.out)). Several planted errors must be caught, among them the printed claim for p < 0. These are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proof, the Lean file, the programs, the picture, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Khalid, Pečarić and Perić for the means H_p and the question.
