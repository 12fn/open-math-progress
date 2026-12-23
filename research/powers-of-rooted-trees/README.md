# Powers of rooted trees: a sum of powers is never a power

**In short.** One can calculate with trees. Take trees with a marked point, the root. To **add** two trees, glue their roots together. To **multiply** A by B, hang a copy of B at every point of A. The tree with one point plays the part of the number 1, and $`X^2`$ is X · X.

![Upper row: two trees A and B with three points each, their sum with five points and their product with nine points. Lower row: X plus the square of Y is the square of Z](figure.svg)

*Upper row: sum and product. The points of A are the blue ones and the black root. Lower row: the equation $`X+Y^2=Z^2`$, where Y is the tree with two points. It has a solution because X carries no exponent.*

In 2016 Fabrizio Luccio, who proposed this arithmetic, asked for solutions of

```math
X^k+Y^k=Z^k ,
```

the equation of Fermat's Last Theorem, but for trees. For k = 2 a solution would be a "Pythagorean" triple of trees.

**There are none, for every exponent k ≥ 2, apart from the trivial ones** in which X or Y is the tree with one point. More is true: **a sum of two or more powers of trees is never a power,** whatever the exponents are, as long as all of them are at least 2 and no tree in the sum is the one-point tree.

**An example you can check by hand.** For k = 2 the numbers of points must satisfy $`n_X^2+n_Y^2-1=n_Z^2`$. Luccio notes that 4, 7, 8 pass this test (16 + 49 − 1 = 64), and leaves open whether such trees exist. They do not. All one needs is this rule:

> **Rule.** If a tree can be written both as P · X and as Q · Z, and X has at most as many points as Z, then Z = W · X for some W. In particular the number of points of X divides that of Z.

Call the trees that hang at the root of a tree its *branches*. The branches of $`Z^2=Z\cdot Z`$ are the branches of Z, which have at most 7 points here, and the trees C · Z, where C is a branch of Z. The same holds for X and Y.

1. Suppose X, Y, Z have 4, 7 and 8 points and $`X^2+Y^2=Z^2`$. Take a branch C of Z. Then C · Z is a branch of $`X^2`$ or of $`Y^2`$. It has at least 8 points, so it is not a branch of X or Y itself. So it has the form D · X or D · Y.
2. If it is D · Y, the rule says that 7 divides 8. So it is D · X, and Z = W · X.
3. Now every branch of $`Z^2`$ is a branch of X or a multiple of X (a tree of the form D · X). The same holds for $`X^2`$. Take away the branches of $`X^2`$. The branches of X go away completely, and only multiples of X are left. These are the branches of $`Y^2`$.
4. So every branch of Y is a multiple of X, and its number of points is divisible by 4. But together the branches of Y have 7 − 1 = 6 points, which is not divisible by 4. **Contradiction.**

The general proof has the same pattern: [PROOF.md](PROOF.md), one page.

> **Checking status (23 December 2026):** short hand proof, with exact computer tests on small trees. The notes behind this page were refereed once, by a separate AI session with its own programs, and the proof for $`X^k+Y^k=Z^k`$ was found correct. The stronger statement on sums of several powers comes from that session. Its proof was worked through again, step by step, when this page was written. A second separate AI session then read all of this page, with the proof, and tested it with its own programs. The verdict was "ready with fixes", and the fixes are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** the two lemmas behind the proof are known (see below). We found no earlier answer to the question. **The journal version of Luccio's paper (2017) was not seen.** It may treat the equation differently. GitHub was searched by name and topic, code and issues, on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Fabrizio Luccio, [*An Arithmetic for Rooted Trees*](https://doi.org/10.4230/LIPIcs.FUN.2016.23), 8th International Conference on Fun with Algorithms (FUN 2016), LIPIcs 49, 23:1–23:14; also [arXiv:1510.05512](https://arxiv.org/abs/1510.05512). On p. 23:10:

> A "more ambitious" problem can be expressed as:
>
> $`X^n+Y^n=Z^n`$   (5)
>
> with the question of deciding wether equation (5) has a tree solution X, Y, Z for any n ≥ 2. In fact even for n = 2 the problem is not simple. Due to Proposition 1 we have the necessary condition $`n_X^2+n_Y^2-1=n_Z^2`$ for its solution, i.e. the existence of a "quasi-Pythagorean" triple of integers. In fact such triples exist, as for example {4, 7, 8}, but the existence of Pythagorean trees with such numbers of vertices is left as an open problem.

The trivial solutions 1 + Yⁿ = Yⁿ are not mentioned there.

## What is proved

**Theorem.** Let r ≥ 2, let $`X_1,\dots,X_r`$ be rooted trees with at least two points each, and let $`a_1,\dots,a_r`$ and c be integers ≥ 2. Then

```math
X_1^{a_1}+X_2^{a_2}+\dots+X_r^{a_r}
```

is not of the form $`Z^c`$ for any rooted tree Z.

**Corollary.** For k ≥ 2, the equation $`X^k+Y^k=Z^k`$ holds only if X or Y is the one-point tree, and then Z is the other one.

- For trees in which the children of each point have an order, the theorem holds too, and in $`X^k+Y^k=Z^k`$ again X or Y must be the one-point tree.
- **Exponents 1 must be excluded.** The lower row of the picture shows $`X+Y^2=Z^2`$ with 13, 2 and 4 points.
- Luccio also defines *negative* trees. They give one more trivial family, $`X^k+(-X)^k=1`$ for odd k, and apart from changes of sign nothing else ([PROOF.md, Section 4](PROOF.md#4-the-exponents-must-be-at-least-2-and-negative-trees)).

## What is not proved

- Nothing is said about other equations between trees, for example with coefficients or with some exponents equal to 1. Luccio's paper asks about several of them.
- This has nothing to do with the difficulty of Fermat's Last Theorem for numbers. Trees have much more structure than numbers, and that makes the question easy.

## What was known, and by whom

- **Fabrizio Luccio (2016):** the arithmetic, the question, and that every tree has a unique factorisation into trees that cannot be factored further (Proposition 15).
- **The product is older under other names.** It is the *rooted product* of graphs of C. D. Godsil and B. D. McKay (1978), also called the *rooted hierarchical product* (L. Barrière, F. Comellas, C. Dalfó and M. A. Fiol, *The hierarchical product of graphs*, Discrete Appl. Math. 157 (2009), 36–48).
- **Unique factorisation for all finite connected rooted graphs:** Wilfried Imrich, Rafał Kalinowski and Monika Pilśniak, [*Hierarchical product graphs and their prime factorization*](https://doi.org/10.26493/2590-9770.1701.10e), Art Discrete Appl. Math. (2025). Wilfried Imrich, Igor Klep and Daniel Smertnig, *Monoid algebras and graph products*, [arXiv:2407.02615](https://arxiv.org/abs/2407.02615), quote this on p. 3 (Corollary 2.6 there): these graphs form a free monoid. They also state cancellation and uniqueness of roots for this product.

So the rule above (Lemma 1) and cancellation (Lemma 2) are known, and we claim nothing for them. What we add is the short argument that compares the small and the large branches, and with it the theorem. For somebody who knows the factorisation theorem it is a small step.

**A remark on Luccio's other question.** The paper asks for the number p(n) of trees with n points that are not a proper product (p. 23:7). With t(n) for the number of all rooted trees, the uniqueness theorem of the paper gives at once t(n) = Σ t(n/d) p(d), summed over the divisors d ≥ 2 of n, and this determines p(n). For n = 2, …, 10 the values are 1, 2, 3, 9, 16, 48, 108, 282, 701.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [check.py](check.py) | Tests the two lemmas for all products with at most 10 points, the numbers p(n) by plain listing, all pairs of trees with 4 and 7 and with 5 and 5 points for k = 2, more than ten thousand sums of two or three powers, and the example in the picture ([check.out](check.out)) |
| [figure.py](figure.py) | Draws the picture and tests that its lower row is a true equation |

The programs test finitely many trees. The theorem rests on the proof.

## Not checked

- The journal version: F. Luccio, *Arithmetic for Rooted Trees*, Theory of Computing Systems 60 (2017), 33–52. Only its record was seen.
- The papers of Godsil and McKay, of Barrière and others, and of Imrich, Kalinowski and Pilśniak were not read. The last one is known to us only through arXiv:2407.02615, which was read in part.
- The quotation was compared with the text extracted from the PDF of the conference paper, not with the page image. The spelling is that of the source.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Luccio for the arithmetic and the question, and Imrich, Kalinowski and Pilśniak for the unique factorisation.
