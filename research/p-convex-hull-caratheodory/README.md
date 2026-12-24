# How many points build a point of a p-convex hull?

**In short.** Stretch a rubber band around some points in the plane. Every place inside is a weighted mean of at most three of the points: the weights are not negative and add up to 1. In n dimensions, n + 1 points are enough. This is the theorem of Carathéodory. Now we change the rule for the weights. For p = 1/2 their square roots must add up to 1, not the weights themselves. In general it is their p-th powers, with a fixed p between 0 and 1. J. Bernués and A. Peña (1997) conjectured that n + 1 different points are still enough if the point 0 lies in the hull. **This is true.** If the p-th powers may also add up to less than 1, it was known before, from a paper of 1995 by the same authors and J. Bastero.

- **The points can even be chosen in general position (*affinely independent*): two different points, three points that are not on one line, four points that are not in one plane, and so on.**, as for Carathéodory: a segment, a triangle, a tetrahedron and so on.
- **n + 1 cannot be made smaller.** For the corners of a simplex around 0, the point 0 needs all of them.
- **The condition on 0 is needed.** For a finite set whose hull does not contain 0, no number of points is always enough.

![Left: the four points (1, 0), (0, 1), (−1, 0), (0, −1) and their hull for p = 1/2, a star with four curved sides, with the point x = (3/16, 1/16) inside. Right: all ways to write x with the four points. From two points, where the sum of the square roots is 0.683, one walks along an axis until the sum is 1. There three points are used.](picture.svg)

> **Status (24 December 2026):** the conjecture is true, in the reading explained [below](#what-was-asked). We know it only from a review; we could not read the paper of 1997 itself. One AI session found the idea, and another one wrote the proof in the present form ([PROOF.md](PROOF.md)), proved it in **Lean 4** ([lean/](lean/)) and wrote this page. A further AI session (also a Claude model) refereed the page on 24 December 2026. It found no error in the theorem, its proof and the Lean statements. It corrected a side remark on polyhedra and the wording in some places. Its own program agrees with the theorem in about 3900 small cases with p = 1/2. No human expert has checked the page. We found no earlier answer in the places searched, but we could not read the papers that cite the paper of 1997, see [prior work](#prior-work).

## The rule, and an example by hand

Take p = 1/2. A *p-convex combination* of different points has coefficients ≥ 0 whose **square roots** add up to 1. Take the four points (1, 0), (0, 1), (−1, 0), (0, −1) and the coefficients

49/256, 25/256, 1/256, 9/256.

The square roots are 7/16, 5/16, 1/16, 3/16, and their sum is 1. The combination is

x = (49/256 − 1/256, 25/256 − 9/256) = (3/16, 1/16).

This uses four points. Can we do it with three?

**Two points are not enough.** Only (1, 0) and (0, 1) can give x, with the coefficients 3/16 and 1/16. But √(3/16) + √(1/16) = 0.433 + 0.25 = 0.683, which is less than 1.

**Add something that cancels.** Add the same number s to the coefficients of (1, 0) and (−1, 0). The point x does not change, but the sum of the square roots grows. For s = 1/16 the coefficients are 1/4, 1/16, 1/16, and the square roots are 1/2, 1/4, 1/4. Their sum is 1. So three points are enough, and three is n + 1 for the plane.

This is the idea in general. First use few points, with a sum that is at most 1. Then add a combination that gives 0, until the sum is 1. The condition that 0 is in the hull makes this possible. The difficulty is to do it without collecting too many points. If one simply adds a combination of n + 1 points that gives 0, one may end with up to 2n + 1 points.

## What was asked

**J. Bernués and A. Peña**, *On the shape of p-convex hulls, 0 < p < 1*, Acta Mathematica Hungarica 74 (1997), 345–353, [doi:10.1023/A:1006532522393](https://doi.org/10.1023/A:1006532522393).

**We have not read this paper.** We know the question only from its review in zbMATH ([1336326](https://zbmath.org/1336326)). There N(A) is the least number m such that every point of the hull p-conv(A) is a combination of m "distinct" points of A. The review has a symbol for these combinations, but it does not say what the symbol means. The review says:

> "They show that if 0 ∈ p-conv(A), then N(A) ≤ 2n − 1, and finally they pose the conjecture that the best possible upper bound for N(A) with the condition 0 ∈ p-conv(A) is n + 1."

A set is *p-convex* if it contains λx + μy for all its points x, y and all λ, μ ≥ 0 with λᵖ + μᵖ = 1. The *p-convex hull* of A is the intersection of all p-convex sets that contain A.

For n = 2 the quoted bound 2n − 1 is already n + 1. So, if the review quotes the bound rightly, the question was open only in three and more dimensions. For n = 1 the bound cannot be right as printed: for A = {−1, 1} the point 0 needs two points.

**How we read it.** The earlier paper is **J. Bastero, J. Bernués and A. Peña**, *The theorems of Caratheodory and Gluskin for 0 < p < 1*, Proceedings of the American Mathematical Society 123 (1995), 141–144, [arXiv:math/9209213](https://arxiv.org/abs/math/9209213). We have read the preprint. Its Theorem 1 says that every point x ≠ 0 of the hull lies in the p-convex hull of at most n linearly independent points of A, and that 0, if it is in the hull, lies in the p-convex hull of at most n + 1 points. In a hull, points may be combined with themselves. In terms of coefficients this means that the p-th powers add up to **at most** 1. So with this meaning the bound n + 1 was known before 1997. The bound 2n − 1 would then be weaker than the known one for n ≥ 3, and the condition on 0 would not be needed. The conjecture must therefore mean combinations of *different* points in which the p-th powers add up to **exactly** 1. This fits the word "distinct" in the review, and it explains the condition on 0. We answer the question in this sense. Whoever has the paper of 1997 can compare.

In this sense the theorem of 1995 does not give the answer at once. It gives n points for x, but the sum may be below 1. If one then adds a combination of n + 1 points that gives 0, the sum becomes 1, but the bound is only 2n + 1.

## The answer

**Theorem.** Let 0 < p < 1, let A be a set in ℝⁿ, finite or infinite, and let 0 lie in its p-convex hull. Then every point of the hull is a p-convex combination of affinely independent points of A. So it is one of at most n + 1 points.

The condition is easy to test: 0 lies in the p-convex hull exactly if it lies in the ordinary convex hull.

**The idea of the proof.** Write x as a combination with coefficients l ≥ 0 of affinely independent points, such that the sum of the p-th powers is at most 1. That this is possible follows as for Carathéodory, because the graph of tᵖ bends downwards (it is *concave*). Among all these ways take one where the plain sum of the coefficients is as large as possible. If the sum of the p-th powers were still below 1, one could move a little further and make the plain sum larger. Here one needs a direction that does not destroy the affine independence, and the condition on 0 gives such a direction. So the sum of the p-th powers is 1. The whole proof takes about one page.

## Without 0 in the hull

- **The set {1} on the line.** Its hull is the interval (0, 1]. But the only p-convex combination of the single point 1 is 1 itself. For p < 1 the hull contains the points closer to 0, because in its definition a point may be combined with itself.
- **In general.** Suppose that A lies on one side of a hyperplane (or on it), and 0 lies strictly on the other side. Then for every m some point of the hull is no p-convex combination of m or fewer different points of A. So for finite sets there is a bound exactly if 0 is in the hull.
- **Three points can be needed on the line.** Let p = 1/2 and take the numbers 1, 1.1, 1.2 with the coefficients 1/9, 1/9, 1/9. The square roots add up to 1, and the combination is 11/30. Two of the numbers give at least 1/2. In the same way, m + 1 numbers can all be needed, for every m and every p < 1.

If sums *below* 1 are also allowed, n points are enough for every point of the hull except 0, for every set. This is the theorem of 1995. [PROOF.md](PROOF.md), Section 6, has a short proof.

## What is known and what is added

- **From the authors, by the review:** the question, and the bound 2n − 1.
- **From the paper of 1995:** the definitions, the description of the hull by coefficients, and the bound n for sums at most 1. Our remark in Section 6 of the proof gives a shorter argument for that bound.
- **Not found elsewhere:** the proof of the bound n + 1. The tools are standard: Carathéodory's way to remove points, the fact that a concave function is smallest at a corner, and a step as in the simplex method of linear programming.
- **Not answered:** we do not know what else the paper of 1997 asks.

This is a small result with a short proof.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: the papers of the two authors together (three, all from 1995 to 1997), and searches for "p-convex hull" and for "p-convex" together with "Carathéodory". On this subject they gave only the two papers named on this page. Some further title searches got no answer;
- OpenCitations: the 12 papers listed as citing the paper of 1997, and the five listed for the paper of 1995. We judged them by their titles. They are about fixed points in p-normed spaces, about p-convex functions and about error bounds. We could not read them. The titles closest to our subject are those of J.-Z. Xiao and X.-H. Zhu (2011) and G. X. Yuan (2022, 2023). We do not know whether one of them has a bound for the number of points;
- DataCite: records on p-convex hulls, on p-convexity with Carathéodory numbers, and records with the names of the authors;
- the preprint of the paper of 1995. It does not have the question;
- one extended web search with the title of the paper;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, Crossref, and the full text of the citing papers. A remark in one of them would have escaped us.

## Checking

```sh
sh check.sh             # about a second, needs Python 3.9
```

[lean/](lean/) has a proof in Lean 4 with Mathlib of the theorem, the sharpness and Theorems 3 and 4 of [PROOF.md](PROOF.md) on sets without 0 in the hull, without gaps (`sorry`) and with the three standard axioms only. [lean/README.md](lean/README.md) explains the statement.

[check.py](check.py) checks the example above with exact fractions. For 306 random sets with 0 in the hull, in dimension 1 to 4 and for p = 1/2, 1/3 and 1/5, it confirms that n + 1 affinely independent points are enough. It also checks the simplex around 0 and the three numbers on the line. At the end, three false statements must be recognised as false. The output is in [check.out](check.out). [picture.py](picture.py) draws the picture. The proof does not use the computations.

## Use of AI

The proof, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bernués and Peña for the question.
