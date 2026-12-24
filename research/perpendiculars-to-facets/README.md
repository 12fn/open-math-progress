# Perpendiculars to the facets of a polytope: does one point do for all?

**In short.** From a point inside a solid, draw the perpendicular to the plane of each face. Sometimes the foot lies in the face, sometimes it falls outside. E. O. Buchman and F. A. Valentine (1982) conjectured for convex polytopes in n-dimensional space ℝⁿ (bounded bodies without dents, with finitely many flat faces, the *facets*) with at most n + 2 facets: if for every n facets some point of the polytope has its feet in all of them, then one point works for all facets. They proved it in the plane. **In every dimension n ≥ 3 the conjecture is false.**

- **In space five faces are enough.** The solid below has a good point for any three of its five faces, but no point for all five. It can be checked by hand.
- **Higher dimensions follow** by building a high, leaning tower over an example of one dimension less.
- **With n + 1 facets in place of n the statement is true.** This is a theorem of the authors, and it follows from Helly's theorem: if every n + 1 of finitely many convex sets in ℝⁿ have a common point, then all of them have one. So for n ≥ 3 the number n + 1 cannot be lowered to n, even if the polytope has only n + 2 facets.

![Left: the solid with five facets and the point (0, 38, 60) with its perpendiculars. The foot for facet 4 falls outside. Right: a table of four points, each good for four facets, and the four inequalities that add up to a contradiction.](picture.svg)

> **Status (24 December 2026):** settled for all n ≥ 3, the answer is no, for the conjecture as it is stated in a review. **We have not read the paper itself, and we have not read one survey that cites it (Eckhoff, 1993). The survey may report an answer**, see [prior work](#prior-work). We found no earlier answer in the places searched. The result is proved by hand ([PROOF.md](PROOF.md)) and also **proved in Lean 4** for all n ≥ 3 ([lean/](lean/)), so a computer has checked every step of a proof. One AI session found an example in dimension 3. Another AI session found the smaller example and the proof for all n, and wrote this page. A further AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, found no error in the proof, and confirmed the solid with its own program. It found one mistake: the two small extra examples for dimensions 4 and 5 were not bounded, so they were not polytopes. They have been replaced. No human expert has checked the page.

## The example by hand

The solid P consists of all points (x, y, z) with

1. x − y ≥ −97,
2. 4x + y + z ≥ 0,
3. 3y ≥ z,
4. 4x ≤ y + z,
5. x + y ≤ 39.

It is a triangular prism with two slanted ends. The ends are the facets 1 and 4, which are triangles. The other three facets are quadrilaterals.

**Three facets.** Take the point (17, 21, 51). It lies in P. Its feet are

- on facet 1: go 46.5 steps of (−1, 1, 0) to (−29.5, 67.5, 51). There 4x + y + z = 0.5, 3y − z = 151.5, y + z − 4x = 236.5 and x + y = 38. So the foot is in P;
- on facet 3: (17, 17.4, 52.2). There y + z − 4x = 1.6 and x + y = 34.4;
- on facet 4: (17.89, 20.78, 50.78), rounded. There x + y = 38.67 and 3y − z = 11.56;
- on facet 5: (17.5, 21.5, 51). There y + z − 4x = 2.5.

The inequalities not mentioned hold with much room. So this point is good for the facets 1, 3, 4 and 5. Only facet 2 is missing. In the same way

- (0, 20, 20) is good for all facets but 1,
- (17.25, 21.5, 48.75) is good for all facets but 3,
- (0, 38, 60) is good for all facets but 4.

Three facets always leave out one of 1, 2, 3, 4. So one of the four points is good for them.

**All facets.** Suppose that a point is good for the facets 1, 2, 3 and 4. Its foot on facet 1 satisfies inequality 2, its foot on facet 2 satisfies inequality 3, and so on:

| foot on | satisfies | this means | times |
|---|---|---|---|
| 1 | 2 | 5x + 5y + 2z − 291 ≥ 0 | 152 |
| 2 | 3 | −2x + 13y − 5z ≥ 0 | 41 |
| 3 | 4 | −10x + y + 3z ≥ 0 | 30 |
| 4 | 5 | −2x − 7y − z + 234 ≥ 0 | 189 |

For the first line: the foot is (x − k, y + k, z) with k = (x − y + 97)/2, and 4(x − k) + (y + k) + z ≥ 0 gives the inequality. Multiply by the numbers on the right and add. Then x, y and z cancel, and −6 ≥ 0 remains. This is impossible. So no point is good for these four facets, neither in P nor elsewhere in space.

In the picture the foot on facet 5 is hidden behind the point, because it is less than one unit away.

## What was asked

**E. O. Buchman and F. A. Valentine**, *Any new Helly numbers?*, American Mathematical Monthly 89 (1982), 370–375, [doi:10.2307/2321646](https://doi.org/10.2307/2321646). We know the paper only from its [review in zbMATH](https://zbmath.org/3861935) by M. J. C. Baker:

> "For example their theorem 1 states that if for any n+1 faces of a convex polytope P in Eⁿ there is a point in P from which perpendiculars may be drawn to each of these faces, then there is a point in P from which perpendiculars may be drawn to all the faces of P. They show that in E² the above Helly number 3 may be reduced to 2 for polygons of at most 4 sides, and conjecture that it may similarly be reduced in Eⁿ for polytopes with at most n+2 faces."

**How we read it.**

- *Faces* are the facets, the faces of dimension n − 1. In the plane these are the sides. With edges and corners counted too, no polytope with n ≥ 2 has as few as n + 2 faces.
- *A perpendicular may be drawn* means that the foot lies in the facet itself. If the foot only had to lie in the plane of the facet, every point would do.
- *Similarly reduced* means from n + 1 to n. In the plane this is the step from 3 to 2. If a reduction to 2 was meant for every n, the examples refute this too. A point for every n facets is in particular a point for every two.
- *The point lies in P.* It does not help to allow points outside P for the conclusion. In our example in space no point at all is good for all facets, and [Section 6](PROOF.md#6-remarks) of the proof shows the same for examples in every dimension n ≥ 3. This addition was written by the referee session. It is not in Lean, and no other session has checked it.
- It does not matter whether a foot on the edge of a facet counts. The points for n facets have all feet strictly inside, and the points for all facets fail in both cases.

## The answer

**Theorem.** For every n ≥ 3 there is a polytope in ℝⁿ with exactly n + 2 facets such that every n facets have a common good point, and no point of the polytope is good for all facets.

**The idea for higher dimensions.** Put an example P in ℝⁿ on the ground and build a very high tower over it. Its horizontal sections change slowly from P to a polytope whose facets all touch one ball, each facet parallel to the one below it in P. The centre of the ball is good for all sides. The sides are almost vertical, so what happens in a section is almost the same as in one dimension less. Near the ground no point is good for all sides. Now let the tower lean over so much that higher up the perpendicular to the ground misses P. Then no point is good for all sides and the ground. The tower has one dimension and one facet more. The rest of the conditions is easy, see [Section 4](PROOF.md#4-from-dimension-n-to-dimension-n--1) of the proof.

## What is known and what is added

- **From the paper, by the review:** the theorem with n + 1 facets, the case n = 2, and the conjecture.
- **Easy:** for a simplex (n + 1 facets, in space a tetrahedron) the centre of the inscribed ball is good for all facets, because this ball touches every facet. So the conjecture can fail only for exactly n + 2 facets.
- **Not found elsewhere:** the examples for n ≥ 3.
- **Not studied:** which polytopes with n + 2 facets have the property, and polytopes with more than n + 2 facets.

This is a small answer to a side question of an old paper.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- OpenCitations, for both DOIs of the paper: three citing works. G. D. Chakerian and H. Groemer, *Convex bodies of constant width* (1983), judged by its title. P. T. An, *Helly-type theorems for roughly convex-like sets*, Numerical Functional Analysis and Optimization 28 (2007), 553–558 (doi:10.1080/01630560701348426), also judged by its title, which does not touch this question. And the survey of J. Eckhoff, *Helly, Radon, and Carathéodory type theorems*, in the Handbook of Convex Geometry (1993). **We found no free copy of this survey and have not read it. It may report an answer;**
- the chapter on Helly-type theorems in the Handbook of Discrete and Computational Geometry (2017). It cites the paper only for another theorem, about the width;
- zbMATH: 27 papers with "Helly numbers" in the title, judged by their titles, and two searches for perpendiculars, which gave only the paper itself;
- DataCite: records by the authors, on Helly numbers and polytopes, and on perpendiculars and facets. We judged them by their titles;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, Crossref and MathSciNet.

## Checking

```sh
sh check.sh             # about three seconds, needs Python 3.9
```

[check.py](check.py) works with exact fractions. It goes through the example by hand, and it checks all sets of facets again with an exact linear programme. It also checks two small examples in dimensions 4 and 5 and the step from dimension 3 to 4, each time also that the solid is bounded and that no point outside helps. As a test, it finds that in 260 random triangles, quadrilaterals and tetrahedra the conjecture holds. At the end, six false statements must be recognised as false ("planted errors" in [check.out](check.out)). The folder [lean/](lean/) has the proof for all n ≥ 3 in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. [picture.py](picture.py) draws the picture.

## Use of AI

The example, the proof, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Buchman and Valentine for the question.
