# How short can the diagonals of a convex polygon be, if we compare mean squares?

**In short.** Take a convex polygon with n ≥ 4 vertices. Measure all sides and all diagonals, square the lengths, and take the mean of each group. In 2013 Gábor Lükő asked how small the mean squared diagonal can be if the mean squared side is given. **The answer is two thirds of it, for every n ≥ 4.**

- **Which polygon has the minimum?** Only a flat one: two neighbouring vertices are the ends of a segment AB, and all other vertices lie at its midpoint.
- **Real corners.** If the polygon has a proper corner at every vertex, the mean squared diagonal is always larger than two thirds of the mean squared side. But it can come as near as we like.
- **Compare with lengths.** Lükő proved that for the lengths themselves the factor is 1: the mean diagonal is at least as long as the mean side. For squares the factor is smaller, because one long side counts more.

![Five convex polygons and their quotients of mean squared diagonal and mean squared side: flat polygon 2/3, nearly flat trapezoid 0.859, another trapezoid 5/3, square 2, regular hexagon 10/3. Values below 2/3 are impossible.](picture.svg)

> **Status (24 December 2026):** proved. The proof is by hand ([PROOF.md](PROOF.md)). The whole theorem is also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof of it. A reader still has to check that the definitions in Lean say what they should; they are explained in [lean/README.md](lean/README.md). One AI session found the inequality and its proof. The directing session confirmed the value 2/3 for the flat polygon. Another AI session worked out the case of equality, wrote the Lean proof, the programs and this page. A further AI session (also a Claude model) refereed the proof, the Lean statements and this page on 24 December 2026. It proved every step again and found no wrong step. Its corrections are included, among them a Lean theorem for the case of equality in the version for all pairs. Its own program searched for a quotient below 2/3 with 4 to 12 vertices and found none. No human expert has checked the proof. We found no earlier answer in the places searched, but we could not read all papers on neighbouring questions, see [prior work](#prior-work).

## An example by hand

Take a segment AB of length 2 with the midpoint M. Consider the "pentagon" A, M, M, M, B. It goes from A to M, stays there for three vertices, goes on to B, and returns to A.

- The five sides have the lengths 1, 0, 0, 1, 2. The mean of their squares is (1 + 0 + 0 + 1 + 4)/5 = 6/5.
- The five diagonals: A to the second and the third M, B to the first and the second M, and the first M to the third M. Their lengths are 1, 1, 1, 1, 0. The mean of the squares is 4/5.

The quotient is (4/5)/(6/5) = 2/3.

Now a polygon with real corners. The trapezoid (−100, 0), (−1, −1), (1, −1), (100, 0) has the squared sides 9802, 4, 9802, 40000, with the mean 14902. Both squared diagonals are 10202. The quotient is 0.6846, a little more than 2/3. For the square it is 2.

## What was asked

**Gábor Lükő**, *On the mean length of the diagonals of an n-gon*, Elemente der Mathematik 68 (2013), 28–32, [doi:10.4171/EM/215](https://doi.org/10.4171/EM/215). The last of three open questions on page 31:

> "What is the minimum of the mean squared length of the diagonals of an n-gon if the mean squared length of the sides is given assuming convexity of the n-gon?"

The paper does not define "convex". But vertices may coincide there ("Multiple points […] are allowed"), and the extremal polygons of its two theorems are flat. So we also allow this. Precisely, a *convex polygon* here is a limit of polygons with real corners and the same number of vertices.

## The answer

**Theorem.** Let n ≥ 4, and take a convex polygon with n vertices, not all at one point. Then

mean squared diagonal ≥ (2/3) · mean squared side.

Equality holds exactly if two neighbouring vertices are the ends of a segment and all other vertices are its midpoint. For polygons with real corners there is never equality, and 2/3 is still the best constant for every n ≥ 4.

**The same for all pairs.** Let n ≥ 3. The sum of the squared distances over all pairs of vertices, sides included, is at least n/3 times the sum of the squared sides. For triangles this is always an equality. For n ≥ 4 equality holds for the same flat polygons.

**The idea of the proof.** Look at the polygon from the side, so that only the projections of the vertices to a line are seen. If we go once round a convex polygon, the projection goes up once and down once. Three places cut this tour into three pieces: the lowest vertex, the highest vertex, and any third one. Within one piece the projection never turns back. So the sum of its squared steps is at most the square of the whole piece. This leaves only three numbers to compare, and for three numbers the inequality is an identity. Finally, by Pythagoras, squared lengths are sums over two perpendicular projections. This is why squares are easier here than other powers.

For four vertices there is a proof in three lines with a theorem of Euler, see [PROOF.md](PROOF.md), Section 7.

**Convexity is necessary.** The polygon A, B, A, B goes twice there and back. Its diagonals have length 0.

## What is known and what is added

- **From the paper of Lükő:** the question, and the answer for lengths instead of squares: the mean diagonal is at least as long as the mean side. The paper also states the *maximum* for squares, from Lükő's dissertation of 1972: the affine images of the regular n-gon have it. For the hexagon this gives the quotient 10/3 of the picture.
- **The maximum** is also in later work, in a more general form: Pavel Pech, *Inequality between sides and diagonals of a space n-gon and its integral analog*, Časopis pro pěstování matematiky 115 (1990), 343–350, [free PDF](https://dml.cz/handle/10338.dmlcz/118412). It bounds diagonals from above and does not use convexity.
- **A neighbouring question** has been studied more: the sum of the squared distances of all vertices of a convex polygon with a given *perimeter*. The papers are listed below. If the perimeter is given, the minimum is a different problem.
- **Not found in the places searched:** the factor 2/3 for a given mean squared side, and the case of equality.
- **Not studied here:** other powers, and Lükő's other two open questions.

This is a small result with a short proof.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- DataCite: the author's name; diagonals, pairwise or squared distances of convex polygons with sides or perimeter; squared side lengths; discrete Wirtinger inequalities;
- zbMATH: searches in titles for sides, diagonals, squared distances and polygons, and for discrete Wirtinger inequalities, with the reviews where they were shown;
- OpenCitations: no paper is listed that cites the question;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Papers on squared distances of a convex polygon with given perimeter.** We read the arXiv version of the last one. The others we know only from their abstracts or reviews, or by title:

- G. Larcher and F. Pillichshammer, *The sum of distances between vertices of a convex polygon with unit perimeter*, Amer. Math. Monthly 115 (2008), 350–355 (review: also bounds for squared distances);
- P. Novotný, *A note on sum of squared distances between vertices of a convex polygon*, Geombinatorics 18 (2009), 185–186;
- J. Januszewski, two papers in Geombinatorics 20 (2011), 110–114, and 21 (2012), 97–100 (review: a lower bound, and polygons with values near n/8 − 1/(8n) for perimeter 1);
- A. Dumitrescu, *Metric inequalities for polygons*, J. Comput. Geom. 4 (2013), 79–93, [arXiv:0912.3929](https://arxiv.org/abs/0912.3929) (also for polygons that are not convex). It gives the exact maximum of the sum over all pairs for a given perimeter, and bounds for the minimum. The sum of the squared sides is not considered there.

Also not read: F. Pillichshammer, *On the sum of squared distances in the Euclidean plane*, Arch. Math. 74 (2000), 472–480, which Lükő cites, and H. S. Witsenhausen's paper of 1974 on squared distances for a given diameter.

**Not searched:** GitHub and Crossref. An inequality of this kind may also stand in a problem column that no database shows.

## Checking

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) works with exact fractions. It computes the examples of this page. It goes through all sequences of small whole numbers with 3 to 8 terms and checks the inequality on a line and its case of equality. It tests 1400 random convex polygons with 4 to 10 vertices, the flat polygon for n = 4, …, 40, and polygons near it. At the end, false statements must be recognised as false ([check.out](check.out)). [picture.py](picture.py) draws the picture.

[lean/](lean/) has the proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. Its check needs a built Mathlib and takes about ten seconds.

## Use of AI

The proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Gábor Lükő for the question.
