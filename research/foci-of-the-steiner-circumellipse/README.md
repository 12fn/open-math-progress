# The foci of the Steiner circumellipse: three questions about triangles

**In short.** Take a triangle ABC with BC = √27 and CA = AB = √63. There is a point P with the distances 1, 7, 7 from A, B, C. For each side, take the square of its length. Subtract the square of the difference of the distances from P to its two ends:

- BC: 27 − (7 − 7)² = 27,
- CA: 63 − (7 − 1)² = 27,
- AB: 63 − (1 − 7)² = 27.

Three times the same number. **Which points P do this?** Every triangle has a special ellipse, the *Steiner circumellipse*. It is the smallest ellipse through the three corners. An ellipse has two *foci*: the distances of a point of the ellipse from the two foci always have the same sum. **P must be one of these two foci.** In the example the other one has the distances 9, 3, 3, and 1 + 9 = 7 + 3 = 7 + 3.

This one fact proves a conjecture from 2022 and answers two more questions of the same paper. It also adds something to a theorem of Floor van Lamoen from 2021. The two foci are known as the *Bickart points* of the triangle.

![Left: triangle ABC with its Steiner circumellipse, the foci P and Q, and six points on a circle. Right: a dashed triangle, the triangle of the reflections of P, three hyperbolas through P and Q, and a circle through their six vertices](figure.svg)

*Left: the example, with Theorem 1. Right: Theorems 2 and 3. Blue: the Steiner circumellipse and its foci. Red: the six points and their circle. Grey curves: the hyperbolas.*

> **Status (23 December 2026):** short proofs by hand, not in Lean. An AI session refereed the notes behind this page. It found one missing exception, and it added the short proof of the lemma and Theorem 4. Another AI session refereed this page. It found no error in the proofs, but it found that the main part of Theorem 1 was published in 2021. Its corrections were made, and nobody has read the text again since. No human expert has checked it. The lemma may well be old. More: [prior work](#prior-work), [checking](#checking).

## The lemma

Let d_A, d_B, d_C be the distances from a point P to A, B, C. Put

κ_A = BC² − (d_B − d_C)², κ_B = CA² − (d_C − d_A)², κ_C = AB² − (d_A − d_B)².

The Steiner circumellipse has its centre in the centroid G. Let S(X − G) = 1 be its equation, where S is a quadratic form. Let m ≥ n be its half axes and c² = m² − n².

**Lemma.** κ_A = κ_B = κ_C if and only if P is a focus of the Steiner circumellipse. The common value is then 3n².

*Proof.* An affine map takes an equilateral triangle and its circumcircle to ABC and this ellipse. In a circle of radius 1 the sides have the squared length 3. So S = 3 on the three side vectors. A quadratic form is determined by its values at v, w and v + w. So a form with the same value κ on the three side vectors is (κ/3)S.

Let ℓ(X) = α + g·X be the affine function with the values d_A, d_B, d_C at A, B, C. The form q(v) = |v|² − (g·v)² has the values κ_A, κ_B, κ_C on the side vectors.

*Let all three be κ.* Then q = (κ/3)S. For a vector v ≠ 0 orthogonal to g we have q(v) = |v|² > 0, so κ > 0. The function

|X − P|² − ℓ(X)² − (κ/3)(S(X − G) − 1)

has no quadratic part. It is 0 at A, B and C, so it is 0 everywhere. So the ellipse is the curve |X − P| = |ℓ(X)|. If g = 0, this is a circle with the centre P. If not, |ℓ(X)| is |g| times the distance of X from the line ℓ = 0. This is the description of an ellipse by the focus P and a directrix. (P is not on that line, or the curve would not be an ellipse.)

*Conversely,* let the ellipse be x²/m² + y²/n² = 1 and P = (c, 0). A point X = (x, y) of the ellipse has the distance m − cx/m from P. So ℓ(X) = m − cx/m, and q = (1 − c²/m²)x² + y² = n²S. So κ_A = κ_B = κ_C = 3n². ∎

If ABC is not equilateral, there are two such points. If it is, P = G is the only one.

## The P-conic (2020 and 2021)

Let P be different from A, B, C. From A go the distance PA in the direction from B to P, and also in the direction from C to P. Do the same at B and C. Rabinowitz, Suppa, Altıntaş and van Lamoen proved that the six end points lie on a conic, the *P-conic*. On p. 11 they ask:

> **Open Question 1.** For any triangle △ABC, must there exist a point P such that the Rabinowitz P-conic is a circle? Is the center of this circle a known triangle center?

**Theorem 1.** The six points lie on a circle if and only if P is a focus of the Steiner circumellipse. The centre is then G − (P − G)/2, and the radius is √(3n² + 9c²/4).

**Most of this is not new.** Floor van Lamoen answered the question in 2021 in the paper *Rabinowitz circles*: for each of the two foci the P-conic is a circle, the centre is a focus of the Steiner *inellipse*, which touches the sides at their midpoints, and the two circles have the same size. We found this paper only after we had written our proof. Theorem 1 adds that no other point P gives a circle, and it gives the radius.

*Idea:* the six points are the ends of three chords through P. For a circle, the two parts of each chord have the same product. These products are κ_A, κ_B, κ_C.

## Three hyperbolas (2022)

Garcia, Gheorghe, Moses and Reznik study the three *P-hyperbolas* of a triangle. Each has two corners as foci and passes through P. If P has the same distance from both corners, the hyperbola degenerates to the perpendicular bisector. Then we count the midpoint of the side as both vertices. If P is a corner, or on the line through both corners but not between them, the hyperbola degenerates to two rays. Then the two corners are the vertices. Their Proposition 22 says that for one pair of points P the six vertices lie on a circle.

**Theorem 2.** Let P be different from the circumcentre O. The six vertices lie on a circle if and only if P is a focus of the Steiner circumellipse. The centre is then O, and the three hyperbolas have exactly two common points: the two foci.

*The exception:* for P = O the vertices are the midpoints of the sides. They always lie on a circle, the nine-point circle.

Now let T be a triangle. X₅₅ is the point between incentre and circumcentre that divides the segment in the ratio r : R of the two radii. X₇ is the Gergonne point: there the lines from the corners to the touching points of the incircle meet. The *reflection triangle* of a point has as corners its reflections in the three sides. On p. 29:

> **Conjecture 1** Let T′ be the X₅₅-reflection triangle of a reference triangle T. The 6 vertices of the P-hyperbolas of T′ passing through X₅₅-of-T lie on a circle, concentric with the circumcircle of T′ which coincides with X₇-of-T

**Theorem 3.** The conjecture is true, and X₅₅ of T is a focus of the Steiner circumellipse of T′.

The paper also asks for an expression for the second common point of the three hyperbolas, which is marked "???" in its Figure 22. By Theorem 2 it is 2G′ − X₅₅, where G′ is the centroid of T′. (If T is equilateral, the two points coincide.) For hyperbolas through an arbitrary point P we have no such formula. On p. 31 there is one more question:

> Figure 22: given △A′B′C′ can one always find a △ABC such that the former is its X₅₅-reflection triangle?

**Theorem 4.** Not always. The number of such triangles ABC is the number of foci of the Steiner circumellipse of A′B′C′ that lie *inside* A′B′C′. A focus on a side does not count.

All three numbers occur. For isosceles triangles with base 2 and height 1, base 3 and height 4, base 5 and height 4 there are 0, 1 and 2 solutions.

The proofs of the four theorems are in [PROOF.md](PROOF.md).

## Prior work

- S. Rabinowitz, E. Suppa, A. Altıntaş, F. van Lamoen, *Rabinowitz Conics Associated with a Triangle*, Int. J. Computer Discovered Math. 5 (2020), 1–12, [PDF](https://www.journal-1.eu/2020/RabinowitzConic.pdf): the conic, the question, and the circle for the equilateral triangle.
- F. van Lamoen, *Rabinowitz circles*, Int. J. Geometry 10 (2021), No. 2, 67–73, [PDF](https://ijgeometry.com/wp-content/uploads/2021/03/5.-67-73.pdf): the answer to that question, with a different proof. The P-conics of the two Bickart points are circles of the same size, and their centres are the foci of the Steiner inellipse.
- C. Kimberling, *Bicentric Pairs of Points*, [web page](https://faculty.evansville.edu/ck6/encyclopedia/BicentricPairs.html): the foci of the two Steiner ellipses are the pairs PU(116) and PU(118), with coordinates by P. Moses.
- R. Garcia, L. G. Gheorghe, P. Moses, D. Reznik, *Triads of Conics Associated with a Triangle*, KoG 26 (2022), [doi 10.31896/k.26.2](https://doi.org/10.31896/k.26.2): the hyperbolas, their second common point, the pair of Proposition 22 with an equation for it, the conjecture and the questions.

For the lemma and the three questions of 2022 we found no earlier source on 23 December 2026. We made some web searches and a few queries in zbMATH and DataCite. We looked at the entries for these foci and for X₅₅ in Kimberling's *Encyclopedia of Triangle Centers*, at the papers of Rabinowitz of 2025 and 2026 in two journals (mostly by word search), and at some public lists of results by other AI-assisted projects.

**Not read, and it could matter:** Bickart's own paper and the older literature on these foci.

## Checking

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) tests the lemma and Theorem 1 in fractions, and the other statements from the definitions with 50 digits, on random triangles ([check.out](check.out)). These are tests, not a proof. [figure.py](figure.py) draws the picture. There has been no peer review.

## Use of AI

The proofs, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite the authors of the papers of 2020 and 2022 for the questions, and Floor van Lamoen for the circles of Theorem 1.
