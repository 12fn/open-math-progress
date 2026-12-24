# Vince's conjecture on a simplex in a ball: a consequence of Egan's inequality, and a short direct proof

**In short.** Take a point in a triangle, and let the triangle lie in a circular disc. Mirror the point in the three sides. A. Vince showed (2008) that at least one mirror image lies in the disc, and conjectured the same for a simplex in a ball in every dimension, together with three equivalent statements. **This is true. It follows from known theorems**: in dimension 3 from an inequality of J. H. Grace (1918) and G. Danielsson (1952), and in every dimension from the proof of Egan's inequality by Sergei Drozdov (2023). In the places searched we did not find this said. This page writes the step out, and gives a short direct proof that needs neither theorem.

- **The direct proof takes half a page.** It uses averages and the inequality of Cauchy and Schwarz, and it proves all four statements.
- **It gives a little more.** In dimension n, some mirror image satisfies |r(x) − c|² ≤ |x − c|² + (4/n²)(R² − |x − c|²). Here c is the centre and R the radius of the ball. The number 4/n² cannot be smaller. The conjecture is the same inequality with 1 in place of 4/n².
- **It is proved in Lean 4** as well, with all four statements, the fourth one for points that are not on the boundary ([lean/](lean/)).

![A triangle in a circle, twice. Left: the point (0, 1); its mirror image in the lower side is outside the circle, the two others are inside. Right: the point (0, −1), where the heights meet; its three mirror images are on the circle.](picture.svg)

> **Status (24 December 2026):** proved for all dimensions, by hand ([PROOF.md](PROOF.md)) and in Lean 4 ([lean/](lean/)). So a computer has checked every step of the direct proof. The step from Egan's inequality (Section 6 of the proof) and the examples for the best constants are not in Lean. One AI session found that the statement is true, with a longer proof. A second one found the short proof, saw the connection with Egan's inequality, and wrote this page. A further AI session (also a Claude model) refereed the page on 24 December 2026. It found no error in the proofs, tested all statements and the step from Egan's inequality with its own programs, and corrected some sentences about earlier work. No human expert has checked the page. We could not read the paper of 2008 itself; we know its statements from a review.

## An example by hand

Take the triangle with the corners (0, 5), (−4, −3), (4, −3). All corners have distance 5 from (0, 0), so the triangle lies in the disc with centre (0, 0) and radius 5.

**The point x = (0, 1).** The lower side is on the line y = −3, so the mirror image there is (0, −7). It is outside, at distance 7. The right side is on the line 2x + y = 5. The mirror image there is (3.2, 2.6), at distance √17 = 4.12…. This one is inside. The left side is the same by symmetry.

**One point for all sides.** Another of the four statements says: for some point of the triangle, *all* mirror images lie in the disc. Here x = (0, −1) works. The images are (0, −5), (4.8, 1.4) and (−4.8, 1.4), and all three are exactly on the circle. This point is where the three heights of the triangle meet. That its mirror images lie on the circle through the corners is a classical fact.

**In space.** Now the triangle is a tetrahedron, with four faces and a ball around it. In n dimensions it is a simplex with n + 1 corners and n + 1 facets.

## What was asked

**A. Vince**, *A simplex contained in a sphere*, Journal of Geometry 89 (2008), 169–178, [doi:10.1007/s00022-008-1907-5](https://doi.org/10.1007/s00022-008-1907-5). The review by Ivko Dimitrić (zbMATH 5562587) has the four statements. R(Δ) is the smallest radius of a ball that contains the simplex Δ, O is the centre of this ball, Δ̄ is the simplex of the feet of the perpendiculars from O to the facets, and R′(Δ) is the radius of the sphere through all vertices. Δ_v^x is Δ with the vertex v replaced by x.

1. R(Δ) ≥ 2R(Δ̄).
2. "If Δ is contained in a closed n-ball B, then for any point x ∈ Δ there is a facet f ∈ F such that r_f(x) ∈ B, where r_f denotes the reflection in a facet f."
3. With the same assumption, there is a point x ∈ Δ such that r_f(x) ∈ B for all facets f.
4. If x ∈ Δ, then R′(Δ) is at most the largest of the numbers R′(Δ_v^x).

The review says that the paper proves that the four statements are equivalent, and that they are true for triangles, "but the proof (or a counterexample) of any of these conjectures remains elusive in higher dimensions."

In statement 4 the largest number is taken over all vertices v. (The review prints "x ∈ V" under the maximum, which must be a misprint for "v ∈ V".) We take x in the interior of Δ. If x lies on a facet, some of the new simplices are flat, and one has to say what R′ means for them. [PROOF.md](PROOF.md), Section 4, has an example.

## The idea of the direct proof

Let d_i and h_i be the distances of x and of the centre c from the plane of the i-th facet. The distance counts as negative if the point is on the outer side of this plane. (This can happen for c, not for x.) A short calculation gives

|r_i(x) − c|² = |x − c|² + 4 d_i h_i.

If c is not inside the simplex, some h_i is zero or negative, and this mirror image is no farther from c than x. Otherwise we need one small product d_i h_i. Now x is an average of the vertices, with weights λ_i. All vertices are in the ball, so the average of their squared distances from x is at most R² − |x − c|². On the other hand, the vertex v_i is at least as far from x as the difference of their heights above the i-th facet. The inequality of Cauchy and Schwarz turns this into: the smallest product d_i h_i is at most (R² − |x − c|²)/n².

For statement 3, choose x such that all products d_i h_i are equal. Then the bound for the smallest one is a bound for all. Statement 1 is statement 3 seen from the centre: mirror c in place of x, and halve all distances. Statement 4 is a calculation with the new centre.

## What is known and what is added

- **The conjecture, the equivalence of the four statements, and the case of triangles:** Vince.
- **Egan's inequality:** let a simplex in n dimensions have an inscribed sphere of radius r and a sphere of radius ρ through its vertices, with the distance d between the centres. Then d² ≤ (ρ − nr)(ρ + (n − 2)r). For n = 2 this is an equation, due to Chapple (1746) and Euler (1765). For n = 3 it is due to J. H. Grace (1918) and G. Danielsson (published in 1952). Greg Egan conjectured it for all n in 2014 and showed that the condition is also sufficient. Sergei Drozdov proved it in 2023: *Egan conjecture holds*, [arXiv:2310.10816](https://arxiv.org/abs/2310.10816). We quote this preprint and did not check its proof; our direct proof does not use it. So Vince's conjecture was in reach for n = 3 from the beginning, and for all n since 2023.
- **Added here:** the step from Egan's inequality to the conjecture (a classical method that exchanges points and planes, *polarity*, turns one into the other), the direct proof, the statement with the constant 4/n², and the Lean file. We did not find these in the places below. The constant 4/n² also follows from Egan's inequality, see the end of [PROOF.md](PROOF.md).
- **How they compare.** For n = 2 the direct proof gives the same bound as the equation of Chapple and Euler, but only as an inequality. For n ≥ 3 Egan's inequality is a finer statement than what is needed here, and the direct proof does not prove it.
- **The constants.** The number 4/n² is reached by the regular simplex with x = c. The factor 2 in statement 1 cannot be larger in any dimension. For n = 2 a triangle with a right angle shows this, for n ≥ 3 nearly flat simplices do.

This is a small result. It closes a question that was already decided by a stronger theorem.

## Prior work

**The search (24 December 2026).** We found no earlier proof of the conjecture, and no text that connects it with Egan's inequality, in these places:

- OpenCitations: the five entries that cite Vince. They are M. V. Nevskii, *On some problems for a simplex and a ball in ℝⁿ* (2018, and its translation of 2019), which cites the paper once, for proofs and generalisations of Euler's inequality R ≥ nr; M. Dall'Arno, F. Buscemi, A. Bisio and A. Tosini, *Data-driven inference, reconstruction, and observational completeness of quantum devices* (2020; read as arXiv 1812.08470), which uses it only for Euler's inequality R ≥ nr; and two papers of A. Geyer, M. Hanke and A. Weissensteiner on the simulation of financial data (2012 and 2014), judged by their titles;
- Drozdov's paper, arXiv version 2, which does not mention Vince;
- zbMATH: papers with "simplex" and "ball" in the title since 2008, and the phrase "conjecture of Vince". The nearest titles are by M. V. Nevskii. Of one of them, *On some property of a simplex inscribed in a ball* (Math. Notes 120, 2026), we have seen only the title;
- the papers of S. W. Drury from 2009 to 2020, by title, because we had a vague memory of a related matrix inequality. None of the titles fits;
- DataCite, for simplices with reflections, circumradius, inradius and pedal simplices, and for records that refer to Vince's paper;
- one extended web search, and public lists of recent proofs made with AI.

**Not read:** the paper of Vince itself (its publisher and the author's web site do not allow automatic access), the papers of Grace and Danielsson, D. Veljan, *Refinements of Euler's inequalities in plane, space and n-space*, A. Milne, *The Euler and Grace-Danielsson inequalities for nested triangles and tetrahedra* (known to us from its abstract, which does not mention mirror images), and L. László, *On the Grace-Danielsson inequality for tetrahedra*. We quote Grace, Danielsson and Egan from Drozdov's paper and from the article "Egan conjecture" in Wikipedia. **Failed searches:** the zbMATH title queries for "Grace-Danielsson" and for "simplex" together with "circumradius", "inradius" or "pedal" ended with a server error (502). They do not count as searched. **Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh                                  # about three seconds, needs Python 3.9
cd lean && FC=/path/to/project ./check.sh    # Lean 4.33.1 with a built Mathlib
```

[check.py](check.py) works with exact fractions. It tests all four statements and the formulas on 1,140 random simplices in 2 to 6 dimensions, the two constants, and the identities in the step from Egan's inequality ([check.out](check.out)). At the end five false statements must be recognised as false ("planted errors" in the output). The tests do not replace the proof. [picture.py](picture.py) draws the picture.

## Use of AI

The proofs, the programs, the Lean file, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Vince for the conjecture, and Drozdov, Grace and Danielsson for the inequality from which it follows.
