# Polynomials with few distinct roots must be large somewhere on the unit circle

**In short.** Take a polynomial of degree n whose first and last coefficients are 1 in absolute value. If it has only r distinct roots, how small can its largest absolute value on the unit circle be? S. V. Konyagin and V. F. Lev conjectured in 2002 that it is at least 2^(n/r), and proved this with e^(1/4) = 1.28 in place of 2. **The conjecture is true.**

- **The bound cannot be improved.** The polynomials (z^r − c)^(n/r) with |c| = 1 reach it, and up to a constant factor no others do.
- **The proof takes about one page** and uses only calculus on the circle: a lemma about lengths, and the Cauchy–Schwarz inequality. The conjecture is also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof.
- **It gives a little more.** Move the roots to the unit circle. Then the polynomial has one local maximum between any two neighbouring roots. Already the average of these maxima (in the sense of the geometric mean, weighted with the lengths of the arcs) reaches the bound.
- **The inequality was within reach since 1994.** It also follows in a few lines from a theorem of V. N. Dubinin about planes with radial slits. We found no place where this is said.

![Top: the absolute value on the unit circle of two polynomials of degree 6 with three distinct roots. For (z³ − 1)² all three hills have the height 4. For roots at 0°, 80° and 200° with multiplicities 3, 1 and 2 the largest value is 7.4. Bottom: the slope function of the proof on the three arcs; the lengths of the three parts above a level t always have the sum π − 2 arctan t.](picture.svg)

*Status (24 December 2026): settled, the conjecture is true. Proved by hand ([PROOF.md](PROOF.md)), and the conjecture itself also in Lean 4 for all polynomials. One AI session picked the question and found a first proof, through slit maps. A second AI session read the paper, checked that proof, found the shorter one, and wrote the Lean file and this page. A third AI session (also a Claude model) refereed the proof, the program, the Lean statements and this page on 24 December 2026. It derived every step again and found no error in the proof. It corrected what this page said about earlier work, above all for Theorem 3. No human expert has checked the page. We found no earlier answer in the places searched, see [prior work](#prior-work).*

## An example by hand

Take P(z) = (z − 1)²(z + 1). The degree is n = 3, and there are r = 2 distinct roots, 1 and −1. The conjecture says: somewhere on the unit circle |P(z)| ≥ 2^(3/2), that is |P(z)|² ≥ 8.

Let z be on the unit circle with real part x. Then |z − 1|² = 2 − 2x and |z + 1|² = 2 + 2x. So

|P(z)|² = (2 − 2x)² (2 + 2x).

At x = −1/3 this is (8/3)² · (4/3) = 256/27 = 9.48. This is more than 8.

Now try to do better with (z − 1)³(z + 1)³ = (z² − 1)³, degree 6 and again two roots. Here |P(z)|² = ((2 − 2x)(2 + 2x))³ = (4 − 4x²)³. The largest value is 64, at x = 0. So the largest |P| is 8 = 2^(6/2), exactly the bound.

**Why must it be large at all?** Take a polynomial with first coefficient 1 and all roots on the circle. The logarithm of |P(z)| is positive where |P(z)| is above 1 and negative where it is below 1. Its average over the whole circle is 0. Near each root it goes down to −∞. So it must be positive somewhere else. If there are few roots, their multiplicities are high on average. Then the valleys are wide, and some hill between them must be high.

## What was asked

**S. V. Konyagin and V. F. Lev**, *On the maximum value of polynomials with given degree and number of roots*, Chebyshevskii Sbornik 3, no. 2(4) (2002), 165–170, [zbMATH 5032194](https://zbmath.org/5032194). We read the [authors' version](http://math.haifa.ac.il/seva/Papers/polymax.dvi) of 6 pages, dated January 2003. M(P) is the maximum of |P(z)| for |z| = 1, and r(P) is the number of distinct roots.

> "**Conjecture 1.** Let P ∈ C[z] be a polynomial of degree n = deg P > 0 with r = r(P) distinct roots. Then M(P) ≥ √|a_0 a_n| 2^(n/r), where a_n and a_0 are the leading coefficient and the constant term of P."

The authors proved the inequality with e^(n/(4r)) and remarked that their method gives some constant larger than e^(1/4). They also gave the polynomials a(z^r + c)^(n/r) with |c| = 1, for which the conjectured bound is reached. They showed that the roots may be moved to the unit circle. They also proved the conjecture in these cases: all roots have the same multiplicity; the directions of the roots are equally spaced; the roots lie in at most two directions from 0. And they gave an equivalent form with weights: for r points on the unit circle and weights p_j ≥ 0 with sum r, some z on the circle has ∏ |z − z_j|^(p_j) ≥ 2.

## The answer

**Theorem 1.** Conjecture 1 is true. Equality holds exactly for P(z) = a(z^r − c)^(n/r) with |c| = 1, where r divides n.

**Theorem 2.** Let z_1, …, z_r be different points on the unit circle with positive weights w_1, …, w_r of sum 1. Let U(z) = Σ w_j log|z − z_j|, let L_1, …, L_r be the lengths of the arcs between neighbouring points, and m_1, …, m_r the maxima of U on these arcs. Then

(L_1 m_1 + … + L_r m_r)/(2π) ≥ (log 2)/r,

with equality only for a regular r-gon with equal weights.

**Theorem 3.** If P has two distinct roots with multiplicities p and q, then M(P) ≥ √|a_0 a_n| · 2ⁿ √(p^p q^q/nⁿ). This is sharp for (z − 1)^p(z + 1)^q. For p = 2, q = 1 it is the number √(256/27) = 3.08 from the example.

## The idea of the proof

Walk along the circle and look at the height U. Let h(θ) be twice its slope at the angle θ. On every arc between two neighbouring roots, h falls from +∞ to −∞. Fix a height t ≥ 0, and look at the part of each arc where h is above t. It is a piece at the beginning of the arc, with a length x_k (picture, bottom).

1. **The sum of these lengths does not depend on the points and the weights.** It is always π − 2 arctan t. One sees this from a classical fact: the average of a harmonic function over a circle is its value at the centre.
2. **The hills are high if the pieces are long.** How far U lies below its maximum m_k, integrated over the rising part of the arc, is one quarter of the integral of x_k(t)² over all t ≥ 0. The falling part is treated in the same way.
3. **The sum of r squares is smallest if all pieces are equal** (Cauchy–Schwarz). Then it is (π − 2 arctan t)²/r.

As the mean of U over the circle is 0, the sum of all L_k m_k is at least C/r, with a constant C that does not depend on anything. For r = 1 there is equality, and one reads off C = 2π log 2.

## What is known and what is added

- **From the paper:** the conjecture, the polynomials that reach the bound, the step to roots on the unit circle, the special cases above, and the bound with a smaller constant.
- **Theorem 3 is a special case of a known theorem.** B. Farkas, B. Nagy and S. G. Révész (*A minimax problem for sums of translates on the torus*, Trans. London Math. Soc. 5 (2018), 1–46, [doi:10.1112/tlm3.12010](https://doi.org/10.1112/tlm3.12010); Theorem 13.3 of the preprint [arXiv:1512.09169](https://arxiv.org/abs/1512.09169)) fix the multiplicities and the cyclic order of points on the circle, and ask for the points with the smallest maximum. They prove that there is exactly one best choice up to rotation, and that it is the one where all hills have the same height. For two points these are opposite points, by symmetry. Theorem 3 only adds the value.
- **Known since 1994:** if one removes from the plane r radial rays that all begin at distance 1 from 0, then the *conformal radius* at 0 is at least 4^(1/r), the value for equal angles. (This number says how large the remaining region is, seen from 0. For a disc with the centre 0 it is the usual radius.) This is due to V. N. Dubinin. Section 7 of PROOF.md shows how the inequality follows from it. In this sense the conjecture is a corollary of a known theorem.
- **Step 1 is known in another form.** It is a case of Löwner's lemma: if B is a finite Blaschke product with B(0) = 0, then the points of the unit circle that B sends into a given arc form a set as long as this arc. (We quote this from memory.) A theorem of G. Boole on sums of fractions on the line is of the same type.
- **Not found elsewhere:** the statement that the conjecture is true, the direct proof, the cases of equality in Theorem 1, and Theorem 2.
- **Not answered:** a formula for the best bound for given multiplicities when there are three or more roots. Theorem 1 is then not sharp unless all multiplicities are equal. The theorem of Farkas, Nagy and Révész describes the best points by equal hills. Section 7 of PROOF.md expresses the best bound by the conformal radius of a plane with slits.

This settles a question from a short note. We do not claim that it is a deep result.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- the survey of V. N. Dubinin, *Methods of geometric function theory in classical and modern problems for polynomials*, Russian Math. Surveys 67:4 (2012), 599–684, [doi:10.1070/RM2012v067n04ABEH004803](https://doi.org/10.1070/RM2012v067n04ABEH004803), searched in the full text: neither Konyagin nor Lev is named, and there is no bound by the number of distinct roots on the circle. Its page 664 quotes the theorem about slits;
- DataCite: records by Konyagin, by Lev and by Dubinin, and records on distinct roots, dissymmetrization, polynomials with multiplicities on the unit circle, and capacities of stars, by title;
- zbMATH: searches for the title words of the source and for polynomials with few distinct zeros;
- one extended web search with the title of the source;
- our own list of results, and public lists of recent proofs made with AI.

**Near by.** Several papers study the smallest possible maximum of sums of translates of concave functions. For the function log|2 sin(θ/2)| and fixed weights these are the sums U of Theorem 2. The referee read the main theorems of two of them: the paper of B. Farkas, B. Nagy and S. G. Révész quoted above, and B. Nagy and S. G. Révész, *On the weighted trigonometric Bojanov–Chebyshev extremal problem* ([arXiv:2309.06083](https://arxiv.org/abs/2309.06083), 2023). They fix the weights, move the points, and show that the best points have equal hills. For unequal weights we found no value there and no lower bound by the number of points, so we see no short way from them to Theorem 1 or 2. For equal weights the regular r-gon is best; this is due to D. P. Hardin, A. P. Kendall and E. B. Saff (2013), for all concave even functions, as quoted in the first of these two papers. P. C. Fenton (2000) began this theory on an interval.

**Not searched:** GitHub, Crossref, Google Scholar, and lists of papers that cite the source (it has no DOI that we know of). We have not read Dubinin's paper of 1994 itself (*Symmetrization in the geometric theory of functions of a complex variable*, Russian Math. Surveys 49:1 (1994), 1–79).

## Checking

```sh
sh check.sh        # about one second, needs Python 3.9
cd lean && FC=/path/to/project ./check.sh   # about five seconds, needs Lean 4.33.1 with a built Mathlib
```

[check.py](check.py) checks the example with exact fractions. With floating-point numbers it tests the lemma about lengths, the formula of step 2, Theorems 1 and 2 for random points, weights and roots, Theorem 3 for five pairs of multiplicities and 40 angles each, and the cases of equality ([check.out](check.out)). Four false statements must be recognised as false ("planted errors" in the output). These are tests of the formulas and not a part of the proof. [picture.py](picture.py) draws the picture.

The folder [lean/](lean/) has the proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. It contains Conjecture 1 for all polynomials, the inequality of Theorem 2, and the polynomials (z^r − 1)^m that reach the bound. Not in Lean are the cases of equality in Theorems 1 and 2 (so also the statement that no other polynomials reach the bound), and Theorem 3.

## Use of AI

The proofs, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Konyagin and Lev for the conjecture, Dubinin for the theorem about slits, and Farkas, Nagy and Révész for the best points with given multiplicities.
