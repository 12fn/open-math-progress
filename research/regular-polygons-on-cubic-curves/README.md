# Can a regular pentagon slide along a cubic curve?

**In short.** A *cubic* is a curve given by an equation of degree 3 in x and y, for example 2y² = (x − 1)(4x² − 3). Take a regular pentagon with all five corners on such a curve. **Can it move, and perhaps grow or shrink, so that all five corners stay on the curve?** It can if the cubic is a circle together with a line: the pentagon turns in the circle. But this cubic falls into two simpler curves. In 2022 Hans Dirnböck and Gunter Weiss conjectured that no *irreducible* cubic, that is one that does not fall apart, allows such a motion. **The conjecture is true**, also for hexagons: an irreducible cubic contains only finitely many regular pentagons and hexagons. Regular polygons with seven or more corners are easy: an irreducible cubic contains none at all. We also list all cubics that do allow a motion.

![Four cubics, each with a regular pentagon. An oval with a second branch: one pentagon. A circle and a line, three parallel lines, three lines through one point: the pentagon is shown in three positions](figure.svg)

> **Status (23 December 2026):** both proofs, here and in [LIST.md](LIST.md), were refereed by another AI session, which found them right. Nothing is in Lean, and no human expert has checked it. We found no earlier proof in a small search, but we do not claim to be first. More: [checking](#checking), [prior work](#prior-work).

## The statement

The source says on page 57:

> **Conjecture 1** There is no irreducible cubic carrying a one-parameter set of regular pentagons.

It does not define "one-parameter set". The sentence before it speaks of "a one-parameter set of similar cubics" through the pentagons of one circle. That is the same motion, seen from the pentagon. Page 61 speaks of a "similarity-motion", so the size may change. We use the weakest meaning: *infinitely many different regular pentagons with all corners on the same cubic*. Every continuous motion gives infinitely many, so this covers it.

**Theorem 1.** Let n ≥ 5, and let F be a real polynomial of degree 3 in x, y. If the curve F = 0 contains the corners of infinitely many regular n-gons, then F is reducible.

For n ≥ 7 more is true, and it is easy: one regular n-gon is enough. Its corners lie on a circle, and by Bézout a circle and an irreducible cubic have at most 6 common points. So the interesting cases are n = 5 and n = 6. The proof below treats all n ≥ 5 together.

*Irreducible* means the same over the real and over the complex numbers here. If a real cubic splits over ℂ, it has one or three linear factors. Conjugation permutes them, so one of them is real up to a factor.

**Theorem 2.** The cubics with infinitely many regular n-gons are exactly these:
- n ≥ 5: a circle and any line (the polygon turns);
- n = 5 or 6: the three lines through the corners of one regular n-gon that are parallel to one of its sides (it slides);
- n = 5: an axis of a regular pentagon and two lines through the other four corners that meet on this axis: two sides (extended) or two diagonals (it grows from the common point);
- n = 6: the three long diagonals of a regular hexagon (it grows).

The proof of Theorem 2 is in [LIST.md](LIST.md). It continues the proof below.

## Five conditions

Write w = x + iy, F_w = (F_x − iF_y)/2 and F_w̄ = (F_x + iF_y)/2. Put h = F_ww̄ = (F_xx + F_yy)/4, which is real. The numbers p = F_www̄ and q = F_w̄w̄w̄ are constant, and not both are 0. Let the polygon have the centre c and the corners c + ωᵏz, where ω = e^{2πi/n} and r = |z| > 0.

In the Taylor expansion of F(c + ωᵏz) the term with zᵃz̄ᵇ has the factor ω^{(a−b)k}, and |a − b| ≤ 3. All n values are 0 exactly if, for each remainder of a − b modulo n, the terms with this remainder add up to 0 (discrete Fourier transform). For n ≥ 5 this means, at the point c:

- (0) F + h r² = 0;
- (1) 2F_w + p r² = 0;
- (2) 3F_ww z² + q z̄³ = 0 if n = 5 (because −3 and 2 have the same remainder), and F_ww = 0 if n ≥ 6;
- (3) Re(q̄z³) = 0 if n = 6, and q = 0 if n ≥ 7.

**Example.** Let F = (x − 1)(4x² − 3) − 2y² and n = 5. Then p = q = 3, F_ww = 6x − 1, h = 6x − 3. By (1), y = 0 and 3r² = 3 + 8x − 12x². By (2), r = |6x − 1|. So 120x² = 44x, that is x = 0 or x = 11/30. Only x = 0 satisfies (0). Then r = 1 and z⁵ = 1. So this curve contains exactly one regular pentagon, the one in the picture. The curve is irreducible, because (x − 1)(4x² − 3)/2 is not the square of a polynomial.

## Proof of Theorem 1

**Step 1: one centre c belongs to infinitely many polygons.** If p ≠ 0, (1) gives only one r. So F is 0 at infinitely many points of one circle. The circle is irreducible, so F is the circle times a linear factor.

If p = 0, then q ≠ 0, so n ≤ 6. For n = 5, (2) gives r = 3|F_ww|/|q| and then z⁵, so there are at most five z, a contradiction. For n = 6, (3) allows six directions, so infinitely many r occur. By (0) and (1), F, h and F_w are 0 at c, and F_ww = 0 by (2). So F = Re(q̄(w − c)³)/3: three lines through c at 60° to each other.

From now on infinitely many centres occur.

**Step 2: n ≥ 6.** By (2) all centres satisfy F_ww = q̄c + pc̄ + const = 0. This real-linear system has infinitely many solutions but is not trivial. So the solutions form a line, and |p| = |q| ≠ 0. By (3) this is impossible for n ≥ 7.

**Step 3: n = 5.** *p ≠ 0:* otherwise h is a constant, and (1) reads q̄c²/2 + ec + hc̄ + g = 0 with constants e, g. For h = 0 it has at most two solutions. For h ≠ 0 it gives c̄ as a polynomial of degree 2 in c. Put this into the conjugate equation: c is a root of a polynomial of degree 4. Both contradict infinitely many centres. *q ≠ 0:* otherwise (2) reads pc̄ + const = 0, which allows one centre.

Turn the plane and scale F so that p = 1. Then h = 2x + const. By (1) and (2), all centres satisfy F_y = 0 and A = 0, where

A = F_x + (9/|q|²)|F_ww|².

Suppose that F_y is not the zero polynomial. The Laplacian of F_y is 4h_y = 0. The Laplacian of A is at least 4h_x = 8, because |F_ww|² is a sum of two squares of linear functions. So A is not a constant multiple of F_y. Both have degree at most 2 and infinitely many common zeros. By Bézout they have a common factor, and it must be linear. The remaining factors have at most one common zero. So all centres except at most one lie on a line.

If F_y = 0, F is a cubic polynomial in x alone and has a real root. So F is reducible.

**Step 4: infinitely many centres on a line (n = 5 or 6).** Again let p = 1. Let c(t) run along the line with speed 1, let κ be the real part of c′, and put ρ(t) = −2F_w(c(t)). At infinitely many t we have ρ = r² by (1) and F = −hρ by (0). So the polynomial ρ is real, and F = −hρ on the whole line. Along the line h′ = 2κ and F′ = 2Re(F_w c′) = −κρ. Differentiate F = −hρ:

κρ = −hρ′.

If κ ≠ 0, shift t so that h = 2κt. Then ρ = −2tρ′. Here ρ is not the zero polynomial, because r > 0. Comparing the leading coefficients gives 1 = −2 deg ρ, a contradiction. So κ = 0. Let the line be x = 0. Then h is constant on it, and hρ′ = 0.

*Case A: h = 0 on the line.* Then F = −hρ = 0 there, so x divides F.

*Case B: h ≠ 0.* Then ρ is constant on the line, and so are F and F_w. The function F_ww is linear along the line, and |F_ww| is constant by (2). So F_ww is constant too. Write F = a₀(y) + a₁(y)x + a₂(y)x² + a₃x³. We know now that F, F_x, F_xx − F_yy are constant for x = 0. So a₀, a₁, a₂ are constant, and F is a cubic polynomial in x alone, hence reducible. ∎

## What is not treated

Squares and triangles: there the remainders mix in another way, and this proof does not work. We did not study them. An equilateral triangle can move on an equilateral hyperbola; the source starts from this fact.

## Prior work

- **The source:** H. Dirnböck, G. Weiss, *János Bolyai's Angle Trisection Revisited*, KoG 26 (2022), 52–61, [doi 10.31896/k.26.5](https://doi.org/10.31896/k.26.5).
- **Our search** (23 December 2026): a few web searches, one DataCite query ("regular pentagons" and "cubic"), and public lists of results by other AI-assisted projects. We found nothing relevant. The tools are standard, and experts in kinematics may know the result.

One small arXiv query (regular pentagons and cubic) gave nothing on this question. No citation index was searched. Worth looking up: regular polygons inscribed in cubics or other algebraic curves; similarity motions with several points on one curve; papers that cite the source.

## Checking

One AI session found a proof. A second one refereed it, found it right, and sketched the list of Theorem 2. A third one did every step again from the start, shortened Steps 2 and 3, proved Theorem 2, added the example, and wrote this text. A fourth one refereed this text and the list with its own exact tests, found both proofs right, and asked for small additions, which are made here. There has been no peer review.

```sh
sh check.sh        # less than a second, needs Python 3.9
```

[check.py](check.py) tests the conditions (0) to (3) on random cubics for n = 5 to 12, the example, the formulas of Step 3 and of Theorem 2, and all families ([check.out](check.out)). It uses exact fractions for formulas and floating point numbers for corners. These are tests, not a proof. [figure.py](figure.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Dirnböck and Weiss for the conjecture.
