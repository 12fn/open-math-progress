# Convex sets with one interior lattice point: two conjectures on the width

**In short.** Take squared paper and mark every crossing of the lines. These points are the *lattice points*, and neighbours have distance 1. Now draw a convex shape (a shape without dents) which has exactly one lattice point O in its interior. Lattice points on the border are allowed. The *width* of the shape is the width of the narrowest corridor between two parallel walls into which it fits. How wide can such a shape be, and how small can its area be for its width? Two conjectures give answers:

- **M. A. Hernández Cifre, P. R. Scott and S. Segura Gomis (1997):** if O is also the centre of gravity of the shape, then the width is at most √5 ≈ 2.23607, and only one quadrilateral reaches this value.
- **P. W. Hillock and P. R. Scott (2002):** the area divided by the cube of the width is always at least about 0.24257, and an equilateral triangle found by the authors is best.

**Both are false, but only by a little.** There is a quadrilateral with width 2.2404…, and a larger equilateral triangle with the ratio 0.24117. Both can be checked by hand.

![Two shapes on the lattice. Left: a quadrilateral P, Q, R, S around the lattice point O, with the narrowest strip of width 2.2404. Right: an equilateral triangle around O with one side on the line x + 7y = 6 and height 2.3940](figure.svg)

*The two examples. In the left picture the points (1, 0), (0, 1) and (−1, −1) seem to lie on the border. They are just outside, too close to see. In the right picture (−1, 1), (−1, 0) and (0, −1) lie exactly on the sides.*

> **Checking status (23 December 2026):** short hand proofs, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. That referee found them sound, corrected a quotation, and added the simple examples shown here and the family of quadrilaterals. These additions were proved again and tested when this page was written. The text of this page, with all proofs, was then refereed once, by another AI session, against page images of the two sources and with its own exact programs. It found no error in the proofs. Its corrections, all small, are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier counterexample. But the conjectures are more than 20 years old and our search was limited, so an earlier answer may exist. In particular we could not read a paper of 2000 on nearly the same subject. See [Not checked](#not-checked) and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The sources

**[H]** M. A. Hernández Cifre, P. R. Scott, S. Segura Gomis, *On the centre of gravity and width of lattice-constrained convex sets in the plane*, Beiträge zur Algebra und Geometrie 38 (1997), no. 2, 423–427. On page 425, with ω for the width:

> **Conjecture 1.** Let K ⊂ E² be a convex set, which does not contain any other point of the integer lattice **Z**² in its interior besides the origin O; if the centroid of K lies at O, then ω(K) ≤ √5 when the equality sign is attained if and only if K is the quadrilateral K₀ shown in Figure 2.

K₀ has the corners (−1, −1), (4/3, −2/3), (2/3, 2/3), (−2/3, 4/3) (page 424). The authors used it to refute an older conjecture of Scott (1982) with the smaller bound 3/√2 = 2.1213…

**[HS]** P. W. Hillock, P. R. Scott, *Inequalities for lattice constrained planar convex sets*, J. Inequal. Pure Appl. Math. 3 (2002), no. 2, Art. 23. On page 4, with A for the area and w for the width:

> **Conjecture 4.1.** Let K ∈ 𝒦² with G(K°, Γ′) = 1. Let O be the circumcentre of K in (4.2). Then
>
> (4.1) A/w³ ≥ (1/√3) · 4/(√2(5 + √3)) ≈ 0.243, ℰ₁ (Figure 6.1b),
>
> (4.2) A ≤ α ≈ 4.05, 𝒬₁ (Figure 6.1f).

Here G(K°, Γ′) is the number of points of Γ′ in the interior of K, and ℰ₁ is an equilateral triangle of width √2(5 + √3)/4 ≈ 2.38014. The page prints Γ′, which in this paper is another lattice, larger by the factor √2. But the title of the section, "Conjectures for sets containing one interior lattice point", and the text on page 5, "for a set K ∈ 𝒦² with G(K°, Γ) = 1", show that the usual integer lattice Γ is meant. (With Γ′ the inequality would fail already for a copy of ℰ₁, enlarged by the factor √2.)

**We treat (4.1) only.** We say nothing on (4.2).

## Example 1, by hand

Take the quadrilateral K with the corners

**P = (−303, −300), Q = (396, −196), R = (202, 200), S = (−194, 396), all divided by 300.**

We calculate without the divisor. So the lattice points are now the points whose coordinates are multiples of 300.

**The centroid is O.** We have Q + S = (202, 200) = R and P = −(3/2)R. So the line PR passes through the midpoint R/2 of QS, and the triangles PQR and PRS have the same area. The centroid of K is therefore the mean of the two centroids (P + Q + R)/3 and (P + R + S)/3. The sum 2P + 2R + (Q + S) is −3R + 2R + R = 0.

**The sides.** A point (x, y) is in the interior of K if and only if it satisfies these four conditions:

| side | condition |
|---|---|
| PQ | 104x − 699y < 178188 |
| QR | 396x + 194y < 118792 |
| RS | 196x + 396y < 118792 |
| SP | −696x + 109y < 178188 |

**O is the only lattice point inside.** The lowest corner is P, so all interior points have y > −300. From the other corners we see y ≤ 396 and −303 ≤ x ≤ 396. So for a lattice point only y = 0 or 300 and x = −300, 0 or 300 are possible.

- (300, 0): in QR the left side is 118800, too large (by 8). For (300, 300) it is larger still.
- (0, 300): in RS the left side is 118800, too large.
- (−300, 0): in SP the left side is 208800, too large. For (−300, 300) it is larger still.

**The width.** The narrowest corridor of a polygon always has one wall along a side (see [PROOF.md](PROOF.md)). So we need for each side the distance of the farthest corner. It is the number in the third column, divided by the length of the side, and by 300.

| side | farthest corner | difference of the values | length² of the side | width² |
|---|---|---:|---:|---:|
| PQ | S | 475168 | 699² + 104² = 499417 | 5.0233 |
| QR | P | 296980 | 396² + 194² = 194452 | 5.0396 |
| RS | P | 296980 | 396² + 196² = 195232 | **5.0195** |
| SP | Q | 475168 | 696² + 109² = 496297 | 5.0549 |

For instance 296980² = 88197120400 is larger than 5 · 300² · 195232 = 87854400000. All four values are larger than 5. So the width of K is larger than √5.

## Example 2, by hand

Take the equilateral triangle with these sides: one lies on the line x + 7y = 6, which passes through (−1, 1). The other two sides have this direction turned by 120° and by 240°. They pass through (−1, 0) and (0, −1). The interior of the triangle is given by

- x + 7y < 6,
- −(1 + 7√3)x − (7 − √3)y < 1 + 7√3, in decimals −13.12x − 5.27y < 13.12,
- (7√3 − 1)x − (7 + √3)y < 7 + √3, in decimals 11.12x − 8.73y < 8.73.

The corners are about (−1.426, 1.061), (−0.396, −1.505) and (1.311, 0.670). So only lattice points with coordinates −1, 0, 1 are possible.

- (−1, 1), (0, 1), (1, 1) give 6, 7, 8 in the first line: not inside.
- (−1, 0) and (−1, −1) give 13.12 and 18.39 in the second line: not inside.
- (0, −1), (1, −1), (1, 0) give 8.73, 19.86 and 11.12 in the third line: not inside.

Only O remains. The width of an equilateral triangle is its height. Written with normals of length √50, the three constants are 6, (1 + 7√3)/2 and (7 + √3)/2, and the height is their sum divided by √50:

```math
w=\frac{10+4\sqrt3}{\sqrt{50}}=\frac{\sqrt2\,(5+2\sqrt3)}{5}=2.39400\ldots
```

For an equilateral triangle A = w²/√3, so A/w³ = 1/(√3 w): the wider the triangle, the smaller the ratio. The triangle ℰ₁ has the width √2(5 + √3)/4. Ours is wider: (5 + 2√3)/5 > (5 + √3)/4 is the same as 3√3 > 5, or 27 > 25. The ratio is 0.241165…, below the conjectured 0.242569….

## What is proved

**Theorem 1.** For every ε with 0 < ε ≤ 1/81 the quadrilateral K(ε) with the corners

```math
P=(-1-\varepsilon,\,-1),\quad Q=\Bigl(\tfrac43(1-\varepsilon),\,-\tfrac23(1-2\varepsilon)\Bigr),\quad R=\tfrac23\,(1+\varepsilon,\,1),\quad S=\Bigl(-\tfrac23(1-3\varepsilon),\,\tfrac43(1-\varepsilon)\Bigr)
```

has its centroid at O, has no other lattice point in its interior, and its width is larger than √5.

Example 1 is K(1/100), and K(0) is K₀. So there are such quadrilaterals as close to K₀ as we like: **K₀ is not even a local maximum.**

**Theorem 2.** Among the convex sets with exactly one interior lattice point there is an equilateral triangle of width √(4 + √3) = 2.39417… Its ratio is

```math
\frac A{w^3}=\frac1{\sqrt{3\,(4+\sqrt3)}}=0.241148\ldots
```

Every such set of width at most √(4 + √3) has a ratio at least as large.

This triangle is a little better than Example 2. Its sides pass through the same three lattice points. Its first side lies on (√3 − 1)x + (3 + √3)y = 4.

The proofs are in [PROOF.md](PROOF.md).

## What was known, and what stays true

- **The width without the condition on the centroid** is at most 1 + √2 = 2.41421…, by a theorem of P. R. Scott (1985), quoted in [HS], page 5. So the true maximum in Conjecture 1 lies between 2.2404 (Example 1) and 1 + √2.
- **For triangles** with their centroid at O the authors of [H] proved ω ≤ 3/√2. That theorem is not affected.
- The authors of [H] write that K₀ is best among the quadrilaterals that are symmetric in the line y = x. Our examples do not have this symmetry.
- **For small widths** the authors of [HS] proved their inequality themselves (w ≤ √2(5 + √3)/4 ≈ 2.38014). They used the known theorem A ≥ w²/√3. Our second statement in Theorem 2 is the same argument with the larger triangle.

## What is not proved: the best values

These values come from numerical searches with floating point numbers. They are not theorems.

- **Conjecture 1.** The largest width found is **2.2428593** (width² = 5.0304), for a quadrilateral with the corners (−1.01242, −1.00197), (1.32421, −0.63092), (0.66992, 0.64233), (−0.62042, 1.33124). Three programs, written in separate sessions, gave the same value. Two of them also tried pentagons and hexagons, one of them heptagons too.
- **Conjecture 4.1.** Nothing below **0.241148**, the ratio of the triangle in Theorem 2, was found. So this may be the right constant. Only the widths between 2.39417 and 1 + √2 = 2.41421 are open. In this range we only know A/w³ ≥ 1/(√3 w) ≥ 0.23914.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) tests K₀, both examples, the triangle of Theorem 2 and the formulas for K(ε) with exact arithmetic (fractions and numbers a + b√3), and the best quadrilateral found with floating point numbers ([check.out](check.out)). [figure.py](figure.py) draws the picture, and check.sh draws it again and compares. The search programs are not included.

## Not checked

- **Not read:** M. A. Hernández Cifre, G. Salinas Martínez, S. Segura Gomis, *Bounds for the area and width of lattice-constrained convex sets in the plane*, Rend. Circ. Mat. Palermo Suppl. 65 (2000), 157–165 (Zbl 0977.52022). Its review speaks only of triangles with centroid O. The paper could still contain a remark on Conjecture 1.
- **Only searched for key words:** M. Bohnert, [arXiv 2305.11485](https://arxiv.org/abs/2305.11485), on bounds for the area with k interior lattice points. It works with the *lattice width*, which is another notion of width. It cites neither of our two sources and does not mention the centroid.
- Scott's paper of 1985 was not read. We take the bound 1 + √2 from [HS].
- We have no lists of the papers that cite [H] and [HS].

## Use of AI

The notes, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Hernández Cifre, Scott and Segura Gomis, and Hillock and Scott, for the questions.
