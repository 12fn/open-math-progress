# Proofs: convex sets with one interior lattice point

A *lattice point* is a point with two integer coordinates, and O = (0, 0). For two vectors we write det(X, Y) = x₁y₂ − x₂y₁.

## 1. The width of a polygon

The *width* of a convex set K is the least distance between two parallel lines that have K between them.

**Lemma 1.** The narrowest strip around a convex polygon has a side of the polygon on one of its two lines.

*Proof.* Let the strip have the unit normal n. If each of its lines meets the polygon only in one corner, say u and v, then the strip has the width |(u − v) · n| = |u − v| cos φ > 0, where φ is the angle between u − v and ±n. The same two corners stay in charge if n is turned a little. But cos φ is strictly concave for −90° < φ < 90°, so it has no local minimum there. So this strip is not the narrowest one. ∎

So the width of a polygon is the smallest of the *edge widths*: for each side, the largest distance of a corner from the line of this side.

## 2. A quadrilateral with its centroid at O

Let Q and S be vectors with D = det(Q, S) > 0. Put

```math
R=Q+S,\qquad P=-\tfrac32\,(Q+S),\qquad K=\text{the quadrilateral }PQRS .
```

**Lemma 2.** K is convex, with the corners in this order. Its centroid is O. Its edge widths are

| side | QR | RS | PQ | SP |
|---|---|---|---|---|
| edge width | (5/2) D / \|S\| | (5/2) D / \|Q\| | 4D / \|Q − P\| | 4D / \|S − P\| |

*Proof.* The diagonals PR and QS cross at the point (Q + S)/2 = R/2, which is an inner point of both. So the quadrilateral is convex.

The diagonal PR passes through the midpoint of QS. So Q and S have the same distance from the line PR, and the triangles PQR and PRS have the same area. The centroid of K is the mean of the centroids of these two triangles, which is

(2P + 2R + Q + S)/6 = (−3R + 2R + R)/6 = 0.

*The side QR* has the direction S. The function X ↦ det(X, S) has the value D at Q and R, 0 at S, and −(3/2)D at P. The largest difference is (5/2)D, and it must be divided by |S|. *The side RS* is treated in the same way, with X ↦ det(Q, X).

*The side PQ.* We have Q − P = (5Q + 3S)/2, S − P = (3Q + 5S)/2 and R − P = (5Q + 5S)/2. So det(Q − P, S − P) = (25 − 9)D/4 = 4D and det(Q − P, R − P) = (25 − 15)D/4 = (5/2)D. The larger one is 4D. The side SP follows by exchanging the roles of Q and S. ∎

The proof also shows: a point X in the interior of K satisfies

```math
\det(X,S)<D\quad\text{and}\quad\det(Q,X)<D .\qquad(1)
```

## 3. Theorem 1

**Theorem 1.** Let 0 < ε ≤ 1/81 and

```math
Q=\Bigl(\tfrac43(1-\varepsilon),\,-\tfrac23(1-2\varepsilon)\Bigr),\qquad S=\Bigl(-\tfrac23(1-3\varepsilon),\,\tfrac43(1-\varepsilon)\Bigr).
```

Then the quadrilateral K(ε) of Section 2 has its centroid at O, contains no other lattice point in its interior, and has a width larger than √5.

Here R = (2/3)(1 + ε, 1) and P = (−1 − ε, −1). For ε = 0 we get the quadrilateral K₀ of Hernández Cifre, Scott and Segura Gomis, with width √5. For ε = 1/100 we get

(−303, −300)/300, (396, −196)/300, (202, 200)/300, (−194, 396)/300.

*Proof.* First

```math
D=\tfrac{16}9(1-\varepsilon)^2-\tfrac49(1-2\varepsilon)(1-3\varepsilon)=\tfrac49N,\qquad N=3-3\varepsilon-2\varepsilon^2 .
```

This is positive. Lemma 2 gives the centroid.

**Lattice points.** Let X = (x, y) be a lattice point in the interior of K(ε). The second coordinates of P, Q, R, S are −1, −(2/3)(1 − 2ε), 2/3 and (4/3)(1 − ε). So P is the only lowest corner and −1 < y < 4/3. In the same way −1 − ε < x < 4/3. So y is 0 or 1, and x is −1, 0 or 1. Note that

```math
\tfrac43(1-\varepsilon)=D+\tfrac89\varepsilon^2>D .
```

- (1, 0): det(X, S) is the second coordinate of S, which is (4/3)(1 − ε) > D. This is against (1).
- (1, 1): det(X, S) = (4/3)(1 − ε) + (2/3)(1 − 3ε) > D, against (1).
- (0, 1): det(Q, X) is the first coordinate of Q, which is (4/3)(1 − ε) > D, against (1).
- (−1, 0) and (−1, 1): the side PS goes from P up to S. At the height y it is at P + t(S − P) with t = (y + 1)/(7/3 − 4ε/3) ≥ 3/7. The first coordinate of S − P is 1/3 + 3ε > 0. So the first coordinate of this point of the side is at least −1 − ε + (3/7)(1/3 + 3ε) = −6/7 + (2/7)ε > −1. The interior points at this height lie to the right of the side. So X is not one of them.

Only O remains.

**The width.** We have

```math
|Q|^2=\tfrac49(5-12\varepsilon+8\varepsilon^2),\quad |S|^2=\tfrac49(5-14\varepsilon+13\varepsilon^2),\quad |Q-P|^2=\tfrac19(50-6\varepsilon+17\varepsilon^2),\quad |S-P|^2=\tfrac19(50-38\varepsilon+97\varepsilon^2)
```

and N² = 9 − 18ε − 3ε² + 12ε³ + 4ε⁴. By Lemma 2 the squares of the edge widths are

```math
RS:\ \frac{25N^2}{9(5-12\varepsilon+8\varepsilon^2)},\qquad QR:\ \frac{25N^2}{9(5-14\varepsilon+13\varepsilon^2)},\qquad PQ:\ \frac{256N^2}{9(50-6\varepsilon+17\varepsilon^2)},\qquad SP:\ \frac{256N^2}{9(50-38\varepsilon+97\varepsilon^2)} .
```

They are larger than 5 exactly if the following four numbers are positive. (In each case multiply by the denominator, subtract, and in the first two cases divide by 5.)

| side | number | why it is positive for 0 < ε ≤ 1/81 |
|---|---|---|
| RS | 5N² − 9(5 − 12ε + 8ε²) = 18ε − 87ε² + 60ε³ + 20ε⁴ | 18 > 87ε |
| QR | 5N² − 9(5 − 14ε + 13ε²) = 36ε − 132ε² + 60ε³ + 20ε⁴ | 36 > 132ε |
| PQ | 256N² − 45(50 − 6ε + 17ε²) = 54 − 4338ε − 1533ε² + 3072ε³ + 1024ε⁴ | 4338/81 + 1533/81² < 53.56 + 0.24 < 54 |
| SP | 256N² − 45(50 − 38ε + 97ε²) = 54 − 2898ε − 5133ε² + 3072ε³ + 1024ε⁴ | 2898/81 + 5133/81² < 35.8 + 0.8 < 54 |

By Lemma 1 the width of K(ε) is larger than √5. ∎

**Remarks.**

- For small ε the narrowest strip lies along RS, and the square of the width is 5 + 2ε plus terms of order ε². The corners of K(ε) tend to the corners of K₀ for ε → 0. So K₀ is not a local maximum of the width.
- The three points (1, 0), (0, 1), (−1, −1) lie on the border of K₀ and outside the closed set K(ε). So nothing depends on how one treats lattice points on the border. For (−1, −1) note that P is the only point of K(ε) with second coordinate −1.
- We do not say that 1/81 is the largest possible ε.

## 4. Theorem 2

Let K be a convex set with exactly one lattice point in its interior, A its area and w its width. We use two known theorems, both quoted in the paper of Hillock and Scott (pages 2 to 5): A ≥ w²/√3 for every convex set in the plane, with equality for equilateral triangles only, and w ≤ 1 + √2 for our sets (P. R. Scott, 1985).

**Theorem 2.** (a) There is an equilateral triangle T with exactly one interior lattice point, of width h = √(4 + √3) = 2.39417… So A/w³ = 1/(√3 h) = 0.241148… for T.

(b) If w ≤ h, then A/w³ ≥ 1/(√3 h).

*Proof of (a).* Let m₁ = (a, b) be a vector, and let m₂ and m₃ be the vectors that arise from m₁ by turning it by 120° and 240°. Then m₁ + m₂ + m₃ = 0. We consider the triangle

```math
T(m_1):\qquad m_1\cdot X\le m_1\cdot(-1,1),\qquad m_2\cdot X\le m_2\cdot(-1,0),\qquad m_3\cdot X\le m_3\cdot(0,-1).
```

Let σ be the sum of the three constants on the right. If σ > 0, this is an equilateral triangle with height σ/|m₁|: at the corner on sides 2 and 3 we have m₁ · X = −(m₂ + m₃) · X, which is σ less than the constant of side 1. With m₂ = ½(−a − √3b, √3a − b) and m₃ = ½(−a + √3b, −√3a − b) the constants are b − a, (a + √3b)/2 and (√3a + b)/2. So

```math
\sigma=\tfrac12\bigl((\sqrt3-1)\,a+(3+\sqrt3)\,b\bigr).\qquad(2)
```

Take m₁ = (√3 − 1, 3 + √3). Then |m₁|² = 16 + 4√3 and σ = ½(16 + 4√3). The height is ½√(16 + 4√3) = √(4 + √3) = h. We get m₂ = (−1 − 2√3, −√3) and m₃ = (2 + √3, −3), and T is given by

- (√3 − 1)x + (3 + √3)y ≤ 4,
- −(1 + 2√3)x − √3y ≤ 1 + 2√3,
- (2 + √3)x − 3y ≤ 3.

The corners are about (−1.413, 1.064), (−0.413, −1.514) and (1.319, 0.641). So an interior lattice point has the coordinates −1, 0 or 1. The three points (−1, 1), (−1, 0), (0, −1) lie on the sides. The others are outside, except O:

- (0, 1) gives 3 + √3 > 4, and (1, 1) gives 2 + 2√3 > 4 in the first line,
- (−1, −1) gives 1 + 3√3 > 1 + 2√3 in the second line,
- (1, 0) gives 2 + √3 > 3, and (1, −1) gives 5 + √3 > 3 in the third line.

O itself satisfies all three with "<". For an equilateral triangle A = w²/√3, so A/w³ = 1/(√3 h).

*Proof of (b).* A/w³ ≥ (w²/√3)/w³ = 1/(√3 w) ≥ 1/(√3 h). ∎

**Example 2 of the main page** is T((1, 7)). Here (2) gives σ = 10 + 4√3, and the height is (10 + 4√3)/√50 = 2.39400…

**Remarks.**

- By (2) and the inequality of Cauchy and Schwarz, no triangle T(m₁) is higher than T. This only concerns equilateral triangles whose sides pass through these three points.
- The conjecture says that 1/(√3 w₁) with w₁ = √2(5 + √3)/4 ≈ 2.38014 is the least value of A/w³. As h > w₁, it is false.
- **What is open:** the range h < w ≤ 1 + √2, that is 2.39417… < w ≤ 2.41421… There we only know A/w³ ≥ 1/(√3 w) ≥ 1/(√3(1 + √2)) = 0.23914…
- The lattice points on the sides are not essential. Shrink T a little towards O. Then the closed triangle contains only one lattice point, and the ratio is still below the conjectured value.
- Read literally, with the lattice Γ′ (see the main page), the conjecture is false as well. Γ′ consists of the points (x, y) with x + y odd. It arises from the integer lattice by a turn of 45°, scaling by √2 and a shift. The image of T has the ratio 0.241148…/√2 = 0.1705…
