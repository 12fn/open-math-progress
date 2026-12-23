# Proofs of Theorems 1 to 4

The notation and the lemma are in [README.md](README.md). In short: d_A, d_B, d_C are the distances of P from A, B, C, and κ_A = BC² − (d_B − d_C)², and so on. The lemma says that κ_A = κ_B = κ_C if and only if P is a focus of the Steiner circumellipse, and then the common value is κ = 3n².

## Theorem 1 (the P-conic)

Put P at the origin. Let u_A, u_B, u_C be the unit vectors from A, B, C to P, and

e₁ = u_B − u_C, e₂ = u_C − u_A, e₃ = u_A − u_B.

As A = −d_A u_A, the points A + d_A u_B and A + d_A u_C are −d_A e₃ and d_A e₂. So the six points are

d_C e₁ and −d_B e₁, d_A e₂ and −d_C e₂, d_B e₃ and −d_A e₃.

By the cosine rule d_B d_C |e₁|² = 2d_B d_C(1 − cos ∠BPC) = κ_A. In the same way d_C d_A |e₂|² = κ_B and d_A d_B |e₃|² = κ_C.

**A circle gives a focus.** Suppose first that P lies on the line AB, but not between A and B. Then e₃ = 0 and e₁ = −e₂ ≠ 0. All six points are on one line, and four of them are different: 0, d_A e₂, d_B e₂, −d_C e₂. So they are on no circle. The same holds for the lines BC and CA.

For all other P the vectors u_A, u_B, u_C are three different points of the unit circle. They are not on one line, so e₁, e₂, e₃ have different directions. The six points are the ends of three chords through P, and P is between the ends. For a circle the product of the two parts is the same for every chord. So κ_A = κ_B = κ_C, and P is a focus by the lemma.

**A focus gives a circle.** Take ℓ(X) = α + g·X from the lemma. In the coordinates used there, P = (c, 0), g = (−c/m, 0), and α, the value of ℓ at P, is m − c²/m = n²/m > 0. From d_A = ℓ(A) = α − d_A g·u_A we get g·u_A = α/d_A − 1, and the same for B. So

g·e₃ = α(d_B − d_A)/(d_A d_B), and |e₃|² = κ/(d_A d_B).

Put o = κg/(2α). Then 2 o·e₃ = (d_B − d_A)|e₃|². So for t = d_B and for t = −d_A

|te₃ − o|² = |o|² + t(t − d_B + d_A)|e₃|² = |o|² + d_A d_B|e₃|² = |o|² + κ.

The same holds for e₁ and e₂. So all six points have the same distance from o. As κ = 3n², we have o = (−3c/2, 0), seen from P. So the centre is (−c/2, 0) = G − (P − G)/2, and the square of the radius is 9c²/4 + 3n². ∎

The Steiner inellipse is the image of the circumellipse under X → G − (X − G)/2. So the centre of the circle is one of its foci.

## Theorem 2 (the P-hyperbolas)

The hyperbola with the foci B and C through P consists of all X with |XB − XC| = |d_B − d_C|. Its vertices have the distance |d_B − d_C|/2 from the midpoint of BC. Let O be the circumcentre and R the circumradius. Then the square of the distance of these two vertices from O is

R² − BC²/4 + (d_B − d_C)²/4 = R² − κ_A/4. (1)

So if κ_A = κ_B = κ_C, all six vertices lie on a circle about O.

Conversely, let P ≠ O, and let the vertices lie on a circle. The three differences d_B − d_C, d_C − d_A, d_A − d_B have the sum 0, and they are not all 0. So at most one of them is 0. On each of the two other sides there are two different vertices, symmetric to the midpoint. So the centre of the circle is on the perpendicular bisectors of two sides, and it is O. By (1), κ_A = κ_B = κ_C, and P is a focus by the lemma.

Now let P ≠ O be a focus. Then the triangle is not equilateral, and there is another focus Q. For A, B and C the sum of the distances from P and Q is 2m. So the differences for Q are those for P with the opposite sign, and Q lies on the three hyperbolas. Every common point X of the three hyperbolas has the same κ_A, κ_B, κ_C as P. By the lemma X is a focus, so X = P or X = Q. ∎

## Theorem 3 (Conjecture 1)

Let A, B, C be the angles of T, a, b, c the sides, s half their sum, and P = X₅₅. The distances of the incentre and the circumcentre from BC are r and R cos A (negative if they are on the other side of BC). P divides the segment between them in the ratio r : R. So its distance from BC is (R·r + r·R cos A)/(R + r) > 0. So P is inside T, and its reflections A′, B′, C′ in BC, CA, AB have the distances

PA′ = h(1 + cos A), PB′ = h(1 + cos B), PC′ = h(1 + cos C), with h = 2Rr/(R + r). (2)

PB′ and PC′ are perpendicular to CA and AB and point outwards, so ∠B′PC′ = π − A. The three angles of this kind at P are less than π and have the sum 2π. So P is inside A′B′C′, and A′, B′, C′ are not on a line. By the cosine rule

B′C′² − (PB′ − PC′)² = 2 PB′·PC′(1 + cos A) = 2h²(1 + cos A)(1 + cos B)(1 + cos C). (3)

This is the same for the three sides of T′. So P is a focus by the lemma. By (1) the six vertices lie on a circle about the circumcentre of T′.

It is well known that the circumcentre of the reflection triangle of P is the isogonal conjugate of P, and that the distances of isogonal conjugates from the sides are reciprocal. Now 1 + cos A = 2s(s − a)/(bc), which is proportional to a(s − a). And X₇ has the weights 1/(s − a), 1/(s − b), 1/(s − c), so its distances from the sides are proportional to 1/(a(s − a)), and so on. So the circumcentre of T′ is X₇. ∎

If T is equilateral, so is T′, and P is its centre. Then the three hyperbolas are the perpendicular bisectors.

## Theorem 4 (going back)

**A solution gives an inner focus.** Let A′B′C′ be the reflection triangle of P = X₅₅ of a triangle ABC. By Theorem 3, P is a focus. The vectors PA′, PB′, PC′ are perpendicular to the sides of ABC and point outwards, because P is inside ABC. The outer unit normals, multiplied by the lengths of the sides, have the sum 0. So a combination of PA′, PB′, PC′ with positive factors is 0, and P is inside A′B′C′. Also P determines ABC: its sides lie on the perpendicular bisectors of PA′, PB′, PC′.

**An inner focus gives a solution.** Let P be a focus inside A′B′C′. Then a combination of PA′, PB′, PC′ with positive factors is 0, and no two of these vectors are parallel. So the points that are closer to P than to A′, B′ and C′ form a bounded region with three sides. This is a triangle ABC with P inside, and A′, B′, C′ are the reflections of P in its sides. As before ∠B′PC′ = π − A. By the lemma and the cosine rule, 2 PB′·PC′(1 + cos A) = κ, and the same for the other two sides. So PA′ : PB′ : PC′ = (1 + cos A) : (1 + cos B) : (1 + cos C). Inside a triangle there is only one point whose distances from the sides have given ratios. By (2) it is X₅₅. So P = X₅₅ of ABC.

Different foci give different triangles ABC, because X₅₅ is different. (If A′B′C′ is equilateral, the two foci coincide and count once.) ∎

**The isosceles examples.** Let the base be w and the height h. The ellipse has the half axes w/√3 (parallel to the base) and 2h/3. If w/√3 > 2h/3, the foci are on the parallel to the base through G. Its part inside the triangle has the half length w/3. So both foci are inside if w²/3 − 4h²/9 < w²/9, that is w² < 2h², and otherwise none. This gives 0 for w = 2, h = 1, and 2 for w = 5, h = 4. For w = 3, h = 4 the foci are on the axis of symmetry, at the distance √(64/9 − 3) = 2.02… from G. The apex is at the distance 8/3 from G and the base at 4/3. So one focus is inside.
