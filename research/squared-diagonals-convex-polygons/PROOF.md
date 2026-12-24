# The mean squared diagonal of a convex polygon: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statement, Sections 2 to 4 the inequality, Section 5 the equality, Section 6 strictly convex polygons, Section 7 a short separate proof for four vertices, and Section 8 remarks. The theorem of Section 1 is also proved in Lean, see [lean/README.md](lean/README.md).

## 1. The statement

A polygon is a finite sequence of points P₁, …, P_n of the plane, its *vertices*. The numbers are read cyclically, so P_{n+1} = P₁. The *sides* are the n segments P_i P_{i+1}. The *diagonals* are the segments between all other pairs of vertices. For n ≥ 3 there are n(n − 3)/2 of them.

**What is a convex polygon?** We use two meanings.

- *Strictly convex:* for all i < j < k, the triangle P_i, P_j, P_k is a proper triangle and is passed counterclockwise. This is the usual meaning: every side has all other vertices strictly on its left. (For clockwise polygons, reverse the order. The lengths stay the same.)
- *Convex:* a limit of strictly convex polygons with the same number of vertices. So vertices may coincide or lie on a side, and the polygon may be flat.

The paper with the question does not define "convex". But vertices may coincide there, and the extremal polygons of its two theorems are flat. So the second meaning fits the question. Part 4 of the Theorem gives the answer for the first meaning.

It would not be enough to ask for "no clockwise triangle P_i, P_j, P_k with i < j < k". For four points A, B, A, B all triangles are flat, but this sequence goes twice there and back. It is not a limit of strictly convex polygons (Section 2), and both diagonals have length 0.

Let S be the sum of the squared sides, D the sum of the squared diagonals, and T = S + D the sum over all pairs of vertices.

**Theorem.** Let P₁, …, P_n be a convex polygon, not all vertices at one point.

1. If n ≥ 3, then T ≥ (n/3) S.
2. If n ≥ 4, then the mean squared diagonal is at least 2/3 of the mean squared side:

   D / (n(n − 3)/2) ≥ (2/3) · S/n.

3. If n ≥ 4, then equality holds in 1 or in 2 exactly if two neighbouring vertices are the ends A, B of a segment and all other n − 2 vertices are its midpoint. These polygons are convex.
4. If n ≥ 4, then there is no equality for strictly convex polygons. But 2/3 cannot be replaced by a larger number for them, for any n.

For n = 3 we have T = S, so 1 is an equality for all triangles.

**1 and 2 are the same for n ≥ 4.** T ≥ (n/3) S means D ≥ ((n − 3)/3) S. Now divide by n(n − 3)/2.

## 2. A convex polygon seen from the side

Take a line, and let x_i be the projection of P_i to this line, as a number.

**Lemma 1.** Let P be convex and i < j < k < l. Then no number separates the pair x_i, x_k from the pair x_j, x_l. That is, min(x_i, x_k) ≤ max(x_j, x_l) and min(x_j, x_l) ≤ max(x_i, x_k).

*Proof.* If P is strictly convex, the segments P_i P_k and P_j P_l are the diagonals of a convex quadrilateral. So they have a common point. Its projection lies between x_i and x_k and also between x_j and x_l. This gives both inequalities. They stay true for limits. ∎

For the points A, B, A, B on a line this is false. So they are not a convex polygon.

**Lemma 2.** Let P be convex, let x_a be the smallest and x_b the largest of the numbers x_i, and x_a < x_b. On the way from a to b (forwards in the cyclic order) the numbers never go down. On the way from b back to a they never go up.

*Proof.* The statement of Lemma 1 does not change if we begin the numbering at another vertex, because the two pairs only change places. So let a = 1. Let 1 < j < k < b. By Lemma 1 for 1, j, k, b, min(x_j, x_b) ≤ max(x_1, x_k), that is x_j ≤ x_k. Let b < j < k ≤ n. By Lemma 1 for 1, b, j, k, min(x_b, x_k) ≤ max(x_1, x_j), that is x_k ≤ x_j. At the ends 1 and b there is nothing to prove. ∎

## 3. The inequality on a line

**Lemma 3.** Let n ≥ 3, let x_1, …, x_n be as in Lemma 2, and let m be their mean. Let t be any place other than a and b. Then

3 Σ (x_i − m)² − Σ (x_i − x_{i+1})² ≥ 3 Σ′ (x_i − m)² + (x_a + x_b + x_t − 3m)², (1)

where Σ′ runs over all places other than a, b, t. So Σ (x_i − x_{i+1})² ≤ 3 Σ (x_i − m)².

*Proof.* If u, v ≥ 0, then u² + v² ≤ (u + v)². So in a monotone chain of numbers, the sum of the squared steps is at most the square of the whole way. The places a, b, t cut the cycle into three monotone chains. So

Σ (x_i − x_{i+1})² ≤ (x_a − x_b)² + (x_b − x_t)² + (x_t − x_a)². (2)

For any three numbers u, v, w and any m,

(u − v)² + (v − w)² + (w − u)² + (u + v + w − 3m)² = 3 [(u − m)² + (v − m)² + (w − m)²].

Take u = x_a, v = x_b, w = x_t. With (2) this is (1). ∎

If all x_i are equal, then the last inequality of Lemma 3 is 0 ≤ 0.

## 4. The inequality for polygons

For numbers x_1, …, x_n with the mean m, the sum of (x_i − x_j)² over all pairs i < j is n Σ (x_i − m)². For a direction u, let x_i be the projections to a line with this direction, and put

Φ(u) = 3 Σ (x_i − m)² − Σ (x_i − x_{i+1})².

By Lemma 3, Φ(u) ≥ 0 for every direction u. Now take two perpendicular directions u and v. By Pythagoras, squared lengths are the sums of the squares of the two projections. So

Φ(u) + Φ(v) = (3/n) T − S. (3)

The left side is not negative. This is part 1 of the Theorem, and so also part 2. ∎

## 5. Equality

Let n ≥ 4, and suppose that equality holds. Then the right side of (3) is 0 for every pair of perpendicular directions. So Φ(u) = 0 for every direction u.

*Equality on a line.* Suppose that Φ(u) = 0 and that the x_i are not all equal. Then both squares on the right side of (1) are 0, for every choice of t. There are at least two places other than a and b. If t is one of them, then (1) shows that all the others have x_i = m. Now take one of the others as t. Then also the first one has the value m. So x_i = m for all i other than a, b, and by the last term of (1), x_a + x_b = 2m.

Also a and b are neighbours. Otherwise there is a place with the value m on both ways between a and b. Let h = x_b − x_a. Then the sum of the squared steps is at most 4 (h/2)² = h². But 3 Σ (x_i − m)² = 3 · 2 (h/2)² = 3h²/2, which is larger. So Φ(u) would be positive.

*Equality in the plane.* Choose a direction u that is not perpendicular to any of the finitely many vectors P_i + P_j − 2P_k which are not zero. Here i = j is allowed. So two different vertices have different projections. Not all vertices are equal, so the x_i are not all equal. Hence there are two neighbours a, b with x_a + x_b = 2x_k for all other k. By the choice of u, P_a + P_b = 2P_k. So all other vertices are the midpoint of P_a P_b. The points P_a and P_b are different, because otherwise all vertices would be equal.

*The converse.* Let two neighbours be A and B, at the distance 2, and all others the midpoint M. The sides are 2, 1, 1, 0, …, 0, so S = 4 + 1 + 1 = 6. The diagonals join A or B with one of n − 3 points M, or two points M. So D = 2(n − 3) = ((n − 3)/3) S.

*The flat polygon is convex.* Let A = (−1, 0) and B = (1, 0). For small e > 0 take the points of the parabola y = e(x² − 1) with x = −1, e, 2e, …, (n − 2)e, 1, in this order. Three points of the parabola with x₁ < x₂ < x₃ form a counterclockwise triangle. (Twice its area is e(x₂ − x₁)(x₃ − x₁)(x₃ − x₂).) So this polygon is strictly convex. For e → 0 it tends to A, M, …, M, B. ∎

## 6. Strictly convex polygons

If n ≥ 4 and equality holds, then P_a, P_b and any other vertex lie on a line. So a strictly convex polygon has no equality. The polygons on the parabola in Section 5 are strictly convex, and their quotient of the two means tends to 2/3. So no larger constant is possible. This is part 4. ∎

## 7. Four vertices

For n = 4 there is a shorter proof. Let p and q be the two diagonals, and d the distance of their midpoints. By an old theorem of Euler, S = p² + q² + 4d². This holds for any four points. If the quadrilateral is convex, then the diagonals have a common point. (This is also true for limits, because a limit of common points is a common point.) Its distances to the two midpoints are at most p/2 and q/2. So d ≤ (p + q)/2, and

4d² ≤ (p + q)² ≤ 2(p² + q²).

So S ≤ 3(p² + q²), and this is part 2 for n = 4: (p² + q²)/2 ≥ (2/3)(S/4).

## 8. Remarks

- **Only the up-and-down property is used.** Parts 1 and 2 hold for every closed polygon whose projections to *two* perpendicular lines go up once and down once. For the equality this is not enough. The points (0, 0), (2, 0), (1, −3), (1, 3) in this order form a crossing quadrilateral with S = 60 and D = 20, so the quotient is 2/3 and the polygon is not flat.
- **Without convexity** there is no positive constant for n = 4, see A, B, A, B. If n is even and the vertices are A, B, A, B, …, then the quotient is (n − 4)/(2(n − 3)), which is less than 1/2.
- **Other powers.** For the flat polygon A, M, …, M, B, the mean p-th power of the diagonals divided by the mean p-th power of the sides is 4/(2ᵖ + 2). This is 1 for p = 1 and 2/3 for p = 2. For p = 1, the paper of the question proves that 1 is the minimum. It names only one polygon with equality there, with n − 1 vertices at A and one at B. The formula shows that A, M, …, M, B has equality for p = 1 too. We have not studied other values of p. The proof above needs p = 2, because it uses Pythagoras.
