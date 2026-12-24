# Inscribed triangles that are smaller than all three corners: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. An AI session that did not write the proofs has refereed them. No human expert has read them. Section 1 fixes the words, Section 2 has the two examples with numbers, Section 3 the first-order changes at the midpoints, Section 4 the main theorem, Section 5 a test for other measures, Section 6 triangles with two equal sides, Section 7 the other direction of the conjecture. The program [check.py](check.py) tests all numbers and formulas with exact arithmetic.

## 1. Words

ABC is a triangle with the sides a = BC, b = CA, c = AB. The points X, Y, Z lie inside the sides BC, CA, AB. The *inner triangle* is XYZ. The *corners* are AZY, BXZ and CYX. As in the source, a *measure* μ is a function of the three sides of a triangle that does not depend on their order. The points X, Y, Z form a *μ-minimal configuration* if μ(XYZ) is strictly smaller than μ of each of the three corners.

F is the area, U the perimeter, s = U/2, ρ = F/s the radius of the inscribed circle and R = abc/(4F) the radius of the circumscribed circle. The radii of the escribed circles are ρ_a = F/(s − a) and so on. By Heron's formula

ρ_a ρ_b ρ_c = F³/((s − a)(s − b)(s − c)) = F s = F U/2, and ρ_a + ρ_b + ρ_c = 4R + ρ.

A measure is *monotone* if μ(T) < μ(T') whenever the triangle T lies in T' and T ≠ T'. F, U and ρ are monotone, as the source notes. So every product FⁱUʲ with i ≥ 0, i + j ≥ 0 and (i, j) ≠ (0, 0) is monotone too: for j ≥ 0 this is clear, and for j < 0 it is a constant times ρ⁻ʲ Fⁱ⁺ʲ.

**The function in the conjecture.** B and C are fixed, and A' moves on the side from C to A. The function is μ(A'BC) as a function of the length A'C. If μ is monotone, then this function is strictly increasing, because the triangles are nested. So it has no local minimum. This holds for every triangle ABC. (For A' = C there is no triangle any more. If one counted this end as a minimum, then F, U and ρ would have local minima too, and the conjecture would contradict the theorems of the source.)

## 2. Two examples

**Example 1: longest side plus a multiple of the perimeter.** Let μ = (longest side) + εU with 0 < ε < 1. The longest side does not get larger if a triangle is replaced by a triangle inside it, and U gets strictly smaller. So μ is monotone.

Take an equilateral triangle with side 13, and AZ = BX = CY = 8. Then AY = BZ = CX = 5. Each corner has an angle of 60° between sides of lengths 5 and 8. The third side is √(25 + 64 − 40) = 7. So each corner has the sides 5, 7, 8 and the inner triangle has the sides 7, 7, 7. The values are 8 + 20ε for the corners and 7 + 21ε for the inner triangle. The inner value is smaller, because ε < 1.

**Example 2: the product of the radii of the escribed circles.** This is half of F U, so we use F U. Take

A = (0, 0), B = (3000, 0), C = (−600, 75), X = (1272, 36), Y = (−328, 41), Z = (1400, 0).

X lies on BC with BX/BC = 36/75, Y on CA with CY/CA = 34/75, and Z on AB with AZ/AB = 35/75. *Areas.* A corner has the area of ABC times the two ratios at its vertex. In units of 1/5625 of ABC:

- corner A: 35 · 41 = 1435, corner B: 36 · 40 = 1440, corner C: 34 · 39 = 1326, inner triangle: 5625 − 1435 − 1440 − 1326 = 1424.

*Perimeters.* A side is at least as long as the difference of the x-coordinates of its ends. So the perimeter is at least twice the largest such difference in the triangle. This gives at least 2 · 1728 = 3456 for corner A (from −328 to 1400), at least 2 · 1728 = 3456 for corner B (from 1272 to 3000) and at least 2 · 1872 = 3744 for corner C (from −600 to 1272). For the inner triangle we need an upper bound. A side with differences u and v is at most u + v²/(2u) long. With the differences (1600, 5), (1728, 41), (128, 36) we get

U(XYZ) ≤ 3456 + 25/3200 + 1681/3456 + 1296/256 < 3461.6.

*Area times perimeter.* Inner triangle: at most 1424 · 3461.6 < 4 929 400. Corner A: at least 1435 · 3456 = 4 959 360. Corner B: at least 1440 · 3456 = 4 976 640. Corner C: at least 1326 · 3744 = 4 964 544. So the inner triangle has the smallest value. As F U is monotone, the direction "a minimal configuration exists ⇒ there is a local minimum" is false for the product that the source proposes.

## 3. First-order changes at the midpoints

If X, Y, Z are the midpoints, all four triangles are congruent, with the sides a/2, b/2, c/2. We move the points a little:

BX = (1/2 + x) a, CY = (1/2 + y) b, AZ = (1/2 + z) c, with small numbers x, y, z of any sign.

**Areas.** F(AZY)/F(ABC) = (1/2 − y)(1/2 + z). So to first order log F changes by 2(z − y) in corner A, by 2(x − z) in corner B and by 2(y − x) in corner C. The sum is 0. So F(XYZ) does not change to first order.

**Perimeters.** In corner A the side AY changes by −by and AZ by +cz. The angles at Y and Z are γ and β at the start. By the law of cosines the side YZ changes to first order by −by cos γ + cz cos β. Together the perimeter changes by cz(1 + cos β) − by(1 + cos γ). Write

p = s − a, q = s − b, r = s − c, so that a = q + r, b = r + p, c = p + q.

Then c(1 + cos β) = ((a + c)² − b²)/(2a) = 2sq/a and b(1 + cos γ) = 2sr/a. The perimeter at the start is s. So the first-order changes of log U in the three corners are

u_A = 2(qz − ry)/a, u_B = 2(rx − pz)/b, u_C = 2(py − qx)/c.

The perimeters of the three corners have the sum U(ABC) + U(XYZ). So log U(XYZ) changes by u_A + u_B + u_C.

**The differences.** Let μ = FⁱUʲ with real numbers i, j. Let v_A be the first-order change of log μ(AZY) − log μ(XYZ), and v_B, v_C the same for the other corners. Then

v_A = 2i(z − y) − j(u_B + u_C), v_B = 2i(x − z) − j(u_C + u_A), v_C = 2i(y − x) − j(u_A + u_B). (1)

**The determinant.** Put

m = i + j/2, n = j/2, κ = (c − a)/b, λ = (a − b)/c, τ = (b − c)/a.

From p − r = c − a and p + r = b we get p/b = (1 + κ)/2 and r/b = (1 − κ)/2. In the same way q/c = (1 + λ)/2, p/c = (1 − λ)/2, r/a = (1 + τ)/2, q/a = (1 − τ)/2. Put this into (1) and collect:

v_A/2 = n(κ + λ) x + (−m + nλ) y + (m + nκ) z,

v_B/2 = (m + nλ) x + n(λ + τ) y + (−m + nτ) z,

v_C/2 = (−m + nκ) x + (m + nτ) y + n(τ + κ) z.

Let D be the determinant of these three rows. Let S = κ + λ + τ and P = κλτ. The two products of the three outer terms, (m + nκ)(m + nλ)(m + nτ) and (−m + nκ)(−m + nλ)(−m + nτ), have the sum 2m²nS + 2n³P. The product of the diagonal is n³(κ + λ)(λ + τ)(τ + κ) = n³(Σ + 2P), where Σ = κ²(λ + τ) + λ²(τ + κ) + τ²(κ + λ). The three products with a minus sign have the sum

n[(λ + τ)(n²κ² − m²) + (τ + κ)(n²λ² − m²) + (κ + λ)(n²τ² − m²)] = n³Σ − 2m²nS.

So D = 4n(m²S + n²P). Now pqr/(abc) can be written in two ways, as (p/b)(q/c)(r/a) and as (r/b)(p/c)(q/a). So (1 + κ)(1 + λ)(1 + τ) = (1 − κ)(1 − λ)(1 − τ), and this says S = −P. Therefore

D = 4n(n² − m²)P = −2 i j (i + j) (a − b)(b − c)(c − a)/(abc). (2)

The determinant of v_A, v_B, v_C is 8D.

## 4. The main theorem

**Theorem 1.** Let i, j be real numbers, and μ = FⁱUʲ. If i, j and i + j are all different from 0, then every triangle with three different sides has a μ-minimal configuration. There are such configurations with X, Y, Z as close to the midpoints as we like.

*Proof.* By (2) the determinant is not 0. So there are x₀, y₀, z₀ with v_A = v_B = v_C = 1. Put x = t x₀, y = t y₀, z = t z₀. All sides of the four triangles are differentiable functions of t near t = 0. At t = 0 the four values of μ are equal. The three differences log μ(corner) − log μ(XYZ) have the derivative 1 there. So they are positive for all small t > 0. ∎

**Corollary.** Let e, f ≥ 0, not both 0, and μ = ρᵉUᶠ. All these measures are monotone. A μ-minimal configuration exists in some triangle exactly if e ≠ 0, f ≠ 0 and e ≠ f. So the exceptions are the powers of U, of ρ and of ρU = 2F.

*Proof.* Up to a constant factor, μ = FᵉUᶠ⁻ᵉ. The three conditions of Theorem 1 are e ≠ 0, f ≠ e and f ≠ 0. In the three excluded cases there is no minimal configuration, by Theorems 3, 4 and 5 of the source. ∎

**Negative powers.** For negative powers of F, U and ρ the inner triangle must have the largest value of F, U or ρ. This is possible. In Example 1 the inner triangle has the sides 7, 7, 7 and the corners have 5, 7, 8 with an angle of 60° between 5 and 8. The areas are √3/4 times 49 and 40, the perimeters are 21 and 20, and the inradii are √3/2 times 7/3 and 2.

**Why area, perimeter and inradius are special.** Take a triangle with three different sides. By (2) the determinant is a constant, not 0, times i j (i + j). So it vanishes for exactly three kinds of products: powers of F (j = 0), powers of U (i = 0) and powers of ρ = 2F/U (i + j = 0). In these three cases a weighted sum of the three differences is 0 to first order, for every movement of the points, and all three weights are positive:

- for F: v_A + v_B + v_C = 0;
- for U: qr v_A + rp v_B + pq v_C = 0;
- for F/U: p v_A + q v_B + r v_C = 0.

So near the midpoints not all three corners can win to first order. For all other products there is no such relation, and all three corners win together if the points move in the right direction.

*Proof of the three relations.* The first one is clear from (1). For the second one, (1) gives v_A = −(u_B + u_C) and so on. The sum is minus

(rp + pq) u_A + (pq + qr) u_B + (qr + rp) u_C = pa u_A + qb u_B + rc u_C = 2(pqz − pry) + 2(qrx − pqz) + 2(pry − qrx) = 0.

For the third one, v_A = 2(z − y) + u_B + u_C and so on. The coefficient of x in the sum p v_A + q v_B + r v_C is

p(2r/b − 2q/c) + q(2 − 2q/c) + r(−2 + 2r/b) = 2r(p + r)/b − 2q(p + q)/c + 2q − 2r = 0,

and the coefficients of y and z are 0 by cyclic exchange. ∎

**An example.** For the triangle with the sides 13, 14, 15 the program finds minimal configurations for eleven pairs (i, j) by the recipe of the proof, and it checks each one exactly.

## 5. Two tests for other measures

**Test 1.** *If some triangle T with the sides k, l, 1 and an angle of 60° opposite to the side 1 has μ(T) > μ(equilateral triangle with side 1), then a μ-minimal configuration exists.*

*Proof.* Take an equilateral triangle with side k + l, and AZ = BX = CY = k. Then AY = BZ = CX = l. All three corners are congruent to T, and the inner triangle is equilateral with side 1. ∎

This is Fig. 4 of the source, where it is used for the circumradius. Example 1 is the case k = 8/7, l = 5/7. The side 1 can be replaced by any other length. The same triangle shows that the sum of the fifth powers of the sides has a minimal configuration: 5⁵ + 7⁵ + 8⁵ = 52700 and 3 · 7⁵ = 50421.

**Test 2.** *Let log μ be a continuously differentiable function of the sides. If for some triangle the three first-order differences v_A, v_B, v_C at the midpoints are linearly independent, then a μ-minimal configuration exists.*

The proof is the one of Theorem 1. The test needs no monotonicity and no local minimum. It is only sufficient. For the circumradius the three differences are dependent in the triangles with the sides 4, 5, 6 and 3, 5, 7 (computed exactly), but minimal configurations exist.

**The other measures that the source names.** Take A = (0, 0), B = (72, 0), C = (−24, 6), X = (24, 3), Y = (−8, 2), Z = (24, 0). The squares of the side products abc are 9 483 300 for the inner triangle and 40 264 704, 47 962 368, 644 864 400 for the corners A, B, C. The areas are 48, 24, 72, 72. So the circumradii abc/(4F) are 16.04 inside and 66.10, 24.05, 88.17 in the corners. The sums ρ_a + ρ_b + ρ_c = 4R + ρ are 65.59 inside and 265.14, 97.64, 354.19 in the corners. So this configuration is minimal for abc, for R and for ρ_a + ρ_b + ρ_c.

## 6. Triangles with two equal sides

If two sides are equal, the determinant (2) is 0 for all i, j. Let b = c, let g = a/(2b) be the cosine of the angles at B and C, and κ = 1 − 2g. Then λ = −κ and τ = 0, and the rows of Section 3 satisfy

(m − nκ) v_A + (m + nκ) v_B + (m + nκ) v_C = 0. (3)

Let i + j > 0 and i > 0. Then m > |n|, so all three weights are positive. So the first order alone never gives a minimal configuration. The second order decides. The points where v_A = v_B = v_C = 0 are exactly the multiples of (x, y, z) = (m + nκ, m − nκ, m − nκ). The rank is 2, because the first two rows, in the columns y and z, have the determinant (m + nκ)² > 0. So v_A, v_B, v_C can be any three numbers that satisfy (3). Along this line let q t² be the second-order term of the weighted sum (3) of the three differences of log μ. Then

- **if q < 0, there is no minimal configuration near the midpoints.** Suppose there are some with displacements d → 0. All three differences are positive, and their weighted sum is O(|d|²) by (3). So each difference is O(|d|²), and d has the distance O(|d|²) from the line. Then the weighted sum is q t² + O(|t|³) < 0 for small t, a contradiction.
- **if q > 0, there are minimal configurations as close to the midpoints as we like.** Take d = t (m + nκ, m − nκ, m − nκ) + t² d'. The second-order terms of the three differences are three numbers with the weighted sum q plus the values of v_A, v_B, v_C at d'. These values can be any three numbers with weighted sum 0. So all three terms can be made positive.

A computer algebra system gives

q g/4 = g⁴(16i³j + 28i²j² + 12ij³ + j⁴) − g³(20i³j + 32i²j² + 13ij³) + g²(2i²j² + 2ij³ − j⁴) − g(12i⁴ + 16i³j + 8i²j² + 3ij³) − i²j(i + j). (4)

We did not write out this calculation by hand. The session that refereed this page derived (4) again with its own program. The program check.py compares (4) with exact configurations in 56 cases. Two consequences, for 0 < g < 1:

- **i, j > 0:** q < 0. The terms with g⁴ and g³ together are negative except for j⁴g⁴, and j⁴g⁴ < j⁴g². Also 2i²j²g² < 8i²j²g and 2ij³g² < 3ij³g. So for F U and its relatives an isosceles triangle has no minimal configuration near the midpoints.
- **j < 0 < i + j:** for g → 0 the last term is positive and decides, so q > 0. So very slim isosceles triangles have minimal configurations for these products. An example: base 1, height 20, μ = F³/U², with BX/BC = 0.49, CY/CA = 0.47, AZ/AB = 0.48, where BC is the base. The corners have at least 1.0013 times the inner value.

**Open here:** whether an isosceles triangle can have a minimal configuration for F U far from the midpoints. A numerical search over ten shapes found none.

## 7. The other direction: a local minimum without a minimal configuration

Let μ be the length of the shortest side. This is a function of the three sides that does not depend on their order.

*There is a local minimum.* Take C = (0, 0), B = (4, 3) and A = (8, 0), and let A' = (t, 0) move on the side CA. Then BC = 5, A'C = t and A'B = √((t − 4)² + 9). For t = 4 the sides are 3, 4, 5 and μ = 3. For t between 3 and 8, t ≠ 4, the sides 5, t and A'B are all larger than 3, so μ > 3. This is a strict local minimum.

*There is no minimal configuration, in any triangle.* The shortest side of XYZ is also a side of a corner. For example, YZ is a side of the corner AZY. So this corner has a shortest side that is at most as long. ∎

This μ is continuous, but not differentiable where the two shortest sides are equal. By Test 2 this matters: a differentiable measure has a minimal configuration as soon as the three differences are independent for one triangle, with or without a local minimum. We do not know whether every differentiable measure with a strict local minimum has a minimal configuration. (A constant measure has a local minimum that is not strict, and no minimal configuration.)
