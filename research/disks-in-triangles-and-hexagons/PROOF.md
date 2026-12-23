# Proofs: disks in triangles and hexagons

**Words.** A *disk* has radius 1. A polygon *contains n disks* if n disks lie in it without overlap. (They may touch each other and the sides.) This means: there are n points, the centres, with mutual distances at least 2, and each centre lies in the polygon at a distance of at least 1 from the line of every side. All polygons are convex. *Smallest* means smallest area, as in Problem 1 of the paper.

Section 1 needs nothing but school geometry and one theorem of the authors. Sections 2 and 3 use a known theorem, Oler's inequality. We do not prove it here.

## 1. Conjecture 3 is false

Let m ≥ 2 and n = 3m(m − 1) + 1. By Theorem 5 of the authors the smallest hexagon that contains n disks is the regular hexagon with side

s = 2(m − 1) + 2/√3.

(Section 3 gives another proof.) Its area is H = (3√3/2)s² = 6√3(m − 1)² + 12(m − 1) + 2√3.

**Proposition 1.** For every m ≥ 2 there is a hexagon with area H − 2√3 that contains n − 1 disks. So Conjecture 3 is false for every centred hexagonal number n > 1.

*Proof.* Place the regular hexagon with two horizontal sides. The centres lie in 2m − 1 horizontal rows with m, m + 1, …, 2m − 1, …, m + 1, m points. Neighbours in a row have distance 2, and neighbouring rows have distance √3. The rows at the bottom and at the top, and the ends of all rows, are at distance 1 from the sides next to them.

Keep the lines of the four slanted sides. Move the bottom side and the top side both up by √3.

*It is still a hexagon.* The slanted sides make an angle of 60° with the horizontal ones. So if a horizontal side moves by √3, its length changes by 2 · √3/tan 60° = 2. The bottom side gets the length s + 2, and the top side the length s − 2. This is positive, because s ≥ 2 + 2/√3. The bottom side stays below the middle of the old hexagon, because s√3/2 > √3. Each slanted side becomes longer or shorter by 2. So the sides are s + 2 and s − 2 in turn, and all angles are still 120°.

*The disks.* The m disks of the bottom row are now outside. We take them away. The next row is at distance 1 from the new bottom side. Above the old top row there is place for one more row. Put m − 1 new centres above the gaps of the top row, at height √3 above it. Each of them has distance 2 from its two neighbours below. The end points of this row come from the end points of the row below by a step of length 2 parallel to the slanted sides. So they are at distance 1 from these sides too. The row is at distance 1 from the new top side. Together n − m + (m − 1) = n − 1 disks remain.

*The area.* The part lost at the bottom is a trapezoid with height √3 and parallel sides s and s + 2. Its area is √3(s + 1). The part gained at the top is a trapezoid with height √3 and parallel sides s and s − 2. Its area is √3(s − 1). So the new area is H − 2√3.

*The conjecture.* Every smallest hexagon for n disks has area H. A smallest hexagon for n − 1 disks has at most the area H − 2√3. So they are not the same. ∎

**Remark (the new hexagon is best possible).** Theorem 4 of the authors says that a hexagon that contains N disks has at least the area

```math
W(N)=\sqrt{12}\,(N-1)+(2-\sqrt3)\,\bigl\lceil\sqrt{12N-3}-3\bigr\rceil+2\sqrt3 .
```

For N = n we have 12n − 3 = (6m − 3)². For N = n − 1 we have 12N − 3 = (6m − 3)² − 12, and this is larger than (6m − 4)², because the difference is 12m − 19 > 0. So in both cases the rounded number is 6m − 6. This gives W(n) = H and W(n − 1) = H − 2√3. So the hexagon of Proposition 1 is a smallest one for n − 1 disks, and the two smallest areas differ by exactly 2√3.

More generally W(N) ≥ W(N − 1) + 2√3 for every N ≥ 2, because the rounded number does not decrease. So if the bound of Theorem 4 is attained for N − 1 disks, then the smallest hexagons for N − 1 and for N disks are never the same.

## 2. Conjecture 1 is true

**Oler's inequality.** Let X be a compact convex set in the plane, with area A and perimeter P. (For a segment, P is twice its length. For a point, P = 0.) If X contains n points with mutual distances at least 1, then

```math
n\;\le\;\frac{2}{\sqrt3}\,A+\frac12\,P+1 .
```

If the distances are at least 2, we shrink everything by the factor 1/2. Then A becomes A/4 and P becomes P/2, so

```math
n\;\le\;\frac{A}{2\sqrt3}+\frac P4+1 .\qquad(1)
```

References: J. H. Folkman and R. L. Graham, *A packing inequality for compact convex subsets of the plane*, Canad. Math. Bull. 12 (1969), 745–752. They state the inequality in this form on page 745 and give a short proof. It is a special case of a theorem of N. Oler, Acta Math. 105 (1961), 19–48, which we have not read. In *A finite packing problem*, Canad. Math. Bull. 4 (1961), 153–155, Oler used the inequality to show that an equilateral triangle with side m − 1 contains at most m(m + 1)/2 points with mutual distances at least 1. This is the case of equilateral triangles in Theorem 2.

**Theorem 2.** Let m ≥ 1 and n = m(m + 1)/2. Every triangle that contains n disks has at least the area

T = √3(m − 1)² + 6(m − 1) + 3√3

and at least the perimeter 6(m − 1) + 6√3. In both cases equality holds only for the equilateral triangle with side 2(m − 1) + 2√3, and this triangle does contain n disks.

*Proof.* Let Q be a triangle with inradius ρ that contains n disks. Let k be the sum of the cotangents of its three half angles. The sides of Q are cut by the incircle into pieces of length ρ·cot(half angle), each length twice. So

- the perimeter of Q is 2kρ,
- the area of Q is ρ · (half of the perimeter) = kρ².

The three half angles add up to 90°, and the cotangent is strictly convex between 0° and 90°. So

k ≥ 3 cot 30° = 3√3, with equality only for the equilateral triangle. (2)

Since Q contains a disk, ρ ≥ 1. The points of Q at a distance of at least 1 from the three sides form a triangle Q′ with the same angles, the same incentre and the inradius t = ρ − 1. (If t = 0, it is one point.) So Q′ has the area kt² and the perimeter 2kt. All centres lie in Q′. We put p = kt. Then (1), for Q′, says

2√3(n − 1) ≤ kt² + √3p. (3)

*Step 1: p ≥ 3(m − 1).* By (2) we have kt² = p²/k ≤ p²/(3√3). So (3) gives

2√3(n − 1) ≤ p²/(3√3) + √3p.

The right side increases with p. For p = 3(m − 1) it is √3(m − 1)² + 3√3(m − 1) = √3(m − 1)(m + 2). This is exactly the left side, because n − 1 = (m − 1)(m + 2)/2. So p ≥ 3(m − 1).

*Step 2: the area.* We have area(Q) = k(t + 1)² = kt² + 2p + k. By (3), kt² ≥ 2√3(n − 1) − √3p. So

```math
\begin{aligned}
\mathrm{area}(Q)&\ge 2\sqrt3\,(n-1)+(2-\sqrt3)\,p+k\\
&\ge \sqrt3\,(m-1)(m+2)+3(2-\sqrt3)(m-1)+3\sqrt3\\
&=\sqrt3\,(m-1)^2+6(m-1)+3\sqrt3=T .
\end{aligned}
```

*The perimeter* of Q is 2k(t + 1) = 2p + 2k ≥ 6(m − 1) + 6√3.

*Equality.* In both cases equality needs k = 3√3 and p = 3(m − 1). So Q is equilateral and has the perimeter 6(m − 1) + 6√3.

*The disks.* The equilateral triangle with side a = 2(m − 1) + 2√3 has the area (√3/4)a² = √3(m − 1 + √3)² = T. Its inner triangle Q′ has the side 2(m − 1). In it there is place for rows of m, m − 1, …, 1 points with distance 2. ∎

**Remark.** The authors proved the statement on the area for m = 1, 2, 3, with their Theorem 4. For m = 4 this theorem gives the bound 16 + 13√3 ≈ 38.52, and the true value is T = 18 + 12√3 ≈ 38.78. The reason is that Theorem 4 looks at all packings of 10 disks. The best one has a hull with a shorter perimeter, but it is not triangular. In the proof above, Oler's inequality is used for the triangle Q′ and not for the hull of the centres.

## 3. Containers with at most six sides

**Theorem 3.** Let m ≥ 1 and n = 3m(m − 1) + 1. Every convex polygon with at most six sides that contains n disks has at least the area H = 6√3(m − 1)² + 12(m − 1) + 2√3 and at least the perimeter 12(m − 1) + 4√3. In both cases equality holds only for the regular hexagon with side 2(m − 1) + 2/√3.

The statement on the area is the theorem of the authors (Theorem 5, the case of centred hexagonal numbers).

*Proof.* Let Q be such a polygon, with outer unit normals u₁, …, uⱼ in this order around the circle, 3 ≤ j ≤ 6. Let θᵢ be the angle between uᵢ and the next normal. Then 0 < θᵢ < 180°, and the sum of all θᵢ is 360°. Put k = sum of tan(θᵢ/2).

*The number k.* The tangent is strictly convex between 0° and 90°, so k ≥ j · tan(180°/j). This decreases with j, so k ≥ 6 tan 30° = 2√3, with equality only for j = 6 and equal angles. (4)

*The inner polygon.* Let Q′ be the set of the points of Q at a distance of at least 1 from the lines of all sides. It is convex and compact, and it contains the n centres. It is a polygon whose sides have normals among the uᵢ, or a segment, or a point. (For a segment both of its normals are among the uᵢ, because otherwise the inequalities would leave room on one side of it.) Let A′ and P′ be its area and perimeter (with P′ = twice the length for a segment). For each i let gᵢ be the largest value of uᵢ · x on Q′, and let

Q₁ = the set of all x with uᵢ · x ≤ gᵢ + 1 for all i.

Q has the inequalities uᵢ · x ≤ hᵢ with some hᵢ ≥ gᵢ + 1. So Q₁ is contained in Q.

*The size of Q₁.* Q₁ is made of the following pieces that do not overlap: Q′ itself; a rectangle of width 1 on each side of Q′; and for each i a kite at the point where the lines uᵢ · x = gᵢ and uᵢ₊₁ · x = gᵢ₊₁ meet. (If the side of Q′ for some uᵢ has length 0, its rectangle is missing. A segment has two rectangles, one on each side.) A kite has two sides of length 1 and two sides of length tan(θᵢ/2), and its area is tan(θᵢ/2). So

area(Q₁) = A′ + P′ + k and perimeter(Q₁) = P′ + 2k. (5)

*The bound for P′.* Q′ has at most six sides. By the isoperimetric inequality for polygons, A′ ≤ P′²/(4 · 6 tan 30°) = P′²/(8√3), and for P′ > 0 equality holds only for a regular hexagon. Together with (1) for Q′ this gives

3m(m − 1) = n − 1 ≤ A′/(2√3) + P′/4 ≤ P′²/48 + P′/4. (6)

For P′ = 12(m − 1) the right side is 3(m − 1)² + 3(m − 1) = 3m(m − 1). So P′ ≥ 12(m − 1).

*The area.* By (6), A′ ≥ 6√3m(m − 1) − (√3/2)P′. So

```math
\begin{aligned}
\mathrm{area}(Q)&\ge A'+P'+k\;\ge\;6\sqrt3\,m(m-1)+\Bigl(1-\frac{\sqrt3}2\Bigr)P'+2\sqrt3\\
&\ge 6\sqrt3\,m(m-1)+(12-6\sqrt3)(m-1)+2\sqrt3\\
&=6\sqrt3\,(m-1)^2+12(m-1)+2\sqrt3=H .
\end{aligned}
```

*The perimeter.* Q₁ is a convex set inside the convex set Q, so its perimeter is not larger. So perimeter(Q) ≥ P′ + 2k ≥ 12(m − 1) + 4√3.

*Equality.* In both cases equality needs P′ = 12(m − 1), k = 2√3 and Q = Q₁. For P′ = 12(m − 1) there is equality everywhere in (6), so Q′ is a regular hexagon with side 2(m − 1), or a point if m = 1. By k = 2√3, Q has six sides and equal angles. So Q = Q₁ is the regular hexagon with side 2(m − 1) + 2/√3. It contains n disks, by Section 1 (and for m = 1 it is the regular hexagon around one disk). ∎

**Remark.** Q₁ and formula (5) are also behind Theorem 4 of the authors. Their proof uses the inequality of Wegner, ours that of Oler. For triangles the argument of this section gives Theorem 2 again.

## 4. Two other readings of Conjecture 3

**Regular hexagons.** One can read the conjecture for *regular* hexagons only: "the smallest regular hexagon that contains n disks is the same as the one for n − 1 disks". The example of Section 1 says nothing on this version, because the new hexagon is not regular. For n = 7 this version is true:

**Proposition 4.** A regular hexagon that contains six disks has at least the side 2 + 2/√3. So it is at least as large as the smallest one for seven disks.

*Proof.* The centres lie in the regular hexagon Q′ with the same middle point O and a side t that is smaller by 2/√3. Suppose t < 2. Every point of Q′ has a distance of at most t from O. If O is a centre, then every other centre has a distance less than 2 from it, a contradiction. If O is not a centre, look from O at the six centres. The six angles between neighbouring directions add up to 360°, so one of them is at most 60°. The two centres there have distances a and b from O, with a ≥ b, and the square of their distance is at most a² + b² − 2ab cos 60° = a² − b(a − b) ≤ a² < 4, again a contradiction. So t ≥ 2. ∎

We do not know the answer for n = 19 or any larger n.

**Perimeter.** One can also ask for the smallest *perimeter*. The hexagon of Section 1 has the same perimeter as the regular one, so it does not decide this question. For n = 7 another example does:

**Proposition 5.** There is a hexagon that contains six disks and has a smaller perimeter than every hexagon that contains seven disks.

*Proof.* Take one disk with the centre O and five disks around it, with centres at the corners of a regular pentagon at distance 2 from O. Neighbours in the pentagon have the distance 4 sin 36° = √(10 − 2√5) > 2. Draw the regular pentagon whose sides touch the five disks from outside, and cut off one of its corners by the tangent to the disk at this corner that is perpendicular to the line from O to the corner. This is a hexagon that contains the six disks. Four of its exterior angles are 72° and two are 36°. By (5), with the pentagon of the centres as Q′, its perimeter is

5 · 4 sin 36° + 8 tan 36° + 4 tan 18° = 5√(10 − 2√5) + 8√(5 − 2√5) + (4/5)√(25 − 10√5).

From √5 > 2.236 we get √(10 − 2√5) < 2.3512, √(5 − 2√5) < 0.7267 and √(25 − 10√5) < 1.6249. So the perimeter is less than 11.756 + 5.8136 + 1.29992 < 18.870. By Theorem 3 every hexagon that contains seven disks has at least the perimeter 12 + 4√3 > 12 + 4 · 1.732 = 18.928. ∎

We did not look at larger n here.
