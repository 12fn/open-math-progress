# Proofs

The [README](README.md) has the question in plain language, the credits and the checking status. Sections 2 to 4 are hand proofs, Section 5 is a computation. Nothing here is checked in Lean and no human expert has reviewed it.

## 1. Conventions and what the rule predicts

P is a set of n points in the plane, no three on a line. Two segments between points of P *meet* if they share an end or cross. A *valid colouring* gives different colours to segments that do not meet. So the segments of one colour, a *class*, pairwise meet. $`\chi(P)`$ is the least number of colours.

For $`m\ge1`$ let s(m) be the largest integer s with $`s(s+1)/2\le m`$, and let f(m) be the least number of colours for m points in convex position. By Theorem 1 of Fabila-Monroy, Jonsson, Valtr and Wood ([arXiv:1804.01057v2](https://arxiv.org/pdf/1804.01057v2))

```math
f(m)=m-s(m).
```

**The rule.** Let m be the size of a largest subset of P in convex position. Colour the segments inside this subset with f(m) colours, and give each of the other n − m points one new colour for all its segments that are not yet coloured. This is always a valid colouring. It has

```math
n-m+f(m)=n-s(m)
```

colours. If there are several largest convex subsets, the number is the same for each. The conjecture says that $`\chi(P)=n-s(m)`$ for every P. We always have $`\chi(P)\le n-s(m)`$, and the number n − s(m) does not increase when m grows.

## 2. Ten points [hand]

**Theorem 1.** Let 0, 1, …, 8 be the corners of a convex nonagon, in this order. The three diagonals 04, 37 and 16 cross each other. Let 9 be a point inside the small triangle between them, with no three of the ten points on a line. Suppose that 04 separates 9 from the corners 1, 2, 3, that 37 separates it from 4, 5, 6, and that 16 separates it from 7, 8, 0. (In some nonagons the triangle lies on the other side of the three diagonals. For them the table below does not work.) Then $`\chi(P)=6`$, and the rule gives 7.

*The rule.* All ten points are not in convex position, so m = 9, s(9) = 3 and 10 − 3 = 7.

*Six colours are enough.* The classes are

| class | segments |
|---|---|
| A | 14 24 34 35 36 39 49 |
| B | 12 13 23 26 27 29 |
| C | 07 08 18 28 38 48 78 89 |
| D | 05 15 25 45 46 56 57 58 59 |
| E | 01 02 03 04 09 16 17 19 |
| F | 06 37 47 67 68 69 79 |

They have 7 + 6 + 8 + 9 + 8 + 7 = 45 segments, and each segment occurs once. We check that two segments of a class always meet.

*Both segments join corners.* They cross exactly if their ends alternate around the nonagon. This is quickly read off the table. For example 14 and 36 in class A alternate: 1, 3, 4, 6.

*One segment ends at 9.* A segment from the corner j to the point 9 stays inside the nonagon. So it crosses the diagonal ab exactly if ab separates j from 9. By assumption

* the diagonal 04 separates 9 from the corners 1, 2, 3,
* the diagonal 37 separates 9 from the corners 4, 5, 6,
* the diagonal 16 separates 9 from the corners 7, 8, 0.

A diagonal with both ends among 0, …, 4 therefore separates 9 from all corners strictly between its ends. The same holds for diagonals with both ends among 3, …, 7, and for those with both ends among 6, 7, 8, 0, 1. The pairs that do not share an end are these sixteen:

| class | crossings |
|---|---|
| A | 39 with 14 and 24; 49 with 35 and 36 |
| B | 29 with 13 |
| C | 89 with 07 |
| D | 59 with 46 |
| E | 19 with 02, 03 and 04; 09 with 16 and 17 |
| F | 69 with 37 and 47; 79 with 06 and 68 |

In each case the corner lies strictly between the ends of the diagonal, on the side described above.

*Five colours are not enough.* Nine points in convex position have 36 segments. By Lemma 4 of arXiv:1804.01057v2, k ≤ m − 3 colours cover at most $`km-k(k-1)/2`$ of the segments between m points in convex position. For m = 9 and k = 5 this is 45 − 10 = 35. ∎

**Two positions.** (a) The regular nonagon with its centre. The diagonals 04, 37 and 61 are turned into each other by a third of a turn and do not pass through the centre, so the centre lies in the triangle. Each of them cuts off an arc of 160°, less than half of the circle. So it separates the centre from the three corners inside this arc, as Theorem 1 asks. No diagonal of a regular nonagon passes through the centre, so no three points are on a line.

(b) The *grid set*

| 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| (2, 6) | (3, 4) | (9, 1) | (14, 3) | (16, 7) | (17, 12) | (12, 17) | (8, 17) | (1, 12) | (10, 10) |

The program [example.py](example.py) tests all conditions of Theorem 1 for the grid set, with integers. We need this set in the next section. There the regular nonagon does not work with the same choices.

## 3. From one triangular size to the next [hand]

**Theorem 2.** For every $`S\ge4`$ there is a set $`P_S`$ of S(S + 1)/2 points, not in convex position, with a valid colouring with S(S + 1)/2 − S colours.

The colouring of the new points is the one of arXiv:1804.01057v2, Section 3, for convex position, which is due to Jonsson. Here it is attached to another starting set.

**The points.** Let $`P_4`$ be the grid set. For S > 4 put M = S(S + 1)/2 − 10 and add the points

```math
q_j=(j,\;D-j^2),\qquad j=1,\dots,M,
```

on one arc high above the grid set. Here D is one large number, chosen once for the given S. We call the points of $`P_4`$ *low* and write x(p) for the first coordinate. No two low points have the same x(p).

**Lemma 1.** If D is large enough, the following holds for all low points p, p′ and all indices.

* (a) No three points of $`P_S`$ are on a line.
* (b) If x(p′) < x(p) and i < j, the segments $`p\,q_i`$ and $`p'q_j`$ cross.
* (c) If i < j < k, the segments $`p\,q_j`$ and $`q_iq_k`$ cross.
* (d) If i < j < k < l, the segments $`q_iq_k`$ and $`q_jq_l`$ cross.
* (e) If the vertical ray upwards from p crosses the inside of a segment ab between low points, then each segment $`p\,q_j`$ crosses ab.

*Proof.* When D grows, the line through p and $`q_j`$ becomes vertical. Near the low points it is as close as we like to the vertical line through p, and near the arc to the vertical line through $`q_j`$. So for large D: a low point p′ with x(p′) < x(p) is on its left, one with x(p′) > x(p) on its right, and the points $`q_i`$ with i < j are on its left, those with i > j on its right. (∗)

The line through $`q_i`$ and $`q_k`$ has the slope −(i + k). For large D all low points are below it. For i < j < k the point $`q_j`$ is above it, because the parabola is concave. The lines through two low points are not vertical, so for large D all $`q_j`$ are above them. (∗∗)

(a) No three points of the grid set are on a line. The other cases follow from (∗∗) and from the fact that no three points of a parabola are on a line. (b) By (∗) the line $`p'q_j`$ has $`q_i`$ on its left and p on its right. The line $`p\,q_i`$ has p′ on its left and $`q_j`$ on its right. (c) By (∗) the line $`p\,q_j`$ separates $`q_i`$ from $`q_k`$. By (∗∗) the line $`q_iq_k`$ separates p from $`q_j`$. (d) The points of the arc are in convex position in the order of their indices. (e) The points a and b are on different sides of the vertical line through p, so by (∗) also of the line $`p\,q_j`$. The point p is below the line ab and $`q_j`$ is above it. ∎

**Good colourings.** Let R consist of the low points and of $`q_1,\dots,q_t`$ for some t ≤ M. A valid colouring of the segments of R is *good* if

* each class has an *apex*, a point of R, and different classes have different apexes,
* for each class with apex a, each of its segments contains a or is crossed by all segments $`a\,q_j`$ with j > t.

**Start.** The colouring of the grid set in Section 2 is good for t = 0. The apexes are 3, 2, 0, 4, 1, 9 for the classes A to F. By Lemma 1(e) it is enough that the vertical ray upwards from the apex crosses each segment of the class that does not contain the apex. The apex must lie strictly between the ends in the first coordinate, and the segment must be higher there:

| class | apex | height of the other segments above x(apex) |
|---|---|---|
| A | 3 = (14, 3) | 14: 6.5; 24: 5.3; 49: 8 |
| B | 2 = (9, 1) | 13: 3.5 |
| C | 0 = (2, 6) | 18: 8; 28: 10.6; 38: 11.3; 48: 11.7; 78: 12.7; 89: 11.8 |
| D | 4 = (16, 7) | 05: 11.6; 15: 11.4; 25: 10.6; 56: 13; 57: 12.6; 58: 12; 59: 11.7 |
| E | 1 = (3, 4) | 02: 5.3; 03: 5.8; 04: 6.1; 09: 6.5 |
| F | 9 = (10, 10) | 06: 14.8; 37: 12.3; 47: 14.5; 67: 17; 68: 16.1 |

**Lemma 2.** Let R have r points and a good colouring with r − s classes, and let $`t+s+1\le M`$. Then R with the next s + 1 points of the arc has a good colouring with r classes. This is (r + s + 1) − (s + 1), so s has grown by one.

*Proof.* There are s points of R that are not apexes. Order them as $`y_1,\dots,y_s`$: first the low ones by decreasing x, then those on the arc by increasing index. Let $`i_1,\dots,i_{s+1}`$ be the new points in the order of the arc.

*Step 1.* To each old class add the segments from its apex to all new points. The added segments share the apex. An old segment without the apex is crossed by each of them, because the old colouring is good.

*Step 2.* For a = 1, …, s put h = s + 1 − a. The new class number a has the apex $`i_a`$ and the segments

* $`y_l\,i_a`$ for l ≤ h,
* $`y_l\,i_{a+1}`$ for l ≥ h,
* $`i_a\,i_b`$ for all b with a < b ≤ s + 1.

*The new classes are valid.* Two kinds of pairs do not share an end.

* $`y_l\,i_a`$ and $`y_k\,i_{a+1}`$ with l ≤ h ≤ k and l ≠ k, so l < k. If both y are low, then $`x(y_k)\lt x(y_l)`$, and they cross by (b). If $`y_l`$ is low and $`y_k`$ is on the arc, then $`y_k`$ comes before $`i_a`$ and $`i_{a+1}`$ there, and they cross by (c). If both are on the arc, the order is $`y_l,y_k,i_a,i_{a+1}`$, and they cross by (d). The fourth case, $`y_l`$ on the arc and $`y_k`$ low, does not occur, because l < k.
* $`i_a\,i_b`$ and $`y_l\,i_{a+1}`$ with b > a + 1. They cross by (c) if $`y_l`$ is low, and by (d) if it is on the arc.

*Each new segment is in exactly one class.* A segment from an old apex to a new point is in the class of the apex. A segment $`i_a\,i_b`$ with a < b has a ≤ s and is in the new class a. A segment $`y_l\,i_j`$ is in the new class j if j ≤ s and l ≤ s + 1 − j. It is in the new class j − 1 if j ≥ 2 and l ≥ s + 2 − j. For 2 ≤ j ≤ s exactly one of these holds. For j = 1 the first one holds for all l ≤ s, for j = s + 1 the second one for all l ≥ 1.

*The colouring is good.* The apexes $`i_1,\dots,i_s`$ are new and different. Let c be a later point of the arc. For the old classes the added segments contain the apex. In the new class a the only segments without the apex are $`y_l\,i_{a+1}`$. They are crossed by $`i_a\,c`$, by the same argument as for $`i_a\,i_b`$. ∎

**End of the proof of Theorem 2.** The grid set has a good colouring with 10 − 4 classes, so s = 4. Using Lemma 2 for s = 4, 5, …, S − 1 gives a set with 10 + 5 + 6 + … + S = S(S + 1)/2 points and S(S + 1)/2 − S classes. The point 9 is inside the nonagon, so $`P_S`$ is not in convex position. ∎

## 4. Every size from 10 on [hand]

**Theorem 3.** For every $`n\ge10`$ there is a set of n points with a valid colouring with n − s(n) colours, for which the rule gives at least n − s(n) + 1.

*Proof.* Put S = s(n), so $`S\ge4`$. Let N = S(S + 1)/2 and k = n − N. Then 0 ≤ k ≤ S, because n < (S + 1)(S + 2)/2. For k = 0 take $`P_S`$. It is not in convex position, so m ≤ N − 1. For k ≥ 1 we add k points very near the point 9 of $`P_S`$.

*A line that halves the other points.* Turn a directed line around the point 9 and count the points of $`P_S`$ on its left. No line through 9 contains two other points. So the count changes by one each time the line passes over a point. After half a turn the count L has become N − 1 − L. So at some moment there are exactly ⌊(N − 1)/2⌋ points on one side, the *small side*, the other ⌈(N − 1)/2⌉ on the other side, and none except 9 on the line. Let w be the direction of this line, and let v be a vector across it that points to the small side.

*The new points.* Write c for the point 9 and take the *cluster*

```math
c_t=c+\delta t\,w+\delta^2t^2\,v,\qquad t=0,1,\dots,k,
```

with a small δ > 0. So $`c_0`$ is the point 9. The cluster lies on a small, flat arc. The line through $`c_i`$ and $`c_j`$ has the direction $`w+\delta(i+j)v`$. If δ is small enough, then

* no three of the n points are on a line,
* each line through two points of the cluster has the same points of $`P_S`$ on its two sides as the halving line,
* no segment between two points of $`P_S`$ other than 9 comes near the cluster,
* if one point of the cluster takes the place of 9, all triples of points of $`P_S`$ keep their orientation.

*The colouring.* Colour the segments of $`P_S`$ with N − S colours. Then give each of $`c_1,\dots,c_k`$ one new colour for all its segments to earlier points. This is valid, and it has N − S + k = n − S colours.

*Convex subsets have at most N − 1 points.* Let A be a subset in convex position.

* **A has at most one point of the cluster.** Put 9 in its place. This gives a subset of $`P_S`$ in convex position with the same number of points. $`P_S`$ itself is not in convex position. So |A| ≤ N − 1.
* **A has exactly two points c′, c″ of the cluster.** Suppose A also has points p and q on different sides of the line c′c″. In a convex quadrilateral with the corners p, q, c′, c″ the segment pq would then cross the segment c′c″. But pq does not come near the cluster. So the other points of A are all on one side of the line, and |A| ≤ 2 + ⌈(N − 1)/2⌉. This is at most N − 1, because ⌊(N − 1)/2⌋ ≥ 4.
* **A has at least three points of the cluster.** Let $`c_h,c_i,c_j`$ with h < i < j be three of them, and let p be a point outside the cluster that is not on the small side. The point $`c_i`$ is on the same side of the line $`c_hc_j`$ as p, because the arc bends towards the small side at its ends. Seen from p, the point $`c_i`$ lies between $`c_h`$ and $`c_j`$, because p is not on the halving line and the cluster is nearly parallel to it. So $`c_i`$ is inside the triangle $`p\,c_hc_j`$, and p is not in A. Hence |A| ≤ (k + 1) + ⌊(N − 1)/2⌋ ≤ (S + 1) + ⌊(N − 1)/2⌋. This is at most N − 1 if S + 1 ≤ ⌈(N − 1)/2⌉. For S = 4 this says 5 ≤ 5. For S ≥ 5 it follows from (N − 1)/2 − (S + 1) = (S² − 3S − 6)/4 > 0.

*The rule.* So m ≤ N − 1 and s(m) ≤ S − 1. The rule gives n − s(m) ≥ n − S + 1. ∎

**Remark.** The colourings do not depend on any theorem about convex position. The count of the rule does: it uses that m points in convex position really need m − s(m) colours. For n ≤ 14 only f(9) = 6 is needed, which both programs in Section 5 confirm. For larger n we rely on the lower bound in arXiv:1804.01057v2.

## 5. At most nine points [computation]

**Theorem 4.** For every set of n ≤ 9 points, no three on a line, $`\chi(P)=n-s(m)`$. So the rule is right.

For n = 1, 2, 3 there are 0, 1 and 1 colours, and the rule gives the same. For 4 ≤ n ≤ 9 it is a complete computation. Whether two segments meet, and which subsets are in convex position, depends only on the *order type*: the list that says for each three points whether they turn left or right. The programs run through all **abstract** order types, up to relabelling and reflection. These are the lists that satisfy the usual conditions on four and five points. Every set of points has one. A few abstract types with nine points do not come from points. They do no harm here, because the rule holds for them too.

| points | order types | largest convex subset : least number of colours (number of types) |
|---:|---:|---|
| 4 | 2 | 3 : 2 (1), 4 : 2 (1) |
| 5 | 3 | 4 : 3 (2), 5 : 3 (1) |
| 6 | 16 | 4 : 4 (9), 5 : 4 (6), 6 : 3 (1) |
| 7 | 135 | 4 : 5 (30), 5 : 5 (93), 6 : 4 (11), 7 : 4 (1) |
| 8 | 3,315 | 4 : 6 (77), 5 : 6 (2,529), 6 : 5 (684), 7 : 5 (24), 8 : 5 (1) |
| 9 | 158,830 | 5 : 7 (88,433), 6 : 6 (66,643), 7 : 6 (3,710), 8 : 6 (43), 9 : 6 (1) |

In every row the number of colours is n − s(m).

**Two programs** compute this table, with the same result. For each type both find the largest convex subset and the exact least number of colours. They show that n − s(m) colours are enough and that one colour less is not.

| | [ordertypes.cpp](ordertypes.cpp) | [audit/chi.cpp](audit/chi.cpp) (first referee) |
|---|---|---|
| list of types | adds an extreme point to each smaller type, in all possible ways | writes down all sign lists of n − 1 points sorted around an extreme point |
| equal types | compared by the number of points to the left of each line | compared by their sorted sign lists |
| colours | plain backtracking, segment by segment | all largest classes, then an exact covering search |
| time for n = 9 | 15 s | 68 s |

Both lists use the same known fact: if the other points are sorted around an extreme point, then for any four of them, in this order, the orientations of the triples (abc, abd, acd, bcd) change at most once.

## 6. The other conjecture

Fabila-Monroy, Hidalgo-Toscano, Leaños and Lomelí-Haro ([arXiv:1711.05425](https://arxiv.org/abs/1711.05425), v5, p. 3) conjecture that $`\chi(P)\ge f(n)`$ for all sets of n points. Nothing here contradicts it. The colourings in Theorem 3 have n − s(n) = f(n) colours, **not fewer**. By Theorem 4 it holds for n ≤ 9, since s(m) ≤ s(n).

*Sets that need no more colours than convex position.* For most n they are easy to find. Take n − 1 points in convex position and a further point inside their polygon, with a colour of its own. This gives f(n − 1) + 1 colours, and this is f(n) unless n = s(s + 1)/2 for some s (Lemma 16 of the thesis). So only the sizes 10, 15, 21, … in Theorem 2 add something. For the size 6 there is no such set, by the table above.
