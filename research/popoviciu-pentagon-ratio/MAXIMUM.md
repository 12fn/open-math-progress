# The largest inner pentagon for every ratio k

This page belongs to [README.md](README.md) and uses Sections 1 to 4 of [PROOF.md](PROOF.md). The proof has a part by hand (Sections 1 to 4 and 6) and a part by computer (Section 5). No human expert has read it.

## 1. The theorem

Let C₂(k) be the largest value of s/S among all convex pentagons, degenerate ones with S > 0 included. M(k) is the number of the paper, and R(k) the value of the regular pentagon, formula (6) of PROOF.md.

**Theorem 5 (computer-assisted).** There are two numbers k_a and k_b with

5.17725 < k_a < 5.17732 and 5.49445 < k_b < 5.49452

and the following properties.

- **0 < k ≤ k_a:** C₂(k) = M(k). For k < k_a the maximum is reached only by the pentagons of the paper: a triangle EBC with A on EB and D on EC, |EA|/|AB| = u⋆, |ED|/|DC| = v⋆, up to a cyclic change of the names.
- **k_a < k < k_b:** C₂(k) is larger than M(k) and larger than R(k). The maximum is reached only by pentagons that have exactly one vertex on the segment between its two neighbours. So they are quadrilaterals with a fifth vertex on one side.
- **k ≥ k_b:** C₂(k) = R(k). For k > k_b the maximum is reached only by the regular pentagon and its affine images.

So the inequality of Conjecture 1 is true exactly for k ≤ k_a. For k = 1 this agrees with Theorem 4 of Mabry and Nikonorov. The limit k → ∞, where the five lines are the diagonals, is included in the computation (t = 1 below), and there the result agrees with Theorem 1.2 of Cho, Ismailescu, Kim and Lee.

At k = k_a both the pentagon of the paper and a pentagon with one vertex on a side reach the maximum. At k = k_b the regular pentagon and a pentagon with one vertex on a side do. We have no formula for C₂(k) between k_a and k_b.

## 2. From pentagons to five numbers

Let S = 1, and let a₀, …, a₄ be the ears. They satisfy (1) of PROOF.md, and by (2) there

s = 1 − t + t·f, f = Σ T_j, T_j = a_j a_{j+1}(t²/N_j − 1), N_j = t(1 − a_{j+3}) + (1 − t)a_j − t(1 − t)a_{j+1}. (7)

Ears at distance two do not overlap, so

a_j + a_{j+2} ≤ 1 for all j. (8)

A point lies in at most two ears, because among three ears there are always two at distance two. So Σ a_j ≤ 2.

**Lemma 2.** N_j ≥ t²(1 − a_{j+3}). So a_j a_{j+1} t²/N_j ≤ a_j a_{j+1}/(1 − a_{j+3}) ≤ min(a_j, a_{j+1}), and T_j ≤ min(a_j, a_{j+1}).

*Proof.* By (8), a_{j+1} ≤ 1 − a_{j+3}. So N_j ≥ t(1 − a_{j+3}) − t(1 − t)(1 − a_{j+3}). The rest follows from a_j ≤ 1 − a_{j+3} and a_{j+1} ≤ 1 − a_{j+3}, which is (8) again. ∎

If N_j = 0, then a_{j+3} = 1 and a_j = a_{j+1} = 0. There T_j means 0. By Lemma 2, f is then continuous on the closed bounded set of all (a₀, …, a₄) with a_j ≥ 0, (1) and (8). So f has a maximum on this set, also for t = 1. The set may contain points that belong to no pentagon. Section 6 shows that the maximum is reached by pentagons, so C₂(k) exists as a largest value.

**Lemma 3.** N_j ≥ a_j + t²a_{j+1} − t a_j a_{j+1}, and if 0 < a_j, a_{j+1} < 1, equality holds only for a_{j+2} = a_{j+4} = 0. So T_j ≤ Γ(a_j, a_{j+1}) with Γ(x, y) = xy(t²/(x + t²y − txy) − 1), and Γ ≤ m(t). Here m(t) = r²(1 − r) for t = r(2 − r)².

*Proof.* Solve (1) for b = a_{j+3}, with x = a_j, y = a_{j+1}, p = a_{j+2}, q = a_{j+4}:

(1 − x)(1 − y) − b = (p(1 − y)x + q(1 − x)y)/(1 − p − q) ≥ 0.

If p + q = 1, then (1) becomes xp + yq = xy. As y ≤ 1 − q = p by (8), this gives x(p − y) = 0 and yq = 0. For y = 0 the bound b ≤ (1 − x)(1 − y) is b ≤ 1 − x, which is (8). For q = 0 we have p = 1 and x ≤ 1 − p = 0, and the bound is b ≤ 1 − y, again (8). Put this bound for b into N_j. Section 2 of PROOF.md shows that the maximum of Γ is r²(2 − r) − r² = r²(1 − r), only for x = tr and y = r/t. ∎

By (5) of PROOF.md, 1 − t + t·m(t) = M(k). So C₂(k) = M(k) means that the maximum of f is m(t). Let ρ(t) = (R(k) − 1 + t)/t be the value of f for the regular pentagon.

## 3. Small k by hand

**Lemma 4.** For 0 < t ≤ 1/20, that is k ≤ 1/19: f ≤ m(t), with equality only for the pentagons of the paper.

*Proof.* Let P be the set of all j with T_j > 0. For j in P we have N_j < t². Two consequences:

- by Lemma 3, a_j(1 − t a_{j+1}) < t²(1 − a_{j+1}), so a_j < t²; (9)
- by the definition of N_j, 1 − a_{j+3} < t + (1 − t)a_{j+1}, so a_{j+1} + a_{j+3} > 1 − t. (10)

*P contains j and j + 1.* Then a_j, a_{j+1} < t², and (10) gives b = a_{j+3} > 1 − t − t² ≥ 0.9475. (10) for j + 1 gives a_{j+2} + a_{j+4} > 1 − t. So one of these two is at least 0.475.
 If it is q = a_{j+4}, then N_{j+3} ≥ (1 − t)(b − tq) ≥ 0.85, and T_{j+3} ≤ −bq(1 − 0.003) < −0.44.
 If it is p = a_{j+2}, then N_{j+2} ≥ p(1 − t) ≥ 0.45 by Lemma 3, and T_{j+2} ≤ −pb(1 − 0.006) < −0.44.
 The positive terms are below t² ≤ 0.0025 each, by (9) and Lemma 2. So f < 0.

*P contains no neighbours.* Then P has at most two elements. If P is empty, f ≤ 0. If P = {j}, then f ≤ T_j ≤ m(t). Equality needs equality in Lemma 3, and so the pentagon of the paper.
 Let P = {j, j + 2}. Then a_j, a_{j+2} < t². By (10) for j + 2, a_{j+3} + a_j > 1 − t, so b = a_{j+3} > 1 − t − t², and y = a_{j+1} ≤ 1 − b < t + t² ≤ 0.0525. So

T_j ≤ xy·t²/(x(1 − ty)) ≤ t²y/(1 − ty) < 0.0527 t²,

and by (9) for j + 2 with p = a_{j+2}: p < t²(1 − b)/(1 − t). So T_{j+2} ≤ pb·t²/(t²b) − pb = p(1 − b) < t²·0.0525²/0.95 < 0.003 t².
 Together f < 0.056 t². But m(t) ≥ t²/16 = 0.0625 t², because m(t)/t² = (1 − r)/(2 − r)⁴ and (1 − r/2)⁴ ≤ 1 − r for 0 ≤ r ≤ 1/2. ∎

## 4. What the computer checks

The names of the vertices can be changed cyclically. So we may assume that a₀ + a₂ is the smallest of the five sums a_j + a_{j+2}. We write α = a₀, β = a₂, p = a₃, q = a₄ and e = a₁. By (1),

e = ((1 − p)(1 − q) − α(1 − q) − β(1 − p))/(1 − α − β). (11)

As Σ a_j ≤ 2, the smallest sum satisfies α + β ≤ 4/5. **The region K** is the set of all (α, β, p, q) with

α, β, p, q, e ≥ 0, α + β ≤ 4/5, α ≤ q, β ≤ p, α + β ≤ e + p, α + β ≤ e + q, α + p ≤ 1, β + q ≤ 1.

The other parts of (8), e + p ≤ 1 and e + q ≤ 1, follow from (11), because

(1 − p − e)(1 − α − β) = q(1 − p − α) + αp ≥ 0 and (1 − q − e)(1 − α − β) = p(1 − q − β) + βq ≥ 0. (12)

Every convex pentagon gives a point of K after a cyclic change of the names. K may contain other points, too. This does no harm: an upper bound on K is a bound for all pentagons, and Section 6 shows that the points where the maximum is reached belong to pentagons.

**Lemma 5.** Let K′ be the larger set of all (α, β, p, q) with α, β, p, q ≥ 0, α + β < 1, α + p ≤ 1 and β + q ≤ 1. On K′, e does not increase if one of the four variables grows and the others stay fixed. So if a point of K has α > 0, then the point with a slightly smaller α is also in K, and the same is true for β.

*Proof.* A point of K′ stays in K′ if one of the variables gets smaller, and (12) holds on K′. The derivative of e in p is −(1 − q − β)/(1 − α − β) ≤ 0, in q it is −(1 − p − α)/(1 − α − β) ≤ 0, in α it is (e − (1 − q))/(1 − α − β) ≤ 0, and in β it is (e − (1 − p))/(1 − α − β) ≤ 0. If α goes down and e goes up, all conditions of K stay true. ∎

So for a point of K in a box, e is at most its value at the lower corner of the box. It is at least the value at the upper corner, if that corner is in K′. The corners themselves need not be in K.

**The five statements.** r is the parameter, with t = r(2 − r)². Put r₀ = 835584, r₁ = 19121466, r₂ = 19121528, r₃ = 19393382, r₄ = 19393439, r₅ = 25633307, all divided by 2²⁶. Here t(r₀) < 1/20 and r₅ > 1/φ², so that k = ∞ is included.

- **(A)** For r₀ ≤ r ≤ r₁: if a point of K is a maximum of f on K, then α = β = 0 or f < m(t) there.
- **(gap 1)** For r₁ ≤ r ≤ r₂: the same, or the point lies in a certain box Z₁. In Z₁ we have α > 0, ∂f/∂β < 0 and ∂(f − m)/∂r > 0.
- **(B)** For r₂ ≤ r ≤ r₃: a maximum of f on K has β = 0. There are points of K with f > m(t) and f > ρ(t).
- **(gap 2)** For r₃ ≤ r ≤ r₄: a maximum of f on K is the regular pentagon, or α = β = 0, or f < ρ(t) there, or it lies in a certain box Z₂. In Z₂ we have α > 0, ∂f/∂β < 0 and ∂(f − ρ)/∂r < 0.
- **(C)** For r₄ ≤ r ≤ 1/φ²: a maximum of f on K is the regular pentagon, or α = β = 0, or f < ρ(t) there.

The two boxes, rounded: Z₁ has 0.017 ≤ α ≤ 0.057, 0 ≤ β ≤ 0.02, 0.229 ≤ p ≤ 0.269, 0.292 ≤ q ≤ 0.333. Z₂ has 0.083 ≤ α ≤ 0.124, 0 ≤ β ≤ 0.02, 0.256 ≤ p ≤ 0.297, 0.251 ≤ q ≤ 0.292. The derivatives in r are taken for fixed α, β, p, q.

**Where the equality is.** Interval boxes alone cannot decide a point where f is equal to the bound. There are two such places, and both are treated by an argument and not by small boxes.

- *The pentagon of the paper* has α = β = 0. If α = β = 0, only the term T₃ is left, and f = Γ(p, q) ≤ m(t) by Lemma 3, with equality only for p = tr, q = r/t. This is done by hand for all p, q. Near this place, and everywhere else where it helps, the program shows ∂f/∂α < 0 or ∂f/∂β < 0 on a whole box. Then no point of the box with α > 0 (or β > 0) is a maximum on K, by Lemma 5. What remains of the box is its face α = 0 (or β = 0). In the end only α = β = 0 remains.
- *The regular pentagon* is α = β = p = q = a⋆ = (5 − √5)/10. Its derivatives in α, β, p, q are 0. For the derivative of f along the surface (1) at this point is a linear function on the vectors with sum 0 that does not change under the cyclic shift, and only 0 has this property. The program shows that the matrix of the second derivatives of f is negative definite on a whole cube around this point. So f is strictly concave there, and f < ρ(t) in the cube except at its centre.

## 5. How the computer checks it

[maximum.cpp](maximum.cpp) works with intervals. All operations are done with the rounding mode "up" of the processor (IEEE 754, set by the standard function fesetround), and each interval [a, b] is stored as −a and b, so that both ends are always rounded to the safe side. The program first tests that the rounding mode is respected. Only additions, multiplications and divisions are used in this way. √5 is replaced by two numbers whose squares are checked. Square roots and the search for good starting points occur only for guesses, and nothing depends on their quality.

The program keeps a list of boxes in the variables (α, β, p, q, r) that cover K for a small piece of r. A box is finished if one of these tests succeeds, and otherwise it is cut into halves.

1. The box has no point of K. For this, e is bounded by its values at two corners of the box, by Lemma 5.
2. An upper bound of f − m (or f − ρ) on the box is negative. The bound is computed term by term, with Lemma 2, or by the mean value theorem from the centre of the box and bounds for all five derivatives.
3. ∂f/∂α < 0 or ∂f/∂β < 0 on the box, as explained above. If the box touches α = 0, it is replaced by its face.
4. α = β = 0 on the box (in part B: β = 0).
5. In parts gap 2 and C: the box lies in the cube around the regular pentagon.
6. In the two gaps: the box lies in Z₁ or Z₂.

For the cube, the second derivatives are enclosed on small sub-boxes with the help of third derivatives. An approximate inverse of the Cholesky factor is applied from both sides, and the result must be strictly diagonally dominant with positive diagonal. In part B, f − m is replaced by f − f(X) with a fixed point X for each piece of r. The program shows that X is a point of K and that f(X) > m and f(X) > ρ on the piece. So a point with f < f(X) is not a maximum on K.

| part | r · 2²⁶ | k | seconds | boxes |
|---|---|---|---|---|
| A | 835584 to 19121466 | 0.0517 to 5.17726 | 9 | 8.1 million |
| gap 1 | to 19121528 | to 5.17732 | 1 | 0.2 million |
| B | to 19393382 | to 5.49446 | 49 | 18.9 million |
| gap 2 | to 19393439 | to 5.49452 | 4 | 0.8 million |
| C1 | to 22145000 | to 11.55 | 166 | 83.0 million |
| C2 | to 25633307 | to infinity | 81 | 48.0 million |

The output is in [maximum.out](maximum.out).

**A second program.** [second.cpp](second.cpp) checks (A), (B) and (C) again, with the same ends. It was written by the same AI session, but it shares no code and little of the method:

- it computes with integers only, in units of 2⁻⁴⁰, and every rounding is written out. A bound in which a number above 2²¹ occurs is not used;
- the region is another one: e is the largest ear, in place of the condition on α + β. Lemma 5 is true for this region, too. Here α + β = 1 is possible, and then e is not given by (11). For boxes near such points the program treats e as a further unknown number between the largest of the other ears and 1;
- the parameter is t, and m(t) is replaced by its lower bounds tρ/(2 − ρ) − ρ² for a rational number ρ near r. By Section 2 of PROOF.md, m(t) is the maximum of these over ρ;
- all derivatives are written out as formulas;
- for the regular pentagon it uses all five ears: with c = Σa_j − Σa_ja_{j+1} − 1 it shows that F = f − λc − 4c² is concave near the regular pentagon, where λ = √5·(sum of the three first derivatives of one term) makes this point critical. On the surface c = 0, F is equal to f. The segment from the regular pentagon to another point of this surface leaves the surface, but c stays small on it: c is a polynomial of degree 2 along the segment and 0 at both ends. The program shows that F is strictly concave where |c| is that small. So F, and with it f, is smaller at the other end.

In part B it also tests that its fixed points are in its region. It does not treat the two gaps. So the second program alone proves the theorem outside the two short intervals for k_a and k_b. What happens inside them rests on the first program.

Its parts take 8 seconds (A), 90 (B) and 249, 146 and 143 (C in three pieces), with 4.9, 28.8 and 212.2 million boxes. The output is in [second.out](second.out).

**Planted errors.** Both programs are also started with false statements: that M(k) is the maximum near k = 5.19 and near k = 7, that for k near 1 even 0.99·m(t) is enough, and that the regular pentagon is the best near k = 5.4 and near k = 2. They must find a pentagon that refutes them, and they do.

## 6. The end of the proof

**k below the first gap.** For t ≤ 1/20 this is Lemma 4. For r₀ ≤ r ≤ r₁ take a maximum of f on K. The point p = tr, q = r/t, α = β = 0 is in K, so the maximum is at least m(t). By (A), α = β = 0, and then f ≤ m(t) with equality only at this point.

**The first gap.** Let h(r) be the maximum of f − m on the part of K in Z₁. As ∂(f − m)/∂r > 0 on Z₁ and K does not depend on r, h is strictly increasing. By (A) for r = r₁, h(r₁) < 0: a maximum of f with α > 0 would contradict (A). By (B) for r = r₂, the maximum of f is above m(t), so by (gap 1) it lies in Z₁, and h(r₂) > 0. So h has exactly one zero r_a, and k_a is the number that belongs to it. For r ≤ r_a the maximum of f is m(t). At r = r_a it is reached at both places. For r > r_a it is larger, and it is reached only in Z₁, and there with β = 0 because ∂f/∂β < 0. In this gap k < k₀, so M(k) > R(k) by Theorem 3, and C₂(k) is also larger than R(k). The next step shows that exactly one ear is 0.

**One vertex on a side.** Let β = 0. Then T₁ = T₂ = 0. If a_{j+3} = 0, then N_j ≥ t − t(1 − t) = t² and T_j ≤ 0. So T₄ ≤ 0, because a₂ = β = 0. Hence f ≤ T₀ + T₃. If one more ear is 0, then T₀ = 0 (for α = 0 or e = 0) or T₃ = 0 (for p = 0 or q = 0), and f ≤ m(t) by Lemma 3. So a maximum with f > m(t) and β = 0 has exactly one ear equal to 0.

Such a point of K does belong to a convex pentagon. Take D = V₀, E = V₁, A = V₂, B = V₃, C = V₄ with C = (0, 0), D = (1, 0), B = (0, 1) and E = ((1 − α)/q, α/q), and put A on the segment EB so that |AB|/|EB| = p/(1 − α). In units of the whole area, the ears at D, C, B are α, q, p, and the ear at A is 0. By (11) the ear at E is e.

**Between the gaps.** By (B) the maximum of f on K is above m(t) and above ρ(t), and every maximum has β = 0. So exactly one ear is 0, and that vertex lies on the segment between its two neighbours.

**The second gap.** Here k > k₀ = 5.44356…, so m(t) < ρ(t) by Theorem 3. The regular pentagon is in K, so the maximum is at least ρ(t), and the points with α = β = 0, where f ≤ m(t), are not a maximum. By (gap 2) a maximum is the regular pentagon or lies in Z₂. The regular pentagon is not in Z₂, because a⋆ = 0.276…. Let h(r) be the maximum of f − ρ on the part of K in Z₂. It is strictly decreasing. By (B) for r = r₃ the maximum is above ρ(t), so h(r₃) > 0. By (C) for r = r₄ the only maximum is the regular pentagon, so h(r₄) < 0. So h has exactly one zero r_b, and k_b is the number that belongs to it. For r < r_b the maximum is reached only in Z₂, with β = 0 as before, and it is above ρ(t) > m(t). So exactly one ear is 0. For r = r_b it is reached at both places, and for r > r_b only by the regular pentagon.

**k above the second gap.** For finite k, m(t) < ρ(t) by Theorem 3. For t = 1 this is 1/φ⁵ < 1/φ⁴. So by (C) the maximum is reached only by α = β = p = q = a⋆. Then also e = a⋆. A pentagon with five equal ears is an affine image of the regular one. ∎
