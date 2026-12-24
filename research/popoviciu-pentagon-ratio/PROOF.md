# The inner pentagon for a general ratio k: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Section 1 has the set-up and an area formula, Section 2 the number M(k), Section 3 the integer pentagon for all k ≥ 6, Section 4 the regular pentagon, Section 5 the number k₁, and Section 6 the third shape. The program [check.py](check.py) tests every formula with exact numbers. The largest value for all k is the subject of [MAXIMUM.md](MAXIMUM.md). That proof needs a computer.

Throughout, k > 0 and t = k/(k + 1), so 0 < t < 1 and k = t/(1 − t). φ = (1 + √5)/2, so φ² = φ + 1.

## 1. Set-up and area formula

The pentagon has the vertices V₀, …, V₄ in counterclockwise order, with indices modulo 5. In the notation of the paper these are A, B, C, D, E. The point X_j on the side V_{j+1}V_{j+2} is V_{j+1} + t(V_{j+2} − V_{j+1}). So |V_{j+1}X_j| : |X_jV_{j+2}| = k, and X₀ = B₁, X₁ = C₁, X₂ = D₁, X₃ = E₁, X₄ = A₁. The lines V_jX_j bound the inner pentagon.

Let S = 1. Let a_j be the area of the *ear* V_{j−1}V_jV_{j+1}. An old formula of Gauss says

Σ a_j − Σ a_j a_{j+1} = 1. (1)

**Area formula.** Put N_j = t(1 − a_{j+3}) + (1 − t)a_j − t(1 − t)a_{j+1}. Then

s = 1 − t + t Σ a_j a_{j+1} (t²/N_j − 1). (2)

*Proof.* Let T_j be the triangle V_jV_{j+1}X_j. It is the part of the pentagon that the line V_jX_j cuts off. The inner pentagon is what remains after all five parts are removed. The area of T_j is t·a_{j+1}. The triangles T_j and T_{j+2} have no common inner points: V_{j+2}, V_{j+3} and X_{j+2} are all on the other side of the line V_jX_j. So only neighbours overlap, and no three triangles have a common inner point. Every side of the pentagon belongs to one of the triangles. The segment V_jX_j begins in T_{j−1} and ends in T_{j+1}. These two triangles do not overlap, so between them the middle part of the segment is left. It runs from the meeting point with the line V_{j−1}X_{j−1} to the meeting point with the line V_{j+1}X_{j+1}. So what remains is bounded by these five middle parts: it is the pentagon of the five meeting points of neighbouring lines. The overlap of T_j and T_{j+1} is the triangle V_{j+1}X_jQ, where Q is the point where V_jX_j and V_{j+1}X_{j+1} meet. The triangle V_{j+1}X_jX_{j+1} has the area t²a_{j+2}. So the overlap is t²a_{j+2}·λ, where λ = |V_{j+1}Q| / |V_{j+1}X_{j+1}|.

To find λ we compare the distances of V_{j+1} and X_{j+1} from the line V_jX_j. This is the same as comparing the areas of triangles with the base V_jX_j.

- For V_{j+1} the area is t·a_{j+1}.
- X_{j+1} is V_{j+2} with weight 1 − t and V_{j+3} with weight t. For V_{j+2} the area is (1 − t)a_{j+1}. For V_{j+3} it is (1 − t)(1 − a_{j+2} − a_{j+4}) + t(1 − a_{j+1} − a_{j+4}), because X_j is V_{j+1} with weight 1 − t and V_{j+2} with weight t.

The sum of the area for V_{j+1} and the area for X_{j+1} is

t a_{j+1} + (1 − t)²a_{j+1} + t(1 − t)(1 − a_{j+2} − a_{j+4}) + t²(1 − a_{j+1} − a_{j+4}) = N_{j+1}.

So λ = t a_{j+1}/N_{j+1}, and the overlap is t³a_{j+1}a_{j+2}/N_{j+1}. Therefore s = 1 − tΣa_j + t³Σ a_ja_{j+1}/N_j. With (1) this is (2). ∎

Formula (2) also holds for degenerate pentagons with S > 0 and all N_j > 0, by continuity. The paper allows degenerate pentagons. Since s/S is continuous there, every strict inequality s > M(k)·S for a degenerate pentagon also holds for all proper pentagons near it.

## 2. The number M(k)

For y = (k + 1)²x the polynomial (7) of the paper, times (k + 1)⁶, is

p(y) = y³ + (11k² + 5k − 3)y² − (k⁴ + 10k³ + 19k² + 10k − 3)y + (k³ + 8k² + 5k − 1). (3)

**Lemma 1.** p has exactly one root y > 1. So M(k) > 1/(k + 1)², and for every x > 1/(k + 1)²: x < M(k) if p((k + 1)²x) < 0, and x > M(k) if p((k + 1)²x) > 0.

*Proof.* p(1) = −k⁴ − 9k³ < 0, and p(y) → ∞. So the number of roots above 1, with multiplicity, is odd. If it were three, their sum would be above 3. But the sum of all roots is −(11k² + 5k − 3) < 3. ∎

**The same number in another form.** For 0 < r < 1/φ² = 0.38196… put

t = r(2 − r)², k = t/(1 − t). (4)

Here 1 − t = (1 − r)(1 − 3r + r²) > 0. As t grows with r, each k > 0 belongs to exactly one r. Then

M(k) = (1 − r)³(1 − r − 2r² + r³). (5)

*Proof.* Put (4) and (5) into (3): the result is identically 0. Further, (k + 1)² = 1/(1 − t)², and

(1 − r)³(1 − r − 2r² + r³) − (1 − t)² = (1 − r)² r (2 − r)² (1 − 2r) > 0.

So (5) gives the root y > 1. ∎

**The pentagon of the paper.** It is a triangle EBC with A on EB and D on EC, |EA|/|AB| = u⋆ and |ED|/|DC| = v⋆. In the form (4), u⋆ = 1/(tr) − 1 and v⋆ = (2 − r)² − 1 = (1 − r)(3 − r). So the ears at A and D have area 0, the ear at B has the area tr, and the ear at C has the area r/t = 1/(2 − r)². This also follows from (2). If the ears at A and D are 0, and those at B and C are p and q, then only one product in (2) is not zero, and

s = 1 − t + t(t²/(1/q + t²/p − t) − pq).

For fixed ρ = √(pq) the sum 1/q + t²/p is at least 2t/ρ, with equality for p = t²q. This leaves tρ/(2 − ρ) − ρ², and its derivative 2t/(2 − ρ)² − 2ρ is 0 for t = ρ(2 − ρ)². For 0 < ρ < 1 this happens only once, because ρ(2 − ρ)² increases up to ρ = 2/3 and is at least 1 > t from there to ρ = 1. The derivative is positive before this point and negative after it, so here is the maximum. So ρ = r, p = tr, q = r/t, and s = 1 − t + t(r²(2 − r) − r²), which is (5).

For r → 1/φ², that is k → ∞, (5) tends to 1/φ⁵ = (5√5 − 11)/2, as in Lemma 3 of the paper.

## 3. One pentagon for all k ≥ 6

Let A = (2, −1), B = (2, 0), C = (0, 2), D = (−1, 2), E = (0, 0). It is strictly convex, with S = 4. The inner pentagon has the corners

- AB₁ ∩ BC₁ = (4k² + 6k + 4, 4k² + 4k) / (5k² + 5k + 2),
- BC₁ ∩ CD₁ = (−k, 4k² + 6k + 2) / (3k² + 3k + 1),
- CD₁ ∩ DE₁ = (−3k − 2, 6k² + 6k + 4) / (6k² + 5k + 2),
- DE₁ ∩ EA₁ = (6k² + 6k, −3k) / (6k² + 7k + 3),
- EA₁ ∩ AB₁ = (4k² + 6k + 2, −2k − 1) / (3k² + 3k + 1).

Put these points into the equations of the lines to check them. The shoelace formula gives s/S = W(k) with

W(k) = (612k⁸ + 3924k⁷ + 10441k⁶ + 15604k⁵ + 14694k⁴ + 9053k³ + 3608k² + 860k + 96) / (8(3k² + 3k + 1)(5k² + 5k + 2)(6k² + 5k + 2)(6k² + 7k + 3)).

**Theorem 1.** For every k ≥ 6: M(k) < (7k + 17)/(50k) < W(k).

*Proof.* Put k = 6 + z with z ≥ 0. For the second inequality multiply by the denominators. The difference of the two sides is

360z⁹ + 21240z⁸ + 553274z⁷ + 8325404z⁶ + 79476988z⁵ + 497043818z⁴ + 2024683264z³ + 5135373504z² + 7253609408z + 4228252416,

and all coefficients are positive. For the first inequality we show that the polynomial (7) is positive for every x ≥ (7k + 17)/(50k). Put x = (7k + 17)/(50k) + d with d ≥ 0. Multiply (7) by (k + 1)⁶(50k)³. The result is a polynomial in z and d with 40 terms, and all its coefficients are positive, the constant term included. The program expands it, and it is written out in the Lean file. ∎

So Conjecture 1 fails for every k ≥ 6. For k = 6 the README has the numbers by hand. The value W(k) tends to 17/120 = 0.1417, which is close to 1/φ⁴ = 0.1459. The reason is that this pentagon is almost an affine image of the regular one. The exact image has the corners (1, −1/φ), (1, 0), (0, 1), (−1/φ, 1), (0, 0), and here 1/φ = 0.618 is replaced by 1/2.

## 4. The regular pentagon

**Theorem 2.** For the regular pentagon and its affine images

s/S = R(k) = (k + φ)² / (φ²(φ²k(k + 1) + 1)). (6)

*Proof.* The vertices are V_j = (cos 72°j, sin 72°j). By symmetry the inner pentagon is regular with the same centre O. So s/S is the square of h/h', where h is the distance of O from the line V₀X₀, and h' = cos 36° = φ/2 is the distance of O from a side. Now (k + 1)X₀ = V₁ + kV₂. We use sin 72° = φ sin 36°, sin 144° = sin 36°, cos 72° = 1/(2φ), cos 144° = −φ/2.

- (k + 1)·det(V₀, X₀) = sin 72° + k sin 144° = (φ + k) sin 36°.
- |(k + 1)(X₀ − V₀)|² = (k + 1)² + 1 + k² + 2k cos 72° − 2(k + 1)(cos 72° + k cos 144°) = (2 + φ)(k² + k) + 3 − φ. As 2 + φ = √5·φ and 3 − φ = √5/φ, this is (√5/φ)(φ²k(k + 1) + 1).

So h² = (k + φ)² sin² 36° · φ / (√5(φ²k(k + 1) + 1)). With sin² 36° = √5/(4φ) and h'² = φ²/4 we get (6). ∎

For k → ∞ this tends to 1/φ⁴ = (7 − 3√5)/2, the value for the five diagonals in the theorem of Cho, Ismailescu, Kim and Lee.

**Theorem 3.** Let k₀ be the only positive root of

G(k) = (8 + 2φ)k⁹ + (24 + 10φ)k⁸ − (42 + 80φ)k⁷ − (388 + 592φ)k⁶ − (893 + 1384φ)k⁵ − (1077 + 1707φ)k⁴ − (770 + 1266φ)k³ − (330 + 572φ)k² − (82 + 145φ)k − (10 + 15φ).

Then 5.44356 < k₀ < 5.44357, and R(k) < M(k) for k < k₀, R(k₀) = M(k₀), R(k) > M(k) for k > k₀.

*Proof.* The coefficients of G change their sign once. So G has exactly one positive root by the rule of Descartes, and G is negative before it and positive after it. The number y = (k + 1)²R(k) is above 1, because

(k + 1)²(k + φ)²/φ² = (k²/φ + φk + 1)² ≥ 1 + 2φk + (φ² + 2/φ)k² > 1 + φ²k + φ²k².

(Here (k + 1)(k + φ)/φ = (k² + φ²k + φ)/φ.) Put y into (3) and simplify with φ² = φ + 1. The result is

φ⁴(φ²k(k + 1) + 1)³ p(y) = k³G(k).

Both sides are polynomials in k of degree at most 12, and the program compares them at 30 points. Now use Lemma 1. ∎

## 5. Where the pentagon of the paper stops being a local maximum

**Theorem 4.** Let H(r) = r⁹ − 12r⁸ + 58r⁷ − 144r⁶ + 192r⁵ − 124r⁴ + 15r³ + 18r² − r − 1. It has exactly one root r₁ in (0, 1/φ²), r₁ = 0.285253…. Let k₁ = 5.20140… belong to r₁ by (4). For k > k₁, s/S grows if the vertex D of the pentagon of the paper is moved outwards, parallel to BC. So for every k > k₁ there are proper convex pentagons with s > M(k)·S.

*Proof.* Let ε, 0, p, q be the ears at D, A, B, C, and a the ear at E. The pentagon of the paper has ε = 0, p = tr and q = r/t. By (1), a = ((1 − p)(1 − q) − ε(1 − q))/(1 − ε). So s is a smooth function of p, q, ε near this point. By Section 2 its derivatives in p and q are 0 there. So only the derivative in ε counts. If D moves outwards with positive speed, then ε grows with positive speed.

In (2) take V₀ = D, V₁ = E, V₂ = A, V₃ = B, V₄ = C. The products that contain ε are a₄a₀ = qε and a₀a₁ = εa. Also a₃a₄ = pq stays, but N₃ changes with a. Put w = t + (1 − t)q. At ε = 0 we have da/dε = −p(1 − q) and

- N₄ = t + (1 − t)q = w,
- N₀ = t(1 − p) − t(1 − t)(1 − p)(1 − q) = t(1 − p)w,
- N₃ = t(p + q − pq) + (1 − t)p − t(1 − t)q = p + t²q − tpq = tr(2 − r), and dN₃/dε = tp(1 − q).

So the derivative of s/t in ε is

q(t²/w − 1) + (1 − p)(1 − q)(t/((1 − p)w) − 1) − t³p²q(1 − q)/N₃².

With p = tr, q = r/t and t = r(2 − r)² the last term is r²(t − r), and the sum becomes

t(t − (1 − t)r)/(t² + (1 − t)r) − 1 + r(1 − r)(t − r) = (1 − r)H(r)/(r⁵ − 8r⁴ + 23r³ − 28r² + 12r + 1).

The denominator is (t² + (1 − t)r)/r and so it is positive. The program counts the roots of H exactly with a Sturm sequence: there is one in (0, 0.382), and H changes there from negative to positive. As k grows with r, the derivative is positive exactly for k > k₁. ∎

The program also moves D by 10⁻¹² for 94 values of r and compares the growth with the formula. The same computation for the vertex A gives a derivative with the sign of 3r⁶ − 25r⁵ + 78r⁴ − 109r³ + 59r² − 3. This has one root in (0, 1/φ²), r = 0.30445…. So moving A outwards helps only for k > 7.017…. The program tests this too. It is not needed for the theorem.

## 6. A third shape

Let A = (7, 0), B = (10, 0), C = (0, 10), D = (−1, 8), E = (0, 0). A lies on the side EB, so this is a quadrilateral with a fifth vertex on one side. Direct computation gives

| k | s/S | M(k) | R(k) |
|---|---|---|---|
| 21/4 | 2640761736223/12631867983625 = 0.209056 | 0.209029 | 0.207324 |
| 27/5 | 3717683465149/18021367829080 = 0.206293 | 0.206027 | 0.205652 |

With (7, −1/1000) in place of (7, 0) the pentagon is strictly convex, and for k = 27/5 the value is still 0.206289. The comparison with M(k) uses Lemma 1 and exact fractions. So for such k neither M(k) nor the regular pentagon gives the maximum.

The pentagon (14, 0), (19, 0), (0, 19), (−1, 14), (0, 0) has s/S = 0.210074 > M(k) = 0.210063 for k = 26/5 = 5.2, a little below k₁. So the inequality already fails before the pentagon of the paper stops being a local maximum.
