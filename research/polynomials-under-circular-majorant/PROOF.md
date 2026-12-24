# Polynomials under a half circle: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. An AI session has refereed it, and no human expert has read it. Section 1 has the statements, Section 2 the example (this part is also proved in Lean 4, see [lean/](lean/)), Section 3 the reason for π/2, Sections 4 to 8 the exact answer for every degree, and Sections 9 and 10 the constant. The program [check.py](check.py) does the exact checks that are mentioned.

## 1. The statements

A polynomial P with real coefficients is *admissible* if 0 ≤ P(x) ≤ √(1 − x²) for all x in [−1, 1]. Let M_n be the largest value of |P′(x)|, over all x in [−1, 1] and all admissible P of degree at most n. If P is admissible, so is P(−x). An admissible P vanishes at 1 and at −1.

**Theorem 1.** For every k ≥ 1 there is an admissible P of degree 18k with |P′(1)| = (1849/1170) · 18k. Here 1849/1170 = 1.58034… > π/2 = 1.57079…. So M_n ≤ (π/2 + o(1)) n is false.

**Theorem 2.** Let n ≥ 2. Write n = 2d + 2 + δ with δ = 0 for even n and δ = 1 for odd n. Among the polynomials p of degree at most d with

(1 − x²)^(1/4) (1 + x)^(δ/2) |p(x)| ≤ 1 on [−1, 1], (1)

let T be one with the largest value p(1). Put Q = (1 − x²)(1 + x)^δ T². Then Q is admissible of degree n, and

M_n = |Q′(1)| = 2^(1+δ) T(1)².

An admissible P of degree at most n with |P′(x_0)| = M_n at some x_0 in [−1, 1] is either P(x) = Q(x), with x_0 = 1, or its mirror image P(x) = Q(−x), with x_0 = −1. For even n these two are the same polynomial.

So T is unique, and it is the Chebyshev polynomial for the weight in (1). For example M_2 = 2, M_3 = 16/(3√3) and M_4 = 3√3, with Q = (3√3/2) x²(1 − x²) for n = 4.

**Theorem 3.** The limit c = lim M_n/n exists and is equal to sup M_n/n. It is the largest value of F(0)² over all even entire functions F of exponential type at most 1, real on the real axis, with |z|^(1/2) |F(z)| ≤ 1 for all real z. And

1.68495 < c < 1.68533.

## 2. The example

Let T_k be the Chebyshev polynomials, T_k(cos t) = cos kt, and

p = 3 + 7T_2 + 8T_4 + 9T_6 + 16T_8 = 2048x⁸ − 3808x⁶ + 2192x⁴ − 400x² + 11, P = (1 − x²) p² / 130.

P has degree 18 and P ≥ 0 on [−1, 1]. The upper bound P² ≤ 1 − x² is the same as (1 − x²) p(x)⁴ ≤ 130². With y = x² this is

H(y) = 130² − (1 − y)(2048y⁴ − 3808y³ + 2192y² − 400y + 11)⁴ ≥ 0 for 0 ≤ y ≤ 1. (2)

Divide [0, 1] at 1/8, 1/4, 1/2, 3/4, 13/16, 7/8, 15/16, 31/32, 63/64, 127/128. On each piece [a, b], write H in the powers of y − a and b − y, that is H = Σ c_k (y − a)^k (b − y)^(17−k). All c_k turn out to be ≥ 0. So (2) holds. (Exact fractions, in check.py and in Lean.)

As p(1) = 3 + 7 + 8 + 9 + 16 = 43, we have P′(1) = −2 · 43²/130 = −1849/65 = −28.446…, and 9π < 28.275.

**Lifting.** If P is admissible of degree N, then P_k(x) = P(T_k(x))/k is admissible of degree kN, and P_k′(1) = k P′(1). Indeed, with x = cos t,

0 ≤ P(cos kt)/k ≤ |sin kt|/k ≤ |sin t|,

and T_k(1) = 1, T_k′(1) = k². This proves Theorem 1. It also gives M_{kN} ≥ k M_N as soon as we know that M_N is taken at an end of the interval (Theorem 2). ∎

## 3. Why π/2?

Let P_m now be the Legendre polynomial of degree m. S. N. Bernstein's inequality in its sharp form says that √(sin t) |P_m(cos t)| < √(2/(π(m + 1/2))) for 0 < t < π. (The form with m + 1/2 is due to V. A. Antonov and K. V. Kholshevnikov.) So for n = 2m + 2

P = (π/2)(m + 1/2)(1 − x²) P_m(x)²

is admissible of degree n, and |P′(1)| = π(m + 1/2) = **(π/2)(n − 1)**. Hence

M_n ≥ (π/2)(n − 1) for even n, and M_n ≥ (π/2)(n − 2) for odd n ≥ 3. (3)

This is a very natural candidate. Whether the authors had it in mind we do not know. But the inequality is strict. It is nearly sharp only for the bumps far from the ends. The first bump next to x = 1 reaches only about 92% of the height of the circle (for large m). This leaves room for a change that makes the slope at 1 larger.

## 4. The extremal polynomial

Fix n ≥ 2, d and δ as in Theorem 2, and let ω(x) = (1 − x²)^(1/4)(1 + x)^(δ/2). For P = (1 − x²)(1 + x)^δ p² we have P/√(1 − x²) = (ωp)². So P is admissible exactly if (1) holds.

The polynomials of degree at most d with (1) form a compact set, so T exists, and T(1) > 0.

**Lemma 1.** T has degree d, with d simple zeros z_1 > … > z_d, and there are points y_1 > z_1 > y_2 > … > z_d > y_{d+1} in (−1, 1) with ω(y_i) T(y_i) = (−1)^(i+1).

*Proof.* Let E be the set of the points with |ωT| = 1. It is a closed set inside (−1, 1), because ω(±1) = 0. Divide E from right to left into the smallest number k of groups with constant sign of T. Suppose k ≤ d. Then there is a polynomial r of degree at most d with r(1) > 0 whose sign on E is opposite to the sign of T: it gets a simple zero between neighbouring groups (k − 1 zeros), and one more zero between E and 1 if T > 0 on the first group. (If E is empty, r = 1.) For small ε > 0 the polynomial T + εr still satisfies (1): near E it is smaller than T in absolute value, and away from E there is a distance to the bound. But its value at 1 is larger, a contradiction. So k ≥ d + 1. Hence T has at least d zeros between the groups, so exactly d, and these are simple. There is no zero in (y_1, 1], so T(y_1) > 0. ∎

Now Q = (1 − x²)(1 + x)^δ T² is admissible of degree n, Q = √(1 − x²) at the *tops* y_i, and Q = 0 at the points z_i. Put

M = |Q′(1)| = 2^(1+δ) T(1)².

We have to show |P′| ≤ M for all admissible P of degree at most n.

*Coordinates.* Put u = 1 − x ∈ [0, 2] and g(u) = P(1 − u). So g(0) = g(2) = 0, 0 ≤ g(u) ≤ μ(u) = √(u(2 − u)), and g′(u) = −P′(1 − u). The points 1 − y_1, 1 − z_1, 1 − y_2, …, 1 − y_{d+1} are called u_1 < u_2 < … < u_m with m = 2d + 1. **Odd index: top. Even index: zero of Q.** Add the point 2, once if δ = 0 and twice if δ = 1. These are m + 1 + δ = n nodes, counted with multiplicity. Let

A(u) = ∏ (1 − u/u_j), over all n nodes.

Then A(0) = 1 and A′(u_j) has the sign (−1)^j for j ≤ m. Put a_j = 1/(u_j² |A′(u_j)|) for j ≤ m.

## 5. Three formulas for g′(v)

Let g be the function of an admissible P of degree at most n, let 0 ≤ v < u_1, and L = Σ 1/(u_j − v) over all n nodes. So L = −A′(v)/A(v).

The rational function R(u) = g(u)/((u − v)² A(u)) has a numerator of degree at most n and a denominator of degree n + 2. So the sum of its residues is 0. The residues are (g′(v) + L g(v))/A(v) at v, and g(u_j)/((u_j − v)² A′(u_j)) at u_j, j ≤ m. The residue ρ at u = 2 is 0 if δ = 0, because g(2) = 0. If δ = 1, it is ρ = 2g′(2)/((2 − v)² A″(2)). Here A has the sign (−1)^m = −1 between u_m and 2, so A″(2) < 0. And g ≥ 0 = g(2) gives g′(2) ≤ 0. So ρ ≥ 0 in all cases.

We write r_j = v/u_j ∈ [0, 1). Then

g′(v) = −L g(v) + A(v) Σ_{j≤m} (−1)^(j+1) a_j g(u_j)/(1 − r_j)² − A(v)ρ. (4)

For v > 0 we multiply R by v/u. As g(0) = 0, there is no pole at 0. The other residues at the nodes get the factor r_j. At v we get g′(v) + (L − 1/v) g(v). So

g′(v) = (1/v − L) g(v) + A(v) Σ_{j≤m} (−1)^(j+1) a_j r_j g(u_j)/(1 − r_j)² − A(v)ρ′, ρ′ ≥ 0. (5)

For v > 0 with vL > 1 we put τ = v − 1/L ∈ (0, v) and multiply R by (v − τ)/(u − τ). This factor is 1 at v and has the derivative −L there, so the terms with g(v) cancel. At τ there is a new residue (v − τ) g(τ)/((τ − v)² A(τ)) ≥ 0. At u_j the factor is 1/(1 + L(u_j − v)). So

g′(v) ≤ A(v) Σ_{j≤m} (−1)^(j+1) a_j g(u_j)/((1 − r_j)² (1 + L(u_j − v))). (6)

(For δ = 1 the factor at u = 2 is positive too, so the residue there keeps its sign.)

## 6. Near the end of the interval

**The point v = 0.** Here (4) gives g′(0) ≤ Σ_{j odd} a_j μ(u_j) =: K, because g(u_j) ≥ 0 for even j and g(u_j) ≤ μ(u_j) for odd j. For P = Q there is equality in every step. (For δ = 1, Q has a double zero at −1.) So K = M, and

|P′(1)| ≤ M. (7)

*Equality.* If |P′(1)| = M, then P = Q at all points with u = u_1, …, u_m, P = Q = 0 at ±1, and for δ = 1 also P′(−1) = 0 = Q′(−1). These are m + 2 + δ = n + 1 conditions, so P = Q.

**Lemma 2.** If 0 < v ≤ u_1/2, then g′(v) < M.

*Proof.* First let vL ≤ 1. Multiply (4) by 1 − vL and (5) by vL and add. The terms with g(v) cancel. So

g′(v) ≤ Σ_{j≤m} (−1)^(j+1) a_j φ_j g(u_j), φ_j = A(v) (1 − vL + vL r_j)/(1 − r_j)².

We have vL = Σ r_i/(1 − r_i) over all n nodes. So 1 − vL(1 − r_j) = (1 − r_j)(1 − S_j), where S_j is the sum of r_i/(1 − r_i) over the other n − 1 nodes. The left side is ≥ 0, so S_j ≤ 1. Hence

φ_j = (1 − S_j) ∏_{i≠j} (1 − r_i) ∈ [0, 1).

So g′(v) ≤ Σ_{j odd} a_j φ_j μ(u_j) < K = M.

Now let vL > 1. In (6) the factor of (−1)^(j+1) a_j g(u_j) is

ψ_j = ∏_{i≠j} (1 − r_i) / ((1 − r_j)(1 + L(u_j − v))).

L contains the term 1/(u_j − v), so 1 + L(u_j − v) ≥ 2. And 1 − r_j ≥ 1/2, because v ≤ u_1/2. So 0 < ψ_j < 1, and again g′(v) < K = M. ∎

**Lemma 3.** Let n ≥ 3, and suppose M ≥ n − 1. If v = 1 − cos t with 0 < t ≤ 1/(n − 1), then g′(v) > −M.

*Proof.* Put N = n − 1 ≥ 2. We use the formulas (4) and (5) with other nodes: u_j = 1 − cos((2j − 1)π/(2N)) for j = 1, …, N, and the node 2 once. These are n nodes, and A(1 − cos t) = cos(Nt) cos²(t/2). Nothing else is needed for (4) and (5); at u = 2 the residue is 0. Let b_j be the numbers a_j for these nodes.

The polynomial W = (1 − x²)U_{n−2}(x), W(cos t) = sin t sin Nt, has W(1 − u_j) = (−1)^(j+1) μ(u_j) and −W′(1) = 2(n − 1). So (4) with v = 0 gives Σ_j b_j μ(u_j) = 2(n − 1). The same formula for Q gives M ≤ Σ_{j odd} b_j μ(u_j). So Σ_{j even} b_j μ(u_j) ≤ 2(n − 1) − M ≤ M.

For t ≤ 1/N we have vL = tan(t/2) (N tan Nt + tan(t/2)). This grows with t, and N tan(1/(2N)) falls with N. So vL ≤ 2 tan(1/4) tan 1 + tan²(1/4) < 0.87 < 1. In (5) we leave out the term with g(v), which is ≥ 0, and the terms with odd j, which are ≥ 0:

g′(v) ≥ −Σ_{j even} b_j r_j μ(u_j) A(v)/(1 − r_j)².

For j ≥ 2, A(v)/(1 − r_j)² ≤ (1 − r_1)/(1 − r_j) ≤ 1 and r_j < 1. So g′(v) > −M. ∎

## 7. Away from the end: a weighted Bernstein inequality

Inequalities of this kind are classical (G. Szegő; J. G. van der Corput and G. Schaake). We give the proof for the case that we need.

**Lemma 4.** Let n ≥ 2, let P be admissible of degree at most n, 0 < t_0 ≤ π/2 and S = sin t_0. Then

|P′(cos t_0)| ≤ (1/2) [ 1/(2S) + √( 1/(4S²) + ( (5/4)(n − 2) + √(1/S² + 4) )² ) ]. (8)

*Proof.* Put β = 2S, β = sinh b with b > 0, γ = cosh b = √(1 + 4S²), and w(t) = (sin² t + β²)/(2β). Then w(t) − |sin t| = (|sin t| − β)²/(2β) ≥ 0. So q(t) = P(cos t) satisfies 0 ≤ q ≤ w. Put h = q − w/2, then |h| ≤ w/2.

Let φ(t) = (n − 2)t + 2 arg sin(t − ib). The derivative of arg sin(t − ib) is Im cot(t − ib) = βγ/(sin² t + β²). So

w φ′ = (n − 2)w + γ > 0,

and φ grows by 2π(n − 2) + 4π = 2πn if t grows by 2π. For every real α

H_α = (w/2) cos(φ + α) = (1/(4β)) Re( e^{iα} e^{i(n−2)t} sin²(t − ib) )

is a trigonometric polynomial of degree at most n, because w = |sin(t − ib)|²/(2β).

*Claim:* |h′ − (w′/w)h| ≤ φ′ √((w/2)² − h²) at t_0. It is enough to prove this for λh with 0 < λ < 1 in place of h. So we may assume |h| < w/2 everywhere. Suppose that the claim is false. For each of the two signs there is an α with H_α(t_0) = h(t_0) and sin(φ(t_0) + α) = ±√(1 − 4h²/w²) at t_0. We have

H_α′ − (w′/w)H_α = −(w/2) φ′ sin(φ + α),

and at t_0 this has the absolute value φ′√((w/2)² − h²). Take the sign for which it has the same sign as h′ − (w′/w)h. Then H_α and h are equal at t_0, both move in the same direction relative to w, and h moves faster. Let [s_0, s_1] be the arc between neighbouring points with cos(φ + α) = ±1 which contains t_0. If H_α = w/2 at s_0 and H_α = −w/2 at s_1, then D = H_α − h is positive at s_0, negative at s_1, and D′(t_0) > 0. So D has a zero in (s_0, t_0), one at t_0 and one in (t_0, s_1). In the other case it is the same with −D. On each of the other 2n − 1 arcs of a period D changes its sign, so it has a zero. Together these are at least 2n + 2 zeros in a period. But D is a trigonometric polynomial of degree at most n and not 0. This is a contradiction.

So at t_0 we can write h = (w/2) cos θ and h′ = (w′/2) cos θ + (wφ′/2) s with |s| ≤ |sin θ|. Hence

|q′| = |w′/2 + h′| ≤ |w′|/2 + (1/2)√(w′² + (wφ′)²).

At t_0 we have w = 5S/4 and w′ = sin t_0 cos t_0/β = (cos t_0)/2, so |w′| ≤ 1/2, and wφ′ = (5/4)(n − 2)S + √(1 + 4S²). As |P′(cos t_0)| = |q′(t_0)|/S, this is (8). ∎

## 8. End of the proof of Theorem 2

For n = 2 we have P = b(1 − x²) with 0 ≤ b ≤ 1, and all is clear. Let n ≥ 3. We use three facts about M:

(9a) (5/4)(n − 2) + √(M²/2 + 4) ≤ 1.608 M, (9b) M ≥ n − 1, (9c) sin(1/(n − 1)) ≥ √2/M.

*Proof of (9).* By (7), M ≥ |P′(1)| for every admissible P of degree at most n. For n ≤ 17, check.py finds an admissible polynomial with rational coefficients for each n, proves the inequality for it exactly, and tests (9). All three conditions stay true if M grows; for (9a) divide by M. For n ≥ 18 we use (3). For even n it gives M ≥ (π/2)(17/18) n, for odd n ≥ 19 M ≥ (π/2)(17/19) n. So M ≥ 1.405 n and (9b) holds. As √(M²/2 + 4) ≤ M/√2 + 2√2/M ≤ M/√2 + 5/2, condition (9a) follows from (5/4) n ≤ 0.9008 M, which is true. For (9c) put a = 1/(n − 1) ≤ 1/17. Then sin a ≥ 0.999a. By (3), M ≥ (π/2)(n − 2), and (n − 1)/(n − 2) ≤ 17/16. So √2/M ≤ 0.9004/(n − 2) ≤ 0.9004 · (17/16) a < 0.957a. ∎

Let P be admissible of degree at most n, and x = cos t_0 with 0 ≤ t_0 ≤ π/2. (For x < 0 take P(−x).) Put v = 1 − x.

* **t_0 = 0:** this is (7).
* **sin t_0 ≥ √2/M:** the right side of (8) falls if S grows. With 1/S ≤ M/√2 and (9a), |P′(x)| ≤ (M/2)[1/(2√2) + √(1/8 + 1.608²)] < M, because 1/(2√2) + √(1/8 + 1.608²) = 1.99996….
* **sin t_0 < √2/M:** By (9c), t_0 < 1/(n − 1), so g′(v) > −M by Lemma 3. For the other sign we show v ≤ u_1/2, then g′(v) < M by Lemma 2. Let y_1 = cos t_1 be the first top. T has all its zeros left of y_1, so 0 < T(y_1) ≤ T(1), and sin t_1 = Q(y_1) ≤ (1 − y_1²) 2^δ T(1)² = (M/2) sin² t_1. So sin t_1 ≥ 2/M. Suppose v > u_1/2, that is sin(t_0/2) > sin(t_1/2)/√2. If t_0 ≤ t_1, then sin t_0 = 2 sin(t_0/2) cos(t_0/2) ≥ √2 sin(t_1/2) cos(t_1/2) = sin(t_1)/√2 ≥ √2/M. If t_1 < t_0 ≤ π/2, then sin t_0 ≥ sin t_1 ≥ 2/M. Both contradict sin t_0 < √2/M.

So |P′(x)| ≤ M for all x. Equality for x ≥ 0 is only possible at x = 1, and then P = Q by Section 6. For x < 0 the same holds for P(−x).

*Even n: Q is symmetric.* Now ω is an even function. So T̃(x) = (−1)^d T(−x) also satisfies (1), and T̃(1) = |T(−1)|, because T has d zeros in (−1, 1). Let κ = T̃(1)/T(1) ≤ 1. Suppose κ < 1. Then T̃ − κT is 0 at x = 1, and at the d + 1 tops of T̃ it has the sign of T̃. So it has d zeros between these tops and one more at 1. Its degree is at most d, so T̃ = κT. But then |ωT̃| ≤ κ < 1, and T̃ has no tops, a contradiction. So κ = 1, and Q̃(x) = Q(−x) has |Q̃′(1)| = M. By Section 6, Q̃ = Q. ∎

## 9. The constant

**The limit.** M_n does not decrease, and M_{kn} ≥ k M_n (Section 2). So M_n ≥ ⌊n/m⌋ M_m for all n ≥ m, and lim M_n/n = sup M_n/n = c. That c is finite follows from the next lemma.

**Lemma 5.** Let N be odd, 0 < τ_1 < … < τ_N < π, x_j = cos τ_j and B(t) = ∏ (cos t − x_j)/(1 − x_j). Let σ_j = τ_j for odd j and σ_j = 2π − τ_j for even j. Then for all n

M_n/n ≤ (1/(π²N)) Σ_j ψ₁(σ_j/(2π))/|B′(τ_j)|, where ψ₁(x) = Σ_{k≥0} 1/(k + x)². (10)

*Proof.* Let P be admissible of degree at most n. By Theorem 2 it is enough to look at P′(1). Put f(t) = (n/N) P(cos(Nt/n)). This is an even entire function of exponential type at most N, bounded on the real axis, with 0 ≤ f(t) ≤ (n/N)|sin(Nt/n)| ≤ |t|. And f″(0) = −(N/n) P′(1).

B is an even trigonometric polynomial of degree N with B(0) = 1. Its positive zeros are simple: τ_1, …, τ_N, 2π − τ_N, …, 2π − τ_1, and so on with period 2π. In each period there is an even number 2N of them. B′ is negative at the first, third, fifth, … zero and positive at the others. The zeros number 1, 3, 5, … are the points σ_j + 2πk with k ≥ 0. (2π − τ_j is number 2N + 1 − j.)

On the sides of the squares with the corners (±1 ± i)(2k + 1)π we have |B(t)| ≥ const · e^{N|Im t|} and |f(t)| ≤ const · e^{N|Im t|}. So the integral of f(t)/(t³B(t)) over the boundary tends to 0 for k → ∞. At 0 the residue is f″(0)/2. At a zero σ it is f(σ)/(σ³B′(σ)), and σ and −σ give the same. So

f″(0) = −4 Σ_{σ>0} f(σ)/(σ³ B′(σ)) ≤ 4 Σ_{j,k} 1/((σ_j + 2πk)² |B′(τ_j)|),

where we left out the zeros with B′ > 0 and used f(σ) ≤ σ at the others. The sum over k is ψ₁(σ_j/(2π))/(4π²). ∎

* One node, τ_1 = π/2, B = cos t: the bound is ψ₁(1/4)/π² = (16/π²)(1 + 1/25 + 1/81 + …) = 1.7424537…. **This is the constant of Pierre, Rahman and Schmeisser.**
* Three nodes, the tops and the zero of the extremal polynomial for n = 4: cos τ = √(2/3), 0, −√(2/3), and B = 3cos³ t − 2 cos t. With θ = arccos(√(2/3))/(2π) the bound is (1/(3π²)) [ (√3/4)(ψ₁(θ) + ψ₁(1/2 − θ)) + ψ₁(3/4)/2 ] = 1.693478….
* 39 nodes, the tops and zeros for n = 40 rounded to five decimals: check.py proves c < 1.68533 with interval arithmetic. Every choice of the nodes gives a true bound, so the rounding does no harm.

**The constant and entire functions.** Let F be as in Theorem 3. Put E(s) = F(s/2)/√2. This is an even entire function of type at most 1/2 with |E(s)| ≤ |s|^(−1/2) for real s, and F(0)² = 2E(0)².

*c ≥ 2E(0)².* Let 0 < η < 1 and E_η(s) = √(1 − η) E((1 − η)s) (sin(ηs/4)/(ηs/4))². The type is at most (1 − η)/2 + η/2 = 1/2. On the real axis |E_η(s)| ≤ |s|^(−1/2) and |E_η(s)| ≤ C|s|^(−5/2). Let d ≥ 1 and

p_d(t) = √(2d) Σ_{j∈ℤ} E_η(2d(t + 2πj)).

By the theorem of Paley and Wiener, the Fourier transform of E_η(2d·) vanishes outside [−d, d]. So p_d is an even trigonometric polynomial of degree at most d, a polynomial in cos t. For 0 < t ≤ π the term j = 0 is at most t^(−1/2) ≤ (sin t)^(−1/2), and the others together are at most C′d^(−2) ≤ C′d^(−2)(sin t)^(−1/2). So P = (1 − x²)(p_d/(1 + C′d^(−2)))² is admissible of degree at most 2d + 2. As |P′(1)| = 2p_d(0)²/(1 + C′d^(−2))², |P′(1)|/(2d + 2) tends to 2E_η(0)² = 2(1 − η)E(0)². Now let η → 0.

*The value c is taken.* For n = 2d + 2 let T be the polynomial of Theorem 2, and E_n(s) = T(cos(s/n))/√n. Then |E_n(s)| ≤ (n |sin(s/n)|)^(−1/2) for real s. We have |T| ≤ T(1) on [−1, 1]: between y_1 and 1 and between −1 and y_{d+1}, T is monotone, and |T(−1)| = T(1) by the symmetry in Section 8; and between y_{d+1} and y_1 we have |T| ≤ 1/ω, which is at most the larger one of |T(y_1)| and |T(y_{d+1})|, because 1/ω is convex. So |E_n(s)| ≤ E_n(0) = √(M_n/(2n)) for real s, and |E_n(s)| ≤ E_n(0) e^{|Im s|/2} for complex s, because T(cos t) is a trigonometric polynomial of degree d. By Montel's theorem a subsequence converges to an even entire function E of type at most 1/2 with |E(s)| ≤ |s|^(−1/2) and 2E(0)² = c. ∎

## 10. The lower bound for c

The Bessel function F = √(π/2) J_0 satisfies the conditions of Theorem 3 and has F(0)² = π/2. This is the limit of the example in Section 3. We change it a little: let ε = 0.0714 and

F(z) = √(π/2) (J_0(z) + ε J_1(z)/z).

F is even and has type 1, and F(0)² = (π/2)(1 + ε/2)² = 1.684953…. We have to show (π/2) z (J_0 + εJ_1/z)² ≤ 1 for z > 0.

*For 0 < z ≤ 2.2:* check.py replaces the function by its power series up to z¹⁶ with a bound for the rest, and proves the inequality for the polynomial exactly.

*For z ≥ 2.2:* With H_ν = J_ν + iY_ν we have (J_0 + εJ_1/z)² ≤ |H_0 + εH_1/z|² = |H_0|² + (2ε/z)(J_0J_1 + Y_0Y_1) + ε²|H_1|²/z². J. W. Nicholson's formula says

|H_ν(z)|² = (8/π²) ∫_0^∞ K_0(2z sinh t) cosh(2νt) dt.

Put w = sinh t, dt = dw/√(1 + w²), and use ∫_0^∞ K_0 = ∫_0^∞ x²K_0 = π/2, ∫_0^∞ x⁴K_0 = 9π/2, ∫_0^∞ xK_1 = π/2.

* (1 + w²)^(−1/2) ≤ 1 − w²/2 + 3w⁴/8 gives |H_0|² ≤ (2/(πz))(1 − 1/(8z²) + 27/(128z⁴)).
* cosh 2t = 1 + 2w² and (1 + 2w²)(1 + w²)^(−1/2) ≤ 1 + 3w²/2 give |H_1|² ≤ (2/(πz))(1 + 3/(8z²)).
* J_0J_1 + Y_0Y_1 = −(1/2)(|H_0|²)′ = (8/π²) ∫ w K_1(2zw)(1 + w²)^(−1/2) dw ≤ (8/π²)(1/(4z²))(π/2) = (2/(πz)) · 1/(2z).

Together

(π/2) z (J_0 + εJ_1/z)² ≤ 1 − (1/8 − ε − ε²)/z² + (27/128 + 3ε²/8)/z⁴.

This is ≤ 1 if (1/8 − ε − ε²) z² ≥ 27/128 + 3ε²/8. For ε = 0.0714 this is true for z ≥ 2.2. ∎

So c ≥ F(0)² > 1.68495, and Theorem 3 is proved.

## 11. Remarks

* **What is computed and not proved.** The numbers M_n in the table of the README come from floating point; for n ≤ 17 check.py proves lower bounds near them. The numbers M_n/(n − 1) for n = 100 and 200 are 1.68532 and 1.68528, so c is probably about 1.6853. In the computations M_n/(n − 1) decreases for even n and increases for odd n. We did not prove this. We know no closed formula for c.
* **An independent test.** A linear programme that looks for the largest |P′(x)| directly, at 25 points x and for n = 2, …, 17, 24 and 41, never gave more than M_n. It is not included, because it needs an extra library.
* **Degrees 16 and more.** In the table M_n/n is above π/2 for the first time for n = 16. The example with degree 18 has smaller numbers.
