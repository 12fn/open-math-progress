# Polynomials with few distinct roots: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statement, Section 2 moves the roots to the unit circle, Section 3 has the lemma about lengths, Section 4 the proof, Section 5 the case of equality, Section 6 two roots with given multiplicities, and Section 7 a second way to the same result through a known theorem of V. N. Dubinin. The program [check.py](check.py) tests the formulas with floating-point numbers. The proof does not use it. The inequalities of Theorems 1 and 2 are also proved in Lean 4 ([lean/](lean/)). No human expert has read this page.

## 1. The statement

Let P(z) = a_n zⁿ + … + a_0 be a complex polynomial of degree n ≥ 1 with exactly r distinct roots, and let M(P) be the maximum of |P(z)| for |z| = 1.

**Theorem 1.** M(P) ≥ √|a_0 a_n| · 2^(n/r). Equality holds if and only if r divides n and P(z) = a(z^r − c)^(n/r) with a ≠ 0 and |c| = 1.

If a_0 = 0, the right side is 0 and M(P) > 0. So from now on a_0 ≠ 0. The main step is a statement about r points on the circle with weights.

**Theorem 2.** Let z_1, …, z_r be different points on the unit circle, and let w_1, …, w_r be positive numbers with sum 1. Put U(z) = Σ_j w_j log|z − z_j|. The points divide the circle into r arcs with lengths L_1, …, L_r (sum 2π). Let m_k be the maximum of U on the arc number k. Then

(L_1 m_1 + … + L_r m_r) / (2π) ≥ (log 2)/r. (1)

Equality holds if and only if the z_j are the corners of a regular r-gon and all weights are 1/r.

So the *mean* of the r local maxima, weighted with the lengths of the arcs, is already at least (log 2)/r. The largest of them is then at least as large. For r = 1 there is one arc, of length 2π.

## 2. The roots may be moved to the unit circle

This step is Lemma 1 of Konyagin and Lev. Let a root be s·e with s > 0 and |e| = 1, and let |z| = 1. Then

|z − se|² / s = s + 1/s − 2 Re(z ē) ≥ 2 − 2 Re(z ē) = |z − e|², (2)

with equality only for s = 1. Let the distinct roots be s_j e_j with multiplicities n_j. Then |a_0| = |a_n| ∏ s_j^(n_j). Multiply (2) over all roots:

|P(z)| ≥ √|a_0 a_n| · ∏ |z − e_j|^(n_j) for |z| = 1. (3)

Among the e_j there are r* ≤ r different points z_1, …, z_(r*). Let w_j be the sum of the multiplicities at z_j, divided by n. Then the product in (3) is e^(nU(z)). By Theorem 2 it is at least 2^(n/r*) ≥ 2^(n/r) for some z on the circle. This proves the inequality of Theorem 1.

## 3. The lemma about lengths

Write z_j = e^(iθ_j) and u(θ) = U(e^(iθ)). As |e^(iθ) − e^(iθ_j)| = 2|sin((θ − θ_j)/2)|, we have

u(θ) = Σ w_j log(2|sin((θ − θ_j)/2)|), u′(θ) = h(θ)/2 with h(θ) = Σ w_j cot((θ − θ_j)/2). (4)

**Lemma.** For every real t, the set of all θ in [0, 2π) with h(θ) > t has the length λ(t) = π − 2 arctan t. It does not depend on the points or on the weights.

*Proof.* Let F(z) = Σ w_j (z_j + z)/(z_j − z). For |z| < 1 each fraction has the real part (1 − |z|²)/|z_j − z|² > 0. So Re F > 0 in the disc, and F(0) = 1. On the circle, F(e^(iθ)) = i h(θ), except at the points z_j.

The function g(z) = arg(F(z) − it), with values between −π/2 and π/2, is the imaginary part of log(F(z) − it). So it is harmonic in the disc, and g(0) = arg(1 − it) = −arctan t. For ρ < 1 the mean of g over the circle |z| = ρ is g(0). Let ρ → 1. At every θ with h(θ) > t the values g(ρe^(iθ)) tend to arg(i(h(θ) − t)) = π/2, and where h(θ) < t they tend to −π/2. The other θ (h(θ) = t, or a pole) are finitely many. As |g| ≤ π/2, the limit may be taken under the integral. So

(1/2π) · [ (π/2) λ(t) − (π/2)(2π − λ(t)) ] = −arctan t,

and this is λ(t) = π − 2 arctan t. ∎

(The lemma is known in another form. The function B = (F − 1)/(F + 1) maps the disc into itself, B(0) = 0, and |B| = 1 on the circle. So B is a finite Blaschke product, and for these the points of the circle that B sends into a given arc form a set as long as the arc. This is usually called Löwner's lemma. The condition h > t says that B lies in a certain arc. On the line in place of the circle, a statement of this type is an old theorem of G. Boole.) If we replace θ by −θ and θ_j by −θ_j, then h changes its sign. So the set with h(θ) < −t has the length λ(t) too.

## 4. The proof of Theorem 2

Look at one arc, θ between a and b, with length L = b − a. (For r = 1, b = a + 2π.) In the arc, h is strictly decreasing, because every cotangent is, and it goes from +∞ to −∞. Let c be its zero. Then u increases from −∞ to m = u(c) and decreases back to −∞.

**The rising half.** For t ≥ 0 let x(t) be the length of the part of the arc with h > t. As h decreases, this part is the interval (a, a + x(t)). We integrate by parts. The boundary term (θ − a)(m − u(θ)) vanishes at c, and it tends to 0 at a, because u has only a logarithm there. So

∫_a^c (m − u) dθ = ∫_a^c (θ − a) u′(θ) dθ = ½ ∫_a^c (θ − a) h(θ) dθ.

Now write h(θ) as the integral of 1 over t from 0 to h(θ), and change the order (everything is ≥ 0):

½ ∫_a^c (θ − a) h(θ) dθ = ½ ∫_0^∞ [ ∫_a^(a + x(t)) (θ − a) dθ ] dt = ¼ ∫_0^∞ x(t)² dt.

**The falling half.** In the same way, ∫_c^b (m − u) dθ = ¼ ∫_0^∞ y(t)² dt, where y(t) is the length of the part of the arc with h < −t.

**All arcs together.** Let x_k, y_k, m_k, L_k belong to the arc number k. The integral of log(2|sin(θ/2)|) from 0 to 2π is 0, a classical value. So the integral of u over the circle is 0, and the sum over all arcs is

Σ L_k m_k = ¼ ∫_0^∞ ( Σ x_k(t)² + Σ y_k(t)² ) dt. (5)

By the lemma, Σ x_k(t) = λ(t) and Σ y_k(t) = λ(t). There are r terms in each sum, so the Cauchy–Schwarz inequality gives Σ x_k² ≥ λ²/r and Σ y_k² ≥ λ²/r. Hence

Σ L_k m_k ≥ (1/r) · ½ ∫_0^∞ λ(t)² dt. (6)

The last integral need not be calculated. For r = 1 there is one point with weight 1 and only one term in each sum. So (6) is an equation, and its left side is 2π log 2, because the largest value of log|z − z_1| is log 2. So ½ ∫ λ² dt = 2π log 2, and (6) becomes (1). ∎

## 5. Equality

*In Theorem 2.* Equality in (1) means equality in Cauchy–Schwarz for almost every t > 0. The functions x_k and y_k are continuous, so x_k(t) = y_k(t) = λ(t)/r for all k and all t > 0. For t → 0 we get x_k(0) = y_k(0) = π/r. So all arcs have the length 2π/r, and the points are the corners of a regular r-gon. Near the left end a of an arc, h(θ) is 2w/(θ − a) plus a bounded term, where w is the weight at a. So t·x_k(t) → 2w for t → ∞. The limit is the same for all k, so all weights are 1/r. Conversely, for the regular r-gon with equal weights, U(z) = (1/r) log|z^r − c| with |c| = 1. All m_k are (log 2)/r, and (1) is an equation.

*In Theorem 1.* Let M(P) = √|a_0 a_n| · 2^(n/r), and let z be a point of the circle where the product in (3) is largest. This product is at least 2^(n/r*) ≥ 2^(n/r). So we have equality everywhere: r* = r, the largest value of U is (log 2)/r, and (3) is an equation at z. The mean in (1) is not larger than the largest value, so there is equality in (1), and all multiplicities are n/r at the corners of a regular r-gon. At z the product is not 0, so equality in (3) requires equality in (2) for each root, and all s_j are 1. So P(z) = a(z^r − c)^(n/r) with |c| = 1. For these polynomials M(P) = |a| 2^(n/r) and |a_0 a_n| = |a|². ∎

**Remarks.** (a) The multiplicities need not be integers: Theorem 2 has real weights. This gives Conjecture 1″ of the paper. Weights 0 and equal points are allowed there, but they only make the number of different points with positive weight smaller, and the bound larger. (b) In terms of the polynomial P* with the roots moved to the circle, (1) says: the geometric mean of the r* local maxima of |P*| on the circle, weighted with the lengths of the arcs, is at least 2^(n/r*).

## 6. Two roots with given multiplicities

**Theorem 3.** Let P have two distinct roots, with multiplicities p and q, p + q = n. Then

M(P) ≥ √|a_0 a_n| · 2ⁿ · √(p^p q^q / nⁿ),

with equality for (z − 1)^p (z + 1)^q.

*Proof.* By (3) we may take roots e_1, e_2 on the circle; if e_1 = e_2, then the maximum is 2ⁿ and we are done. Let e_1 = 1. Turning the circle around or not, we may take e_2 = e^(2iβ) with 0 < β ≤ π/2. Choose σ and τ between 0 and π/2 with sin²σ = p/n and sin²τ = q/n, so σ + τ = π/2.

By symmetry let p ≥ q, so σ ≥ τ. On the longer arc between the roots, a point z at the angle 2s from e_1 has the angle 2(π − β − s) from e_2, for 0 < s < π − β. There |z − e_1|^p |z − e_2|^q = 2ⁿ sin^p(s) sin^q(π − β − s). Take s = σ and put s′ = π − β − σ. As β ≤ π/2, we have s′ ≥ π/2 − σ = τ. As β > 0 and σ ≥ τ, we have s′ < π − σ ≤ π − τ. So sin s′ ≥ sin τ, and the product at z is at least 2ⁿ sin^p(σ) sin^q(τ) = 2ⁿ √(p^p q^q / nⁿ).

For (z − 1)^p (z + 1)^q the product is 2ⁿ sin^p(s) |cos s|^q, and its largest value is at sin² s = p/n. This is the same number. ∎

As p^p q^q / nⁿ ≥ 2^(−n), with equality only for p = q, this is a little more than Theorem 1 for r = 2.

Theorem 3 also follows from Theorem 13.3 of B. Farkas, B. Nagy and S. G. Révész ([arXiv:1512.09169](https://arxiv.org/abs/1512.09169)). For given multiplicities and a given cyclic order of the points, it says that exactly one choice of points up to rotation makes the maximum on the circle smallest, and that this is the choice with equal maxima on all arcs. For two opposite points the two maxima are equal by symmetry.

## 7. A second way, through a known theorem about slits

The inequality of Theorem 1 also follows from a result of V. N. Dubinin on *dissymmetrization* (*Symmetrization in the geometric theory of functions of a complex variable*, Russian Math. Surveys 49:1 (1994), 1–79, Corollary 1.4). We know it from page 664 of the survey of 2012 that is cited in the README. There it is used in the proof of Theorem 3.8, formula (3.17), for at most r rays that begin at a common distance α from the centre. With α = 1 and the centre 0 it says: take the plane without the rays {arg w = b_j, |w| ≥ 1}, j = 1, …, r, and map the unit disc onto it by a one-to-one analytic function φ with φ(0) = 0. Then |φ′(0)| ≥ 4^(1/r), the value for r rays with equal angles.

Let M be the largest value of U on the circle, and put f(z) = z ∏ (1 − z/z_j)^(−2w_j). Then f(0) = 0 and f′(0) = 1. We have z f′(z)/f(z) = F(z) with the F of Section 3. As Re F > 0, f is one-to-one, and its image is starlike with respect to 0. On each arc, z f′/f is purely imaginary, so arg f is constant there, and |f| = e^(−2U) ≥ e^(−2M). So the image of the disc is the plane without r radial slits, which begin at distances ≥ e^(−2M) from 0. It contains the plane without the full rays {arg w = b_j, |w| ≥ e^(−2M)}. By the lemma of Schwarz and the quoted result, 1 = |f′(0)| ≥ e^(−2M) · 4^(1/r), that is M ≥ (log 2)/r.

**Given multiplicities.** The directions of the slits depend only on the weights, because arg f jumps by 2πw_j at z_j. Fix the weights and their cyclic order, and let R = |φ′(0)| for the plane without the rays that begin at distance 1 from 0 and have the angles 2πw_j between neighbours. The same argument gives M ≥ ½ log R. By the theorem of Farkas, Nagy and Révész quoted in Section 6 there are points for which all m_k are equal to M. Then the image of f is exactly the plane without the rays that begin at distance e^(−2M), so M = ½ log R. So ½ log R is the best bound for these weights in this order. For r = 2, Theorem 3 says that R = 4 w_1^(w_1) w_2^(w_2).

So the conjecture of 2002 was within reach of a theorem that was known since 1994. The proof in Sections 3 and 4 does not need it, and it gives the stronger statement (1).
