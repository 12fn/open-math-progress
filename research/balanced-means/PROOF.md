# Proofs

Theorems 1 to 4 have the numbers used in the [README](README.md). Theorem 5 is only here.

**Words.** Let I be an interval. A *mean* on I is a function M of two numbers in I with min(x, y) ≤ M(x, y) ≤ max(x, y). It is *strict* if both inequalities are strict for x ≠ y. It is *quasi-arithmetic* if f(M(x, y)) = (f(x) + f(y))/2 for a continuous, strictly monotone function f. A symmetric mean is *balanced* if

M(M(x, z), M(z, y)) = z for z = M(x, y).  (A)

This is Aumann's equation. For x = y it is trivial. As M is symmetric, it is enough to look at x < y.

All examples here are *translation invariant*: M(x + t, y + t) = M(x, y) + t. Then M(x, x + d) = x + g(d) for d ≥ 0, with g(0) = 0. We write k(d) = d − g(d) for the second part. If g and k are both nondecreasing, then g and k are continuous, because g(d′) − g(d) ≤ d′ − d for d < d′. Then M is continuous and nondecreasing in each variable. If both are strictly increasing, M is strictly increasing in each variable.

## 1. The example with fractions

For d > 0 let p be a power of two (with any integer exponent) such that p ≤ d ≤ 2p, and put

g(d) = min(p, d − p/2).

If d = 2p, one may also take 2p in place of p. Both give p, so g is well defined. Then **E(x, y) = min(x + p, y − p/2)** for x < y, with p ≤ y − x ≤ 2p.

**Theorem 1.** E is a continuous, symmetric, strict mean on the real line, nondecreasing in each variable. It is balanced and not quasi-arithmetic.

*Proof.* On [p, 2p] the function g rises with slope 1 from p/2 to p, on [p, 3p/2], and then stays at p. So g and d − g(d) are nondecreasing. Also 0 < g(d) < d. This gives everything but the last sentence.

*Balance.* All is shifted by t if x and y are shifted by t, and doubled if x and y are doubled. So let x = 0 and y = d with 1 ≤ d ≤ 2. For distances in [1/2, 1] the rule is: go to the smaller one of "left end + 1/2" and "right end − 1/4".

* d ≥ 3/2. Then z = 1 and E(0, 1) = 1/2. The distance from 1 to d is in [1/2, 1], so E(1, d) = min(3/2, d − 1/4) = u. The distance from 1/2 to u is in [3/4, 1], so E(1/2, u) = min(1, u − 1/4) = 1 = z.
* d ≤ 3/2. Then z = d − 1/2, which is in [1/2, 1], and E(z, d) = min(z + 1/2, d − 1/4) = d − 1/4. Further E(0, z) = min(1/2, z − 1/4) = u ≤ z − 1/4. The distance from u to d − 1/4 = z + 1/4 is at least 1/2. It is at most 3/4: for u = 1/2 it is z − 1/4 ≤ 3/4, and for u = z − 1/4 it is 1/2. So E(u, z + 1/4) = min(u + 1/2, z). For u = 1/2 this is min(1, z) = z, and for u = z − 1/4 it is min(z + 1/4, z) = z.

*Not quasi-arithmetic.* E(0, 3) = 2 = E(0, 4). If f(E(x, y)) = (f(x) + f(y))/2 for all x and y, then f(3) = f(4), so f is not strictly monotone. ∎

**Other intervals.** Let I be any interval of positive length. E(x, y) lies between x and y, so E is also a mean on I, with the same properties. It is not quasi-arithmetic there: take x in I and a power of two p so small that x + 4p or x − 4p is in I. In the first case E(x, x + 3p) = x + 2p = E(x, x + 4p). In the second case put y = x − 4p. Then E(y, y + 3p) = E(y, y + 4p) in the same way.

## 2. Every ruler with doubling gives a balanced mean

Let θ be a strictly increasing and concave function on (0, ∞) with

θ(2s) = θ(s) + c for all s > 0  (D)

and a constant c. Think of θ(s) as the place of the mark s on a ruler. Put D(s) = θ(s + 1) − θ(s), G(s) = θ(s + 1/2) − θ(s) and H(s) = θ(s + 1) − θ(s + 1/2).

**Theorem 2.** (a) For every d > 0 there is an s > 0 with D(s) = d, and G(s) depends only on d. With g(d) = G(s), the function M(x, x + d) = x + g(d), extended by symmetry, is a continuous, symmetric, strict, balanced mean, nondecreasing in each variable. If θ is strictly concave, M is strictly increasing in each variable.
(b) M is quasi-arithmetic if and only if θ(s) = α log s + β with constants α > 0 and β. Then M(x, y) = α log((e^(x/α) + e^(y/α))/2).

*Proof of (a).* A concave function on an open interval is continuous. As θ is concave, D, G and H are nonincreasing, and D = G + H. By (D), θ(2ⁿs) = θ(s) + nc for every integer n, and c > 0. So θ tends to −∞ at 0 and to +∞ at ∞. Hence D(s) → ∞ for s → 0. For s → ∞ we have D(s) → 0: the interval from s to 2s contains at least s − 1 disjoint steps of length 1, all before the step at 2s, so (s − 1) D(2s) ≤ c. So D takes every value d > 0. If D(s) = D(s′), then G(s) = G(s′) and H(s) = H(s′), because both are nonincreasing and have the same sum. So g is well defined. When d grows, s can only go down, so g(d) = G(s) and k(d) = H(s) are nondecreasing, and strictly increasing if θ is strictly concave. Both are positive. This gives all but the balance.

*The key property.* Let n be an integer and h = 2⁻ⁿ. Then for all s > 0 and all real t

M(θ(s) + t, θ(s + h) + t) = θ(s + h/2) + t.  (1)

Indeed, by (D) with s′ = 2ⁿs, the distance is θ(s + h) − θ(s) = θ(s′ + 1) − θ(s′) = D(s′), and g of it is G(s′) = θ(s′ + 1/2) − θ(s′) = θ(s + h/2) − θ(s).

*Balance.* Given x < y, take s with D(s) = y − x and t = x − θ(s). So x and y are the marks s and s + 1, shifted by t. By (1), z is the mark s + 1/2, M(x, z) is the mark s + 1/4, M(z, y) is the mark s + 3/4, and the mean of these two is the mark s + 1/2, which is z.

*Proof of (b).* If θ = α log + β, then M(x, y) = α log((e^(x/α) + e^(y/α))/2) by (1), and this is quasi-arithmetic with f(x) = e^(x/α).

Now let f be continuous and strictly monotone with f(M(x, y)) = (f(x) + f(y))/2. Fix t and put h(s) = f(θ(s) + t). By (1), h(s + 2⁻ⁿ/2) is the arithmetic mean of h(s) and h(s + 2⁻ⁿ) for all n. So on every grid s, s + δ, s + 2δ, … with δ a power of two, the function h has equal steps. As h is continuous, it is affine: h(s) = a_t s + b_t with a_t ≠ 0. The function θ is a bijection from (0, ∞) to the real line. So there is v(s) > 0 with θ(v(s)) = θ(s) + t. Then a_0 v(s) + b_0 = a_t s + b_t, that is v(s) = As + B. By (D), θ(v(2s)) = θ(2s) + t = θ(s) + t + c = θ(2v(s)), so v(2s) = 2v(s) and B = 0. We have shown: for every t there is an A > 0 with

θ(As) = θ(s) + t for all s > 0.

Here A = v(1) takes every value in (0, ∞) when t runs through the real line. So θ(As) − θ(s) = θ(A) − θ(1) for all A, s > 0. This is Cauchy's equation for θ(e^r) − θ(1), and its monotone solutions are linear. So θ = α log + β. ∎

**How much freedom is there?** On [1, 2] the function θ can be any strictly increasing concave function with θ(2) = θ(1) + c whose one-sided slopes satisfy θ′(1+) ≤ 2θ′(2−). Then (D) extends it to a concave function on (0, ∞), as (D) halves the slope at each doubling. So there is a free function on [1, 2]. For example, one can join the points (2ᵏ, k) by straight lines.

The example of Section 1 is of another type. It comes in the same way from the ruler θ(s) = s for s ≤ 0 and θ(s) = s/2 for s ≥ 0 on the whole line, with steps 2⁻ⁿ. There (D) is not needed: a step of length 2⁻ⁿ has a length in [2⁻ⁿ/2, 2⁻ⁿ], and these intervals for different n have only end points in common.

## 3. A continuously differentiable example

Let K = 2π/log 2 = 9.0647… and

θ(s) = log s + ε sin(K log s).

Then (D) holds with c = log 2. With r = K log s,

s θ′(s) = 1 + εK cos r,  s² θ″(s) = −(1 + εK cos r + εK² sin r).

So θ is concave exactly if |ε| K √(1 + K²) ≤ 1, that is |ε| ≤ 0.0120966…. For smaller |ε| we have θ″ < 0 and θ′ > 0 everywhere. Take **ε = 1/100**, where εK √(1 + K²) = 0.8267. Let S be the mean of Theorem 2 for this θ.

**Theorem 3.** S is a symmetric, strict, balanced mean on the real line, strictly increasing in each variable, and not quasi-arithmetic. It is continuously differentiable on the whole plane, with positive partial derivatives, and both are 1/2 on the diagonal. Its first derivatives are locally Lipschitz. It is real-analytic away from the diagonal, and it is not twice differentiable at any point of the diagonal.

*Proof.* The first sentence is Theorem 2.

*Away from the diagonal.* D is real-analytic with D′ < 0, because θ″ < 0. So s is a real-analytic function of d, and so is g(d) = G(s). Further g′(d) = G′(s)/D′(s) = G′/(G′ + H′) with G′, H′ < 0. So 0 < g′ < 1, and the partial derivatives 1 − g′ and g′ are positive.

*At the diagonal.* Here d → 0+ means s → ∞. The function s²θ″(s) lies between two negative constants, and s³θ‴(s) and s⁴θ⁗(s) are bounded. We have G′(s) = ∫ θ″(s + u) du over [0, 1/2], and D′(s) is the same integral over [0, 1]. The values of θ″ on [s, s + 1] differ by O(s⁻³), and |D′(s)| is at least a constant times s⁻². So g′(d) = 1/2 + O(1/s), and g′(d) → 1/2. By symmetry S(x, x + d) − x = d + g(−d) for d < 0. Its derivative 1 − g′(−d) also tends to 1/2 for d → 0−. A continuous function whose derivative has a limit at a point is differentiable there with this derivative. So the function m(d) = S(x, x + d) − x is C¹ on the whole line with m′(0) = 1/2, and S(x, y) = x + m(y − x) is C¹ on the plane.

*The first derivatives are locally Lipschitz.* We have to bound g″ near 0. As g′ = G′/D′ is a function of s and ds/dd = 1/D′, g″(d) = (G″D′ − G′D″)/D′³. The numerator is the double integral of θ‴(s + u) θ″(s + v) − θ″(s + u) θ‴(s + v) over 0 ≤ u ≤ 1/2, 0 ≤ v ≤ 1. The integrand is 0 for u = v, and its derivative in v is O(s⁻⁶). So the numerator is O(s⁻⁶). The denominator is at least a constant times s⁻⁶. So g″ is bounded for d → 0.

*Not twice differentiable on the diagonal.* By Taylor's formula G(s) − D(s)/2 = −θ″(s)/8 + O(s⁻³) and D(s) = θ′(s) + O(s⁻²). So for d → 0+

(g(d) − d/2)/d² = (1 + εK cos r + εK² sin r)/(8(1 + εK cos r)²) + O(1/s).

For sin r = 1 and sin r = −1 the main term is (1 ± εK²)/8, that is 0.2277 and 0.0223. Both cases return for arbitrarily large s. So the left side has no limit. If m were twice differentiable at 0, the limit would be m″(0)/2. ∎

So the first derivative has no jump at the diagonal, but the second one never settles down.

For an open interval I, take an increasing bijection φ from I to the real line that is real-analytic with φ′ > 0. Then φ⁻¹(S(φ(x), φ(y))) is a symmetric, strict, balanced mean on I. It is continuously differentiable and strictly increasing in each variable. It is not quasi-arithmetic, because otherwise S would be.

## 4. Twice differentiable means are quasi-arithmetic

**Theorem 4.** Let I be an open interval and M a continuous, symmetric, strict, balanced mean on I that is twice continuously differentiable in a neighbourhood of the diagonal. Then M is quasi-arithmetic.

*Proof.* **Step 1: straightening.** As M(t, t) = t and M is symmetric, both first derivatives are 1/2 on the diagonal. Put q(t) = M₁₁(t, t) − 2M₁₂(t, t) + M₂₂(t, t). This is the second derivative of u ↦ M(t − u, t + u) at u = 0, and it is a continuous function of t. Let w be a positive solution of w′ = qw, and let f be a function with f′ = w. So f is C² and strictly increasing with f″ = q f′. Look at

φ(t, u) = f(M(t − u, t + u)) − (f(t − u) + f(t + u))/2.

For fixed t we have φ = 0 at u = 0, and φ is even in u. Its second derivative in u at u = 0 is f′(t) q(t) − f″(t) = 0. This second derivative is continuous in (t, u). So it is small for small u, uniformly for t in a compact set. On such a set f′ is bounded away from 0. Hence for every compact [x, y] in I and every e > 0 there is a δ > 0 with

|f(M(a, b)) − (f(a) + f(b))/2| ≤ e (f(b) − f(a))² for x ≤ a < b ≤ y, b − a < δ.  (2)

**Step 2: points between x and y.** Fix x < y in I. Put P(0, 0) = x and P(0, 1) = y. On level n + 1 keep all points of level n, P(n + 1, 2k) = P(n, k), and add P(n + 1, 2k + 1) = M(P(n, k), P(n, k + 1)). As M is strict, the points of each level are increasing. We claim that on every level each inner point is the mean of its two neighbours:

M(P(n, k − 1), P(n, k + 1)) = P(n, k) for 0 < k < 2ⁿ.  (3)

For odd k this is the definition. For even k let a, z, b be the points number k/2 − 1, k/2, k/2 + 1 of level n − 1. By induction z = M(a, b), and the claim is M(M(a, z), M(z, b)) = z. This is (A).

The largest gap of level n tends to 0. Indeed, let η > 0. The numbers M(a, b) − a and b − M(a, b) have a positive lower bound γ for x ≤ a, b ≤ y, b ≥ a + η, by compactness. So a gap of length at least η is replaced by two gaps that are shorter by at least γ, and after finitely many levels all gaps are below η.

**Step 3: the gaps become equal.** Write F(k) = f(P(n, k)), L = f(y) − f(x), and let G(k) = F(k + 1) − F(k) be the gaps. Take e > 0 and a level n ≥ 1 so large that (2) can be used for all pairs P(n, k − 1), P(n, k + 1), and that all G(k) ≤ 1/(24e). Let T = G(k) + G(k + 1). By (3) and (2),

|G(k + 1) − G(k)| = 2 |F(k + 1) − (F(k) + F(k + 2))/2| ≤ 2eT².

As T ≤ 1/(12e), this is at most T/6. So T is at most three times each of the two gaps, and

G(k + 1) ≤ G(k)(1 + 6eT) ≤ G(k) exp(6eT), and in the same way G(k) ≤ G(k + 1) exp(6eT).

If k runs through all inner points, the sum of the T is at most 2L. So any two gaps of level n differ at most by the factor exp(12eL). The point M(x, y) has the number 2ⁿ⁻¹ on level n, so there are equally many gaps on both sides of it. Hence f(M(x, y)) − f(x) and f(y) − f(M(x, y)) differ at most by the factor exp(12eL). This holds for every e > 0. So they are equal. ∎

Together with Theorem 3: a C¹ mean with locally Lipschitz derivatives can fail to be quasi-arithmetic, and a C² mean cannot.

## 5. The homogeneous form

If M is a translation invariant mean on the real line, then m(a, b) = e^(M(log a, log b)) is a mean of positive numbers with m(ta, tb) = t m(a, b). Balance, symmetry, continuity, monotonicity and strictness carry over.

M. Raïssouli calls a mean m *stable* if m(m(a, m(a, b)), m(m(a, b), b)) = m(a, b), which is (A), and a *cross mean* if

m(m(a, b), m(c, d)) = m(m(a, c), m(b, d)) for all a, b, c, d > 0.  (4)

**Corollary.** There are stable means that are not cross means.

*Proof.* Take the base 2 and m(a, b) = 2^(E(log₂ a, log₂ b)). For a, b, c, d = 1, 1, 2, 4 the logarithms are 0, 0, 1, 2. The left side of (4) is 2^(E(0, 3/2)) = 2 and the right side is 2^(E(1/2, 1)) = 2^(3/4). ∎

If one wants a mean that is strictly increasing, take m(a, b) = e^(S(log a, log b)). By a theorem of J. Aczél (1948), a continuous, symmetric mean that is strictly increasing in each variable and satisfies (4) is quasi-arithmetic. So S would be quasi-arithmetic too, and it is not.

## 6. All translation invariant examples of this kind

**Theorem 5.** Let M be a continuous, symmetric, balanced, translation invariant mean on the real line that is strictly increasing in each variable, and let M(0, d) ≠ d/2 for all d > 0. Then M or its mirror image −M(−x, −y) is one of the means of Theorem 2, with a strictly concave θ.

*Proof.* The functions g and k of the introduction are continuous and strictly increasing. By continuity, g(d) − d/2 has the same sign for all d > 0. The mirror image exchanges g and k. So let g(d) > d/2 for all d > 0. Then g is a bijection of [0, ∞). Put F = k ∘ g⁻¹. So F is continuous and strictly increasing, and 0 < F(δ) < δ. Three points a < b < c satisfy b = M(a, c) exactly if c − b = F(b − a). In particular g(d) + F(g(d)) = d.

*The relation.* Let x < y have the mean z, and let δ = z − x. The four gaps between x, M(x, z), z, M(z, y), y are g(δ), F(g(δ)), g(F(δ)), F(g(F(δ))). By (A) the third gap is F of the second one. So

g ∘ F = F² ∘ g.  (5)

*Roots of F.* For a dyadic number r = j/2ⁿ ≥ 0 put F_r = g⁻ⁿ ∘ Fʲ ∘ gⁿ. By (5) this does not depend on the choice of j and n. Then F_1 = F, F_r ∘ F_s = F_(r+s), g ∘ F_r = F_(2r) ∘ g, and F_r(δ) < δ for r > 0. So F_r(δ) decreases in r.

*F_r(δ) → δ for r → 0.* Let δ⁻ ≤ δ be the limit and J the interval (δ⁻, δ). For r > 0 we have F_r(δ) ≤ δ⁻, so J and F_r(J) are disjoint. Hence all F_s(J) with different s are disjoint. The intervals Fʲ(gⁿ(J)) = gⁿ(F_(j/2ⁿ)(J)) with 0 ≤ j < 2ⁿ are therefore disjoint. They lie in (0, gⁿ(δ)), so the sum of their lengths is at most gⁿ(δ). On the other hand, d = g(d) + F(g(d)) and (5) give by induction

d = Σ Fʲ(gⁿ(d)), summed over 0 ≤ j < 2ⁿ.

So the sum of the lengths is δ − δ⁻, for δ⁻ > 0; and δ⁻ ≥ F_1(δ) > 0. As g(d) < d has no fixed point besides 0, gⁿ(δ) → 0. So δ⁻ = δ.

*No jumps.* Let ρ > 0 be a real number. Let A and B be the limits of F_r(δ) when the dyadic number r tends to ρ from below and from above. Then A ≥ B > 0. For dyadic numbers r < ρ < r′ we have B ≥ F_(r′)(δ) = F_(r′−r)(F_r(δ)) ≥ F_(r′−r)(A), and this tends to A when r′ − r tends to 0. So A = B. Hence r ↦ F_r(δ) is continuous and strictly decreasing on the dyadic numbers, and it extends to a continuous, strictly decreasing function of all real r ≥ 0. As F_r(δ) is monotone in r and in δ, the rules F_r ∘ F_s = F_(r+s) and g ∘ F_r = F_(2r) ∘ g stay true for real r and s. For r → ∞ it tends to 0, because F has no fixed point in (0, ∞).

*The ruler.* Fix δ₀ > 0. As 0 < g(δ₀) < δ₀, there is an a > 0 with g(δ₀) = F_a(δ₀). Put D(s) = F_(s−a)(δ₀) for s ≥ a. Then D(s + 1) = F(D(s)), and g(D(s)) = F_(2s−2a)(g(δ₀)) = F_(2s−a)(δ₀) = D(2s). For s < a put D(s) = g⁻ⁿ(D(2ⁿs)) with n large. This does not depend on n. Both rules now hold for all s > 0. So D is a continuous, strictly decreasing bijection of (0, ∞) with

D(2s) + D(2s + 1) = g(D(s)) + F(g(D(s))) = D(s).  (6)

Put θ(s) = Σ (D(j + 1) − D(j + s)), summed over j ≥ 0. The sum converges locally uniformly, because D is monotone with limit 0. So θ is continuous and strictly increasing, and θ(s + 1) − θ(s) = D(s). By (6), Σ D(j + 2s) over j < 2N equals Σ D(j + s) over j < N. So θ(2s) − θ(s) is the limit of Σ D(j) over N < j ≤ 2N, which does not depend on s. This is (D), and the limit is finite because both sides converge. Finally θ(s + 2⁻ⁿ) − θ(s) = D(2ⁿs) is strictly decreasing in s for every n. So θ is strictly concave. By construction M(0, D(s)) = g(D(s)) = D(2s) = θ(s + 1/2) − θ(s). ∎

If M(0, d) = d/2 for some d, other means are possible. The arithmetic mean is one, and rulers as in Section 1 give more. We have not worked out this case, and we have not looked at means that are not translation invariant, beyond the change of the scale by a function f.
