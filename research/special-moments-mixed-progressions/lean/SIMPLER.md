# A proof without Brouwer and without Bézout

This is the proof of the Lean file [SpecialMoments.lean](SpecialMoments.lean), in words. Every step below is checked there. It is another way through Sections 3 to 5 of [PROOF.md](../PROOF.md). For the inequality it gives the constant 4/5 in place of 9/20 (the conjecture asks for 1); Section 6 of PROOF.md proves 9/20.

It gives a little more than existence: the solution is the limit of a simple iteration, and the distance to it shrinks by a factor 0.9 or better in every step.

## 0. Notation

Number from the smallest one. Let y_0 < y_1 < … < y_{n−1} be the unknowns x_n < … < x_1, let y_n = 1, and let Q_i ≥ 4 be the number P_j that belongs to y_i. Put

- v_i = Q_i y_i (the wanted roots),
- s_i = y_i / y_{i+1} (the ratios),
- w_i = Q_i s_i = v_i / y_{i+1}.

As on the page, the system (1) is equivalent to

z ∏_{i<n} (z − v_i) = ∏_{k≤n} (z − y_k) + C for all z, with C = (−1)ⁿ y_0⋯y_{n−1}. (2)

(A solution with y_0 < … < y_{n−1} has y_{n−1} < 1, by the equation k = 1.)

## 1. The system is an explicit fixed point equation

Put z = v_i in (2), and divide by y_0⋯y_n:

(w_i − 1) · (Q_i − 1) · ∏_{k<i} (v_i/y_k − 1) · ∏_{k>i+1} (1 − v_i/y_k) = (−1)^i. (3)

All quotients are products of ratios: v_i/y_k = Q_i/(s_k⋯s_{i−1}) for k < i, and v_i/y_k = w_i s_{i+1}⋯s_{k−1} for k > i + 1. So (3) says

w_i = 1 + (−1)^i R_i(w), i = 0, …, n − 1, (4)

where R_i is an explicit function: 1/(Q_i − 1), times factors q/(1 − q) with q = s_k⋯s_{i−1}/Q_i, times factors 1/(1 − u) with u = w_i s_{i+1}⋯s_{k−1}. No roots of polynomials have to be taken.

Conversely, let w solve (4), with w_i ≤ 1.8 and s_i < 1 for all i. Then v_0 < v_1 < …, because v_i/v_{i+1} = w_i/Q_{i+1} < 1. So the two monic sides of (2) agree at the n + 1 different points 0, v_0, …, v_{n−1}, and (2) holds.

## 2. The contraction

**The box.** 1 ≤ w_0 ≤ 1.8, and 0.93 ≤ w_i ≤ 1.07 for i ≥ 1. So s_0 ≤ 0.45 and s_i ≤ ρ = 0.2675 for i ≥ 1.

**The product over k > i + 1.** Its first factor has u_1 = w_i s_{i+1}, and u_{m+1} ≤ ρ u_m. So it is at least 1 − u_1/(1 − ρ), and also at least (1 − u_1)(1 − ρu_1/(1 − ρ)). For i = 0 we have u_1 ≤ 0.4815, and the product is at least 0.4273. For i ≥ 1 we have u_1 ≤ 0.2863, and it is at least 0.609.

**The product over k < i.** For i ≥ 1 its factors q/(1 − q) lie in [0, 1], and the one with k = i − 1 has q ≤ 0.45/4 = 0.1125. So the product is at most 0.1268.

**The box is mapped into itself.** R_0 ≤ 1/(3 · 0.4273) < 0.8, and R_i ≤ 0.1268/(3 · 0.609) < 0.07 for i ≥ 1.

**The map contracts** with the factor 0.9, for the distance δ = max(|Δw_0|/0.8, |Δw_i|/0.07 for i ≥ 1). Here |Δs_0| ≤ 0.2 δ and |Δs_i| ≤ 0.0175 δ for i ≥ 1. All factors in the two products lie in [0, 1], so a product changes at most by the sum of the changes of its factors, and these sums are geometric.

- Row 0: |Δu_1| ≤ 0.2455 δ, the product changes by at most 0.351 δ, and |ΔR_0| ≤ 0.351 δ/(3 · 0.4273²) < 0.8 · 0.9 δ.
- Rows i ≥ 1: the product over k > i + 1 changes by at most 0.061 δ, and the product over k < i by at most 0.0635 δ (this is the case i = 1; for i ≥ 2 the change is much smaller, because the first factor is already at most 0.072). So |ΔR_i| ≤ (1/3)(0.0635/0.609 + 0.1268 · 0.061/0.609²) δ < 0.07 · 0.9 δ.

By Banach's theorem, (4) has exactly one solution in the box. This proves the existence. For the uniqueness it remains to show that every ordered solution lies in the box.

## 3. Interlacing, for every ordered solution

Let y_0 < … < y_{n−1} < y_n = 1 satisfy (2). Note v_j ≥ 4y_j.

**Claim.** For every even e ≤ n: v_j < y_e for all j < e. And y_{e+1} < v_e if e + 1 ≤ n.

*Proof.* Induction on e. For e = 0 the first part is empty. Put z = y_k in (2): y_k ∏_j (y_k − v_j) = C. So the number of j with v_j > y_k has the parity of n, for every k ≤ n.

*Step 1.* Let k = e + 1. The j < e do not count, because v_j < y_e. The j > e count, because v_j ≥ 4y_j ≥ 4y_{e+1}. These are n − e − 1, which has the wrong parity. So j = e counts too: v_e > y_{e+1}.

*Step 2.* Let k = e + 2. The j < e do not count, and the j ≥ e + 2 do. So of j = e and j = e + 1 both count or none. Suppose that both count. Then z ∏_j (z − v_j) has no zero in [y_e, y_{e+2}]. The logarithm of its absolute value is strictly concave there, as a sum of concave functions with log z among them. But by (2) it has the same value log|C| at the three points y_e, y_{e+1}, y_{e+2}. This is impossible. So v_e and v_{e+1} are smaller than y_{e+2}, and the claim holds for e + 2. ∎

So for even e with e + 2 ≤ n

y_e < y_{e+1} < { v_e, v_{e+1} } < y_{e+2}. (5)

The order of v_e and v_{e+1} is open at this moment. For odd i, (5) gives s_i < 1/Q_i ≤ 1/4 and w_i < 1. For even i we have w_i > 1.

## 4. Every ordered solution is in the box

For even e and y_{e+1} < z < y_{e+2} put

g(z) = ∏_{k≤e+1} (z/y_k − 1) · ∏_{k≥e+2} (1 − z/y_k) (this is |∏(z − y_k)|/|C|).

By (2), g(v_e) = g(v_{e+1}) = 1. Let v = min(v_e, v_{e+1}). Then g(z) < 1 for y_{e+1} < z < v, because there z ∏(z − v_j) has the sign of C.

Write c = y_e, b = y_{e+1}, X = y_{e+2}. Then c < b < X/4 and v ≥ 4c, v < X. We go down from the largest index. So we may assume s_k ≤ ρ for all k ≥ e + 2 (for odd k see Section 3). Then the product over k ≥ e + 2 is at least (1 − z/X)(1 − 0.3652 z/X).

**Even e ≥ 2: w_e ≤ 1.07.** By (5), y_k < c/4 for k < e. Suppose v > 1.07 b.

- If v ≤ 0.9 X, then g(v) ≥ 15² · 3 · 0.07 · 0.1 · (1 − 0.33) > 1, a contradiction.
- If v > 0.9 X, take z = X/2. Then g(z) ≥ 7² · 1 · 1 · 0.5 · 0.81 > 1, a contradiction.

So v ≤ 1.07 b. As v_{e+1} ≥ 4b, this is v_e, and w_e ≤ 1.07.

**e = 0: w_0 ≤ 1.8.** Suppose v > 1.8 b.

- If ρ' = v/X ≤ 0.75, then g(v) ≥ 3 (max(1.8, 4ρ') − 1)(1 − ρ')(1 − 0.3652 ρ') > 1, a contradiction. (The two factors v/b ≥ 1.8 and v/b ≥ 4ρ' are used below and above ρ' = 0.45. The smallest value is about 1.09, at ρ' = 0.75.)
- If v > 0.75 X, then 0.99 v is still larger than b, and we compare g(0.99 v) with g(v) = 1. The factor 1 − z/X grows at least by 1.03, because X − v < v/3. The factor z/c − 1 shrinks at most by 1 − 0.04/3, because v ≥ 4c. The factor z/b − 1 shrinks at most by 0.985, because v > 3b. The other factors do not shrink. And 1.03 · (1 − 0.04/3) · 0.985 > 1. So g(0.99 v) > 1, a contradiction.

So v ≤ 1.8 b, this is v_0, and w_0 ≤ 1.8.

**The top.** If e + 1 = n, there is no X, and g(v_e) = 1 says (w_e − 1)(Q_e − 1) ∏_{k<e} (v_e/y_k − 1) = 1. So w_0 ≤ 4/3 if e = 0, and w_e < 1.07 if e ≥ 2.

**Odd i: w_i ≥ 0.93.** Let i = e + 1. By the bounds just proved, y_e ≤ 0.45 y_i. So v_i/y_e ≥ 4/0.45 > 8.88. In g(v_i) = 1 the factor of k = e + 2 is 1 − w_i. So 1 ≥ 7.88 · 3 · (1 − w_i) · 0.6348, and 1 − w_i < 0.07.

So every ordered solution is in the box, and there is exactly one. ∎

## 5. The inequality with 4/5

Let q_i = √Q_i, a_i = √y_i, a_n = 1, Π = q_0⋯q_{n−1}, and let d_i be the distance of a_i from 1/(q_i⋯q_{n−1}). As on the page, with δ_i = a_{i+1} |√w_i − 1|,

Σ (q_i − 1) d_i ≤ (1 − 1/q_0) δ_0 + Σ_{i≥1} δ_i.

- (1 − 1/q_0) δ_0 ≤ 0.3901 a_0, from w_0 − 1 ≤ 1/(0.4273 (q_0² − 1)).
- δ_i ≤ 0.1094 · 0.5173^{i−1} a_0 for i ≥ 1, from R_i ≤ 0.617 ξ with ξ = y_0/(w_i y_{i+1}) ≤ 0.1125 ρ^{i−1}. The sum over i is at most 0.2267 a_0.
- Π a_0 ≤ 1.2707, because Π² = Σ_{k≤n} 1/y_k (the coefficient of z in (2)), and y_0 Σ 1/y_k ≤ 1 + 0.45/(1 − ρ).

Together Π Σ (q_i − 1) d_i ≤ 0.6168 · 1.2707 < 0.8.

## 6. From moments to the system without Bernoulli numbers

The page uses that the coefficients of log(sinh(s)/s) are not 0, by the Bernoulli numbers. This has a short direct proof. Let L = s·(d/ds) log(sinh(s)/s) = s coth(s) − 1 = Σ ℓ_k s^{2k}. Then s L′ + L + L² = s². So ℓ_1 = 1/3, and (2k + 1) ℓ_k = −Σ_{0<i<k} ℓ_i ℓ_{k−i} for k ≥ 2. By induction, ℓ_k has the sign (−1)^{k+1}, and is not 0.
