# Markov constants for nonnegative coefficients: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. The three theorems are also proved in Lean 4 in [lean/](lean/). The statements on equality, the remarks at the end of Section 3, the exact values in Section 5 and the numbers in the examples are not in Lean. The program [check.py](check.py) tests the steps with numbers.

## 1. The statement

Let n ≥ 1, α > −1 and s > 0. For a polynomial P put ‖P‖² = ∫₀^∞ x^α exp(−x^s) P(x)² dx. Let W_n be the set of the polynomials of exact degree n whose coefficients are all nonnegative, and let C_n(α; s) be the supremum of ‖P′‖²/‖P‖² over W_n. For real k ≥ 2 put

H_k = H_k(α; s) = (k²/4) · Γ((α+k−1)/s) / Γ((α+k+1)/s).

**Theorem 1.** Let s ≥ 1. Then C_n(α; s) = max(H_2, H_2n). For n ≥ 2 the equation H_2(α; s) = H_2n(α; s) has exactly one root α_n > −1. So C_n = H_2 for −1 < α ≤ α_n, and C_n = H_2n for α ≥ α_n.

*Equality.* Among all polynomials P ≠ 0 of degree at most n with nonnegative coefficients, ‖P′‖² = C_n ‖P‖² holds exactly for the positive multiples of x if H_2 is the maximum, and of xⁿ if H_2n is the maximum.

**Theorem 2.** For every s with 0 < s < 1 there are α > −1 and n such that C_n(α; s) > max(H_2, H_2n).

**Theorem 3.** For every s > 0, C_n(α; s) = max(H_2, H_4, …, H_2n).

Below, b = 1/s and c = 2b. So Theorem 1 is about 0 < c ≤ 2, Theorem 2 is about c > 2, and Theorem 3 is about all c > 0.

## 2. From polynomials to powers of x (all s > 0)

This step is in the paper of 1986. We give it in full.

Let μ_i = ∫₀^∞ xⁱ x^α exp(−x^s) dx. The substitution t = x^s gives μ_i = b Γ(b(α+i+1)). So for integers k ≥ 2

H_k = (k²/4) μ_{k−2}/μ_k. (1)

Let P = a_0 + a_1 x + … + a_n xⁿ with all a_j ≥ 0. Then

‖P′‖² = Σ_{j,k ≥ 1} jk a_j a_k μ_{j+k−2}, ‖P‖² = Σ_{j,k ≥ 0} a_j a_k μ_{j+k}.

Since jk ≤ (j+k)²/4, (1) gives jk μ_{j+k−2} ≤ H_{j+k} μ_{j+k}. No term in the second sum is negative. So

‖P′‖² ≤ M ‖P‖² with M = max{H_k : k = 2, 3, …, 2n}. (2)

For P = x^m we have ‖P′‖²/‖P‖² = m² μ_{2m−2}/μ_{2m} = H_2m. If 1 ≤ m < n, then x^m + εxⁿ is in W_n for ε > 0, and its quotient tends to H_2m as ε → 0. So

H_2m ≤ C_n for m = 1, …, n. (3)

By (2) and (3) the formula C_n = max(H_2, H_2n) follows if no H_k in between is larger than both ends.

## 3. The key inequality

For u > 0 and 0 < c ≤ 2 let

D(u) = Σ_{m≥0} [1/(u+m) − 1/(u+c+m)], E(u) = Σ_{m≥0} [1/(u+m)² − 1/(u+c+m)²].

With ψ = Γ′/Γ these are D(u) = ψ(u+c) − ψ(u) and E(u) = ψ′(u) − ψ′(u+c), by the usual series for ψ and ψ′.

**Lemma.** D(u)² < 2E(u) for all u > 0 and 0 < c ≤ 2. (The Lemma is contained in a theorem of F. Qi and B.-N. Guo (*Complete monotonicity of divided differences of the di- and tri-gamma functions with applications*, Georgian Math. J. 23 (2016), 279–291, [doi:10.1515/gmj-2016-0004](https://doi.org/10.1515/gmj-2016-0004)); [arXiv:0903.3071](https://arxiv.org/abs/0903.3071), Theorem 1, with |t − s| = c and λ = 2/c. The proof given here is elementary.)

*Proof.* Two sums collapse, one after the other. Put v = u + c.

*(a) A bound for D.* Let A(u) = 1/u + 3/v − 2D(u+1). As D(u+1) − D(u+2) = 1/(u+1) − 1/(v+1),

A(u) − A(u+1) = 1/u + 3/v − 3/(u+1) − 1/(v+1).

The function 3/v − 1/(v+1) decreases in v, because its derivative −3/v² + 1/(v+1)² is negative. So the right side is smallest for c = 2, and there it is

1/u − 3/(u+1) + 3/(u+2) − 1/(u+3) = 6/(u(u+1)(u+2)(u+3)) > 0.

So A(u) > A(u+1) > A(u+2) > …. The terms of D and E are positive and both series converge. D(u+N) and E(u+N) are their remainders after N terms, so they tend to 0 for N → ∞. Hence A(u+N) → 0, and A(u) > 0.

*(b) The inequality.* Let G(u) = 2E(u) − D(u)² and d = 1/u − 1/v > 0. Then D(u) = d + D(u+1) and E(u) = d (1/u + 1/v) + E(u+1). So

G(u) − G(u+1) = 2d(1/u + 1/v) − d² − 2d D(u+1) = d [1/u + 3/v − 2D(u+1)] = d A(u) > 0.

Again G(u+N) → 0, so G(u) > 0. ∎

*The condition c ≤ 2 is sharp.* For u → ∞ we have uD(u) → c and u²E(u) → c. So u²(2E − D²) → 2c − c², which is negative for c > 2.

*Another proof* uses D(u) = ∫₀^∞ e^(−ut) K(t) dt and E(u) = ∫₀^∞ e^(−ut) t K(t) dt with K(t) = (1 − e^(−ct))/(1 − e^(−t)). It is enough that K(r) K(t−r) ≤ 2K(t) for 0 ≤ r ≤ t, and not always with equality. For c ≤ 1 the function K increases or is constant, and K ≤ 1. For 1 < c ≤ 2 the function log K is convex, so the left side is largest at r = 0, and there it is cK(t). For 1 < c ≤ 2 this gives a little more, D² < cE.

## 4. The largest H_k is at an end (s ≥ 1)

For real x ≥ 2 let f(x) = log H_x = 2 log x − log 4 + log Γ(u) − log Γ(u + c), with u = b(x + α − 1). Here u > 0, because x ≥ 2 and α > −1. Then

f′(x) = 2/x − bD(u), f″(x) = −2/x² + b²E(u).

At a point with f′(x) = 0 we have 2/x = bD(u), so 2/x² = b²D(u)²/2. The lemma gives

f″(x) = b² (E(u) − D(u)²/2) > 0.

So every critical point is a strict local minimum, and f has no local maximum inside the interval [2, 2n]. Hence f is largest at an end, and at every x with 2 < x < 2n its value is smaller than the larger one of the two end values. With (2) and (3) this proves C_n = max(H_2, H_2n).

*Equality.* Let ‖P′‖² = C_n ‖P‖² with P ≠ 0. All the estimates in Section 2 must be equalities. If a_0 > 0, then the term a_0²μ_0 of ‖P‖² is lost, and C_n > 0. If a_j, a_k > 0 with j ≠ k and j, k ≥ 1, then jk < (j+k)²/4. So P = a x^m with a > 0 and m ≥ 1, and H_2m = C_n. By the strict inequality above, m = 1 or m = n.

## 5. The threshold (n ≥ 2)

Let q(α) = log(H_2n/H_2), u = b(α+1) and δ = b(2n − 2) > 0. Then

q(α) = 2 log n + [log Γ(u+c) − log Γ(u)] − [log Γ(u+δ+c) − log Γ(u+δ)], q′(α) = b [D(u) − D(u+δ)].

Every term c/((u+m)(u+c+m)) of D decreases in u. So q′ > 0, and q is strictly increasing. For α → −1 we have Γ(u) → ∞, while the other terms stay bounded, so q → −∞. For α → ∞ we use log Γ(x+c) − log Γ(x) = c log x + o(1). It gives q → 2 log n > 0. So q has exactly one zero α_n, with q < 0 before it and q > 0 after it. This holds for every s > 0. Together with Section 4 it proves Theorem 1. ∎

*Exact values.* For s = 1 and s = 2 one gets the values of the paper. For s = 2n − 2 we have δ = 1, and Γ(u+1) = uΓ(u) turns the equation into n²u = u + c. So α_n = 2/(n² − 1) − 1, for example α_3 = −3/4 for s = 4.

## 6. The formula fails for every s < 1

Now c > 2. By (3) it is enough to find α, m and n > m with H_2m > H_2 and H_2m > H_2n.

Take α = 2m. The arguments of the gamma functions in H_2 and in H_2m begin with u_1 = b(2m+1) and u_m = b(4m−1). As Γ(x+c)/Γ(x) divided by x^c tends to 1 for x → ∞,

H_2m/H_2 = m² · [Γ(u_1+c)/Γ(u_1)] / [Γ(u_m+c)/Γ(u_m)] is asymptotically equal to m² · 2^(−c).

This tends to infinity. So we can fix m, and with it α, such that H_2m > H_2. For this α and n → ∞, H_2n is asymptotically equal to n² (2bn)^(−c), which tends to 0 because c > 2. So H_2n < H_2m for some n > m. ∎

*An example.* For s = 1/2, α = 4, n = 3 the values H_2, H_4, H_6 are 1/17160, 1/14280, 1/15960. The other two are H_3 = 1/14560 and H_5 = 25/372096 = 1/14883.84. So the largest H_k is H_4, and C_3(4; 1/2) = 1/14280 by (2) and (3).

## 7. The best constant for every s > 0

For s < 1 the largest H_k can have an odd k, and then (2) and (3) leave a gap. A better estimate of the mixed terms closes it. In this section s > 0 is arbitrary.

For real k ≥ 2 let g(k) = log Γ(b(α+k−1)) − log Γ(b(α+k+1)). So H_k = (k²/4) e^(g(k)), and by (1) μ_{k−2}/μ_k = e^(g(k)) for integers k ≥ 2. With u = b(α+k−1) we get

g″(k) = b² (ψ′(u) − ψ′(u+c)) > 0,

because ψ′ is strictly decreasing, for every c > 0. So g is strictly convex, and 2g(j+k) ≤ g(2j) + g(2k) for all integers j, k ≥ 1, with equality only for j = k. Let M′ = max(H_2, H_4, …, H_2n). For 1 ≤ j, k ≤ n

jk μ_{j+k−2}/μ_{j+k} = jk e^(g(j+k)) ≤ √(j² e^(g(2j)) · k² e^(g(2k))) = √(H_2j H_2k) ≤ M′. (4)

We put this into the formulas for ‖P′‖² and ‖P‖² in Section 2, as for (2), and get ‖P′‖² ≤ M′ ‖P‖². So C_n ≤ M′, and (3) gives C_n ≥ M′. This proves Theorem 3. ∎

*Equality.* As in Section 4: ‖P′‖² = C_n ‖P‖² holds, among the polynomials P ≠ 0 of degree at most n with nonnegative coefficients, exactly for the positive multiples of those x^m with H_2m = C_n.

*An example with an odd k.* For s = 1/2, α = 3, n = 2 the values H_2, H_3, H_4 are 1/7920, 3/22880 and 1/8190. The largest one is H_3, but the best constant is H_2 = 1/7920.
