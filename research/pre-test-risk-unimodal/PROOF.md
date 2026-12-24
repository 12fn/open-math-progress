# The risk after a preliminary test has one peak: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statement, Section 2 writes the risk as a Poisson average, Section 3 shows that the averaged numbers rise and then fall, Section 4 finishes the proof, and Section 5 has remarks. The program [check.py](check.py) tests the formulas.

## 1. The statement

Fix an integer l ≥ 1 and a number α > 0. Let U be a standard normal variable, let W have the chi-square law with l − 1 degrees of freedom (W = 0 if l = 1), and let νV have the chi-square law with ν degrees of freedom, all independent. For ν = ∞ put V = 1. For λ ≥ 0 let

h(λ) = (1/l) · E[(λ² − U² − W) · 1{(U + λ)² + W ≤ αlV}]. (1)

This is the function h(λ, α; l, ν) in formula (3.8) of the paper by Venter and Steel.

**Theorem.** Let l ≥ 1, 0 < α < ∞ and 0 < ν ≤ ∞ (ν need not be an integer). There is a number λ\* > 0 such that h is strictly increasing on [0, λ\*] and strictly decreasing on [λ\*, ∞). Moreover h(0) < 0, h(λ) → 0 for λ → ∞, and so h(λ) > 0 for all λ ≥ λ\*.

So h has its smallest value only at λ = 0 and its largest value only at λ\*, and the largest value is positive.

**Notation.** s = l/2, θ = λ²/2, γ = αl. The rising product is (z)_j = z(z + 1)…(z + j − 1), with (z)_0 = 1. If ν < ∞, put b = ν/2 > 0 and y = γ/(γ + ν), so 0 < y < 1. If ν = ∞, put x = γ/2.

## 2. The risk as a Poisson average

Let Z be a standard normal vector in dimension l, let e be a unit vector, and X = Z + λe. Taking U as the part of Z along e, we get h(λ) = (1/l) E[(λ² − |Z|²) · 1{|X|² ≤ γV}]. Let X_1 be the part of X along e. As |Z|² = |X|² − 2λX_1 + λ²,

l·h(λ) = E[(2λX_1 − |X|²) · 1{|X|² ≤ γV}]. (2)

Write p_k = e^(−θ) θᵏ/k! for the Poisson probabilities, and for whole numbers k ≥ −1

a_k = P(χ²_{l+2k+2} ≤ γV),

where the chi-square variable is independent of V. (For k = −1 the number of degrees of freedom is l ≥ 1.)

**Lemma 1.** l·h(λ) = Σ_{k≥0} p_k c_k with c_k = 4k a_{k−1} − (l + 2k) a_k.

*Proof.* Fix the value of V first and write g(r) = 1{r ≤ γV}. It is well known that |X|² has a Poisson mixture of chi-square laws: E g(|X|²) = Σ p_k g_k, where g_k = E g(χ²_{l+2k}).

*The part |X|².* For a chi-square variable with n degrees of freedom, E[χ²_n g(χ²_n)] = n E g(χ²_{n+2}), because r times the density with n is n times the density with n + 2. So E[|X|² g(|X|²)] = Σ p_k (l + 2k) g_{k+1}.

*The part X_1.* The density of X is a constant times exp(−|x − λe|²/2). Its derivative in λ is (x_1 − λ) times the density. So E[(X_1 − λ) g(|X|²)] is the derivative of Σ p_k g_k in λ. As dθ/dλ = λ and dp_k/dθ = p_{k−1} − p_k, this is λ Σ p_k (g_{k+1} − g_k). Add λ Σ p_k g_k. The result is E[X_1 g(|X|²)] = λ Σ p_k g_{k+1}.

By (2), and as 2λ² = 4θ, we get l·h = 4θ Σ p_k g_{k+1} − Σ p_k (l + 2k) g_{k+1}. Now θ p_k = (k + 1) p_{k+1}, so the first sum is 4 Σ k p_k g_k. Averaging over V turns g_{k+1} into a_k. ∎

**Lemma 2.** Let Δ_k = c_{k+1} − c_k and d_k = a_{k−1} − a_k for k ≥ 0. Then d_k > 0, and with m = s + k + 1

Δ_k = 2a_k − 4k d_k + 2m d_{k+1}. (3)

*Proof.* Δ_k = 4(k + 1)a_k − 4k a_{k−1} + (l + 2k) a_k − (l + 2k + 2) a_{k+1} = 4a_k − 4k d_k + (l + 2k + 2)(a_k − a_{k+1}) − 2a_k. Here l + 2k + 2 = 2m. That d_k > 0 follows from (4) or (5) below. ∎

**The numbers d_k.** For r > 0 and t ≥ 0, one integration by parts gives P(χ²_{2r} ≤ 2t) − P(χ²_{2r+2} ≤ 2t) = tʳ e^(−t)/Γ(r + 1). Use this with r = s + k and 2t = γV.

If ν = ∞, then t = x and

d_k = x^{s+k} e^(−x)/Γ(s + k + 1). (4)

If ν < ∞, then t = (γ/ν)G, where G = νV/2 has the gamma law with parameter b. With ρ = γ/ν, E[(ρG)ʳ e^(−ρG)] = ρʳ Γ(r + b)/(Γ(b)(1 + ρ)^{r+b}). As y = ρ/(1 + ρ),

d_k = y^{s+k} (1 − y)ᵇ Γ(s + k + b)/(Γ(b) Γ(s + k + 1)). (5)

## 3. The numbers c_k rise and then fall

**Proposition.** There is a whole number K ≥ 1 such that Δ_k > 0 for k < K − 1, Δ_{K−1} ≥ 0, and Δ_k < 0 for k ≥ K.

*Proof.* Divide (3) by 2m d_{k+1} > 0:

Δ_k/(2m d_{k+1}) = L_k − R_k, with L_k = a_k/(m d_{k+1}) and R_k = 2k d_k/(m d_{k+1}) − 1. (6)

**We show that L_k is strictly decreasing and R_k is strictly increasing in k.**

*R_k.* By (4) and (5), d_k/d_{k+1} = m/x if ν = ∞, and d_k/d_{k+1} = m/(y(m − 1 + b)) if ν < ∞. So

R_k = 2k/x − 1, or R_k = (2/y) · k/(k + s + b) − 1.

Both increase strictly, since s + b > 0.

*L_k.* As a_k → 0, we have a_k = d_{k+1} + d_{k+2} + …. With (4) and (5) this gives

L_k = Σ_{j≥0} xʲ/(m)_{j+1}, or L_k = Σ_{j≥0} yʲ (m + b)_j/(m)_{j+1}. (7)

In the first sum every term decreases strictly when m grows. In the second sum the logarithm of the term number j has the derivative in m

Σ_{i=0}^{j−1} 1/(m + b + i) − Σ_{i=0}^{j} 1/(m + i) ≤ −1/(m + j) < 0,

since b > 0. So again every term decreases strictly.

*The ends.* For k = 0 we have R_0 = −1 and L_0 > 0, so Δ_0 > 0. For k → ∞, L_k → 0: each term in (7) tends to 0, and it is at most the term for k = 0, and those have a finite sum. But R_k tends to ∞, or to 2/y − 1 > 1. So L_k − R_k is strictly decreasing, positive for k = 0 and negative for large k. Let K be the first k with Δ_k < 0. ∎

The case distinction ν = 1, ν ≥ 2, ν = ∞ is not needed: only b > 0 is used.

## 4. The end of the proof

The numbers c_k grow at most like a constant times k + 1. So the series in Lemma 1 can be differentiated term by term. As dp_k/dθ = p_{k−1} − p_k,

l · dh/dθ = Σ_{k≥0} p_k Δ_k = e^(−θ) θ^{K−1} Q(θ), where Q(θ) = Σ_{k≥0} Δ_k θ^{k−K+1}/k! for θ > 0.

In Q the terms with k < K − 1 have positive numbers Δ_k and negative powers of θ, so they decrease strictly. The term with k = K − 1 is constant. The terms with k ≥ K have negative Δ_k and positive powers, so they also decrease strictly. So Q is strictly decreasing. For θ → ∞ it tends to −∞. For small θ > 0 it is positive: if K > 1, it tends to +∞, and if K = 1, it tends to Δ_0 > 0. So Q has exactly one zero θ\*, with + before it and − after it. The same holds for dh/dθ on θ > 0. As θ = λ²/2 is strictly increasing in λ ≥ 0, the first claim of the theorem follows with λ\* = √(2θ\*).

By Lemma 1, h(0) = c_0/l = −a_0 < 0. For λ → ∞ put M = |Z|. If |X|² ≤ γV, then M ≥ λ/2 or γV ≥ λ²/4. So l·|h(λ)| is at most E[(λ² + M²)(1{M ≥ λ/2} + 1{γV ≥ λ²/4})], and this tends to 0, because M and V have all moments. As h is strictly decreasing on [λ\*, ∞) with limit 0, it is positive there. ∎

## 5. Remarks

1. **What is classical.** Lemma 1 is a form of the usual Poisson mixture for noncentral chi-square laws. The step from one sign change of the numbers Δ_k to one sign change of the average is a well-known property of the Poisson family (total positivity, S. Karlin). Section 4 has a direct proof.
2. **More general parameters.** The number l enters Section 3 only through s > 0, and ν only through b > 0.
3. **The law of V matters.** For other laws of V the statement can fail. Take l = 1 and let αV be 4 or 100, with the probabilities 0.98 and 0.02. Then h(0) = −0.744, h(2.4) = 1.558, h(4.4) = 0.462, h(8.8) = 1.358, and h tends to 0. So there are two peaks. These are values of the closed formula (3.10) of the paper, computed with floating-point numbers.
