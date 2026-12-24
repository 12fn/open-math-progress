# Power sums and the geometric mean: the complete proof

This page belongs to [README.md](README.md). Section 1 translates the question. Sections 2 to 5 prove the two inequalities. Section 6 shows that nothing holds in between. Section 7 is the case n = 2. Section 8 explains the condition n^(p−1) ≥ p and the limits p → 0 and p → 1.

**Setting.** n ≥ 2, t₁, …, t_n > 0, and p is real with p ≠ 0 and p ≠ 1. Put

- S = Σ t_i and G = (t₁⋯t_n)^(1/n);
- Q = (S^p − Σ t_i^p)/(n^p − n) and H_p = Q^(1/p);
- **T = S^p − Σ t_i^p − (n^p − n)G^p.**

If all t_i are equal to c, then G = H_p = c and T = 0.

**Theorem.** Let n ≥ 3.

- (a) G ≤ H_p for all t if and only if p ≥ n/(n − 1).
- (b) G ≥ H_p for all t if and only if p < 0.
- (c) For 0 < p < n/(n − 1), p ≠ 1, there are t with G > H_p and t with G < H_p.
- In (a) and (b) there is equality only if all t_i are equal.

## 1. From H_p to T

We have t_i < S. So S^p = Σ t_i·S^(p−1) is larger than Σ t_i^p for p > 1 and smaller for p < 1. In the same way n^p − n is positive for p > 1 and negative for p < 1. So Q > 0, and H_p is well defined. Also Q − G^p = T/(n^p − n). The map x ↦ x^(1/p) rises for p > 0 and falls for p < 0. Hence:

| p | G < H_p means | G > H_p means |
|---|---|---|
| p > 1 | T > 0 | T < 0 |
| 0 < p < 1 | T < 0 | T > 0 |
| p < 0 | T > 0 | T < 0 |

For p < 0 two signs change, and they cancel. So we have to show, for t not constant: **T > 0 if p ≥ n/(n − 1), and T < 0 if p < 0.**

## 2. Two different values are enough

Let p > 1 or p < 0, and let t be not constant. Look at all positive points with the same sum S and the same product as t. This set is compact: every coordinate is less than S, so by the product no coordinate can be close to 0. On this set S and G are constant. Let t* be a point where Σ t_i^p is largest if p > 1, and smallest if p < 0. Then

T(t*) ≤ T(t) for p > 1, and T(t*) ≥ T(t) for p < 0.

So it is enough to prove the claim for t*. The point t* is not constant, because S > nG by the inequality of the means.

By Lagrange's rule for the two side conditions Σ t_i = S and Σ log t_i = n·log G there are A, B, C, not all 0, with A·t_i^p + B·t_i + C = 0 for every coordinate t_i of t*. (The factor p is absorbed in A.) With t_i = e^(s_i) this reads A·e^(p·s) + B·e^s + C = 0. Such a function of s has at most two real zeros, unless A = B = C = 0. Indeed, with three zeros its derivative pA·e^(ps) + B·e^s would have two zeros by Rolle's theorem. Then pA·e^((p−1)s) = −B at two different places s. This forces A = 0, then B = 0, then C = 0.

So t* has exactly two different values: a value α, n − j times, and a larger value αx with x > 1, j times, where 1 ≤ j ≤ n − 1. (This is known, even with j = 1: see V. Cirtoaje in the section "Prior work" of [README.md](README.md). We do not need j = 1.) Then T(t*) = α^p·Ψ(x) with

Ψ(x) = (n − j + jx)^p − (n − j) − j·x^p − (n^p − n)x^(pj/n).

## 3. One variable

Ψ(1) = 0. Put k = p − 1 and y = 1/x. A short computation gives

Ψ′(x) = p·j·x^k·[ (j + (n − j)y)^k − 1 − (n^k − 1)·y^(p(n−j)/n) ]. (1)

(Use n^p − n = n(n^k − 1) and pj/n − 1 = k − p(n − j)/n.) We show that the bracket is positive for 0 < y < 1:

**(n^k − 1)·y^(p(n−j)/n) < (j + (n − j)y)^k − 1.** (2)

Then Ψ′ has the sign of p. So Ψ(x) > 0 for p ≥ n/(n − 1), and Ψ(x) < 0 for p < 0, for all x > 1. This proves the claim of section 1.

## 4. Proof of (2) for p < 0

Here k < −1. So n^k − 1 < 0. The exponent p(n − j)/n is negative, so y^(p(n−j)/n) > 1. The left side is less than n^k − 1. And j + (n − j)y < n, so the right side is more than n^k − 1. ∎

## 5. Proof of (2) for p ≥ n/(n − 1), n ≥ 3

Here k > 0.

**It is enough to take j = 1.** Let θ = (n − j)/(n − 1), so 0 < θ ≤ 1, and Y = y^θ. By Bernoulli's inequality Y ≤ 1 + θ(y − 1). So

1 + (n − 1)Y ≤ 1 + (n − 1) + (n − j)(y − 1) = j + (n − j)y.

Hence (2) for j = 1 and Y gives (2) for j and y, because Y^(p(n−1)/n) = y^(p(n−j)/n).

**The case j = 1.** Let e = p(n − 1)/n. Then e ≥ 1. This is the only place where the bound n/(n − 1) is used. We have to show

(n^k − 1)y^e < (1 + (n − 1)y)^k − 1 for 0 < y < 1. (3)

- *p < 2.* Then 0 < k < 1. The function u^k is strictly concave, and 1 + (n − 1)y = (1 − y)·1 + y·n. So (1 + (n − 1)y)^k > 1 + y(n^k − 1). And y ≥ y^e.
- *p = 2.* Then k = 1, and (3) says y^e < y. This is true because e = 2(n − 1)/n > 1 for n ≥ 3.
- *p > 2.* Then k > 1. Let g(y) = ((1 + (n − 1)y)^k − 1)·y^(−e). We show that g falls on (0, 1]. Then g(y) > g(1) = n^k − 1, which is (3). Let v = 1 + (n − 1)y, so 1 < v < n for 0 < y < 1. Then
 y^(e+1)·g′(y) = k(v − 1)v^(k−1) − e(v^k − 1).
 With u = 1/v this is −v^k·[ e(1 − u^k) − k(1 − u) ], where 1/n < u < 1. Since u^k is convex, u^k is below the chord between 1/n and 1. This means 1 − u^k ≥ (1 − n^(−k))·(1 − u)·n/(n − 1). As e·n/(n − 1) = p = k + 1, we get
 e(1 − u^k) ≥ (k + 1)(1 − n^(−k))(1 − u) > k(1 − u).
 The last step is n^k > k + 1. It is true because n^k ≥ 3^k ≥ 1 + 2k by Bernoulli. So g′ < 0. ∎

The condition n^k ≥ k + 1 is the condition n^(p−1) ≥ p of the paper. So it plays a part in the proof, but e ≥ 1 is a second condition. For n ≥ 3 the second one is the stronger one for p > 1.

## 6. Between 0 and n/(n − 1)

Let 0 < p < n/(n − 1), p ≠ 1, n ≥ 3, and let ε > 0 be small.

**t = (1, ε, …, ε) has G > H_p.** Here e = p(n − 1)/n < 1, G^p = ε^e, and

T = (1 + (n − 1)ε)^p − 1 − (n − 1)ε^p − (n^p − n)ε^e.

- *p > 1.* The first two terms together are less than a constant times ε, and ε/ε^e → 0. So T < 0 for small ε.
- *p < 1.* The first two terms together are positive. So T ≥ (n − n^p)ε^e − (n − 1)ε^p. Here p − e = p/n > 0, so ε^p/ε^e → 0. So T > 0 for small ε.

By the table in section 1, G > H_p in both cases.

**t = (1, 1, ε, …, ε) has G < H_p.** For ε → 0 we have G → 0 and T → 2^p − 2. This is positive for p > 1 and negative for p < 1. By the table, G < H_p for small ε. (This needs n ≥ 3 and works for every p > 0.) ∎

Together with sections 2 to 5 this proves the theorem: for p < 0 a nonconstant t has G > H_p, so (23) of the paper fails there too.

**Numbers for n = 3.** For p = 5/4 and t = (1, 0.01, 0.01): G = 0.0464 and H_p = 0.0433. For p = 1/2 and t = (1, 1, 0.0001): G = 0.0464 and H_p = 0.2208. For p = −1 and t = (1, 1, 2): Q = (1/4 − 5/2)/(1/3 − 3) = 27/32, so H_p = 32/27 = 1.185…, and G = 2^(1/3) = 1.259….

## 7. The case n = 2

This case is due to the authors of the paper: G ≥ H_p for p ≤ 2 and G ≤ H_p for p ≥ 2, with the limits at p = 0 and p = 1. For p = 2 both are equal, since (t₁ + t₂)² − t₁² − t₂² = 2t₁t₂. Here is a proof in the notation of this page.

Now n/(n − 1) = 2 and j = 1, so t has two values from the start. For p > 2 and for p < 0 sections 3 to 5 work without change. (For p > 2 one needs 2^k > k + 1 for k > 1.) Let 0 < p < 2, p ≠ 1, so −1 < k < 1, k ≠ 0, and e = (k + 1)/2. Let g(y) = ((1 + y)^k − 1)y^(−e) and s = y/(1 + y). So 0 < s < 1/2 for 0 < y < 1. The derivative g′(y) is a positive number times

δ(s) = ks − e(1 − (1 − s)^k).

- *1 < p < 2.* 1 − (1 − s)^k is convex in s and 0 at s = 0. So it is at most 2s(1 − 2^(−k)). Then δ ≥ s(k − (k + 1)(1 − 2^(−k))) = s((k + 1)2^(−k) − 1) > 0, because 2^k < k + 1 for 0 < k < 1. So g rises, g(y) < g(1) = 2^k − 1, and the bracket in (1) is negative. So T < 0, and G > H_p.
- *0 < p < 1.* (1 − s)^k − 1 is convex in s and 0 at s = 0. So it is at most 2s(2^(−k) − 1). Then δ ≤ s(k + (k + 1)(2^(−k) − 1)) = s((k + 1)2^(−k) − 1) < 0, because 2^k > k + 1 for −1 < k < 0. So g falls, g(y) > g(1) = 2^k − 1, and the bracket in (1) is positive. So T > 0, and G > H_p. ∎

## 8. Remarks

**What n^(p−1) ≥ p means.** Let the t_i be nearly equal, t_i = e^(s_i) with small s_i and Σ s_i = 0. Then G = 1, and up to terms of third order

T = (p/2)·(n^(p−1) − p)·Σ s_i².

So near equal t_i the inequality (23) or its reverse, as printed for p > 0, holds exactly if n^(p−1) ≥ p (apart from the case of equality). This is the condition in the paper. It is right near equal t_i. But for 0 < p < p₀ and for 1 < p < n/(n − 1) the inequality breaks down far away from equal t_i, near the border.

**The limits.** For p → 0 the mean H_p tends to H₀ = (nGⁿ/S)^(1/(n−1)). Since S ≥ nG, we have H₀ ≤ G. So with this limit (b) holds for p ≤ 0. For p → 1 it tends to H₁ = (S·log S − Σ t_i·log t_i)/(n·log n). For n ≥ 3 neither inequality holds for all t at p = 1. For t = (1, ε, …, ε), H₁ is of the order ε·log(1/ε), and G = ε^((n−1)/n) is larger. For t = (1, 1, ε, …, ε), H₁ tends to 2·log 2/(n·log n), and G tends to 0.
