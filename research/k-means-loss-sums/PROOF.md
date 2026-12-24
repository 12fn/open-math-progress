# The k-variance of a sum: proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the definitions and simple facts, Section 2 the example with three values, Section 3 a lower bound that is always true, Section 4 the failure for every k near the normal law, Section 5 the best constant, and Section 6 the cases where the inequality holds. The program [check.py](check.py) tests the statements.

## 1. Definitions and simple facts

Let X be a random variable with E X² < ∞, and k ≥ 1. The *k-variance* is

D_k(X) = min over all points a_1, …, a_k of E min_i (X − a_i)².

It is well known that the minimum exists. For k = 1 it is the variance. We also use the definition in dimension d, with the squared length in place of the square.

**The conjecture of Pärna and Lember:** D_k(X + Y) ≥ D_k(X) + D_k(Y) for independent X and Y.

(a) D_k(X + c) = D_k(X) and D_k(tX) = t² D_k(X). D_k(X) ≤ Var X.

(b) For independent X and Y, D_k(X + Y) ≥ max(D_k(X), D_k(Y)). *Proof.* For a fixed value y of Y, E min_i (X + y − a_i)² ≥ D_k(X). Average over y, and exchange X and Y. ∎

(c) For a best choice of points let q(X) be the point next to X, with ties broken in a fixed way. Then each point is the mean of the values that it serves: E[X | q(X)] = q(X). Otherwise, moving the point would lower the loss.

(d) In dimension 1, each best point serves an interval. So for a law on finitely many values, D_k is found by going through all ways to cut the ordered values into k blocks. A block with total weight P and mean m has the loss Σ p(x)(x − m)².

## 2. Three values are enough

**Theorem 1.** Let X and Y be independent, both with the values −1, 0, 1 and the chances 1/6, 4/6, 1/6. Then D_2(X) + D_2(Y) = 4/15 and D_2(X + Y) = 62/243 < 4/15.

*Proof.* For X there are two cuts, and they are mirror images. Take {−1, 0} and {1}. The first block has the weights 1/6 and 4/6 at distance 1. Its loss is (1/6)(4/6)/(5/6) = 2/15. So D_2(X) = 2/15.

X + Y has the values −2, −1, 0, 1, 2 with the weights 1, 8, 18, 8, 1, divided by 36. Cut it into {−2, −1, 0} and {1, 2}. For the first block (with whole weights) the sum of x² is 4 + 8 = 12, the sum of x is −10, and the total weight is 27. The loss is 12 − 100/27 = 224/27. The second block has the loss 1 · 8/9 = 8/9. Together this is 248/27, and divided by 36 it is 62/243. So D_2(X + Y) ≤ 62/243. This is enough for the inequality, and the other cuts are not better: the cut next to −2 leaves the block −1, 0, 1, 2 with the loss 20 − 4/35 > 248/27, and the rest follows by symmetry. So 62/243 is the exact value. ∎

The program confirms 62/243. It goes through all cuts.

**Examples for k = 3, 4, 5.** Again X and Y have the same symmetric law on whole numbers. The weights at 0, 1, 2, … are listed, and the same weights stand at −1, −2, ….

| k | weights at 0, 1, 2, … | total | D_k(X) + D_k(Y) | D_k(X + Y) | ratio |
|---|---|---|---|---|---|
| 2 | 4, 1 | 6 | 4/15 | 62/243 | 0.957 |
| 3 | 3, 2, 0, 1 | 9 | 116/135 | 1252/1539 | 0.947 |
| 3 | 4, 4, 1, 0, 1 | 16 | 17/12 | 575/496 | 0.818 |
| 4 | 9, 4, 1, 1 | 21 | 14/39 | 40320169/114866780 | 0.978 |
| 5 | 6, 8, 6, 0, 1 | 36 | 8/21 | 267160262/727407135 | 0.964 |

These values were computed with exact fractions, by going through all cuts with a recursion.

## 3. A lower bound that is always true

**Theorem 2.** Let X and Y be independent with finite variances, not both constant, and k ≥ 1. Put V = Var X + Var Y and κ = (D_k(X) + D_k(Y))/V. Then 0 ≤ κ ≤ 1 and

D_k(X + Y) ≥ (D_k(X) + D_k(Y)) / (1 + √(1 − κ)).

So the factor lies between 1/2 (κ near 0) and 1 (κ = 1). For k = 1 we have κ = 1, and the bound is an equality.

*Proof.* We may assume E X = E Y = 0. Let Z = X + Y, let q be the best choice for Z as in (c), R = Z − q(Z) and D = D_k(Z) = E R². By (c), E[R | q(Z)] = 0, so E R = 0 and E[R q(Z)] = 0. Therefore

D = E[R(Z − q(Z))] = E[R Z] = E[R X] + E[R Y]. (1)

Let u(y) = E[R | Y = y]. For a fixed y, R − u(y) = X − (q(X + y) − y + u(y)). The bracket has at most k values. So E[(R − u(y))² | Y = y] ≥ D_k(X), and E[R² | Y = y] ≥ D_k(X) + u(y)². Averaging over y gives E u(Y)² ≤ D − D_k(X). So

E[R Y] = E[u(Y) Y] ≤ √(Var Y · (D − D_k(X))). (2)

In the same way E[R X] ≤ √(Var X · (D − D_k(Y))). With (1) and the Cauchy–Schwarz inequality,

D² ≤ V · (2D − D_k(X) − D_k(Y)). (3)

If D_k(X) + D_k(Y) = S > 0, write D = rS. As S = κV, (3) says κr² − 2r + 1 ≤ 0. So r ≥ (1 − √(1 − κ))/κ = 1/(1 + √(1 − κ)). If S = 0 there is nothing to prove. ∎

The same proof works in every dimension d, with V the sum of the variances of all components.

## 4. It fails for every k ≥ 2, also for smooth laws

**Theorem 3.** Let k ≥ 2 and d ≥ 1. Let X be a standard normal vector in dimension d. There are vectors Y, independent of X, with a density that is a mixture of two centred normal densities, such that D_k(X + εY) < D_k(X) + D_k(εY) for all small ε > 0. For d = 1, every Y = √W · N will do, where N is standard normal, W > 0 is independent of N and not constant, and E W² < ∞.

For example, Y can have the Laplace law with density e^(−|y|)/2: here W is an exponential variable with mean 2.

*Proof.* Write N for a standard normal vector and c = D_k(N). For points a = (a_1, …, a_k) and v > 0 let F_a(v) = E min_i |√v N − a_i|². By (a), F_a(v) ≥ c v, with equality if and only if a is a best choice for √v N.

*Step 1: for a suitable W, D_k(Y) > c E W.* Let a be a best choice for Y = √W N. Then D_k(Y) = E F_a(W) ≥ c E W. Equality needs F_a(W) = c W with probability one.

- *Dimension 1.* Suppose that the points a are a best choice for √v N and also for √v′ N, with v < v′. The points are all different, since a further point always lowers the loss of a law with positive density. Let b be the middle between the two largest points. The largest point serves [b, ∞). So by (c) it is the mean of √v N under the condition √v N > b, and the same holds for v′. Put h(x) = E[N | N > x] and g(s) = s h(b/s). Then g(√v) = g(√v′). But g is strictly increasing. To see this, let φ be the normal density and Φ its distribution function. Then h = φ/(1 − Φ), h′ = h(h − x), and the variance of N under the condition N > x is 1 + xh − h² = 1 − h(h − x). It is positive, so h(h − x) < 1. Also h > 0 and h > x. With x = b/s we get g′(s) = h − x h′. For x ≤ 0 this is at least h > 0. For x > 0 it is h(1 − x(h − x)) > h(1 − h(h − x)) > 0. So no points are best for two different values of v. As W is not constant, F_a(W) = c W cannot hold with probability one. (It is also known that the normal law has exactly one best choice of k points, see Fleischer 1964 and Trushkin 1982. We do not need this.)
- *Any dimension, without uniqueness.* The best choices a for N form a bounded set: let max |a_i| ≤ A for all of them. (Suppose that a sequence of best choices is unbounded. For a subsequence some points converge, at most k − 1 of them, and the others tend to infinity. If no point converged, the loss would tend to infinity. By Fatou's lemma, c would be at least the loss of the limit points, which is at least D_{k−1}(N). But D_{k−1}(N) > D_k(N), since a further point always lowers the loss of a law with positive density.) If a is a best choice for √v N, then by (c), E |q(√v N)|² = E |√v N|² − c v = v(d − c), so max |a_i| ≥ √(v(d − c)), and d − c > 0. For v > A²/(d − c) no choice is best for both N and √v N. So let W take the values 1 and v, each with chance 1/2.

*Step 2: normal mixtures of nearly equal size.* Let a be a best choice for N. The function F_a is smooth for v > 0, as v enters through the normal density. F_a(v) − c v ≥ 0 with equality at v = 1, so F_a(1) = c and F_a'(1) = c. As F_a(v) grows at most linearly, there is a constant B with

F_a(v) ≤ c v + B(v − 1)² for all v ≥ 1/2. (4)

Let μ = E W and v_0 = 1 + ε²μ, with ε so small that v_0 ≤ 2. Given W = w, the law of X + εY is that of √(1 + ε²w) N. Use the points √v_0 a for X + εY. By scaling, their loss for √(1 + ε²w) N is v_0 F_a((1 + ε²w)/v_0). The argument of F_a is at least 1/2, and its mean over W is 1. So by (4)

D_k(X + εY) ≤ v_0 (c + B ε⁴ Var(W)/v_0²) ≤ c + c ε²μ + B ε⁴ Var W.

On the other side D_k(X) + D_k(εY) = c + ε² D_k(Y). The difference is

D_k(X) + D_k(εY) − D_k(X + εY) ≥ ε²(D_k(Y) − c μ) − B ε⁴ Var W,

and this is positive for small ε by Step 1. ∎

**Example.** For k = 2, X standard normal and Y Laplace with density e^(−|y|/s)/(2s), s = 3/4: D_2(X) = 1 − 2/π and D_2(Y) = s².

For both laws the best cut is at 0. *Proof.* Take a law with mean 0 and a cut at t ≥ 0. Let p be the chance of values above t, and let M be the integral of x over this part of the law. Then the loss is the variance minus M²/(p(1 − p)). For the normal law M = φ(t). The square [−t, t]² lies in the disc of radius √2 t, so (1 − 2p)² ≤ 1 − e^(−t²), that is 4p(1 − p) ≥ e^(−t²). So M²/(p(1 − p)) ≤ 4φ(t)² e^(t²) = 2/π, with equality for t = 0. For the Laplace law with s = 1 we have p = e^(−t)/2 and M = (1 + t)p. So M²/(p(1 − p)) = (1 + t)²/(2e^t − 1) ≤ 1, because e^t ≥ 1 + t + t²/2, with equality for t = 0. The variance is 2, and the loss is 1. ∎

With the points ±E|X + Y| the loss of X + Y is 1 + 2s² − (E|X + Y|)², where

E|X + Y| = √(2/π) + 2s e^{1/(2s²)} Φ(−1/s).

This gives D_2(X + Y) ≤ 0.8466, while D_2(X) + D_2(Y) = 0.9259.

## 5. The best constant

Let C_k be the largest number such that D_k(X + Y) ≥ C_k (D_k(X) + D_k(Y)) for all independent X and Y with finite variances.

**Theorem 4.** 1/2 ≤ C_{k+1} ≤ C_k for all k ≥ 1, C_1 = 1, C_2 < 0.81, and C_k < 0.777 for all k ≥ 3.

*Proof.* C_k ≥ 1/2 follows from (b) or Theorem 2. C_1 = 1 is the addition of variances. The two numbers come from these symmetric laws. The value −t has the same weight as t.

| k | law | weights | total |
|---|---|---|---|
| 2 | X | 3 at ±3, 5 at ±15, 1 at ±71 | 18 |
| 2 | Y | 3 at 0, 3 at ±7, 7 at ±39 | 23 |
| 3 | X and Y | 28 at ±14, 11 at ±28, 13 at ±48, 7 at ±123 | 118 |

For k = 2, D_2(X) = 31712/81, D_2(Y) = 100527/368 and D_2(X + Y) = 23068076/42849. The ratio is 0.80995. For k = 3, D_3(X) = 30450228/45253 and D_3(X + Y) = 10223927656/9778129. The ratio is 0.77694. The program [check.py](check.py), Section 3, confirms this with exact fractions, by going through all cuts. It remains to show C_{k+1} ≤ C_k.

By the triangle inequality in L², |√D_k(X) − √D_k(X')| ≤ (E(X − X')²)^{1/2}. So laws with finitely many values are enough for C_k. Let X and Y be such, with D_k(X) + D_k(Y) > 0. For small δ > 0 let X' be X with chance 1 − δ and the far point M = δ^(−3/4) with chance δ. Define Y' in the same way, with the same M. Then δM² → ∞ and δ²M² → 0 for δ → 0.

*D_{k+1}(X') ≥ (1 − δ) D_k(X) for small δ.* With M as one of the points, the loss is at most D_k(X). So a best choice has a point within distance (D_k(X)/δ)^{1/2} of M, and this distance is small compared with M. If this point served a value of X, the loss would be at least a constant times M², a contradiction for small δ. So the values of X are served by at most k other points.

*D_{k+1}(X' + Y') ≤ D_k(X + Y) + o(1).* Take the best k points for X + Y and the point M. With chance (1 − δ)² no variable is at the far point, and the loss is D_k(X + Y) on average. With chance at most 2δ exactly one is there, and the point M gives a loss of at most E X² + E Y². With chance δ² the sum is 2M, and the loss is at most δ²M² → 0 on average.

So the ratio for X' and Y' and k + 1 has an upper limit of at most the ratio for X, Y and k. ∎

**Corollary.** Theorem 1 and this step give, for every k ≥ 2, an example with finitely many values, where X and Y have the same law.

**Remark (many points).** For a density f with a finite moment of some order above 2 and k → ∞, k² D_k(X) tends to (1/12)(∫ f^{1/3})³ (Panter and Dite 1951; Zador 1982). The cube is the entropy power of Rényi of order 1/3. So the conjecture for large k is close to an entropy power inequality of this order. It is known that inequalities of this type fail in general for orders below 1 (Li, Marsiglietti and Melbourne 2019). We have not used this.

## 6. Cases where the inequality holds

1. k = 1: equality.
2. X and Y both normal, in dimension 1: X + Y is normal, so all three k-variances are the same multiple of the variance, and there is equality.
3. X or Y has at most k values: then its k-variance is 0, and (b) gives the inequality.
4. The inequality always holds up to a factor of 2, and up to the better factor of Theorem 2.

It is not enough that both laws are symmetric and log-concave: the law 1/6, 4/6, 1/6 has these properties on the whole numbers, and so have the normal and the Laplace density.

## References

- P. E. Fleischer, Sufficient conditions for achieving minimum distortion in a quantizer, IEEE International Convention Record, 1964.
- J. Li, A. Marsiglietti, J. Melbourne, [arXiv:1901.10616](https://arxiv.org/abs/1901.10616), 2019.
- P. F. Panter, W. Dite, Quantization distortion in pulse-count modulation with nonuniform spacing of levels, Proceedings of the IRE 39, 1951.
- A. V. Trushkin, Sufficient conditions for uniqueness of a locally optimal quantizer for a class of convex error weighting functions, IEEE Transactions on Information Theory 28, 1982, 187–198.
- P. L. Zador, Asymptotic quantization error of continuous signals and the quantization dimension, IEEE Transactions on Information Theory 28, 1982, 139–149.
