# Symmetrized Chebyshev polynomials: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. The theorem is also proved in Lean 4, see [lean/](lean/). No human expert has read the proof. The program [check.py](check.py) tests the formulas below with exact numbers, for power series up to a fixed power of t.

## 1. The statement

T_n and U_n are the Chebyshev polynomials of the first and second kind. For k variables put

S = (x₁ + 1/x₁) + … + (x_k + 1/x_k), R_n = T_n(c S/(2k)), S_n = U_n(c S/(2k)).

These are Laurent polynomials. "All coefficients" means all coefficients of all monomials, for all n ≥ 0. The number c is real.

**Theorem.**

- (a) For k ≥ 1, all coefficients of all R_n are nonnegative if and only if c ≥ √k.
- (b) For k ≥ 2, all coefficients of all S_n are nonnegative if and only if c ≥ √(k/2).
- (c) For k = 1, all coefficients of all S_n are nonnegative if and only if c ≥ 1.

If c > 0 is below the bound in (a) or (b), already the constant coefficient of R_2 or S_2 is negative.

**Corollary.** Let A > 0 and ε < 1/2. Then for all large k the choice c = A k^ε gives a negative coefficient, for both kinds.

## 2. The conditions are necessary

*Second polynomial.* In S² the constant coefficient is 2k, because x_i · (1/x_i) appears twice for each i. So (c S/(2k))² has the constant coefficient c²/(2k). As T_2(z) = 2z² − 1 and U_2(z) = 4z² − 1, the constant coefficients are

R_2: c²/k − 1, S_2: 2c²/k − 1.

They are nonnegative only if c² ≥ k and c² ≥ k/2. The coefficient of x₁ in R_1 is c/(2k), and in S_1 it is c/k. So c ≥ 0. This gives the "only if" parts of (a) and (b). The corollary follows, because A²k^(2ε)/k tends to 0.

*Part (c).* Let 0 ≤ c < 1, k = 1. Put x₁ = 1. The sum of the coefficients of S_n is U_n(c) = sin((n+1)φ)/sin φ with c = cos φ and 0 < φ ≤ π/2. Let n + 1 be the smallest integer with (n+1)φ > π. Then (n+1)φ is at most π + φ < 2π, so the sum is negative.

## 3. Generating functions

From now on c > 0. We use power series in t whose coefficients are Laurent polynomials. Such a series is called *positive* if all its coefficients are nonnegative. Sums and products of positive series are positive. If A is positive and has no constant term in t, then 1/(1 − A) = 1 + A + A² + … is positive.

Let w = (k/c)². From Σ U_n(z) uⁿ = 1/(1 − 2zu + u²) and Σ_{n≥1} 2T_n(z) uⁿ = (2zu − 2u²)/(1 − 2zu + u²), with z = c S/(2k) and u = (k/c) t, we get

H := 1/(1 − S t + w t²) = Σ (k/c)ⁿ S_n tⁿ, N := (S t − 2w t²) H = Σ_{n≥1} 2 (k/c)ⁿ R_n tⁿ.

So we have to show:

- (a′) for w ≤ k the series N is positive (and H as well);
- (b′) for w ≤ 2k and k ≥ 2 the series H is positive;
- (c′) for w ≤ 1 and k = 1 the series H is positive.

**Lemma 1 (smaller w).** If H is positive for w, then also for every smaller w′. If H and N are positive for w, then also for w′.

*Proof.* Let d = w − w′ > 0. Then 1/H′ = 1/H − d t². So H′ = H G with G = 1/(1 − d t² H), and G is positive. Also N′ = (S t − 2w t² + 2d t²) H G = N G + 2d t² H′. ∎

**Lemma 2 (gluing).** Divide the variables into two groups with the sums S₁ and S₂. If H₁ is positive for (S₁, w₁) and H₂ for (S₂, w₂), then H is positive for (S₁ + S₂, w₁ + w₂). If N₁ and N₂ are positive too, then so is N.

*Proof.* We have 1/H = 1/H₁ + 1/H₂ − 1. Hence H = H₁ H₂ G with G = 1/(1 − (H₁ − 1)(H₂ − 1)). As H₁ − 1 and H₂ − 1 are positive without constant term in t, G is positive. Further N = (S₁t − 2w₁t²) H + (S₂t − 2w₂t²) H = N₁ H₂ G + N₂ H₁ G. ∎

This is the formula for free products of groups or monoids.

## 4. Proof of (a) and (c)

One variable x and w = 1: 1 − (x + 1/x) t + t² = (1 − xt)(1 − t/x). So H = 1/((1 − xt)(1 − t/x)) is positive, and

N = xt/(1 − xt) + (t/x)/(1 − t/x)

is positive. With Lemma 1 this proves (c′). Gluing k such pieces gives w = k, and with Lemma 1 we get (a′). ∎

## 5. Two variables, w = 4

**Lemma 3.** W = 1/(1 − s t + 4t²) with s = x + 1/x + y + 1/y is positive.

*Proof.* Write x = ab and y = b/a with new letters a, b. Then s = ab + b/a + a/b + 1/(ab). Take the matrices

P = diag(a, 1/a), Q = diag(b, 1/b), J = [[1, 1], [1, −1]].

The matrix M = P J Q J has the trace s and the determinant 1 · (−2) · 1 · (−2) = 4. So W = 1/det(1 − tM) = Σ tⁿ tr Symⁿ(M), where Symⁿ is the action on the homogeneous polynomials of degree n in two letters. In the basis of monomials Symⁿ(P) and Symⁿ(Q) are diagonal with the entries a^(n−2i) and b^(n−2j), and Symⁿ(J) has the entries K(i, j) = coefficient of zʲ in (1 − z)ⁱ(1 + z)^(n−i), for 0 ≤ i, j ≤ n. (These are Krawtchouk numbers.) Hence the coefficient of tⁿ in W is

Σ_{i,j} K(i, j) K(j, i) a^(n−2i) b^(n−2j) = Σ_{i,j} K(i, j) K(j, i) x^(n−i−j) y^(i−j).

Now Σ_{i,j} C(n, i) K(i, j) rⁱ zʲ = (1 + z + r(1 − z))ⁿ = (1 + r + z − rz)ⁿ does not change if r and z are exchanged. So C(n, i) K(i, j) = C(n, j) K(j, i), and

K(i, j) K(j, i) = K(i, j)² C(n, i)/C(n, j) ≥ 0. ∎

## 6. Three variables, w = 6

**Lemma 4.** H = 1/(1 − (s + z + 1/z) t + 6t²) is positive, where s and W are as in Lemma 3 and z is the third variable.

*Step 1: a series η in x and y only.* There is exactly one power series η in t with

η = 1 + s t η − 6t² η + t² η²: (1)

the coefficients follow one after the other. Dividing by η gives 1/η + t²η = 1 − s t + 6t². So

1 − (s + z + 1/z) t + 6t² = (1/η) (1 − z t η)(1 − t η/z), H = η / ((1 − z t η)(1 − t η/z)).

If η were positive, we would be done. But its coefficient at t² is s² − 5, with the constant coefficient −1. We show that this is the only negative coefficient, and that it does no harm.

*Step 2: what we know about W.* From W(1 − s t + 4t²) = 1 we get

(s t − t²) W = K with K = W − 1 + 3t² W, (2)

and W = 1 + s t + (s² − 4)t² + (s³ − 8s)t³ + (s⁴ − 12s² + 16)t⁴ + …. The following are positive:

- s² − 4, s³ − 9s and s⁴ − 10s² + 4. With p_m = xᵐ + x⁻ᵐ and q_m = yᵐ + y⁻ᵐ they are p₂ + q₂ + 2p₁q₁, p₃ + q₃ + 3p₂q₁ + 3p₁q₂ and p₄ + q₄ + 6p₂ + 6q₂ + 4p₁q₁ + 4p₃q₁ + 4p₁q₃ + 6p₂q₂;
- K, because W − 1 is positive;
- X = W − 1 − s t − s t³. Its terms are (s² − 4)t² + (s³ − 9s)t³ and then the terms of W from t⁴ on;
- F = (s t − t²) X − s t³. By (2), F = W − 1 + 3t²W − s t − t²(s² − 1) − s²t⁴ + s t⁵. The terms up to t² cancel. At t³ we have (s³ − 8s) + 3s = (s³ − 9s) + 4s, at t⁴ we have (s⁴ − 12s² + 16) + 3(s² − 4) − s² = s⁴ − 10s² + 4, and from t⁵ on only positive terms.

*Step 3: the main induction.* Put

M = η − 1 − s t + t², D = (η − 1)² − s² t².

*Claim: M and D are positive.* First, write (1) as η(1 − s t + 4t²) = 1 − 2t²η + t²η² and multiply by W. This gives η = W(1 − 2t²η + t²η²) = W(1 − t² + t²(η − 1)²) = W(1 − t² + s²t⁴ + t²D). As W(1 − s²t² + 4t² + 4s t³) = (1 + s t) W (1 − s t + 4t²) = 1 + s t, we get

M = X + W Z, Z = 4t⁴ + 4s t⁵ + t² D. (3)

Second, η − 1 = s t − t² + M, so

D = 2(s t − t²) M − 2s t³ + M² + t⁴ = 2F + 2K Z + M² + t⁴. (4)

Here we used (3), (2) and the definition of F. By (3) and (4), the coefficients of M and D at tⁿ are nonnegative combinations of positive things and of coefficients of D at smaller powers of t: in Z there is the factor t², and M begins with t². So M and D are positive by induction on n.

*Step 4: the end.* Let q = η² − 1 = 2(η − 1) + (η − 1)² = 2s t − 2t² + 2M + s²t² + D. It is positive, because s² − 2 is positive. So η² = 1 + q is positive as well. Put

G = 1/(1 − t²η²), B = η G.

G is positive, and G − t²G = 1 + t²(η² − 1) G = 1 + t² q G. Hence

B = (1 + s t + M − t²) G = 1 + t² q G + (s t + M) G is positive.

Now use 1/((1 − zv)(1 − v/z)) = (1/(1 − v²)) (1 + Σ_{m≥1} vᵐ(zᵐ + z⁻ᵐ)) with v = tη:

H = B (1 + Σ_{m≥1} tᵐ ηᵐ (zᵐ + z⁻ᵐ)).

For even m the factor ηᵐ is a power of η², and the term is positive. For odd m we have B ηᵐ = G η^(m+1), again with a power of η². So H is positive. ∎

## 7. Proof of (b)

Every k ≥ 2 is a sum of numbers 2 and 3. Glue pieces with two variables (w = 4) and, for odd k, one piece with three variables (w = 6). By Lemma 2 the series H is positive for w = 2k, and by Lemma 1 for all w ≤ 2k. ∎

## 8. Remarks

**Another way to (a).** Take 2k letters x_i, y_i, where only x_i and y_i commute, for each i. By the theory of P. Cartier and D. Foata (1969) the words up to these exchanges have the generating function 1/(1 − t Σ(x_i + y_i) + t² Σ x_i y_i), and the logarithm of this series is also known to be positive. Putting y_i = 1/x_i gives (a′) for w = k.

**An easy bound for the second kind.** Reduced words in the free group with k generators have the generating function (1 − t²)/(1 − S t + (2k − 1) t²). So H is positive for w = 2k − 1, that is, for c ≥ k/√(2k − 1). The theorem goes from 2k − 1 to 2k, which is the largest possible value.

**Cyclically reduced words.** A word is cyclically reduced if no letter is followed by its inverse, also from the last letter to the first. By Theorem 0.1 of the preprint, the number of cyclically reduced words of length n with given exponent sums e₁, …, e_r is the coefficient of x₁^(e₁) ⋯ x_r^(e_r) in

2(2r − 1)^(n/2) R_n(r/√(2r − 1); x₁, …, x_r) + (r − 1)(1 + (−1)ⁿ). (5)

Here c = r/√(2r − 1), and c² = r²/(2r − 1) is smaller than r for every r ≥ 2. So by (a) some coefficient of the first part must be negative. We can say which:

*For r ≥ 2 and c = r/√(2r − 1), the only negative coefficient in all R_n is the constant coefficient of R_2.*

*Proof.* The second part of (5) concerns only the constant coefficient, and only even n. All other coefficients are counts, up to a positive factor. For n = 2 no word is counted in the constant coefficient, so the first part has the constant coefficient −2(r − 1) there. For even n ≥ 4 put m = (n − 2)/2. The words aᵐ b a⁻ᵐ b⁻¹, where a is any of the 2r letters and b any of the 2r − 2 letters different from a and a⁻¹, are cyclically reduced and have all exponent sums 0. There are 4r(r − 1) of them, more than 2(r − 1). So the first part is positive there. ∎

So the correction term is really needed, but only for the words of length 2.
