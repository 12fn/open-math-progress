# Coefficients of quasi-subordinate functions: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Parts (a) and (b) are also proved in Lean 4, see [lean/](lean/). Section 1 has the statement, Section 2 the reduction to sums of absolute values, Sections 3 and 4 the examples, Section 5 the upper bound, Section 6 the limit, and Section 7 remarks. The program [check.py](check.py) tests Sections 2 to 5 with exact fractions.

## 1. The statement

D is the open unit disc. All functions are analytic in D. The function g = Σ b_k zᵏ is quasi-subordinate to f = Σ a_k zᵏ if g(z) = φ(z) f(w(z)) with |φ| ≤ 1, |w| ≤ 1 and w(0) = 0. By the maximum principle then |w| < 1 in D. U_n is the smallest number with |b_n| ≤ U_n max(|a_0|, …, |a_n|) for all such f and g. Let

u_n(t) = 1 + 2t − tⁿ − tⁿ⁺¹ and c_n = max of u_n(t) over 0 ≤ t ≤ 1.

**Theorem.**
(a) U_n > c_n for every n ≥ 3.
(b) √(n+1)/2 < U_n ≤ √(n+1) for every n ≥ 0.
(c) U_n/√(n+1) → 1.

The conjecture of Ren, Owa and Fukui says U_n = c_n. In print the last exponent is n − 1 in place of n + 1. As tⁿ⁻¹ ≥ tⁿ⁺¹ on [0, 1], the printed number is not larger than c_n, so (a) refutes it, too.

Two simple facts are used below. First, u_n(t) ≤ u_(n+1)(t) for 0 ≤ t ≤ 1, so **c_n grows with n**. Second, **c_n < 3**, because u_n(1) = 1, and for t < 1 we have u_n(t) ≤ 1 + 2t < 3.

## 2. The reduction

For φ = Σ φ_k zᵏ with |φ| ≤ 1 let S_n(φ) = |φ_0| + |φ_1| + … + |φ_n|.

**Lemma 1.** U_n ≥ S_n(φ).

*Proof.* Take w(z) = z and f = a_0 + … + a_n zⁿ, where |a_(n−k)| = 1 and φ_k a_(n−k) = |φ_k|. Then b_n = Σ_k φ_k a_(n−k) = S_n(φ), and the largest |a_k| is 1. ∎

S_n(φ) cannot fall when n grows. So if S_m(φ) > c_q for some m ≤ q, then U_n > c_n for all n from m to q.

## 3. The cases n = 3 to 18

Let φ(z) = (2 − 3z + 4z²)/(4 − 3z + 2z²).

**|φ| < 1 in D.** Write r = |z|² and x = Re z. For real a, b, c we have |a + bz + cz²|² = a² + b²r + c²r² + 2abx + 2bcrx + 2ac Re z². So

|4 − 3z + 2z²|² − |2 − 3z + 4z²|² = 12 − 12r² − 12x + 12rx = 12(1 − r)(1 + r − x).

In D we have r < 1 and x < 1, so the right side is positive. So the denominator has no zero in D, and |φ| < 1.

**The coefficients.** 4φ_k = 3φ_(k−1) − 2φ_(k−2) + (2, −3, 4 for k = 0, 1, 2, and 0 after that). This gives

1/2, −3/8, 15/32, 69/128, 87/512, −291/2048, −1569/8192, −2379/32768, 5415/131072, 35277/524288, 62511/2097152, −94683/8388608, −784137/33554432, ….

**The conjectured constants.** For n ≥ 2, u_n is concave on [0, 1]. So for every s in (0, 1) it lies below its tangent at s, and c_n is at most the larger one of the values of this tangent at 0 and 1. The table gives s and the bound.

| n | S_m | value | s | bound for c_q |
|---|---|---|---|---|
| 3 | S_3 = 241/128 | 1.88281 | 3/5 | c_3 ≤ 1.87680 |
| 4 | S_4 = 1051/512 | 2.05273 | 9/14 | c_4 < 2.03492 |
| 5 | S_5 = 4495/2048 | 2.19482 | 2/3 | c_5 < 2.18793 |
| 6 to 9 | S_6 = 19549/8192 | 2.38635 | 13/17 | c_9 < 2.38416 |
| 10 to 17 | S_10 = 5447059/2097152 | 2.59736 | 21/25 | c_17 < 2.58927 |
| 12 to 18 | S_12 = 88315813/33554432 | 2.63202 | 11/13 | c_18 < 2.60240 |

So U_n > c_n for n = 3, …, 18.

## 4. Polynomials with coefficients ±1

A *Golay pair* of length L consists of two polynomials A and B with L coefficients each, all of them 1 or −1, such that |A(z)|² + |B(z)|² = 2L for |z| = 1.

**Lemma 2.** If there is a Golay pair of length L, then U_n ≥ √(L/2) for every n ≥ L − 1.

*Proof.* On the unit circle |A| ≤ √(2L), and by the maximum principle this is true in D. So φ = A/√(2L) is allowed, and S_(L−1)(φ) = L/√(2L) = √(L/2). Use Lemma 1. ∎

**Lemma 3 (doubling).** If A, B is a Golay pair of length L, then A + zᴸB, A − zᴸB is one of length 2L.

*Proof.* The coefficients are again ±1. For |z| = 1 we have |A + zᴸB|² + |A − zᴸB|² = 2|A|² + 2|B|² = 4L. ∎

**The case n ≥ 19 of (a).** The coefficients

A: 1, 1, −1, 1, −1, 1, −1, −1, 1, 1 and B: 1, 1, −1, 1, 1, 1, 1, 1, −1, −1

form a Golay pair of length 10. To see this, write |A|² for |z| = 1 as a sum of powers of z. The coefficient of zᵏ and of z⁻ᵏ is the sum of the products of two coefficients of A at distance k. For k = 1, …, 9 these sums are −3, 0, −1, 0, 1, −2, −1, 2, 1 for A and 3, 0, 1, 0, −1, 2, 1, −2, −1 for B. They cancel. For k = 0 the sum is 10 + 10 = 20. By Lemma 3 there is a pair of length 20. By Lemma 2, U_n ≥ √10 > 3 > c_n for all n ≥ 19. This completes the proof of (a). ∎

**The lower bound in (b).** A = B = 1 is a Golay pair of length 1. So by Lemma 3 there is a pair for every length 2ᵐ. (These are the polynomials of Shapiro and Rudin.) Choose m with 2ᵐ ≤ n + 1 < 2ᵐ⁺¹. By Lemma 2, U_n ≥ √(2ᵐ/2) > √((n+1)/4). ∎

## 5. The upper bound

For h analytic in D and 0 < r < 1 let M(h) be the mean of |h|² on the circle |z| = r. (The inequality |b_0|² + … + |b_n|² ≤ |a_0|² + … + |a_n|², from which the bound follows, is Lemma 4 of Suk-Young Lee, J. Korean Math. Soc. 12 (1975), 43–50. We give a direct proof of what is needed.)

**Orthogonality.** If h(0) = 0 and a is a number, then M(a + h) = |a|² + M(h). Indeed |a + h|² = |a|² + |h|² + 2 Re(ā h), and the mean of ā h is ā h(0) = 0. Two facts follow by induction.

(i) *M(a_0 + a_1 w + … + a_n wⁿ) ≤ |a_0|² + … + |a_n|².* The sum is a_0 + w·q with q = a_1 + a_2 w + … + a_n wⁿ⁻¹. As w(0) = 0 and |w| ≤ 1, its mean is |a_0|² + M(wq) ≤ |a_0|² + M(q). Now use the statement for n − 1.

(ii) *|h_n|² r²ⁿ ≤ M(h) for the n-th coefficient h_n of h.* Write h = h_0 + z k. Then M(h) = |h_0|² + r² M(k), and h_n is the coefficient of zⁿ⁻¹ in k. For n = 0 the statement is |h_0|² ≤ M(h).

*Proof of the upper bound.* Let p = a_0 + … + a_n zⁿ. Then f − p has a zero of order at least n + 1 at 0. As w(0) = 0, the same is true for f(w) − p(w). So g and φ·p(w) have the same n-th coefficient b_n. By (ii), |φ| ≤ 1 and (i),

|b_n|² r²ⁿ ≤ M(φ p(w)) ≤ M(p(w)) ≤ |a_0|² + … + |a_n|² ≤ (n + 1) max |a_k|².

Let r tend to 1. ∎

## 6. The limit

It is enough to show that for every ε > 0 the lower limit (lim inf) of the numbers U_n/√(n+1) is at least 1 − ε. Put N = n + 1. Let χ be a smooth function on the real line with values in [0, 1], zero outside [0, 1], and with integral at least 1 − ε. Let

P(z) = Σ_{k=0}^{n} χ(k/N) e^{πik²/N} zᵏ.

**Claim.** |P(z)| ≤ √N (1 + C/N) for |z| = 1, where C depends only on χ.

*Proof.* Let z = e^{2πiy}. Poisson's formula for the function χ(x/N) e^{πix²/N + 2πixy} gives P(z) = Σ_m N J(m − y) with m over all integers and

J(v) = ∫ χ(x) e^{πiN(x² − 2xv)} dx = e^{−πiNv²} ∫ χ(x) e^{πiN(x − v)²} dx.

The Fourier transform of e^{πiNx²} is N^{−1/2} e^{πi/4} e^{−πis²/N}. So, with χ̂ for the Fourier transform of χ,

|J(v)| = N^{−1/2} |∫ χ̂(s) e^{−πis²/N} e^{2πisv} ds| ≤ N^{−1/2} (χ(v) + |ρ(v)|), ρ(v) = ∫ χ̂(s) E(s) e^{2πisv} ds, E(s) = e^{−πis²/N} − 1.

We have |E| ≤ πs²/N, |E′| ≤ 2π|s|/N and |E″| ≤ (2π + 4π²s²)/N. The function χ̂ and its derivatives decrease faster than every power of s. So |ρ(v)| ≤ C₁/N, and after two partial integrations v²|ρ(v)| ≤ C₂/N. Together |ρ(v)| ≤ C₃/(N(1 + v²)). At most one of the numbers m − y lies in the open interval (0, 1), where χ can be different from 0. So Σ_m χ(m − y) ≤ 1, and the sum of all |ρ(m − y)| is at most C/N. This gives |P(z)| ≤ N · N^{−1/2} (1 + C/N). ∎

So φ = P/(√N (1 + C/N)) is allowed, by the maximum principle. By Lemma 1,

U_n/√N ≥ (1/N) Σ_k χ(k/N) / (1 + C/N).

For N → ∞ the right side tends to the integral of χ, which is at least 1 − ε. With the upper bound of Section 5 this proves (c). ∎

J.-P. Kahane (1980) proved a stronger statement: there are polynomials of every degree n with all coefficients of size 1 and |P| = (1 + o(1))√n on the whole unit circle. For (c) the weaker version above is enough.

## 7. Remarks

- **The functions of the conjecture.** For φ(z) = (z + t)/(1 + tz) with 0 ≤ t < 1 the coefficients are φ_0 = t and φ_k = (1 − t²)(−t)ᵏ⁻¹. So S_n(φ) = t + (1 + t)(1 − tⁿ) = u_n(t), and U_n ≥ c_n for all n. For n = 1, 2 the paper proves equality.
- **Functions without constant term.** The paper also asks for the best constant V_n in |B_n| ≤ V_n max(|A_1|, …, |A_n|) for F = Σ A_k zᵏ and G = Σ B_k zᵏ with sums from k = 1 on. It proves V_n ≤ U_(n−1). With w(z) = z, F = zf and G = zg the examples above are carried over. So V_n > c_(n−1) for n ≥ 4, and √n/2 < V_n ≤ √n for n ≥ 1. For n = 1, 2, 3 the paper proves V_n = c_(n−1). This number is the maximum of the formula as printed, with the exponent n − 1. So as a formula for V_n it would be right for n = 3 and false for every n ≥ 4.
- **The example is not the best one.** For n = 3 a numerical search in floating point finds functions φ with S_3 = 1.9176.
- **The picture.** It also uses Golay pairs of the lengths 16, 26, 32 and 40. The program checks the pairs of the lengths 26 and 40 and those with a power of 2.
