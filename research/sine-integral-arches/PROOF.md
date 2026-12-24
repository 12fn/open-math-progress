# Proof

**Notation.** For x > 0

si(x) = −∫ₓ^∞ (sin t)/t dt,  Ci(x) = −∫ₓ^∞ (cos t)/t dt.

z₁ < z₂ < … are the positive zeros of si, and z₀ = 0. c₁ < c₂ < … are the positive zeros of Ci. Then |A_k| (k ≥ 0) is the area between the curve si and the axis from z_k to z_{k+1}, and |B_k| (k ≥ 1) is the area between Ci and the axis from c_k to c_{k+1}.

The m-th difference of a sequence (a_k) at k is

Δᵐa_k = Σ_{j=0..m} (−1)ʲ C(m, j) a_{k+j}.

The sequence is *completely monotonic* if Δᵐa_k ≥ 0 for all m ≥ 0 and all k. A function h on an interval is completely monotonic if (−1)ᵐ h⁽ᵐ⁾ ≥ 0 there for all m.

**Theorem 1.** Let K be any integer. The sequence |A_K|, |A_{K+1}|, |A_{K+2}|, … (K ≥ 0) is not completely monotonic, and the sequence |B_K|, |B_{K+1}|, … (K ≥ 1) is not completely monotonic. The same holds for the sequences |cos z_k| and |sin c_k|.

**Theorem 2.** For every m there is a K(m) such that Δᵐ|A_k| > 0 and Δᵐ|B_k| > 0 for all k ≥ K(m).

So every single order is fine far out, but no starting point is good for all orders. Theorem 1 needs no computer. Explicit negative differences are in Section 7.

## 1. One function behind all four sequences

For x > 0 let

f(x) = ∫₀^∞ e^{−xu}/(1+u²) du,  g(x) = ∫₀^∞ u e^{−xu}/(1+u²) du.

These are the usual auxiliary functions (NIST Handbook, Section 6.2(iii) and formulas 6.7.13, 6.7.14):

si = −f cos x − g sin x,  Ci = f sin x − g cos x,  f′ = −g,  g′ = f − 1/x.

Both are positive. Put φ = arctan(g/f), a number in (0, π/2), and R = √(f² + g²). Then

si(x) = −R cos(x − φ(x)),  Ci(x) = R sin(x − φ(x)).

Let s(x) = x − φ(x). From the formulas for f′ and g′,

φ′ = (g′f − g f′)/R² = (f² + g² − f/x)/R² = 1 − f/(xR²),  so s′(x) = f/(xR²) > 0.

As x → 0 we have f → π/2 and g → ∞, so φ → π/2 and s → −π/2. As x → ∞ we have s → ∞. So s maps (0, ∞) onto (−π/2, ∞), it is increasing and real-analytic with positive derivative, and its inverse x(s) is real-analytic on (−π/2, ∞). Define

**h(s) = sin φ(x(s)) = sin(x(s) − s),  −π/2 < s < ∞.**

Then 0 < h < 1, and h(s) → 0 as s → ∞.

The zeros of si are the points with s = (k − ½)π, k = 1, 2, …, and the zeros of Ci are the points with s = (k − 1)π, k = 1, 2, …. At such a point x = s + φ. So cos z_k = (−1)ᵏ sin φ and sin c_k = (−1)ᵏ⁻¹ sin φ, that is

|cos z_k| = h((k − ½)π),  |sin c_k| = h((k − 1)π)  (k ≥ 1),

and the signs alternate.

The functions x si(x) + cos x and x Ci(x) − sin x have the derivatives si(x) and Ci(x). At a zero of si or Ci only cos or sin is left. At x = 0 the first one has the value 1 = cos z₀. Since si and Ci do not change sign inside an arch,

|A_k| = |cos z_k| + |cos z_{k+1}| (k ≥ 0),  |B_k| = |sin c_k| + |sin c_{k+1}| (k ≥ 1).

With H(s) = h(s) + h(s + π) this says |A_k| = H((k − ½)π) for k ≥ 1 and |B_k| = H((k − 1)π) for k ≥ 1.

## 2. h near its left end

Let s = −π/2 + ε with 0 < ε < π/2. Since φ = x − s < π/2, we get x < ε. So φ = π/2 − (ε − x) with 0 < ε − x < ε, and

h(s) = cos(ε − x) > cos ε ≥ 1 − ε²/2.  (1)

In particular h(s) → 1 as s → −π/2.

**Lemma 1.** h is not convex on (−π/2, ∞).

*Proof.* Let h(π/2) = 1 − d, where d > 0. If h were convex, then, since its limit at −π/2 is 1, it would lie below the chord: h(−π/2 + ε) ≤ 1 − dε/π for 0 < ε < π. With (1) this gives ε²/2 > dε/π, that is ε > 2d/π, for all small ε. This is false. ∎

## 3. h in a complex half-plane

**Lemma 2.** h extends to an analytic function on the half-plane Re s > 12, and |h| < 1 there.

*Proof.* The integrals define f and g as analytic functions for Re x > 0. Let X = Re x ≥ 10. Integration by parts gives

x f(x) − 1 = −∫₀^∞ e^{−xu} 2u/(1+u²)² du,  x g(x) = ∫₀^∞ e^{−xu} (1−u²)/(1+u²)² du,

so |x f − 1| ≤ 2/X² ≤ 0.02 and |x g| ≤ 1/X ≤ 0.1. So |g/f| ≤ 0.1/0.98 < 0.11, and φ = arctan(g/f), given by the power series, is analytic with |φ| ≤ artanh 0.11 < 0.12. By Cauchy's estimate on discs of radius 1, |φ′| ≤ 0.12 for Re x ≥ 11.

Let Re s > 12. The map x ↦ s + φ(x) sends the closed disc |x − s| ≤ 0.12 into itself, and it is a contraction there. So it has exactly one fixed point x(s) in the disc. It depends analytically on s by the implicit function theorem, because 1 − φ′ ≠ 0. For real s this is the x(s) of Section 1: there x > s > 12 and x − s = φ(x) < 0.12. So h(s) = sin φ(x(s)) is analytic, and |h| ≤ sinh 0.12 < 1. ∎

## 4. From the sequence to the function

**Proposition.** Let s₀ > 12. If the sequence H(s₀ + jπ), j = 0, 1, 2, …, is completely monotonic, then h is completely monotonic on (−π/2, ∞). The same is true for the sequence h(s₀ + jπ).

*Proof.* By Hausdorff's theorem there is a finite positive measure μ on [0, 1] with H(s₀ + jπ) = ∫ wʲ dμ(w). We may leave out the first term, that is, replace s₀ by s₀ + π and dμ by w dμ. Then μ has no mass at 0. With w = e^{−πp} we get a finite positive measure ν on [0, ∞) with

H(s₀ + jπ) = ∫ e^{−πjp} dν(p),  j = 0, 1, 2, ….

*Uniqueness.* The function L(s) = ∫ e^{−(s−s₀)p} dν(p) is bounded and analytic for Re s > s₀. By Lemma 2 the same holds for H. So L − H is bounded and analytic in this half-plane, with zeros at s₀ + jπ, j ≥ 1. The zeros of a bounded analytic function in a half-plane that is not identically zero satisfy the Blaschke condition; here it would say Σ 1/j < ∞. So L = H for Re s > s₀. (This is a simple case of Carlson's theorem.)

*From H to h.* Since h(s) → 0, for real s > s₀

h(s) = Σ_{i≥0} [H(s + 2iπ) − H(s + (2i+1)π)].

The measure ν has no mass at 0, because H(s₀ + jπ) → 0. All terms are integrals of non-negative functions, so we may sum under the integral:

h(s) = ∫ e^{−(s−s₀)p} / (1 + e^{−πp}) dν(p) = ∫ e^{−(s−s₀)p} dλ(p)  with a finite positive measure λ.  (2)

*To the left.* Let σ be the infimum of the real s for which the integral in (2) converges (σ = −∞ is possible). The integral is analytic for Re s > σ. So by the identity theorem it equals h at all real s that are larger than σ and −π/2. If σ is finite, then by Landau's theorem (Widder, *The Laplace Transform*, Chapter II, Theorem 5b) the function given by the integral has a singularity at the real point σ, because λ is positive. But h is real-analytic on (−π/2, ∞). So σ ≤ −π/2, and (2) holds for all s > −π/2. We may differentiate under the integral, and so (−1)ᵐ h⁽ᵐ⁾ ≥ 0 on (−π/2, ∞).

For the sequence h(s₀ + jπ) the same proof works with h in place of H, without the step from H to h. ∎

## 5. Proof of Theorem 1

If one of the four sequences were completely monotonic from some index on, then it would be so from every later index on. So the assumption of the Proposition would hold for some s₀ > 12. Then h would be convex on (−π/2, ∞), against Lemma 1. ∎

**Remark.** The first arch |A₀| is not an exception. By Section 2, h has the limit 1 at −π/2, so |A₀| = 1 + |cos z₁| = H(−π/2) belongs to the same function H. If |A₀| is left out, or replaced by any other number, the sequence is still not completely monotonic. If it is left out, the failure only comes at a higher order.

## 6. Proof of Theorem 2

Let s₀ be large and real, and let s run through the disc |s − s₀| ≤ s₀/2. There Re x(s) ≥ s₀/2 − 1 and |x(s)| ≤ 2s₀, by the proof of Lemma 2. That proof gives xf = 1 + O(s₀⁻²). One more integration by parts gives x·xg = 1 + O(s₀⁻¹). So φ = 1/x + O(s₀⁻²), and

h(s) = 1/s + ρ(s),  |ρ(s)| ≤ C s₀⁻²  on the disc.

By Cauchy's estimate |ρ⁽ᵐ⁾(s₀)| ≤ m! C s₀⁻² (2/s₀)ᵐ. So (−1)ᵐ h⁽ᵐ⁾(s₀) = m! s₀^{−m−1} (1 + O(1/s₀)), which is positive for s₀ ≥ S(m). (Here m is fixed. The constant in O(1/s₀) grows with m, about like 2ᵐ, so S(m) depends on m.) The same follows for H. Finally

Σ_{j} (−1)ʲ C(m, j) H(s₀ + jπ) = (−1)ᵐ ∫_{[0,π]ᵐ} H⁽ᵐ⁾(s₀ + t₁ + … + t_m) dt > 0. ∎

## 7. Explicit negative differences

**Theorem 3 (by computer, with certified error bounds).**

- Δ¹⁷|A₀| = −0.00034910804…, and Δᵐ|A₀| > 0 for m = 0, …, 16.
- Δ³⁹⁴|A₁| = −0.0000000929429…, and Δᵐ|A₁| > 0 for m = 0, …, 393.
- Δ¹⁸³|B₁| = −0.0000068133513…, and Δᵐ|B₁| > 0 for m = 0, …, 182.

The program [check.py](check.py) uses integers only. Every number is an integer divided by 2⁴⁸⁰ or by a higher power of 2, with a bound for its error.

1. π comes from Machin's formula, logarithms from the series of artanh, and Euler's constant γ from γ = Σ_{j≥1} (−1)ʲ⁻¹ nʲ/(j·j!) − log n − E₁(n) with 0 < E₁(n) < e⁻ⁿ/n.
2. si(x) = Σ_{n odd} ±xⁿ/(n·n!) − π/2 and Ci(x) = γ + log x + Σ_{n even, n ≥ 2} ±xⁿ/(n·n!) are summed at an exact fraction x. The terms grow up to about eˣ/x, so the working precision grows with x. All roundings are counted. The sum stops when the terms decrease and are below the last bit; the rest is then at most one term.
3. By Section 1, exactly one zero of si lies in ((k − ½)π, kπ), namely z_k, and exactly one zero of Ci lies in ((k − 1)π, (k − ½)π), namely c_k. A certified change of sign in an interval of length 2⁻⁴⁵⁹ inside this range encloses it. How the candidate was found does not matter.
4. |cos z_k| = sin(z_k − (k − ½)π) and |sin c_k| = sin(c_k − (k − 1)π). The error of an m-th difference is at most 2ᵐ times the largest error of a term. The largest order is 394, and the bound is then below 10⁻¹⁹.

## 8. Why the orders are so high (explanation, not used above)

We use here, without a proof, that h(s) = ∫₀^∞ e^{−ps} b(p) dp with a real function b. Then

Δᵐ|B₁| = ∫₀^∞ (1 + e^{−πp}) (1 − e^{−πp})ᵐ b(p) dp,

and for |A₁| there is one more factor e^{−πp/2}. By the uniqueness in Section 4, the conjecture would need b ≥ 0. The computed b is positive for p < 1.9419 and negative after that, as far as we looked (p ≤ 9). The factor (1 − e^{−πp})ᵐ removes everything below p ≈ (log m)/π. So the negative part becomes visible only when log m is of the size of 1.94π, that is, for m of some hundreds. The next starting points have more factors e^{−πp}, which hide the negative part longer. The program [second.py](second.py) computes b by numerical integration and gets the same orders 183 and 394 in this way, without any zeros of si or Ci. This is a floating-point check and not a proof.
