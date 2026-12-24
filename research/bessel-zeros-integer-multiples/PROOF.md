# Integer multiples of Bessel zeros: the proofs

This page belongs to [README.md](README.md). J_ν is the Bessel function of the first kind of real order ν > 0, and j(ν, 1) < j(ν, 2) < … are its positive zeros.

> **The conjecture** (C.-H. Hsu, C.-R. Yang, 2016, p. 378; quoted there from [8, p. 719]). "Let ν ⩾ 1 and θ be a positive zero of the first kind Bessel function J_ν(z). Then J_ν(Lθ) ≠ 0 for any integer L ⩾ 2."

**Theorem 1.** For every integer L ≥ 2 there is an order ν > 3/2 such that J_ν(θ) = J_ν(Lθ) = 0, where θ = j(ν, 1) is the first positive zero.

**Theorem 2.** Let E be the set of all ν > 0 for which J_ν(θ) = J_ν(Lθ) = 0 for some θ > 0 and some integer L ≥ 2. Then E is countable, and E is dense in [1/2, ∞).

So the conjecture is false for real orders. But it fails only for countably many orders.

## 1. Facts about the zeros

All of this is classical. We give short proofs, so that nothing depends on a reference except the usual asymptotic formula in Section 4.

Write J_ν(z) = (z/2)^ν F(ν, z)/Γ(ν + 1), with

F(ν, z) = Σ_{k ≥ 0} (−1)^k (z²/4)^k / (k!(ν + 1)(ν + 2)…(ν + k)).

F is real-analytic in both variables for ν > 0 and all z, and F(ν, 0) = 1. For z > 0, F and J_ν have the same zeros. The function u(z) = √z J_ν(z) satisfies

u″ + (1 − (ν² − 1/4)/z²)u = 0. (1)

So all positive zeros are simple.

**(a) j(ν, 1) > ν.** We have z(zJ_ν′)′ = (ν² − z²)J_ν. For small z > 0 both J_ν and zJ_ν′ are positive. As long as J_ν > 0 and z < ν, the function zJ_ν′ increases, so it stays positive, and J_ν increases. So J_ν has no zero in (0, ν].

**(b) If ν > 1/2, two positive zeros differ by more than π.** Let z₁ < z₂ be consecutive zeros with z₂ − z₁ ≤ π, u > 0 between them, and s = sin(z − z₁). Then (u′s − us′)′ = ((ν² − 1/4)/z²)us > 0 between z₁ and z₂. The function u′s − us′ is 0 at z₁, and u′(z₂)s(z₂) ≤ 0 at z₂. This is a contradiction.

**(c) If ν ≥ 2√2·πq for an integer q ≥ 1, then j(ν, q) < 2ν.** For z ≥ 3ν/2 the coefficient in (1) is above 1 − 4/9 = 5/9 > 1/2. Suppose u > 0 on an open interval (a, a + √2π) with a ≥ 3ν/2. With s = sin((z − a)/√2) the function u′s − us′ is strictly decreasing there. But it is −u(a)/√2 ≤ 0 at the left end and u(a + √2π)/√2 ≥ 0 at the right end. This is a contradiction. So each open interval of length √2π to the right of 3ν/2 contains a zero. The interval (3ν/2, 2ν) has length ν/2 ≥ √2π·q. So it contains at least q zeros.

In particular J_ν has infinitely many zeros: far to the right, the same argument works for every ν > 0.

**(d) For each k, j(ν, k) is a real-analytic function of ν > 0.** Fix ν₀ and choose R between j(ν₀, k) and j(ν₀, k + 1). The k zeros of F(ν₀, ·) in (0, R) are simple. By the implicit function theorem each one continues as an analytic function of ν near ν₀. Outside small neighbourhoods of these zeros, F(ν₀, ·) is not 0 on the compact interval [0, R]. So for ν near ν₀ there are no other zeros in [0, R]. Hence the k-th zero is one of these k functions, always the same one.

## 2. Proof of Theorem 1

**The order 3/2.** J_{3/2}(z) is √(2/(πz)) (sin z/z − cos z). Its positive zeros are the positive roots of tan x = x. On (0, π/2) we have tan x > x. On each interval (kπ − π/2, kπ + π/2), k ≥ 1, the function tan x − x increases from −∞ to ∞, and at kπ it is negative. So

kπ < j(3/2, k) < (k + 1/2)π for k = 1, 2, 3, …. (2)

**The argument.** Let L ≥ 2 and let q be an integer with q ≥ 3L/2. Put g(ν) = j(ν, q) − L·j(ν, 1). By (d), g is continuous.

- At ν = 3/2, (2) gives j(3/2, q) > qπ ≥ L · 3π/2 > L·j(3/2, 1). So g(3/2) > 0.
- For ν ≥ 2√2·πq, (c) and (a) give j(ν, q) < 2ν ≤ Lν < L·j(ν, 1). So g(ν) < 0.

So g(ν) = 0 for some ν > 3/2. For this ν and θ = j(ν, 1), the number Lθ = j(ν, q) is a zero as well. ∎

## 3. An explicit example for L = 2

There is an order ν* with 3.2383692821 < ν* < 3.2383692822 and a zero θ of J_{ν*} such that 2θ is a zero, too. Numerically

ν* = 3.23836928216…, θ = 6.670915426…, 2θ = 13.341830852….

*Proof.* Write a and b for the two bounds of ν*. The signs of F and of J_ν are the same. The following values are computed with exact fractions and a bound for the tail of the series ([check.py](check.py), part 1).

| order | point | F |
|---|---|---|
| all ν in [a, b] | 6, 7, 12.5, 14 | 0.04514, −0.01298, 0.00361, −0.00193 |
| a | t = 6.67091542604 | −8.99 · 10⁻¹³ |
| a | 2t = 13.34183085208 | 1.07 · 10⁻¹³ |
| b | t′ = 6.67091542613 | 6.14 · 10⁻¹³ |
| b | 2t′ = 13.34183085226 | −5.58 · 10⁻¹⁴ |

By the first line and by (b), for each ν in [a, b] there is exactly one zero θ(ν) in (6, 7) and exactly one zero η(ν) in (12.5, 14). They are simple, so they are continuous in ν. At ν = a we have θ < t and η > 2t, so η − 2θ > 0. At ν = b we have θ > t′ and η < 2t′, so η − 2θ < 0. So η = 2θ for some ν between a and b. ∎

These two zeros are the first and the third zero of J_{ν*}. (This is a numerical remark. The proof does not need it.)

The number ν* is not special. By Theorem 2 there are such orders arbitrarily near to every ν ≥ 1/2.

## 4. Proof of Theorem 2

**E is countable.** Let ν be in E, with θ and L. Then θ = j(ν, n) and Lθ = j(ν, q) for some q > n ≥ 1. So ν is a zero of the function g(ν) = j(ν, q) − L·j(ν, n). By (d), g is real-analytic on (0, ∞). As in Section 2, g(ν) < 0 for large ν, because j(ν, q) < 2ν and j(ν, n) > ν. So g is not identically 0, and its zeros are isolated. So each g has countably many zeros. There are countably many triples (L, n, q). ∎

**Lemma.** Let K = [a, b] with 0 < a ≤ 1/2 ≤ b. Then, uniformly for ν in K,

j(ν, k) = (k + ν/2 − 1/4)π + O(1/k).

This is the beginning of McMahon's expansion. For one fixed ν it is in every textbook. We need that the constant in O(1/k) and the numbering of the zeros do not depend on ν.

*Proof.* Let c be the maximum of |ν² − 1/4| on K, and let W = u² + u′². By (1), |W′| = 2|uu′| · |ν² − 1/4|/z² ≤ cW/z². So W(z) ≤ e^c W(1) for z ≥ 1. Since W(1) is continuous in ν, there is a number M with |u| ≤ M for all ν in K and z ≥ 1.

Let A(z) = e^{−iz}(u′ + iu). Then A′ = e^{−iz}(u″ + u) = e^{−iz}(ν² − 1/4)u/z². So A has a limit A_∞ for z → ∞, and |A(z) − A_∞| ≤ cM/z. The usual formula u(z) = √(2/π) cos(z − δ) + o(1), with δ = νπ/2 + π/4, for each fixed ν, gives A_∞ = i√(2/π)e^{−iδ}. Hence

u = √(2/π) cos(z − δ) + r₁, u′ = −√(2/π) sin(z − δ) + r₂, |r₁|, |r₂| ≤ cM/z,

for all ν in K and z ≥ 1. Put C = cM√(π/2), and choose R ≥ 1 with C/R ≤ 1/4. Let β_k = (k + ν/2 − 1/4)π. These are the zeros of cos(z − δ).

- If z ≥ R is a zero of u, then |cos(z − δ)| ≤ C/z ≤ 1/4. So z is near some β_k, with |z − β_k| ≤ arcsin(C/z) ≤ 2C/z, and this is less than π/6.
- If β_k − π/6 ≥ R, then u has opposite signs at β_k ± π/6, since there |cos| = 1/2 > 1/4. Between them |sin(z − δ)| ≥ √3/2 > 1/4, so u′ has no zero. So there is exactly one zero ζ_k(ν) with |ζ_k − β_k| ≤ π/6.

Let k be so large that β_k − π/6 ≥ R for all ν in K. Let N(ν) be the number of zeros of J_ν in (0, β_k + π/2). At the point β_k + π/2 the function u is not 0, because |cos| = 1 there. This point is continuous in ν, and the zeros are simple and continuous in ν. So N(ν) is locally constant, and therefore constant on K. For ν = 1/2, J_ν(z) = √(2/(πz)) sin z has the zeros kπ, and β_k = kπ. So N(1/2) = k. The zero ζ_k is the last one below β_k + π/2. Hence ζ_k(ν) = j(ν, k) for all ν in K, and |j(ν, k) − β_k| ≤ 2C/j(ν, k). ∎

**E is dense in [1/2, ∞).** Let L ≥ 2 and m ≥ 1, and put ν₁ = 1/2 + 2m/(L − 1). Let K be an interval as in the Lemma with ν₁ in its interior. For n ≥ 1 let

g_n(ν) = j(ν, Ln + m) − L·j(ν, n).

By the Lemma, uniformly on K for n → ∞,

g_n(ν) → π(Ln + m + ν/2 − 1/4) − Lπ(n + ν/2 − 1/4) = π(m − (L − 1)(ν/2 − 1/4)).

The limit is a linear function of ν. It is positive below ν₁ and negative above ν₁. So for every ε > 0 and all large n, g_n has a zero between ν₁ − ε and ν₁ + ε. This zero is in E. The numbers 2m/(L − 1) are all positive rational numbers. So the points ν₁ are dense in [1/2, ∞), and E is dense there. ∎

**Numerical examples.** The order where L times the n-th zero is the zero number Ln + m:

| L, m | limit ν₁ | n = 1 | n = 3 | n = 10 | last |
|---|---|---|---|---|---|
| 2, 1 | 5/2 | 3.23837 | 2.78137 | 2.58904 | 2.53015 (n = 30) |
| 3, 1 | 3/2 | 1.74283 | 1.58705 | 1.52676 | 1.51344 (n = 20) |
| 4, 1 | 7/6 | 1.29902 | 1.21282 | 1.18068 | |

## 5. Why this does not contradict the theorems of the source

- **Theorem 1 of the source:** "Let ν ⩾ 1 and θ be a positive zero of the Bessel function J_ν. If θ is sufficiently large, then J_ν(Lθ) ≠ 0 for any integer L ⩾ 2." The printed proof lets θ tend to infinity with ν and L fixed. So "sufficiently large" depends on ν and L. In Section 4 the zero θ gets large only together with a change of the order. This shows one thing: for fixed L, the threshold for θ cannot be chosen the same for all ν near a point ν₁ = 1/2 + 2m/(L − 1).
- **Theorem 2 of the source:** the conjecture is true for ν = m + 1/2 with an integer m ≥ 1. So 3/2, 5/2, 7/2, … are not in E. This fits with Theorem 2 above: a dense countable set can avoid these points. For example, orders in E come arbitrarily near to 5/2, but 5/2 is not one of them. (The last step of the printed proof uses that equation (4.5) there is not an identity in θ. This is true. With r(z) = zP_m(z)/Q_m(z), an identity would say R_L(r(z))/S_L(r(z)) = r(Lz). The left side is a rational function of degree L · deg r, the right side has degree deg r, and r is not constant.)
- The source also notes that the statement does not hold for ν < 1, with the example ν = 1/2.

## 6. What is open

For integer orders the question is **not settled here**, and we did not find it settled elsewhere. The same is true for rational orders that are not half of an odd integer. Only countably many orders can be bad, but the proof does not say which ones. The theorem of Siegel, used in the source, says that zeros θ are transcendental for rational ν. This alone does not exclude that Lθ is a zero. Bourget's hypothesis, which Siegel's theorem settles, is a different question: it is about common zeros of J_ν and J_{ν+m} at the same point.

A small computation for the orders 1 to 8 (367 multiples among the first 30 zeros) found no coincidence. This proves nothing.

**What two other papers give for a fixed order.** Both are about zeros of one function J_ν. The short deductions here are ours, not statements of the papers.

- **S. Fischler, T. Rivoal, arXiv 2503.20345.** Their Conjecture 1.10 says: let α be rational, but not ±1/2 and not a negative integer. If an E-function f and J_α have a common zero ξ ≠ 0, then f(x) = g(x)Γ(α + 1)x^{−α}J_α(x) with an E-function g. (E-functions are entire functions of a special kind. For rational ν > 0, x^{−ν}J_ν(x) times a constant is one, and so is f(x) = Γ(ν + 1)(Lx)^{−ν}J_ν(Lx).) Let ν ≥ 1 be rational, and suppose that J_ν(θ) = J_ν(Lθ) = 0 for one θ > 0. Then f(θ) = 0. So by their conjecture f vanishes at *every* positive zero θ′ of J_ν, that is J_ν(Lθ′) = 0 for all of them. This contradicts Theorem 1 of the source, because θ′ can be as large as we like. So Conjecture 1.10 implies the conjecture of Hsu and Yang for all rational ν ≥ 1, and in particular for all integer orders. It is a conjecture, so nothing is settled. For ν = 3/2, 5/2, … their Theorem 1.9 can be used in the same way, but it assumes Schanuel's conjecture. Theorem 2 of the source has no such assumption.
- **G. Binyamini, A. Kiro, G. Kozma, J. Pila, arXiv 2610.28477.** Let ν ≥ 0 be real and ν ≠ 1/2, and let ε > 0. Their Theorem 1.2 bounds the number of points on an algebraic variety whose coordinates are zeros of J_ν. We apply it to the line y = Lx with L ≥ 2. This line is none of the exceptional curves x = const, y = const, y = ±x. So for H ≥ 1 there are at most C·H^ε zeros θ > 0 with Lθ ≤ H and J_ν(Lθ) = 0. Here C depends on ν and ε, but not on L, since the paper says that the constants are uniform for varieties of the same dimension and degree. This does not exclude a single pair. For one fixed L and ν ≥ 1, Theorem 1 of the source gives more, namely only finitely many θ. Their Conjecture 8.4 is for rational orders that are not half of an odd integer. It would imply that different positive zeros of J_ν are algebraically independent: at a zero, J_ν = 0 and the Wronskian leave only two free values besides the zero itself. Then Lθ is never a zero. For ν = 3/2, 5/2, … they deduce the algebraic independence from Schanuel's conjecture (Proposition 8.2).
