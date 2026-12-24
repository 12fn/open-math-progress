# Geometric sum and minimum characterise the exponential law: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. An AI session that did not write the proof has refereed it. No human expert has read it. A proof of Theorem 1 in Lean 4 is in [lean/](lean/). Section 1 has the statement, Section 2 the behaviour near 0, Section 3 the behaviour at infinity, Section 4 the comparison with exponential laws, Section 5 the end of the proof. Section 6 says what the condition (C) is good for, and Section 7 has a second theorem, for a random number of parts. Only standard facts about distribution functions are used.

## 1. The statement

X, X₁, X₂, … are independent random variables with the same law, X ≥ 0 and P(X > 0) > 0. The number ν is independent of them and geometric: P(ν = k) = p qᵏ⁻¹ for k = 1, 2, …, where 0 < p < 1 and q = 1 − p. Put S_k = X₁ + … + X_k. For a fixed whole number n ≥ 1 let X_{1,n} be the smallest of X₁, …, X_n.

**Theorem 1.** If p S_ν and n X_{1,n} have the same law for one p and one n, then X is exponential: P(X > x) = e^(−λx) for all x ≥ 0, with some λ > 0.

Conversely, every exponential law has this property. If X has the rate λ, then S_ν has the rate pλ and X_{1,n} the rate nλ. So both sides have the law of X.

For n = 1 this is the known theorem of B. C. Arnold (1973) and T. A. Azlarov, A. A. Dzamirzaev and M. M. Sultanova (1972). The question of A. V. Kakosyan, L. B. Klebanov and J. A. Melamed (1984) is the case n ≥ 2 under the extra condition

(C) P(X ≤ x)/x has a limit λ with 0 < λ < ∞ as x → 0+.

Theorem 1 does not need (C), and it assumes nothing about moments or ageing.

**Notation.** F(x) = P(X ≤ x). F_k is the distribution function of S_k, so F₁ = F. Let r = p/n, so 0 < r < 1. We have p S_ν ≤ py exactly if S_ν ≤ y, and n X_{1,n} > py exactly if all of X₁, …, X_n are > ry. So the assumption says

p F(y) + p Σ_{k≥2} qᵏ⁻¹ F_k(y) = P(S_ν ≤ y) = 1 − (1 − F(ry))ⁿ for all y ≥ 0. (E)

As P(X > 0) > 0, S_ν takes arbitrarily large values. Hence (1 − F(ry))ⁿ = P(S_ν > y) > 0, and F(x) < 1 for every x. So we can define

ψ(x) = −log P(X > x) for x ≥ 0, α(x) = ψ(x)/x for x > 0.

ψ is finite, non-decreasing and continuous from the right. The law is exponential with rate λ exactly if α(x) = λ for all x > 0. The plan is to look at the smallest and the largest value of α.

## 2. Near zero

**Lemma 1.** (a) F(0) = 0. (b) F(y)/y ≤ F(ry)/(ry) for all y > 0. (c) There are numbers 0 < c < C and x₀ > 0 with c ≤ α(x) ≤ C for 0 < x ≤ x₀. Also α(x) > 0 for every x > 0.

*Proof.* (a) Let a = F(0) < 1. A sum of k non-negative terms is 0 only if every term is 0, so F_k(0) = aᵏ. Then (E) at y = 0 reads pa/(1 − qa) = 1 − (1 − a)ⁿ. If 0 < a < 1, the left side is smaller than a, because p < 1 − qa. The right side is at least a. So a = 0.

(b) By (E), p F(y) ≤ P(S_ν ≤ y) = 1 − (1 − F(ry))ⁿ ≤ n F(ry). Divide by py, and use n/p = 1/r.

(c) *Lower bound.* Choose Y with F(rY) > 0. Every x in (0, Y] is x = rᵐy with a whole number m ≥ 0 and rY < y ≤ Y. By (b), used m times, F(x)/x ≥ F(y)/y ≥ F(rY)/Y > 0. Since ψ = −log(1 − F) ≥ F, the same bound holds for α. In particular F(x) > 0 for all x > 0, and so α(x) > 0.

*Upper bound.* If S_k ≤ y, then each of the k terms is ≤ y. So F_k(y) ≤ F(y)ᵏ. By (E),

(1 − F(ry))ⁿ = 1 − P(S_ν ≤ y) ≥ 1 − pF(y)/(1 − qF(y)) = (1 − F(y))/(1 − qF(y)).

Here 1 − qF(y) = p + q e^(−ψ(y)). Take minus the logarithm:

n ψ(ry) ≤ ψ(y) + log(p + q e^(−ψ(y))).

Now log(p + q e^(−t)) ≤ p + q e^(−t) − 1 = −q(1 − e^(−t)) ≤ −qt + qt²/2 for t ≥ 0. With t = ψ(y) we get n ψ(ry) ≤ p ψ(y) + (q/2) ψ(y)², that is

ψ(ry) ≤ r (1 + bψ(y)) ψ(y) and α(ry) ≤ (1 + bψ(y)) α(y), where b = q/(2p). (1)

By (a), ψ(y) → 0 as y → 0. Choose y₀ > 0 with s = r(1 + bψ(y₀)) < 1. By the first part of (1), ψ(rʲy) ≤ sʲ ψ(y₀) for all y ≤ y₀ and all j ≥ 0. By the second part,

α(rᵐy) ≤ α(y) ∏_{j<m} (1 + b sʲ ψ(y₀)) ≤ α(y) exp( bψ(y₀)/(1 − s) ).

Every x in (0, y₀] is rᵐy with ry₀ < y ≤ y₀, and there α(y) ≤ ψ(y₀)/(ry₀). This gives C. Take for x₀ the smaller of Y and y₀. ∎

## 3. At infinity

**Lemma 2.** α(x) has a finite limit ℓ ≥ 0 as x → ∞.

*Proof.* Let K(x) = P(S_ν > x). We show K(x + y) ≥ q K(x) K(y).

Let τ be the first k with S_k > x. It is finite with probability 1. As the sums do not decrease, S_ν > x means ν ≥ τ. Since P(ν ≥ k) = qᵏ⁻¹ and ν is independent of the X's, K(x) = E q^(τ−1). After the step τ start to count again, and let τ′ be the number of further terms until their sum exceeds y. Then τ′ is independent of τ, and E q^(τ′−1) = K(y). After τ + τ′ terms the whole sum exceeds x + y. So

K(x + y) ≥ E q^(τ+τ′−1) = q · E q^(τ−1) · E q^(τ′−1) = q K(x) K(y).

So the function A(x) = −log(qK(x)) satisfies A(x + y) ≤ A(x) + A(y). It is non-negative, finite and non-decreasing. By the lemma of Fekete, A(x)/x has a finite limit. (Proof: fix y > 0 and write x = jy + z with 0 ≤ z < y. Then A(x) ≤ jA(y) + A(y), so the upper limit of A(x)/x is at most A(y)/y, for every y. So it is at most the lower limit.) By (E), K(x) = (1 − F(rx))ⁿ = e^(−nψ(rx)). Hence nψ(rx)/x has the same limit, and α has a limit too. ∎

This is the step that makes the condition (C) superfluous. It uses that ν is geometric, and that q > 0.

## 4. Comparison with an exponential law

Let λ > 0, G(x) = 1 − e^(−λx), and let G_k be the distribution function of the sum of k independent variables with the law G. G satisfies (E) too. Put d = F − G.

**Lemma 3.** Suppose that d ≥ 0 everywhere, or d ≤ 0 everywhere. Then

(a) |d(y)|/y ≤ |d(ry)|/(ry) for all y > 0;

(b) if d(z) = 0 for one z > 0, or if the left limit d(z−) is 0 for one z > 0, then F = G.

*Proof.* Subtract (E) for G from (E) for F:

p d(y) + p Σ_{k≥2} qᵏ⁻¹ (F_k(y) − G_k(y)) = (1 − G(ry))ⁿ − (1 − F(ry))ⁿ. (2)

If F ≥ G everywhere, then F_k ≥ G_k everywhere: replace the k terms of the sum one after the other. In the same way F ≤ G gives F_k ≤ G_k. So all terms on the left of (2) have the same sign, or are 0. The right side is d(ry) times a sum of n products of numbers between 0 and 1, so its absolute value is at most n|d(ry)|.

(a) So p|d(y)| ≤ n|d(ry)|. Divide by py.

(b) Let d(z) = 0 and take y = z/r. The right side of (2) is 0. So every term on the left is 0. The term k = 1 gives d(z/r) = 0. The term k = 2 is there because q > 0. It gives

0 = F₂(y) − G₂(y) = ∫ d(y − t) dF(t) + ∫₀^y d(y − t) λe^(−λt) dt,

where the first integral is over 0 ≤ t ≤ y. (The first integral is P(X₁ + X₂ ≤ y) − P(X₁ + T ≤ y), the second one P(X₁ + T ≤ y) − P(T + T′ ≤ y), where T and T′ have the law G.) Both integrals have the same sign, so both are 0. The density in the second one is positive. So d(x) = 0 for almost every x in (0, y), and by continuity from the right for every x in [0, y).

We started with d(z) = 0. We got d(z/r) = 0 and d = 0 on [0, z/r). Repeat this with z/r, z/r², …. As r < 1, these numbers tend to infinity. So d = 0 everywhere.

If d(z−) = 0, use the left limits of all functions. Equation (E) stays true with P(X < x) in place of P(X ≤ x) and with P(S_k < y) in place of F_k(y), and the same proof works with these functions. The conclusion is F(x−) = G(x) for all x, and so F = G. ∎

## 5. End of the proof of Theorem 1

Let λ₁ be the infimum and λ₂ the supremum of α on (0, ∞). By Lemma 1(c), by Lemma 2, and because ψ is non-decreasing, α is bounded. So 0 ≤ λ₁ ≤ λ₂ < ∞, and λ₂ > 0.

**Claim.** Let λ be λ₁ or λ₂. Suppose that there are points x_j > 0 with α(x_j) → λ and x_j → z, where 0 ≤ z < ∞. Then X is exponential with rate λ.

*Proof.* First, λ > 0. This is clear for λ₂. For λ₁ it follows from Lemma 1(c) if z = 0, and from ψ(x_j) ≥ ψ(z/2) > 0 for large j if z > 0. Let G and d be as in Section 4. If λ = λ₁, then ψ(x) ≥ λx for all x, that is d ≥ 0. If λ = λ₂, then d ≤ 0. So Lemma 3 can be used.

*Case z > 0.* We have ψ(x_j) → λz. As ψ is monotone, infinitely many of the x_j lie at or above z, and then ψ(z) = λz, or infinitely many lie below z, and then ψ(z−) = λz. So d(z) = 0 or d(z−) = 0. By Lemma 3(b), F = G.

*Case z = 0.* We may take all x_j ≤ 1. Write x_j = r^(m_j) y_j with a whole number m_j ≥ 0 and r < y_j ≤ 1. By Lemma 3(a), used m_j times,

|d(y_j)|/y_j ≤ |d(x_j)|/x_j. (3)

The right side tends to 0. For G(x)/x → λ as x → 0. Also F(x_j)/x_j = (1 − e^(−ψ(x_j)))/x_j has the same limit as α(x_j), because |1 − e^(−t) − t| ≤ t²/2 and because α is bounded. So d(y_j) → 0. Some subsequence of the y_j converges to a number y with r ≤ y ≤ 1. We may assume that all its members are ≥ y, or that all are < y. So d(y) = 0 or d(y−) = 0. By Lemma 3(b), F = G. ∎

If the claim applies to λ₁ or to λ₂, the proof is complete. Otherwise α comes near λ₁ and near λ₂ only at infinity. But there α has the limit ℓ. So λ₁ = ℓ = λ₂, and α is constant. Then ψ(x) = ℓx, with ℓ = λ₂ > 0, and X is exponential. ∎

## 6. What is the condition (C) good for?

**It follows from the identity.** By Theorem 1, the identity implies (C). The proof uses (C) nowhere.

**Without the random sum it is needed.** The authors of the book had a good reason to include it. For p = 1, that is ν = 1, the identity says that X and n X_{1,n} have the same law, or nψ(x/n) = ψ(x). R. C. Gupta (1973) proved that this characterises the exponential law under (C), and it is known that (C) cannot be left out there. Here is an example. Let

ψ(x) = x (1 + ε sin(2π log x / log n)), 0 < ε ≤ (1 + (2π/log n)²)^(−1/2).

If x is replaced by x/n, the sine does not change. So nψ(x/n) = ψ(x). The derivative is 1 + ε sin(·) + ε (2π/log n) cos(·) ≥ 0, so 1 − e^(−ψ) is a distribution function. For n = 2, ε = 0.1 is allowed. Lemma 3(b) fails here, because for q = 0 there is no term with k = 2. Lemma 2 fails too: α = 1 + ε sin(·) has no limit at infinity.

**Near zero alone nothing is decided.** For 0 < p < 1 the equation (E) can be solved from 0 on with a wobble of the same kind, F(y) = y (1 + ε sin(2π log y / log(1/r))) + terms with y², y³, …. The powers y^(j + iωk), with ω = 2π/log(1/r) and |k| ≤ j, can be found one after the other, because the factor p(1 − rʲ⁻¹) in front of the unknown is not 0 for j ≥ 2. We do not prove that this series converges. In [check.py](check.py) we computed it for p = 1/2, n = 2. The function solves (E) up to small numerical errors, but it is not a distribution function: 1 − F falls, rises again and becomes negative. For ε = 0.1 it is 0.1616 at y = 1.5, 0.1672 at y = 2, and −0.0321 at y = 4. This is a computation with floating-point numbers and only an illustration. By Theorem 1, no solution of (E) that wobbles near 0 can be a distribution function, however small the wobble is. In our computations the function fails far away, not near 0, and the smaller the wobble is, the later it tends to fail.

## 7. A random number of parts

C.-Y. Hu and G. D. Lin (2003) also use a random number N of parts. Here (C) is used, and the proof is a different one. An AI session found it for the original question, before it was seen that (C) is not needed there.

**Theorem 2.** Let ν and N be random numbers with values in {1, 2, …}, independent of the X's. Let c = P(ν = 1) > 0, let n₀ be the smallest value of N, and suppose c < n₀. For every λ > 0 there is at most one law on [0, ∞) such that P(X ≤ x)/x → λ as x → 0+, and c S_ν and N X_{1,N} have the same law.

**Corollary.** Let ν be geometric with 0 < p < 1, and let N be any random number with values in {1, 2, …}, independent of the X's. If (C) holds and p S_ν and N X_{1,N} have the same law, then X is exponential.

The corollary follows, because the exponential law with rate λ has all these properties. (Given N = m, the variable mX_{1,m} has the law of X.)

*Remark on the scale.* Under (C) the factor c = P(ν = 1) is the only possible one. For P(aS_ν ≤ x) ~ P(ν = 1) λx/a and P(N X_{1,N} ≤ x) ~ λx, so a = P(ν = 1). For other laws of ν we do not say that a solution exists. The exponential law is a solution only if ν is geometric (compare the Laplace transforms).

*Proof of Theorem 2.* Let F and G be two such laws, with the same λ, and d = F − G. Write π_k = P(ν = k), so π₁ = c. As in Section 1,

Σ_k π_k F_k(y) = 1 − E (1 − F(cy/N))^N, (4)

and the same for G. Let ϱ = c/n₀ < 1. So cy/N ≤ ϱy.

*Step 1: F = G near 0.* By (C) there are y₀ and K with F(x) ≤ Kx and G(x) ≤ Kx for x ≤ y₀. Let y ≤ y₀ and Ky ≤ 1/2. Put D(y) = sup |d(x)|/x over 0 < x ≤ y. By (C), D(y) is finite, and D(y) → 0 as y → 0.

Sums on the left. Replace the k terms with the law F one after the other by terms with the law G. This writes F_k − G_k as a sum of k integrals ∫ d(y − t) dM(t), where M is the distribution function of a sum of k − 1 terms, some with the law F and the others with the law G. So M(y) ≤ (Ky)ᵏ⁻¹, and |F_k(y) − G_k(y)| ≤ k · yD(y) · (Ky)ᵏ⁻¹. The terms with k ≥ 2 give together at most

yD(y) Σ_{k≥2} k (Ky)ᵏ⁻¹ ≤ 6K y² D(y),

because Σ_{k≥2} k tᵏ⁻¹ = t(2 − t)/(1 − t)² ≤ 6t for 0 ≤ t ≤ 1/2.

Right side. Let N = m and x = cy/m. Then (1 − G(x))ᵐ − (1 − F(x))ᵐ is d(x) times a sum of m products, each with m − 1 factors 1 − F(x) or 1 − G(x). Each product differs from 1 by at most (m − 1)Kx. So

| (1 − G(x))ᵐ − (1 − F(x))ᵐ − m d(x) | ≤ |d(x)| m(m − 1)Kx ≤ D(y) K (mx)² = c² K y² D(y).

Together, with (4) for F minus (4) for G: c|d(y)| ≤ E[ N |d(cy/N)| ] + (6 + c²) K y² D(y). Divide by cy. Since N|d(cy/N)|/(cy) = |d(x)|/x at x = cy/N ≤ ϱy,

|d(y)|/y ≤ D(ϱy) + B y D(y), where B = (6 + c²)K/c.

The right side does not decrease in y. So D(y) ≤ D(ϱy) + B y D(y). Use this for y, ϱy, ϱ²y, …, and use D(ϱʲy) → 0:

D(y) ≤ B y D(y) (1 + ϱ + ϱ² + …) = D(y) · By/(1 − ϱ).

For By < 1 − ϱ this gives D(y) = 0. So F = G near 0.

*Step 2: F = G everywhere.* Let Y > 0 be the largest number such that F = G on [0, Y), and suppose Y < ∞. Choose η with 0 < η < Y so small that ϱ(Y + η) < Y and Σ_{k≥2} k F(η)ᵏ⁻¹ ≤ c/2. This is possible because F(0) = 0. Let σ be the supremum of |d| on [Y, Y + η), and let y be in this interval. The right side of (4) uses only values at points ≤ ϱy < Y. So it is the same for F and for G, and

c d(y) = −Σ_{k≥2} π_k (F_k(y) − G_k(y)).

In the integrals ∫ d(y − t) dM(t) only t ≤ η counts, because d = 0 on [0, Y). There F = G, so M(η) ≤ F(η)ᵏ⁻¹. Hence c|d(y)| ≤ σ Σ_{k≥2} k F(η)ᵏ⁻¹ ≤ σc/2. So σ ≤ σ/2, and σ = 0. Then F = G on [0, Y + η), against the choice of Y. ∎

**What stays open here.** We do not know whether (C) can be left out in the corollary. The proof of Theorem 1 does not carry over: in Lemma 3(b) it needs that one value d(ry) decides the whole right side of (2), and with a random N this is an average over several points.
