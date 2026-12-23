# Two dice with different numbers of sides: the complete proof

This page belongs to [README.md](README.md). Sections 0 to 4 prove Theorem 1. Section 5 treats the arc length, and Section 6 a remark of the source.

**Setting.** q, q′ ≥ 2 are integers, equal or not. The first die has the faces 0, …, q − 1 with probabilities p = (p₀, …, p_{q−1}), the second one the faces 0, …, q′ − 1 with probabilities p′. Zeros are allowed. Let x₁, x₂, … be independent rolls of the first die, X = Σ x_i q^{−i}, and let μ be the law of X. In the same way the second die gives X′ and μ′. A die is *fair* if all its faces have the same probability, and *degenerate* if one face has probability 1. We write p^{(a)} for the law of a independent rolls. A block d₁…d_a of rolls of an r-sided die is read as the face d₁r^{a−1} + … + d_a of a die with r^a sides.

**Theorem 1.** μ and μ′ are equal or mutually singular. They are equal exactly in these cases:
1. both dice are fair;
2. both are degenerate, p_j = 1 and p′_k = 1, with j/(q − 1) = k/(q′ − 1);
3. q = r^a and q′ = r^b with integers r ≥ 2 and a, b ≥ 1, and there is an r-sided die s with p = s^{(a)} and p′ = s^{(b)}.

If log q / log q′ is irrational, only cases 1 and 2 are possible. In case 3 one can choose r so that a and b have no common divisor above 1. Then s is the law of the first base-r digit of a face of the first die, so the test is finite.

## 0. Preliminaries

A degenerate die with p_j = 1 gives the unit mass at Σ j q^{−i} = j/(q − 1). For a non-degenerate die every single sequence of rolls has probability 0, and a real number has at most two expansions in base q. So μ has no atoms. Hence a degenerate and a non-degenerate die give singular measures, and two degenerate dice give equal or singular measures as in case 2. **From now on both dice are non-degenerate.**

The points 0 and 1 have measure 0, so we may regard μ and μ′ as measures on the circle ℝ/ℤ. The digits of a number are unique outside a countable set, which has measure 0. So μ determines the law p of the first base-q digit: *two different q-sided dice have different measures.*

Let T_k x = kx mod 1. These maps commute. Put X^{(m)} = Σ_{i≥1} x_{m+i} q^{−i}. Then

(0) q^m X = I_m + X^{(m)}, where the integer I_m depends only on x₁, …, x_m, and X^{(m)} is independent of x₁, …, x_m and has the law μ.

So T_q^m X = X^{(m)} mod 1. For a map S let S_*σ be the image of the measure σ, that is ∫ h d(S_*σ) = ∫ h∘S dσ. Let ‖·‖ be the total variation norm, ‖σ‖ = sup |∫ h dσ| over all Borel functions with |h| ≤ 1. Images do not increase it. Two probability measures are mutually singular if and only if their distance is 2.

## 1. Mixing

**Lemma 1.** Let k ≥ 1 and n ≥ 0 be integers, S = T_k^n and σ = S_*μ. If ν is a probability measure with ν ≪ σ, then ‖(T_q^m)_*ν − σ‖ → 0 as m → ∞.

*Proof.* First let σ = μ and ν = fμ. Given ε > 0, choose a bounded function g of the first M digits with E|f(X) − g| < ε. Let |h| ≤ 1 and m ≥ M. By (0), ∫ h d(T_q^m)_*ν = E[f(X) h(X^{(m)})]. This differs by less than ε from E[g h(X^{(m)})] = E[g] ∫ h dμ, and |E[g] − 1| < ε. So the distance is at most 2ε.

In general let ν = fσ. Then ν = S_*ν₀ with ν₀ = (f∘S)μ, because ∫ h f dσ = ∫ (h∘S)(f∘S) dμ. Also ν₀ is a probability measure with ν₀ ≪ μ. By the first part ‖(T_q^m)_*ν₀ − μ‖ → 0. Apply S_*, which commutes with (T_q^m)_* and does not increase the norm. ∎

**Corollary.** Let σ = S_*μ₁ and τ = R_*μ₂, where μ₁ and μ₂ belong to non-degenerate dice with the same number q of sides, and S, R are maps as in Lemma 1. Then σ and τ are equal or mutually singular.

*Proof.* If they are not singular, their common part, divided by its mass, is a probability measure ν with ν ≪ σ and ν ≪ τ. By Lemma 1, (T_q^m)_*ν converges in norm to σ and to τ. ∎

With S = R = identity this is the case of equal numbers of sides (Theorem 3.3 of the source). A fair q-sided die gives Lebesgue measure. So an unfair q-sided die gives a measure that is singular to Lebesgue measure (Theorem 3.2 of the source).

## 2. The images become constant

**Proposition 2.** Suppose that μ and μ′ are not mutually singular. Then there are an n₀ and a probability measure λ with (T_{q′}^n)_*μ = λ for all n ≥ n₀.

*Proof.* As before there is a probability measure ν with ν ≪ μ and ν ≪ μ′. Lemma 1, used once for each die, gives m and n₀ with

‖(T_q^m)_*ν − μ‖ ≤ 1/4, and ‖(T_{q′}^n)_*ν − μ′‖ ≤ 1/4 for all n ≥ n₀.

Fix m. Apply T_{q′}^n to the first estimate and T_q^m to the second one. The maps commute, so both estimates now speak about the same image of ν. Hence

‖(T_{q′}^n)_*μ − (T_q^m)_*μ′‖ ≤ 1/2 for all n ≥ n₀.

So any two of the measures (T_{q′}^n)_*μ with n ≥ n₀ have distance at most 1. This is less than 2, so they are not singular. By the Corollary they are equal. ∎

## 3. log q / log q′ irrational

Suppose that μ and μ′ are not mutually singular. We show that both dice are fair. Take n₀ and λ from Proposition 2. Let Φ(t) = E e^{2πitX} for real t, and σ̂(k) = ∫ e^{2πikx} dσ(x) for integers k.

**Step 1: |μ̂(N)| ≤ |Φ(N/q^m)| for all integers N and all m ≥ 0.** By (0), NX = (N/q^m) I_m + (N/q^m) X^{(m)}, and the two terms are independent. So μ̂(N) is a product of two factors. The first one has absolute value at most 1, the second one is Φ(N/q^m).

**Step 2: |Φ| takes arbitrarily small values on (0, ∞).** Let Y be an independent copy of X. By dominated convergence

(1/T) ∫₀^T |Φ(t)|² dt = E[(1/T) ∫₀^T e^{2πit(X−Y)} dt] → P(X = Y) = 0 as T → ∞,

because μ has no atoms.

**Step 3: λ is Lebesgue measure.** Let k ≥ 1. For all n ≥ n₀ and m ≥ 0, Proposition 2 and Step 1 with N = kq′^n give

|λ̂(k)| = |μ̂(kq′^n)| ≤ |Φ(kq′^n/q^m)|.

Since log q′ / log q is irrational, the numbers n log q′ − m log q with n ≥ n₀, m ≥ 0 are dense in ℝ. (By Kronecker's theorem the numbers n log q′ with n ≥ n₀ are dense modulo log q. For a given target and large n, the m that is needed is positive.) So the numbers kq′^n/q^m are dense in (0, ∞). Since Φ is continuous, Step 2 gives λ̂(k) = 0. Then also λ̂(−k) = 0, the complex conjugate. So λ has the Fourier coefficients of Lebesgue measure.

**Step 4: the first die is fair.** Put S = T_{q′}^{n₀}. On each of q′^{n₀} intervals S is affine and one-to-one, with slope q′^{n₀}. So for a Borel set A the set S(A) is Borel, and Leb(S(A)) ≤ q′^{n₀} Leb(A). Since S_*μ = λ = Leb,

μ(A) ≤ μ(S^{−1}(S(A))) = Leb(S(A)) ≤ q′^{n₀} Leb(A).

So μ ≪ Leb, and the two are not singular. Lebesgue measure belongs to the fair q-sided die. By the Corollary μ = Leb, and by Section 0 the first die is fair.

**Step 5.** Exchange the two dice. The assumption is symmetric, so the second die is fair as well. ∎

## 4. log q / log q′ rational

**A common root.** Let q^s = q′^t with coprime s, t ≥ 1. For every prime l let v_l(q) be its exponent in q. Then s·v_l(q) = t·v_l(q′), so t divides v_l(q). Let r be the product of all l^{v_l(q)/t}. Then q = r^t and q′ = r^s. We put a = t and b = s, so q = r^a, q′ = r^b, and a, b are coprime.

**Equal or singular.** Let Q = r^{ab} = q^b = q′^a. Take the rolls of the first die in blocks of b, and those of the second die in blocks of a. So μ and μ′ belong to the Q-sided dice p^{(b)} and p′^{(a)}, which are non-degenerate. By the Corollary, or by Theorem 3.3 of the source, μ and μ′ are equal or singular.

**Equality.** If p = s^{(a)} and p′ = s^{(b)}, both measures belong to the r-sided die s, so they are equal. This holds also if a and b have a common divisor.

Conversely let μ = μ′. Let D be the law of the sequence (d₁, d₂, …) of base-r digits of a random point with law μ. These digits are unique outside a countable set, which has measure 0. So we can compute D from either die.
- From the first die: the blocks (d₁, …, d_a), (d_{a+1}, …, d_{2a}), … are independent with the law p. So D does not change if we delete the first a digits.
- From the second die: D does not change if we delete the first b digits.
- Since a, b are coprime, there are integers u, v ≥ 0 with ua = vb + 1. If (d_i) has the law D, so has (d_{i+ua}) = (d_{i+1+vb}). But deleting vb digits does not change D, so (d_{i+1+vb}) has the same law as (d_{i+1}). So D does not change if we delete one digit: the sequence is stationary.
- By the blocks of length a, d_a is independent of (d_{a+1}, d_{a+2}, …). By stationarity, d_i is independent of (d_{i+1}, d_{i+2}, …) for every i ≥ 1. So all digits are independent, with one common law s.

Hence p = s^{(a)} and p′ = s^{(b)}. This proves Theorem 1. ∎

## 5. A rate, and the arc length

**Two dice with the same number of sides.** Let p, t be the probabilities of two different q-sided dice, and ρ = Σ_j √(p_j t_j). By the Cauchy–Schwarz inequality ρ < 1. Let P_n(I) and R_n(I) be the probabilities that n rolls give the word I. Since min(x, y) ≤ √(xy),

Σ_I min(P_n(I), R_n(I)) ≤ Σ_I √(P_n(I) R_n(I)) = ρ^n.

So the common part of the two measures has at most the mass ρ^n for every n. This proves again that they are singular, now with a rate. In Section 4 it applies to the two Q-sided dice.

**Arc length.** Let the die be unfair, and compare it with the fair one: t_j = 1/q and ρ = Σ_j √(p_j/q) < 1. The function f_n of the source is linear on the q^n intervals I of length q^{−n} and grows by P_n(I) on I. Let L_n be the length of its graph and S_n = Σ_I min(q^{−n}, P_n(I)). For x, y ≥ 0, not both 0,

x + y − √(x² + y²) = 2xy / (x + y + √(x² + y²)).

This lies between (2 − √2) min(x, y) and min(x, y): divide by the smaller number (if it is 0, all three are 0). The quotient is 2M/(m + M + √(m² + M²)) for m ≤ M. It is at most 1, and for fixed M it is smallest at m = M. Take x = q^{−n}, y = P_n(I) and add over I:

**(2 − √2) S_n ≤ 2 − L_n ≤ S_n ≤ ρ^n.**

So L_n → 2, at least exponentially fast. By the triangle inequality L_n does not decrease, and L_{n+1} ≤ 2. So **step n + 1 adds at most 2 − L_n ≤ ρ^n to the length.** If the die is non-degenerate, f_n agrees with the distribution function F at the ends of the intervals. So its graph is an inscribed polygon of the graph of F. An increasing curve from (0, 0) to (1, 1) has length at most 2. Hence the graph of F has length 2.

Also S_n = 1 − d_n, where d_n is the total variation distance, with the factor 1/2, between n rolls of the die and n rolls of the fair die. So 2 − L_n tells, up to a factor between 0.585 and 1, how well n rolls can hide that the die is unfair.

## 6. The remark on impossible faces

After its question the source says: "It seems possible to show that when q > q̃, and the q die has only q̃ possible outcomes (with the q − q̃ outcomes having zero probability), the associated measures are mutually singular." Here q̃ is our q′.

**An exception.** Let q′ = 4, p′ = s = (1/3, 2/3, 0, 0), and q = 16, p = s^{(2)}. The 16-sided die has exactly four possible faces: 0, 1, 4, 5 with 1/9, 2/9, 2/9, 4/9. By case 3 with r = 4 the measures are equal.

**The remark is right under a small extra condition.** Let q > q′, and let the first die have exactly q′ possible faces. So it is neither fair nor degenerate. Each of the following conditions implies that the measures are singular.
- *All faces of the second die are possible.* In case 3 all faces of s would be possible, hence all q faces of the first die. But q > q′.
- *The possible faces of the first die are 0, …, q′ − 1.* In case 3 we have q = r^a > r^b = q′. A face below r^b, written with a digits in base r, starts with 0. So s would show 0 with probability 1, and the first die would be degenerate.
