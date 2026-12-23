# The union of pairwise independent events: the complete proof

This page belongs to [README.md](README.md). Section 1 proves the lower bound. Section 2 has the examples. Section 3 explains the number 2. Section 4 is about the expected maximum.

**Setting.** X₁, …, X_n are the indicators of n events, with probabilities p_i. Put

- Z = X₁ + … + X_n, the number of events that happen, and P = P(Z > 0);
- S = Σ p_i and Q = Σ p_i²;
- R = Π(1 − p_i), the probability of no event if the events were independent;
- c = 2/(3(1 − e⁻²)) = 0.77101….

We assume only **E X_iX_j ≤ p_ip_j for i ≠ j**. For pairwise independent events there is equality.

**Theorem 1.** If some p_i > 0, then P > c(1 − R).

**Theorem 2.** No constant above c has this property, not even for three-wise independent events.

## 1. The lower bound

Let S > 0. Then Q > 0 as well.

**Step 1: R ≥ e^(−S)(1 − Q).** For p in [0, 1] we have (1 − p)e^p ≥ (1 − p)(1 + p) = 1 − p². Multiply over all i: R·e^S ≥ Π(1 − p_i²). The last product is at least 1 − Σ p_i², because Π(1 − a_i) ≥ 1 − Σ a_i for numbers a_i in [0, 1].

**Step 2: a lower bound for P.** Let k ≥ 1 be an integer and let κ satisfy

1/(k(k + 1)) ≤ κ and κk(k − 1) ≤ 1.

Then

**P ≥ S/k + κ((k − 1)S − S² + Q).** (2)

*Proof.* For every integer z ≥ 0,

1 − z/k − κz(k − z) = (k − z)(1 − κkz)/k ≥ 0.

Indeed, for z ≤ k − 1 both factors are at least 0, since κkz ≤ κk(k − 1) ≤ 1. For z ≥ k + 1 both are at most 0, since κkz ≥ κk(k + 1) ≥ 1. For z = k the product is 0. So z/k + κz(k − z) is at most 1. For z = 0 it is 0. Hence P ≥ E[Z/k + κZ(k − Z)]. Now E Z = S. Also E Z(Z − 1) = Σ_{i≠j} E X_iX_j ≤ S² − Q, so E Z(k − Z) ≥ (k − 1)S − S² + Q. ∎

For κ = 1/(k(k + 1)) this is the classical bound of Dawson and Sankoff (1967). For k ≥ 2 the other values of κ give mixtures of the bounds for k and k − 1.

**Step 3: what has to be shown.** Put y = ce^(−S). Step 1 gives c(1 − R) ≤ c − y(1 − Q). If κ ≥ y, then (2) gives

P − c(1 − R) ≥ L + (κ − y)Q, where L = S/k + κ((k − 1)S − S²) − c + y.

So it is enough to find k and κ as in Step 2 with κ ≥ y and L ≥ 0, where L > 0 or κ > y. Then P > c(1 − R), because Q > 0. The single probabilities p_i play no role any more: only S is left.

**Step 4: S > 4.** Let k be S rounded up, so k ≥ 5, and κ = 1/(k(k + 1)). We drop κQ > 0 in (2). Since 0 ≤ k − S < 1,

P > S(2k − S)/(k(k + 1)) = (k² − (k − S)²)/(k(k + 1)) ≥ (k² − 1)/(k(k + 1)) = (k − 1)/k ≥ 4/5 > c ≥ c(1 − R).

**Step 5: 0 < S ≤ 4.** Let k be S rounded up, and let κ be the larger one of 1/(k(k + 1)) and y. We need some numbers:

- 0.7710 < c < 0.7711. Put m = ce^(−2). By the definition of c, m = c − 2/3. So 0.1043 < m < 0.1045.
- The graph of e^(−S) lies above its tangents: y ≥ ce^(−a)(1 + a − S) for every a. (T)
- ce^(−1/2) > 0.4676, ce^(−1) > 0.2835, ce^(−5/4) > 0.2208, ce^(−3/2) < 0.173, ce^(−3) > 0.0383.

The condition κk(k − 1) ≤ 1 is empty for k = 1. For k = 2 it says κ ≤ 1/2, and y < ce^(−1) < 0.3. For k = 3 it says κ ≤ 1/6, and y < m. For k = 4 we have y < ce^(−3) < 0.04, so κ = 1/20.

**k = 1, 0 < S ≤ 1.**
- *y ≥ 1/2, κ = y.* L = S − c + y(1 − S²). By (T) with a = 0, y ≥ c(1 − S). So L ≥ S(1 − c − c(S − S²)) ≥ S(1 − 5c/4) > 0.
- *y < 1/2, κ = 1/2.* Then S > 2/5: for S ≤ 2/5, (T) with a = 1/2 gives y ≥ 0.4676 · 1.1 > 1/2. By (T) with a = 1, L = S − S²/2 − c + y ≥ S − S²/2 − c + 0.2835(2 − S). This is concave in S. At S = 2/5 it is above 0.002, at S = 1 above 0.012. So L > 0.

**k = 2, 1 < S ≤ 2.**
- *y ≥ 1/6, κ = y.* L = S/2 − c + y(1 + S − S²). First let 1 + S − S² ≥ 0, and S = 1 + u with 0 < u ≤ 1. By (T) with a = 5/4, y ≥ 0.2208(5/4 − u). So L ≥ 1/2 + u/2 − c + 0.2208(5/4 − u)(1 − u − u²). Here (5/4 − u)(1 − u − u²) = 5/4 − 9u/4 + u(u − 1/8)² − u/64. So L > 0.0049 − 0.0003u > 0. Now let 1 + S − S² < 0. Then S > 1.6 and y < ce^(−3/2) < 0.173. So L > S/2 − c − 0.173(S² − S − 1). This is concave in S, and at S = 1.6 and S = 2 it is positive. So L > 0.
- *y < 1/6, κ = 1/6.* Put s = 2 − S. Then L = 2S/3 − S²/6 − c + y = y − m − s²/6. By (T) with a = 2, y ≥ m(1 + s). So L ≥ s(m − s/6). From m(1 + s) ≤ y < 1/6 we get s < 0.6, because 0.1043 · 1.6 > 1/6. So m − s/6 > 0. Hence L ≥ 0. Here κ > y.

**k = 3, 2 < S ≤ 3.** Put t = S − 2, so 0 < t ≤ 1. Here y ≤ m, and y ≥ m(1 − t) by (T) with a = 2.
- *y ≥ 1/12, κ = y.* L = S/3 − c + y(1 + 2S − S²) = t/3 − m + y(1 − 2t − t²). If 1 − 2t − t² ≥ 0, then y(1 − 2t − t²) ≥ m(1 − t)(1 − 2t − t²) = m(1 − 3t + t² + t³) ≥ m(1 − 3t). If it is negative, then y(1 − 2t − t²) ≥ m(1 − 2t − t²) ≥ m(1 − 3t), as t² ≤ t. In both cases L ≥ t(1/3 − 3m) > 0.
- *y < 1/12, κ = 1/12.* L = S/2 − S²/12 − c + y = t/6 − t²/12 − m + y. For t ≤ 1/2, L ≥ t(1/6 − t/12 − m) ≥ t(1/8 − m) > 0. For t ≥ 1/2, (T) with a = 3 gives y ≥ 0.0383(2 − t). So L ≥ t/6 − t²/12 − m + 0.0383(2 − t). This is concave in t, and at t = 1/2 and t = 1 it is above 0.015. So L > 0.

**k = 4, 3 < S ≤ 4.** κ = 1/20 > y, and L = 2S/5 − S²/20 − c + y. By (T) with a = 3, y ≥ 0.0383(4 − S). The lower bound for L is concave in S. At S = 3 it is above 0.017, at S = 4 above 0.028. So L > 0. This proves Theorem 1. ∎

**Where the bound is tight.** L = 0 only for S = 2. There k = 2, κ = 1/6 and y = m, and what is left in Step 3 is (1/6 − m)Q. This is small if all p_i are small. The examples show this case.

## 2. The examples

**Bunches of k + 1.** Let 1 ≤ k < n. With probability q = kn/((k + 1)(n − 1)) choose k + 1 of the n events at random, each set of k + 1 with the same chance, and let exactly these events happen. Otherwise nothing happens. (q ≤ 1, because kn ≤ (k + 1)(n − 1) means k + 1 ≤ n.) Then

- p_i = q(k + 1)/n = k/(n − 1);
- E X_iX_j = q(k + 1)k/(n(n − 1)) = k²/(n − 1)² = p_ip_j. So the events are pairwise independent;
- the ratio is P/(1 − R) = q/(1 − (1 − k/(n − 1))ⁿ). For n → ∞ it tends to k/((k + 1)(1 − e^(−k))).

For k = 2 the limit is c. **This is the example of Caragiannis, Gravin, Lu and Wang (2021).** It proves Theorem 2 for pairwise independent events. For k = 1 the limit is e/(2(e − 1)). This is the family of Kontorovich (2023).

**Three-wise independent events.** Let n ≥ 5, p = 2/(n − 2), and let

- all n events happen with probability b = 4/((n − 2)²(n − 3));
- exactly three events happen, for each set of three with probability a = 4(n − 4)/((n − 2)³(n − 3));
- nothing happens otherwise.

The probabilities that one, two or three given events happen are

- a(n − 1)(n − 2)/2 + b = (2(n − 1)(n − 4) + 4)/((n − 2)²(n − 3)) = 2/(n − 2) = p, since 2(n − 1)(n − 4) + 4 = 2(n − 2)(n − 3);
- a(n − 2) + b = 4((n − 4) + 1)/((n − 2)²(n − 3)) = 4/(n − 2)² = p²;
- a + b = 4((n − 4) + (n − 2))/((n − 2)³(n − 3)) = 8/(n − 2)³ = p³.

So the events are three-wise independent. The probability that nothing happens is 1 − b − a·n(n − 1)(n − 2)/6 = (n − 4)²/(3(n − 2)²), which is at least 0. It tends to 1/3. So P → 2/3, 1 − R → 1 − e⁻², and the ratio tends to c. This proves Theorem 2. ∎

## 3. Why the number 2 appears

At S = k, the bound (2) with κ = 1/(k(k + 1)) and Q → 0 is k/(k + 1). The bunches of k + 1 events reach it for n → ∞. The independent events give 1 − e^(−k). So no constant can be larger than k/((k + 1)(1 − e^(−k))), for any k. These numbers are

| k | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| k/((k + 1)(1 − e^(−k))) | 0.79099 | **0.77101** | 0.78930 | 0.81493 | 0.83899 |

For k ≥ 4 they are above k/(k + 1) ≥ 4/5. So the minimum is at k = 2, and it is c. Theorem 1 says that nothing between the integers is worse:

**c = min over k ≥ 1 of k/((k + 1)(1 − e^(−k))).**

## 4. The expected maximum

**Corollary.** Let X₁, …, X_n be nonnegative and integrable, with P(X_i > t, X_j > t) ≤ P(X_i > t)P(X_j > t) for i ≠ j and t > 0. Pairwise independent variables have this property. Let X̃₁, …, X̃_n be independent, with the same laws. Then

E max X_i ≥ c · E max X̃_i,

with strict inequality if some X_i is not almost surely 0. The constant c is the largest possible one. (If some X_i is not integrable, both sides are infinite.)

*Proof.* For t > 0 the events {X_i > t} satisfy the assumption of Theorem 1. So P(max X_i > t) ≥ c · P(max X̃_i > t), and the inequality is strict if P(X_i > t) > 0 for some i. Integrate over t from 0 to ∞. Both integrals are finite, because a maximum of nonnegative numbers is at most their sum. If X_i is not almost surely 0, then P(X_i > t) > 0 for all t in some interval (0, ε), so the integrals differ. For variables with the values 0 and 1 the expected maximum is the probability of the union. So Theorem 2 shows that c is the largest constant. ∎

This is the proof of Proposition 4 in the paper of Kontorovich, where the constant is 1/2. Theorem 1 takes the place of Proposition 2 there.
