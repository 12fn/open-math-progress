# Projective factorization over the complete directed graph: the proof

This page belongs to [README.md](README.md), which also has the full references. Status (24 December 2026): see the README. The theorem was refereed by another AI session. The proof in the form given here was read line by line by one more AI session. No human expert has read it. Section 1 has the definition and the theorem, Section 2 one inequality for entropies, Section 3 the case of a state space with one point, Section 4 the main proof, Section 5 closed forms, Section 6 remarks.

## 1. The definition and the theorem

Let n ≥ 2 and V = {1, …, n}. Every v in V has a finite nonempty state space X_v, and X = X_1 × … × X_n. For x in X write x₋ᵥ for x without its coordinate x_v. For a function Q on X let Q₋ᵥ be its marginal: Q₋ᵥ(x₋ᵥ) is the sum of Q over the coordinate x_v. A *law* is a probability distribution.

In the complete directed graph K_n the parents of v are all other vertices. So pa(v) = V − v and cl(v) = V in Definition 2.1 of the paper. The projectivity condition for u and v says that Q_u and Q_v have the same marginal on V − u. So the definition reads as follows.

**Definition over K_n.** A law P on X is *projectively factorizable* (PF) if there are laws Q_1, …, Q_n on X such that

- for every w, all of Q_1, …, Q_n have the same marginal R_w on V − w;
- for every x in X, P(x) = Q_1(x)/R_1(x₋₁) · … · Q_n(x)/R_n(x₋ₙ). (1)

If R_v(x₋ᵥ) = 0 then also Q_v(x) = 0, as R_v is a marginal of Q_v. Such a ratio 0/0 counts as 0.

**Theorem.** Let P be a law on X.

- **(A)** If every X_v has at least two points, then P is PF over K_n. One can choose Q_2 = Q_3 = … = Q_n. If P is not a product law, one can also choose all marginals R_v positive everywhere.
- **(B)** If some X_v has only one point, then P is PF over K_n if and only if P is the product of its one-dimensional marginals, that is, the n quantities are independent.

## 2. An inequality for entropies

Let H(Q) = −Σ Q ln Q, with 0 ln 0 = 0. For a law Q on X put

Δ(Q) = Σ_v H(Q₋ᵥ) − (n − 1) H(Q).

**Lemma.** Δ(Q) ≥ 0, and Δ(Q) = 0 only if Q is a product law.

This is known as Han's inequality. The proof of Lemma 2.3 in the paper also shows it. Here is a short proof. Let (Z_1, …, Z_n) have the law Q. By the chain rule, H(Q) is the sum of H(Z_v | Z_1, …, Z_{v−1}). A condition on more quantities does not increase the entropy. So

H(Q) ≥ Σ_v H(Z_v | all others) = Σ_v (H(Q) − H(Q₋ᵥ)).

This is Δ(Q) ≥ 0. Suppose that Δ(Q) = 0. Then equality holds in every term. The term v = 1 says that Z_1 is independent of (Z_2, …, Z_n). The quantities can be taken in any order. So every Z_v is independent of all the others together, and Q is a product law. ∎

## 3. One state space with one point: proof of (B)

Let X_w have one point. Then a law on X is determined by its marginal on V − w. The Q_v have the same marginal there. So they are all equal to one law Q, with R_v = Q₋ᵥ.

Let P be PF. If Q(x) > 0, then all R_v(x₋ᵥ) > 0, so P(x) > 0 by (1). If Q(x) = 0, then P(x) = 0. So P and Q are positive at the same points, and the relative entropy D(Q‖P) = Σ Q ln(Q/P) is a finite number ≥ 0. By (1),

D(Q‖P) = −H(Q) − Σ_v Σ_x Q(x) ln(Q(x)/R_v(x₋ᵥ)) = −H(Q) + n H(Q) − Σ_v H(Q₋ᵥ) = −Δ(Q) ≤ 0.

So D(Q‖P) = 0 and Δ(Q) = 0. Hence P = Q, and this is a product law.

Conversely, let P be a product law. Take Q_v = P for every v. If P(x) > 0, then P(x)/P₋ᵥ(x₋ᵥ) is the marginal probability of x_v, and the product over v is P(x). If P(x) = 0, both sides of (1) are 0. So P is PF. This direction holds for all state spaces. ∎

This is the argument of Lemma 2.3 in the paper, which says that *consistent* factorization over K_n means independence. With one point in X_w, projective and consistent factorization are the same.

## 4. At least two points everywhere: proof of (A)

If P is a product law, take Q_v = P as in Section 3. From now on P is not a product law. Let S be the set of points with P(x) > 0.

**The factors.** For each v choose a function a_v on X_v that is nowhere 0 and has the sum 0. This is possible because X_v has at least two points: take 1 at all points but one, and minus their number at the last one. Put

h(x) = a_1(x_1) · … · a_n(x_n).

Then h is nowhere 0, and all marginals h₋ᵥ are 0. Let h⁺ = max(h, 0) and h⁻ = max(−h, 0), so h = h⁺ − h⁻.

Let N be a function on X with N ≥ 0 that is 0 outside S. Put

Q_1 = N + h⁻, Q_2 = … = Q_n = N + h⁺. (2)

These functions are not normalised yet. They have the following properties.

- They are nonnegative. As Q_2 − Q_1 = h, they have the same marginals R_v on every V − v, and the same total mass.
- At every x one of h⁺(x), h⁻(x) is 0 and the other one is positive. So the smaller one of Q_1(x), Q_2(x) is N(x), and the larger one is positive.
- Hence all R_v are positive everywhere.

**The function to minimise.** Let φ(z) = z ln z for z > 0 and φ(0) = 0. This is continuous for z ≥ 0. For N as above put

F(N) = Σ_v Σ_x Q_v(x) ln(Q_v(x)/R_v(x₋ᵥ)) − Σ_{x∈S} N(x) ln P(x). (3)

As Q_v has the marginal R_v, the first part is the sum over v of [Σ_x φ(Q_v(x)) − Σ_y φ(R_v(y))]. So F is continuous on the set of all N ≥ 0 on S.

**(a) F has a minimum.** Let M > 0 be the sum of N, and q = N/M. Then q is a law on S. If all Q_v are divided by M, the first part of (3) is divided by M, as the ratios do not change. So F(N)/M is

Σ_v [Σ_x φ(Q_v(x)/M) − Σ_y φ(R_v(y)/M)] − Σ_{x∈S} q(x) ln P(x).

Here Q_v/M differs from q by at most max|h|/M, and R_v/M differs from q₋ᵥ by at most a constant divided by M. As φ is uniformly continuous on bounded intervals, F(N)/M = f(q) + o(1) for M → ∞, uniformly in q, with

f(q) = Σ_v [H(q₋ᵥ) − H(q)] − Σ_{x∈S} q(x) ln P(x) = Δ(q) + D(q‖P).

Both terms are ≥ 0. If both are 0, then q = P and q is a product law. This is excluded. So f is positive on the compact set of all laws on S. As f is continuous there, f ≥ c for some c > 0. So F(N) ≥ (c/2)M for all large M, and F(N) → ∞ for M → ∞. A continuous function with this property has a minimum on the closed set N ≥ 0. Let N be a point where it is attained.

**(b) N is positive on S.** Suppose that N(x) = 0 for some x in S. Replace N(x) by a small e > 0. Those of the Q_v(x) that were 0 are now e, and there is at least one of them. They change F by e ln e each. The other Q_v(x) and all R_v were positive, so their terms change by O(e) only. The last sum in (3) changes by O(e). So F changes by k e ln e + O(e) with k ≥ 1. This is negative for small e. But F is minimal at N, a contradiction.

**(c) The minimum gives the factors.** By (b), all Q_v and R_v are positive at the points of S. So F can be differentiated there, and the derivative with respect to N(x) is 0. For φ the derivative is ln z + 1. If N(x) grows, all Q_v(x) and all R_v(x₋ᵥ) grow at the same rate. So

0 = Σ_v [ln Q_v(x) + 1 − ln R_v(x₋ᵥ) − 1] − ln P(x), x in S.

This is (1) at x. Now let x be outside S. Then N(x) = 0, so Q_1(x) = 0 or Q_2(x) = 0, while all R_v(x₋ᵥ) are positive. So the right side of (1) is 0, and this is P(x).

At last divide Q_1, …, Q_n by their common mass. The ratios do not change, and now the Q_v are laws. ∎

## 5. Closed forms

In both examples the state spaces are {0, 1}, and a_v is 1 and −1, up to sign. The weights below must be divided by their sum.

**Two opposite corners.** Let P(000) = w and P(111) = 1 − w with 0 < w < 1. Put

a = w/(1 − w), b = 1/(1 − √(1 − w)).

| | 000 | 111 | 100, 010, 001 | 011, 101, 110 |
|---|---|---|---|---|
| Q_1 | a | b | 1 | 0 |
| Q_2 = Q_3 | a + 1 | b − 1 | 0 | 1 |

The sum is a + b + 3 in both rows, and b > 1. For each of the three pairs, both rows give the same marginal: a + 1 at 00, b at 11, and 1 at 01 and at 10. So (1) gives at 000 the value a(a + 1)²/(a + 1)³ = a/(a + 1) = w, and at 111 the value b(b − 1)²/b³ = (1 − 1/b)² = 1 − w. At each of the other six points Q_1 or Q_2 is 0. For w = 3/4 we get a = 3 and b = 2. This is the example in the README.

**Two equal bits and a third quantity that is always 0.** Let P(000) = s² and P(110) = r² with s, r > 0 and s² + r² = 1. Put a = 1/(1 − s) and b = 1/(1 − r).

| | 000 | 110 | 101, 011 | 100, 010, 001, 111 |
|---|---|---|---|---|
| Q_1 | a | b | 1 | 0 |
| Q_2 = Q_3 | a − 1 | b − 1 | 0 | 1 |

The sum is a + b + 2 in both rows. The common marginals are

- first and second quantity: a at 00, b at 11, and 1 at 01 and 10;
- first and third, and also second and third: a at 00, b at 10, and 1 at 01 and 11.

So (1) gives a(a − 1)²/a³ = (1 − 1/a)² = s² at 000, and in the same way r² at 110. At the other six points it gives 0. For s = 3/5 and r = 4/5 the weights, times 2, are 5, 10, 2, 2 and 3, 8, 2, 2, 2, 2, with the sum 19.

**The same law without the second value.** Let now X_3 = {0}. Then P is not a product law, so by (B) it is not PF. One can see it directly. All factors are equal to one law Q on the four pairs, and (1) becomes P = Q²/(Q′Q″), where Q′ and Q″ are the marginals of the first and the second bit. P(00) and P(11) are positive, so Q(00) and Q(11) are positive. P is 0 at 01 and 10, so Q is 0 there. Then Q(00) = Q′(0) = Q″(0), and the right side is 1 at 00. But P(00) = s² < 1.

## 6. Remarks

- **The four kinds of factorization.** The paper writes MF, CF, PF, RF for marginal, consistent, projective and recursive factorization. It shows that over K_n MF = CF means independence, that every law is RF, and that over K_2 every law is PF. With (A): if all state spaces have at least two points, then over K_n, n ≥ 2, every law is PF. So MF = CF ⇒ PF = RF, and the first implication cannot be reversed. This is what the paper says for K_2.
- **What does not change.** The Example 3.3 of the paper is a law that is RF and not PF. It is about the circuit C_3, not about K_3, and it stands. So the diagram in Section 5 of the paper stays as it is. Its three open implications (from MF, CF and PF to RF) are not touched here.
- **The factors are not unique.** In (1) the denominators do not depend on the numbering of the factors. So one can exchange Q_1 and Q_2. In Section 4 they are different, so this gives other factors for the same law.
- **Two points are used only once,** in the choice of a_v. Part (B) shows that this assumption is needed.
- **Computing the factors.** F is convex, as z ln(z/r) is convex in (z, r), and Q_v and R_v depend on N in an affine way. So the factors come from a convex problem with one unknown for each point of S. We have no closed form for a general law on three bits.
- **Another proof.** The proof that was found at the start used supports of a special shape, a family of functions like F, and an argument with an intermediate value. The referee found the shorter way with one function F, with n different multiples of h. The form with only h⁺ and h⁻ is from the session that wrote this page.
