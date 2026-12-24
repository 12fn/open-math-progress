# Matching the moments of the uniform law with mixed progressions: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statement, Section 2 turns the moments into one polynomial identity, Section 3 has the key estimate, Section 4 the existence, Section 5 the uniqueness, Section 6 the inequality, and Section 7 remarks on real numbers below 2. The program [check.py](check.py) tests the formulas and computes the constants.

## 1. The statement

For an integer p ≥ 2 let X be uniform on the p numbers p − 1, p − 3, …, 1 − p. Let p_1, …, p_n ≥ 2 be integers, and let X_1, …, X_n be independent, where X_j belongs to p_j. Let Y be uniform on [−1, 1], and Π = p_1 p_2 ⋯ p_n.

**Theorem.**

1. There are unique numbers a_1 > a_2 > … > a_n > 0 such that Z = a_1X_1 + … + a_nX_n has the same first 2n moments as Y.
2. Without the condition on the order there are exactly n! solutions with positive a_j. For each order of the indices, exactly one of them has the a_j decreasing in this order. In no solution are two of the a_j equal. The equations for the squares a_j² have no other solutions, also not in complex numbers.
3. For the solution in part 1,

 Σ_j (p_j − 1) |a_j − 1/(p_1⋯p_j)| < (9/20) · 1/Π.

The equations (1) below make sense for real numbers p_j > 1. The theorem holds for them with all real p_j ≥ 2.

**Corollary (integers p_j): the ruler.** Cut [−1, 1] into Π equal parts and number them from left to right. Then each part contains exactly one value of Z, in its interior, and the values come in the dictionary order of (X_1, …, X_n). In particular, all values lie strictly between −1 and 1.

*Proof of the corollary.* Put a_j⁰ = 1/(p_1⋯p_j) and a_0⁰ = 1. Then (p_j − 1)a_j⁰ = a_{j−1}⁰ − a_j⁰. The numbers Z⁰ = Σ_j a_j⁰X_j are the centres of the Π parts, in dictionary order: the largest one is Σ_j (p_j − 1)a_j⁰ = 1 − 1/Π, and a step to the next word changes Z⁰ by 2/Π. (If the places after j go from one end to the other end, the change is 2a_j⁰ − 2Σ_{k>j} (p_k − 1)a_k⁰ = 2a_n⁰.) By part 3 and |X_j| ≤ p_j − 1, the value Z differs from Z⁰ by less than (9/20)/Π. The half of a part has the length 1/Π. So Z lies in the same part. ∎

## 2. From moments to one polynomial identity

**Cumulants.** (The step to (1) is also in the source, Lemma 2, for equal p_j.) The mean of e^{saX} is sinh(pas)/(p sinh(as)), a geometric sum. The mean of e^{sY} is sinh(s)/s. Let L(s) = log(sinh(s)/s) = Σ_{k≥1} c_k s^{2k}, with c_k = 2^{2k−1}B_{2k}/(k(2k)!). The Bernoulli numbers B_{2k} are not 0, so no c_k is 0. The logarithm of the mean of e^{sZ} is Σ_j [L(p_j a_j s) − L(a_j s)], and for Y it is L(s). All odd moments of Z and Y are 0. The first 2n moments agree exactly if the first 2n coefficients of the logarithms agree. So the condition is

Σ_j (p_j^{2k} − 1) a_j^{2k} = 1 for k = 1, …, n.

**Notation.** Write P_j = p_j² and x_j = a_j². From now on the P_j are real numbers with **P_j ≥ 4**. The equations are

Σ_j (P_j^k − 1) x_j^k = 1 for k = 1, …, n. (1)

**The identity.** By (1), the n + 1 numbers P_1x_1, …, P_nx_n, 0 and the n + 1 numbers 1, x_1, …, x_n have the same power sums of the orders 1, …, n. By Newton's identities this means: their elementary symmetric functions of the orders 1, …, n are the same. So (1) is equivalent to

z ∏_j (z − P_jx_j) = (z − 1) ∏_j (z − x_j) + C, with C = (−1)ⁿ x_1x_2⋯x_n. (2)

The constant follows from z = 0. Put x_0 = 1, G(z) = ∏_{k=0}^{n} (z − x_k) and F = G + C. We need: the roots of F are P_1x_1, …, P_nx_n and 0.

**Another form.** For x_1, …, x_n ≠ 0 put H(z) = ∏_{k=0}^{n} |z/x_k − 1|. Then |G(z)| = |C| H(z). So H = 1 at every root of F.

## 3. The key estimate

Let t_j = x_j/x_{j−1} for j = 1, …, n. The *box* is the set of all x with x_0 = 1 and

0 < t_j ≤ 1/4 if n − j is odd, 0 < t_j ≤ 1/2 if n − j is even. (3)

**Lemma 1.** ∏_{m≥0} (1 − 2^{−3m−1})(1 − 2^{−3m−2}) > 1/3.

*Proof.* The product begins with (1 − 1/2)(1 − 1/4)(1 − 1/16)(1 − 1/32)(1 − 1/128)(1 − 1/256). With exact fractions, the first 24 factors have a product above 0.33603, and the other factors change it by less than 2^{−35} in proportion. ∎

**Lemma 2.** Let x be in the box, and let 0 ≤ i ≤ n − 1 with n − i odd. Then H(2x_i) > 1, and for i ≥ 1 also H(x_{i−1}/2) > 1.

*Proof.* Let z be one of the two points. By (3), t_i ≤ 1/4 for i ≥ 1, so x_i < 2x_i ≤ x_{i−1}/2 < x_{i−1}. In both cases z ≥ 2x_i, and z ≤ x_{i−1}/2 for i ≥ 1.

*Factors with k ≥ i.* The factor k = i is at least 2 − 1 = 1. As n − (i + 1) is even, t_{i+1} ≤ 1/2, and the factor k = i + 1 is at least 4 − 1 = 3. The later factors are larger than 3. So these factors have a product of at least 3.

*Factors with k < i.* They are 1 − z/x_k. We have z/x_{i−1} ≤ 1/2. The numbers x_{i−1}/x_{i−2} = t_{i−1}, t_{i−2}, t_{i−3}, … are at most 1/2, 1/4, 1/2, …. So z/x_k is at most 1/2, 1/4, 1/16, 1/32, 1/128, … for k = i − 1, i − 2, …. By Lemma 1 these factors have a product above 1/3. ∎

**Lemma 3.** Let x be in the box. Then F has n + 1 different real roots u_0 > u_1 > … > u_{n−1} > u_n = 0. For i ≤ n − 1,

- if n − i is odd: x_i < u_i < 2x_i,
- if n − i is even: x_i/2 < u_i < x_i.

*Proof.* 0 is a root by the choice of C. Take i ≥ 1 with n − i odd. For x_i < z < x_{i−1} the sign of G(z) is (−1)^i, because exactly i of the numbers x_k are larger than z. So G and C have opposite signs there. At x_i and at x_{i−1} we have F = C. At 2x_i and at x_{i−1}/2 we have |G| > |C| by Lemma 2, so F has the opposite sign. So there is a root u_i in (x_i, 2x_i) and a root u_{i−1} in (x_{i−1}/2, x_{i−1}). If n is odd, there is also i = 0: C < 0 and F(1) = C < 0, while G(2) > |C| by Lemma 2. So there is a root u_0 in (1, 2). This gives one root for each i = 0, …, n − 1. The intervals for different i do not meet, because x_i ≤ x_{i−1}/2, and 2x_i ≤ x_{i−1}/2 if n − i is odd. So the roots are different and positive, and u_0 > u_1 > … > u_{n−1}. Together with 0 these are n + 1 roots, and F has degree n + 1. ∎

## 4. Existence

Let β_j = 1/4 if n − j is odd and β_j = 1/2 if n − j is even. Let K be the set of all t = (t_1, …, t_n) with 1/(2P_j) ≤ t_j ≤ β_j. It is not empty, compact and convex. For t in K put x_j = t_1⋯t_j, take the roots u_i of Lemma 3, and define

T(t)_j = u_{j−1}/(P_j x_{j−1}).

By Lemma 3 with i = j − 1 and by P_j ≥ 4,

- if n − j is even: 1 < u_{j−1}/x_{j−1} < 2, so 1/P_j < T(t)_j < 2/P_j ≤ 1/2;
- if n − j is odd: 1/2 < u_{j−1}/x_{j−1} < 1, so 1/(2P_j) < T(t)_j < 1/P_j ≤ 1/4.

So T maps K into K. The roots of F are simple and depend continuously on t. So T is continuous, and by Brouwer's theorem it has a fixed point. There, x_j = t_jx_{j−1} = u_{j−1}/P_j, that is u_{j−1} = P_jx_j. So the roots of F are P_1x_1, …, P_nx_n and 0. This is (2), and so x solves (1). As t_j ≤ 1/2, we have x_1 > x_2 > … > x_n > 0.

**Every order.** Let π be a permutation of 1, …, n. The same argument for the numbers P_{π(1)}, …, P_{π(n)} gives a solution of (1) with x_{π(1)} > x_{π(2)} > … > x_{π(n)} > 0. Different permutations give different solutions, because the order of the coordinates is different. So (1) has at least n! solutions.

## 5. Uniqueness

The equations (1) are n polynomial equations in n unknowns, of the degrees 1, 2, …, n. Their parts of highest degree are Σ_j (P_j^k − 1)x_j^k. Suppose that all of them vanish at a complex point x. Then P_1x_1, …, P_nx_n and x_1, …, x_n have the same power sums of the orders 1, …, n. So they are the same numbers up to the order. But the largest absolute value in the first list is at least 4 times the largest one in the second list. So x = 0. Hence the system has no solution at infinity. By Bézout's theorem it has exactly 1 · 2 ⋯ n = n! complex solutions, counted with multiplicity.

We have found n! different ones. So these are all solutions, and each is simple. Exactly one of them has x_1 > x_2 > … > x_n > 0. Going back to a_j = √x_j, parts 1 and 2 of the theorem are proved. ∎

By this section, the solution in part 1 is the one in the box. So the bounds of Section 3 hold for it, with u_{j−1} = P_jx_j. We use this now.

## 6. The inequality

Let x be the solution with x_1 > … > x_n > 0. For i = 0, …, n − 1 let w_i = u_i/x_i. So

t_{i+1} = w_i/P_{i+1}, u_i/x_{i+1} = P_{i+1}, and H(u_i) = 1 is the equation

|w_i − 1| · ∏_{k>i} (u_i/x_k − 1) · V_i = 1, V_i = ∏_{k<i} (1 − u_i/x_k). (4)

**Step 1: the ratios t_j.** We have V_i > 1/3 for all i. For n − i odd this was shown in Lemma 2, because u_i < 2x_i. For n − i even, u_i < x_i and t_i ≤ 1/2, t_{i−1} ≤ 1/4, …. So the numbers u_i/x_k are at most 1/2, 1/8, 1/16, 1/64, …, and these are not larger than the numbers in Lemma 1.

Let i ≤ n − 3. The product of two neighbouring t_j is at most 1/8. So the factors k = i + 1, i + 2, i + 3 in (4) are at least 4 − 1 = 3, 4 · 2 − 1 = 7 and 4 · 8 − 1 = 31, and further factors are larger than 1. So |w_i − 1| < 3/(3 · 7 · 31) = 1/217. Hence t_j ≤ (218/217)/4 < 0.252 for j ≤ n − 2. Also t_{n−1} ≤ 1/4. So

t_j < 0.252 for all j ≤ n − 1. (5)

**Step 2: the last ratio.** Write w = w_{n−1} and p = p_n, P = p². We know 1 < w < 2. By (4) and (5), (w − 1)(P − 1)V_{n−1} = 1 with V_{n−1} ≥ ∏_{m≥1} (1 − 0.252^m w). So h(w) ≤ 1 for

h(w) = 3(w − 1) ∏_{m≥1} (1 − 0.252^m w).

The logarithm of h is concave on the interval [1.68, 2], and h(1.68) > 1, h(2) > 1 ([check.py](check.py), section 4). So h > 1 on this interval, and therefore **w < 1.68**. This gives t_n = w/P < 0.42. And V_{n−1} ≥ ∏_{m≥1} (1 − 1.68 · 0.252^m) > 1/c with c = 2.02. So

w − 1 < c/(P − 1). (6)

**Step 3: the product Π.** Compare the coefficients of z in (2). This gives Π² = P_1⋯P_n = 1 + Σ_j 1/x_j = S/x_n, with

S = Σ_{j=0}^{n} x_n/x_j ≤ 1 + 0.42(1 + 0.252 + 0.252² + …) < 1.5625, so √S < 1.25. (7)

**Step 4: the sum.** Let a_0 = 1, δ_j = p_ja_j − a_{j−1} and d_j = a_j − 1/(p_1⋯p_j), d_0 = 0. Then p_jd_j = d_{j−1} + δ_j. So (p_j − 1)|d_j| ≤ |d_{j−1}| + |δ_j| − |d_j|. We add this for j < n. Then

Σ_{j<n} (p_j − 1)|d_j| ≤ Σ_{j<n} |δ_j| − |d_{n−1}|, and (p_n − 1)|d_n| ≤ (1 − 1/p_n)(|d_{n−1}| + |δ_n|).

Together,

Σ_j (p_j − 1)|d_j| ≤ (1 − 1/p_n)|δ_n| + Σ_{j<n} |δ_j|. (8)

Here δ_{i+1} = √u_i − √x_i = a_i(√w_i − 1). We bound the three parts of Π times (8).

*The part j = n.* By (7) and x_n = w x_{n−1}/P we have Π a_{n−1} = p√(S/w). So the part is

(p − 1)√S (1 − 1/√w).

With v = w − 1 we have √(1 + v) ≤ 1 + v/2, so 1 − 1/√w ≤ v/(2 + v). By (6) this is at most c/(2(p² − 1) + c). Put q = p − 1 > 0. Then

(p − 1) · c/(2(p² − 1) + c) = c/(4 + 2q + c/q) ≤ c/(4 + 2√(2c)).

So this part is at most 1.25 · 2.02/(4 + 2√4.04) < 0.3149.

*The part j = n − 1 (for n ≥ 2).* Let i = n − 2, w' = w_i < 1, Q = P_{n−1} and ε = 1 − w'. In (4) there are two factors with k > i: Q − 1 and Q/t_n − 1. By (5), V_i ≥ ∏_{m≥1} (1 − 0.252^m) > 0.68. So ε ≤ 1/(3 · (4/0.42 − 1) · 0.68) < 0.058, and w' + √w' > 1.91. Further, Π a_i = √(S/(t_{n−1}t_n)) with t_{n−1} = w'/Q, and |√w' − 1| = ε/(1 + √w'). So the part is

√S · √Q √t_n / ((Q − 1)(Q − t_n) V_i (w' + √w')).

It decreases in Q and increases in t_n. With Q = 4 and t_n = 0.42 it is at most

1.25 · 2 · √0.42 / (3 · 3.58 · 0.68 · 1.91) < 0.1162.

*The parts j ≤ n − 2 (for n ≥ 3).* Let i = j − 1 ≤ n − 3, Q = P_{i+1} and X = x_{i+1}/x_n. By (5), 1/X ≤ 0.42 · 0.252^{n−i−2}. In (4), the factor k = i + 1 is Q − 1. The factor k = i + 2 is Q/t_{i+2} − 1 > 4/0.252 − 1 > 14.8. The factor k = n is QX − 1 ≥ 3X. Other factors with k > i are larger than 1. As |w_i − 1| < 1/217, the bound V_i > 0.68 holds here too, and w_i + √w_i > 1.98. With Π a_i = √(S · QX/w_i) and √Q/(Q − 1) ≤ 2/3, the part is at most

1.25 · (2/3) / (1.98 · 3 · 14.8 · 0.68 · √X).

The sum over i = n − 3, n − 4, … is a geometric sum with the ratio √0.252. It is below 0.0092.

Together: 0.3149 + 0.1162 + 0.0092 = 0.4403 < 9/20. ∎

## 7. Remarks

- **Equal p_j in the source.** There the polynomial with the roots 1/x_j is known explicitly: it is a truncated q-exponential series with q = p². So for equal p_j the uniqueness up to the order is clear at once, and the estimates in the source hold for all real p ≥ 2. The source finds its roots by sign changes. For mixed p_j we have no such formula. This is why Section 4 uses a fixed point, and Section 5 counts the solutions.
- **The constant.** The bound 9/20 is not the best one. For p_1 = … = p_n = 2, the sum in part 3 times Π is 0.154701, 0.249630, 0.281029, 0.289490 for n = 1, 2, 3, 4, and 0.292366 for n = 9. So no constant below 0.29236 is possible. In all tests, the largest value for a given n was at p_1 = … = p_n = 2. This is not proved. For equal p_j, the proof in the source ends with the bound 2p/(p² + p + 1). It is 4/7 for p = 2 and 6/13 for p = 3, and it is smaller than 9/20 for p ≥ 4.
- **Real numbers below 2, for n = 2.** Let A = P_1 − 1 > 0 and B = P_2 − 1 > 0. Put s = Ax_1. Then (1) becomes (1 + 1/A + 1/B)s² − (1 + 2/B)s + 1/B = 0, with the discriminant 1 − 4/(AB). So there are real solutions exactly if (p_1² − 1)(p_2² − 1) ≥ 4. For p_1 = p_2 this means p_1 ≥ √3.
- **Uniqueness can fail below 2.** For p_1 = √2 and p_2 = √6 we have 11s² − 7s + 1 = 0. The two solutions are x = (0.41982, 0.11604) and x = (0.21654, 0.15669). Both have x_1 > x_2. So in part 1 the condition p_j ≥ 2 cannot be dropped, and for p_1 = p_2 < √3 there is no real solution at all.
