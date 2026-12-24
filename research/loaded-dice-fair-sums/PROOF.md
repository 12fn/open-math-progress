# Loaded dice with the sum of fair dice: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statement, Section 2 the translation into polynomials, Section 3 the construction for 12 and more sides, Section 4 the proof that small dice do not work, and Section 5 the version in which every side has a positive probability. The program [check.py](check.py) tests all steps with exact arithmetic.

## 1. The statement

A *die* with k sides shows 1, 2, …, k with probabilities p_1, …, p_k ≥ 0 that add up to 1. Some probabilities may be 0. The die is *fair* if all of them are 1/k, and *loaded* otherwise. Dice are thrown independently, and they may differ from each other.

**Theorem.** Let r ≥ 2 and k ≥ 1.

(a) There are r loaded dice with k sides whose sum has the same law as the sum of r fair dice if and only if k ≥ 12, or k = 10 and r is even.

(b) There are such dice with all probabilities positive if and only if k ≥ 13, or k = 12 and r is even.

**Corollary.** Suppose that only at least one of the r dice has to be loaded. Then this is possible if and only if k = 10 or k ≥ 12, for every r ≥ 2.

*Proof of the corollary.* Fair dice can be cancelled (divide by their polynomials in Section 2). So we need s loaded dice for some s with 1 ≤ s ≤ r. One loaded die alone cannot have the law of a fair one. If k = 10 or k ≥ 12, take s = 2. Otherwise no s ≥ 2 works by (a). ∎

If in addition all probabilities have to be positive, the same argument with (b) gives the condition k ≥ 12, for every r ≥ 2.

## 2. Translation into polynomials

Put C(x) = 1 + x + … + x^(k−1) and θ = π/k. A die has the polynomial p_1 + p_2 x + … + p_k x^(k−1). The polynomial of a sum is the product of the polynomials. So the product of the r polynomials must be C^r / k^r. This has a non-zero constant term and the degree r(k−1). Hence each of the r polynomials has a non-zero constant term and the exact degree k − 1. Multiply each polynomial by a constant so that its constant term is 1. Then we ask for

P_1 P_2 ⋯ P_r = C^r, all P_i of degree k − 1, with coefficients ≥ 0 and constant term 1, and all P_i ≠ C. (1)

Let n be the largest integer with 2n < k. For j = 1, …, n put

η_j = 2 cos(2jθ), q_j = 1 − η_j x + x².

Then C = q_1 q_2 ⋯ q_n for odd k, and C = (1 + x) q_1 q_2 ⋯ q_n for even k. The factors q_j have no real zeros. By unique factorisation over the real numbers, each P_i is a product of factors q_j, and of factors 1 + x if k is even. For even k the degree k − 1 is odd, so every P_i has at least one factor 1 + x. There are r of them in all, so every P_i has exactly one. Therefore P_i is given by its exponents

m = (m_1, …, m_n), with m_1 + … + m_n = n. (2)

The fair die has m = (1, …, 1). Equation (1) says that the r exponent vectors add up to (r, …, r). We call m *possible* if all coefficients of its polynomial are ≥ 0.

## 3. Twelve or more sides

Start with the fair die, take away the factor q_j, and put in q_i instead.

**Lemma 1.** Let i ≠ j be in {1, …, n}, and write c_i = cos(iθ), c_j = cos(jθ). So 0 < c_i, c_j < 1.

- If i > j, all coefficients of C q_i / q_j are positive.
- If i < j, all coefficients are at least min(1, (c_j − c_i²) / (c_j (1 − c_j))). So they are ≥ 0 if cos²(iθ) ≤ cos(jθ), and positive if cos²(iθ) < cos(jθ).

*Proof.* Put a = 2jθ. We have 1/q_j = Σ x^s sin((s+1)a) / sin a. As C = (1 − x^k)/(1 − x), the coefficient d_t of x^t in C/q_j is, for 0 ≤ t ≤ k − 3, the sum of these numbers for s = 0, …, t:

d_t = [cos(a/2) − cos((t + 3/2)a)] / (2 sin(a/2) sin a) = [c_j − u_t] / (4 (1 − c_j²) c_j), with u_t = cos((2t+3)jθ).

Since q_i = q_j + (η_j − η_i) x, we get C q_i / q_j = C + (η_j − η_i) x C/q_j. The first and the last coefficient are 1. The others are 1 + (η_j − η_i) d_t. Here η_j − η_i = 4(c_j² − c_i²), so they are

1 + (c_j² − c_i²)(c_j − u_t) / ((1 − c_j²) c_j).

If i > j, then c_i < c_j, and the smallest possible value is at u_t = 1. It is 1 − (c_j² − c_i²) / ((1 + c_j) c_j) = (c_j + c_i²) / (c_j (1 + c_j)) > 0. If i < j, then c_i > c_j, and the smallest possible value is at u_t = −1. It is 1 − (c_i² − c_j²) / ((1 − c_j) c_j) = (c_j − c_i²) / (c_j (1 − c_j)). ∎

**Lemma 2.** Let k ≥ 12. Then cos²(3θ) ≤ cos(4θ), with equality only for k = 12, and cos²(4θ) < cos(5θ).

*Proof.* We have cos(jθ) − cos²(iθ) = sin²(iθ) − 2 sin²(jθ/2). So we compare sin(iθ)/sin(jθ/2) with √2. The function y cot y is strictly decreasing for 0 < y < π. Hence, for α > β > 0, the quotient sin(αθ)/sin(βθ) is strictly decreasing for 0 < αθ < π, because its logarithmic derivative is (αθ cot(αθ) − βθ cot(βθ))/θ < 0. So it is enough to look at the largest angle θ = 15°, that is, k = 12.

- i = 3, j = 4: sin 45° / sin 30° = √2.
- i = 4, j = 5: sin² 60° = 3/4, and 2 sin² 37.5° = 1 − cos 75° = 1 − (√6 − √2)/4. This is less than 3/4, because √6 − √2 > 2.44 − 1.42 > 1. ∎

**The dice.** For k ≥ 12 we have n ≥ 5. By the two lemmas, the following dice are possible. None of them is fair.

- Two dice: C q_3/q_4 and C q_4/q_3. Their product is C².
- Three dice: C q_3/q_4, C q_4/q_5 and C q_5/q_3. Their product is C³.

Every r ≥ 2 can be written as 2a + 3b with integers a, b ≥ 0. Take a times the two dice and b times the three dice. This proves (a) for k ≥ 12. For k ≥ 13 all inequalities are strict, so all probabilities are positive. This is the first part of (b).

**Ten sides, r even.** Let φ = (1 + √5)/2. Then η_1, …, η_4 = φ, φ − 1, 1 − φ, −φ. The coefficients d_t of C/q_j satisfy d_t = 1 + η_j d_(t−1) − d_(t−2) for 0 ≤ t ≤ k − 3, with d_(−1) = d_(−2) = 0. This gives

C q_3/q_4 = 1 + φx² + x⁴ + x⁵ + φx⁷ + x⁹,

C q_4/q_3 has the coefficients 1, 2, 3−φ, 4−2φ, 5−2φ, 5−2φ, 4−2φ, 3−φ, 2, 1.

They are all ≥ 0, and the product is C². Take r/2 copies of both.

## 4. Fewer sides

**Lemma 3 (every k ≥ 3).** A possible die never contains the factor q_1 twice. So in every solution of (1), each of the r dice contains q_1 exactly once.

*Proof.* Let P = Σ a_t x^t be a possible die, with t = 0, …, k − 1 and a_0 = 1. Put s_t = t − (k−1)/2 and f(y) = Σ a_t exp(i s_t y) = exp(−i(k−1)y/2) P(exp(iy)). If q_1² divides P, then P has a double zero at exp(2iθ), so f′(2θ) = 0. This says that Σ a_t s_t exp(2i s_t θ) = 0. The imaginary part is

Σ a_t s_t sin(2 s_t θ) = 0.

But |2 s_t θ| ≤ (k−1)π/k < π. So s_t sin(2 s_t θ) ≥ 0 for every t, and it is positive for t = 0. As a_0 = 1, the sum is positive. This is a contradiction. The second sentence follows because the r exponents m_1 are at most 1 and add up to r. ∎

**The plan.** Now go on in the same way with q_2, then q_3, and so on. Suppose we know for some j that all r dice have m_1 = … = m_(j−1) = 1. If no possible die of this kind has m_j ≥ 2, then all r dice have m_j ≤ 1. These numbers add up to r, so m_j = 1 for all of them.

For the last index n nothing has to be shown: by (2), m_n = 1 if all others are 1. If this works for all j < n, then all dice are fair, and (1) has no solution. We do not need to know r.

**k ≤ 6.** For k ≤ 2 there is no q_j, and for k = 3, 4 there is only q_1. For k = 5, 6 we have n = 2, and Lemma 3 is enough.

**k = 7, …, 11.** We need the first coefficients of a die with the exponents m:

- a_1 = 1 − Σ (m_j − 1) η_j;
- a_2 = (a_1² − p)/2 with p = −1 + Σ (m_j − 1) η_j². Here p is the sum of the squares of the zeros. For C this is −1, and Σ (m_j − 1) = 0;
- for C q_i/q_j: a_3 = 1 + (η_j − η_i)(η_j + η_j²), because d_2 = 1 + η_j + (η_j² − 1).

The values of η_j are

| k | η_1 | η_2 | η_3 | η_4 | η_5 |
|---|---|---|---|---|---|
| 7 | 1.2470 | −0.4450 | −1.8019 | | |
| 8 | 1.4142 | 0 | −1.4142 | | |
| 9 | 1.5321 | 0.3473 | −1 | −1.8794 | |
| 10 | 1.6180 | 0.6180 | −0.6180 | −1.6180 | |
| 11 | 1.6825 | 0.8308 | −0.2846 | −1.3097 | −1.9190 |

The next table has all dice with m_1 = 1 whose first exponent different from 1 is at least 2, except the die 1,1,2,0 for k = 10, which comes below. Each die in the table has a negative coefficient. So (1) has no solution for k = 7, 8, 9, 11.

| k | exponents | negative coefficient |
|---|---|---|
| 7 | 1,2,0 | a_1 = −0.357 |
| 8 | 1,2,0 | a_1 = −0.414 |
| 9 | 1,2,0,1 | a_1 = −0.347 |
| 9 | 1,2,1,0 and 1,3,0,0 | a_1 = −1.227 and −2.574 |
| 9 | 1,1,2,0 | a_3 = −0.453 |
| 10 | 1,2,0,1 | a_1 = −0.236 |
| 10 | 1,2,1,0 and 1,3,0,0 | a_1 = −1.236 and −2.472 |
| 11 | 1,2,2,0,0 and 1,2,0,2,0 | a_1 = −2.775 and −0.725 |
| 11 | 1,2,0,0,2 | a_2 = −0.666 |
| 11 | 1,2,1,1,0 and 1,2,1,0,1 and 1,2,0,1,1 | a_1 = −1.750 and −1.141 and −0.115 |
| 11 | 1,3,1,0,0 and 1,3,0,1,0 and 1,3,0,0,1 | a_1 = −3.890 and −2.865 and −2.256 |
| 11 | 1,4,0,0,0 | a_1 = −5.006 |
| 11 | 1,1,2,1,0 and 1,1,2,0,1 and 1,1,3,0,0 | a_1 = −0.634 and −0.025 and −1.659 |
| 11 | 1,1,1,2,0 | a_3 = −0.074 |

The value −0.025 is 1 − η_3 + η_4 = 1 − 2cos(6π/11) + 2cos(8π/11) = −0.0251, so four digits are enough.

**k = 10.** Lemma 3 and the table show that all dice in (1) have m_1 = m_2 = 1. So m_3 + m_4 = 2, and a loaded die has the exponents (1, 1, 2, 0) or (1, 1, 0, 2). If all r dice are loaded, let e of them be of the first kind and f of the second. The exponents of q_3 add up to 2e = r. So r is even. This finishes the proof of (a). ∎

## 5. All probabilities positive

For k ≤ 11 and k ≠ 10 there is nothing to show, by (a). For k = 10 the die (1, 1, 2, 0) is needed, and it has four coefficients 0 (Section 3). So all probabilities can never be positive.

Let k = 12. Then η_1, …, η_5 = √3, 1, 0, −1, −√3, and

a_1 = 1 − (m_2 − 1) + (m_4 − 1) + √3 (m_5 − 1) for m_1 = 1.

We follow the plan of Section 4, now with positive coefficients. The case m_2 ≥ 2, with the values of m_2, …, m_5:

| m_2, …, m_5 | |
|---|---|
| 2,2,0,0 and 2,0,2,0 | a_1 = −1 − √3 and 1 − √3 |
| 2,0,0,2 | a_2 = 1 − √3, as a_1 = √3 − 1 and p = 2 |
| 2,1,1,0 and 2,1,0,1 and 2,0,1,1 | a_1 = −√3 and −1 and 0 |
| 3,1,0,0 and 3,0,1,0 and 3,0,0,1 | a_1 = −2 − √3 and −1 − √3 and −2 |
| 4,0,0,0 | a_1 = −3 − √3 |

The case m_2 = 1, m_3 ≥ 2: for m_3, m_4, m_5 = 2,1,0 and 2,0,1 and 3,0,0 we get a_1 = 1 − √3 and 0 and −√3.

No die in these lists has only positive coefficients. So all dice have m_1 = m_2 = m_3 = 1, and a loaded one has (m_4, m_5) = (2, 0) or (0, 2). As for k = 10, both kinds occur equally often, and r is even. On the other hand, C q_4/q_5 and C q_5/q_4 have only positive coefficients, by Lemmas 1 and 2. Take r/2 copies of both. This finishes the proof of (b). ∎

## 6. Remarks

- **Lemma 1 for two dice.** If cos²(iθ) ≤ cos(jθ) for some i < j ≤ n, then C q_i/q_j and C q_j/q_i are a pair for two dice. The test is sufficient but not necessary: for k = 10 it fails for all i < j, but the pair (3, 4) works.
- **The method of the source.** Behrends bounds |η_i − η_j| times a bound for |d_t| and uses r neighbouring zeros for r dice. This gives the bound 16(r − 1). Here two and three dice are enough as building blocks, so the bound does not grow with r.
- **Lemma 3 holds for every k.** So in every solution of (1) the characteristic function of each die has its first positive zero at 2π/k, and this zero is simple, however large k is. For other dice the first zero can be double: the die with the probabilities 1/4, 1/2, 1/4 has the polynomial (1 + x)²/4.
