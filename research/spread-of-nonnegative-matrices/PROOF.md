# The spread of a nonnegative matrix with a zero on the diagonal: the proofs

This page belongs to [README.md](README.md). Section 2 has the lower bound, Section 3 the exact values for n ≤ 5, Section 4 the constants of Kingman, Section 5 the strict inequality for n ≥ 6, Section 6 the certificates for n = 7, 8, 11. Section 2 and Section 3 are also in [Lean 4](lean/README.md).

## 1. Notation

Let n ≥ 2 and let A = (a_ij) be a nonnegative n × n matrix with a_11 = 0 and spectral radius r(A) > 0. Let λ_1, …, λ_n be its eigenvalues, with multiplicity. The spread s(A) is the largest |λ_i − λ_j|. By the theorem of Perron and Frobenius, r(A) is an eigenvalue. Let k_n be the infimum of s(A)/r(A). (The zero may stand at any place of the diagonal. Renumbering moves it to a_11.)

Both s and r are multiplied by c if A is multiplied by c > 0. So we may take r(A) = 1.

## 2. The lower bound

**Theorem 1.** Let D_n be the largest of the numbers [m + √(m(n−1)(n−m))]/n, m = 1, …, n−1. Then k_n ≥ 1/D_n ≥ 2/(1+√n).

**Proof.** Let r(A) = 1 and s = s(A). Put q_i = 1 − a_ii and x_i = 1 − Re λ_i. Then q_1 = 1. As |λ_i| ≤ 1 and 1 is an eigenvalue, 0 ≤ x_i ≤ s, and one of the x_i is 0. Three facts:

- Σ x_i = Σ q_i. Both are n minus the trace of A.
- Σ x_i² ≥ Σ q_i². Indeed (Re z)² ≥ Re z² gives Σ x_i² ≥ Re Σ (1 − λ_i)² = tr (I − A)². This trace is Σ q_i² plus the sum of the products a_ij a_ji over i ≠ j, and these are not negative.
- Σ q_i² ≥ 1 + (Σ x_i − 1)²/(n−1). This is the inequality of Cauchy and Schwarz for q_2, …, q_n, whose sum is Σ x_i − 1.

Together, (n−1) Σ x_i² ≥ (n−1) + (Σ x_i − 1)². (1)

So the x_i are not all 0, and s > 0. Write x_i = s y_i and t = 1/s. Then 0 ≤ y_i ≤ 1, one of the y_i is 0, and (1) says

f(y) := (n−1) Σ y_i² − (Σ y_i − t)² − (n−1) t² ≥ 0.

As a function of a single y_i, f is a quadratic polynomial with leading coefficient n − 2 ≥ 0. So it is convex in each variable, and it does not get smaller if y_i is moved to one of the ends 0 or 1, the better one. We do this for one variable after the other, but leave the one that is 0 as it is. At the end m of the y_i are 1 and the others 0, with 0 ≤ m ≤ n−1, and still f ≥ 0. That is

n t² − 2mt + m² − (n−1)m ≤ 0. (2)

For m = 0 this is impossible, as t > 0. For m ≥ 1 it gives t ≤ [m + √(m(n−1)(n−m))]/n ≤ D_n. So s ≥ 1/D_n.

It remains to show D_n ≤ (1+√n)/2. With z = m/n the number is z + √(n−1) √(z(1−z)). Put z = (1 + cos θ)/2. Then it is 1/2 + (cos θ + √(n−1) sin θ)/2 ≤ 1/2 + √n/2. ∎

**A shorter way to 2/(1+√n).** Let X = Σ x_i. As x_i² ≤ s x_i, (1) gives X² − (2 + (n−1)s) X + n ≤ 0. So the discriminant is not negative: 2 + (n−1)s ≥ 2√n, hence s ≥ 2(√n − 1)/(n−1) = 2/(1+√n).

## 3. The exact values for n = 2, 3, 4, 5

**Theorem 2.** k_n = n/(2(n−1)) for n = 2, 3, 4, 5.

**Proof.** For m = n−1 the number in Theorem 1 is 2(n−1)/n. For n ≤ 5 it is the largest one:

| n | m = 1 | m = 2 | m = 3 | m = 4 |
|---|---|---|---|---|
| 2 | **1** | | | |
| 3 | 1 | **4/3** | | |
| 4 | 1 | 1.366 | **3/2** | |
| 5 | 1 | 1.380 | 1.580 | **8/5** |

So k_n ≥ n/(2(n−1)). Drnovšek's matrix has the entries a_{i,i+1} = n−i, a_ii = n for i ≥ 2, a_ij = 2 if i−j is positive and even, and 0 elsewhere. Its eigenvalues are 2(n−1), once, and n−2, taken n−1 times. So the quotient is n/(2(n−1)). For n = 4 and n = 5 these are

```
0 3 0 0        0 4 0 0 0
0 4 2 0        0 5 3 0 0
2 0 4 1        2 0 5 2 0
0 2 0 4        0 2 0 5 1
               2 0 2 0 5
```

with the characteristic polynomials (x−6)(x−2)³ and (x−8)(x−3)⁴. ∎

The four states in README.md come from the first matrix A: the vector (1, 2, 2, 2) is an eigenvector for 6, and the jump rates are a_ij v_j/v_i with v = (1, 2, 2, 2).

## 4. Kingman's constants

A *Q-matrix* here is a real N × N matrix with q_ij ≥ 0 for i ≠ j and row sums ≤ 0. Its norm ‖Q‖ is the largest sum of the absolute values in a row. Let κ_N be the supremum of ‖Q‖ over all Q-matrices whose eigenvalues have real part ≥ −1. This is k_N in Kingman's Theorem 3.

**Corollary.** κ_N ≤ 1 + √N. For N = 2, 3, 4, 5, κ_N = 4(N−1)/N, that is 2, 8/3, 3, 16/5.

**Proof.** Let N ≥ 2, q_i = −q_ii ≥ 0 and let q = q_1 be the largest of them. The sum of the absolute values in row i is at most 2q_i. So ‖Q‖ ≤ 2q. The discs of Gershgorin show that all eigenvalues have real part ≤ 0. Put x_i = −Re λ_i, so 0 ≤ x_i ≤ 1. As in Section 2,

(N−1) Σ x_i² ≥ (N−1) q² + (Σ x_i − q)².

Now none of the x_i has to be 0. With x_i² ≤ x_i the shorter way of Section 2 gives X² − (N − 1 + 2q) X + Nq² ≤ 0 for X = Σ x_i. So N − 1 + 2q ≥ 2√N q and q ≤ (1+√N)/2. For N = 1, ‖Q‖ ≤ 1.

With the corners instead, q ≤ [m + √(m(N−1)(N−m))]/N for some m with 1 ≤ m ≤ N, or q = 0. The case m = N, which could not occur in Section 2, gives q ≤ 1. So for N ≤ 5, q ≤ 2(N−1)/N by the table in Section 3.

This value is reached. Take Drnovšek's matrix A with its positive eigenvector v for the eigenvalue 2(N−1), and let D be the diagonal matrix of v. Then Q = (D⁻¹AD − 2(N−1)I)/N has row sums 0 and the eigenvalues 0 and −1. As a_11 = 0, the first row has the entry −2(N−1)/N, and so the norm is 4(N−1)/N. ∎

For N = 3 this is Kingman's example (5.14), divided by 3.

**Diagonal entries.** Kingman's (5.13) is about a real N × N matrix A that is nonnegative outside the diagonal. Let ρ be its largest real eigenvalue and σ the smallest real part of an eigenvalue. No eigenvalue has a real part larger than ρ. Then (5.13) says a_ii ≥ ρ − 2√N (ρ − σ). The proof of Theorem 1, with q_i = ρ − a_ii and x_i = ρ − Re λ_i ≤ ρ − σ, gives a_ii ≥ ρ − (1+√N)(ρ − σ)/2 for N ≥ 2.

**With the inverse.** Let ‖e^{−Q}‖ ≤ M. The spectral radius of e^{−Q} is then at most M, so all eigenvalues of Q have real part ≥ −ln M. Kingman concludes ‖Q‖ ≤ κ_N ln M. So ‖Q‖ ≤ (1+√N) ln M.

## 5. Strict inequality for n ≥ 6

**Theorem 3.** k_n > 1/D_n for all n ≥ 6.

**Proof. The infimum is reached** by a stochastic matrix P with p_11 = 0. Take matrices A_1, A_2, … whose quotients tend to k_n. Small changes make all entries outside the diagonal positive, and the quotients still tend to k_n, because the eigenvalues depend continuously on the matrix. Such a matrix A has a positive eigenvector v for r = r(A). The matrix with the entries a_ij v_j/(r v_i) is stochastic, has the eigenvalues of A divided by r, and still has the zero at place (1,1). The stochastic matrices form a compact set, so a part of the sequence converges. The limit P has spectral radius 1 and spread k_n.

**Suppose s(P) = 1/D_n.** Then t = D_n in Section 2. So f ≤ 0 at every corner, and f(y) ≥ 0 for the y that belongs to P. For n ≥ 3, f is strictly convex in each variable. If some y_i were not 0 or 1, one could reach a corner with f > 0. So all y_i are 0 or 1, and f(y) = 0. Then all inequalities in Section 2 are equalities. In particular all eigenvalues are real. So P has the eigenvalue 1, taken n−m times, and the eigenvalue 1−s, taken m times, where (2) is an equality for t = D_n.

For n ≥ 6, m = n−2 gives a larger number than m = n−1, because 2(n−1)(n−2) > n², that is n² − 6n + 4 > 0. So m ≤ n−2, the eigenvalue 1 is at least double, and s < n/(2(n−1)) < 1.

Call two states equivalent if each can be reached from the other. Let T be the block of P that belongs to the class of state 1, and let h be its size. Its eigenvalues are among those of P.

*The class is closed (it cannot be left).* Then T is stochastic and irreducible, so 1 is a simple eigenvalue of T. For P the multiplicity of 1 is the number of closed classes. So there is another closed class, and h ≤ n−1. Also h ≥ 2, because p_11 = 0. T has the eigenvalue 1 once and 1−s taken h−1 times. The inequality (1) for T, with h−1 of the x_i equal to s and one equal to 0, is

(h−1)² s² ≥ (h−1) + ((h−1)s − 1)², that is 2(h−1) s ≥ h.

So s ≥ h/(2(h−1)) > n/(2(n−1)), a contradiction.

*The class is not closed.* Then r(T) < 1, so all h eigenvalues of T are 1−s. T has a zero on the diagonal, so the inequality of Cauchy and Schwarz for the other h−1 diagonal entries gives (tr T)² ≤ (h−1) Σ t_ii² ≤ (h−1) tr T². (For h = 1, T = 0.) So h²(1−s)² ≤ (h−1) h (1−s)², and this forces s = 1, a contradiction. ∎

## 6. Drnovšek's matrices are not optimal from n = 7 on

**Theorem 4.** k_7 < 0.5715, k_8 < 0.5455 and k_11 < 0.4987. So k_n < n/(2(n−1)) for all n ≥ 7, and k_n < 1/2 for all n ≥ 11.

**Proof.** The file [matrices.json](matrices.json) has three rational matrices B of size 7, 8 and 11 (row, column, numerator; the denominator is 10²⁴). Their entries outside the diagonal are not negative. The smallest diagonal entry is b_11 = −c. So A = B + cI is nonnegative with a_11 = 0. The program [check.py](check.py) proves with exact fractions:

- all eigenvalues of B have modulus less than ρ. This is the test of Schur and Cohn for the characteristic polynomial;
- the characteristic polynomial of B is negative at l. As it is positive for large x, B has a real eigenvalue larger than l.

So s(A) = s(B) < 2ρ and r(A) > c + l, and k_n < 2ρ/(c + l).

| n | c (rounded) | ρ | l | 2ρ/(c+l) is less than |
|---|---|---|---|---|
| 7 | 2.500203 | 1.00001 | 0.99999 | 0.5715 |
| 8 | 2.666928 | 1.0001 | 0.99999 | 0.5455 |
| 11 | 3.022714 | 1.003 | 0.99999 | 0.4987 |

If a 1 × 1 block with the entry r(A) is added to A, neither the spread nor the spectral radius changes. So k_{n+1} ≤ k_n. The bound for 7 is less than 7/12, the bound for 8 is less than n/(2(n−1)) for n = 8, 9, 10, and the bound for 11 is less than 1/2. ∎

**A matrix to try.** For n = 7, ten decimals are enough to get below 7/12 = 0.5833. The entries of B that are not 0:

```
b11 = -2.5002028905   b12 = 2.0004398193   b16 = 1.4997630203
b22 = -0.3371684286   b24 = 1.3371684329
b33 =  0.1833643548   b36 = 0.8166356986
b41 =  0.5183943934   b44 = -0.3371691795   b45 = 0.8187748159
b52 =  1.2263070937   b55 = -0.2263070122
b66 = -0.0158518569   b67 = 1.0158517720
b71 =  0.6811787713   b73 = 0.3346732413    b77 = -0.0158520817
```

Here ρ = 1.006 and l = 0.999 are possible, and the quotient is less than 0.575. The eigenvalues are close to 1, 0.751 and −1. The last one is almost a fivefold eigenvalue, so rounding moves it a lot. This is why so many decimals are needed.

The matrices were found by a numerical search. We do not claim that they are the best ones.
