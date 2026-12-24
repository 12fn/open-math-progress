# Norms of inverses of band matrices: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read the proofs. Theorems 1, 2 and 3 are also proved in Lean 4 for real matrices, see [lean/](lean/). The program [check.py](check.py) tests the formulas with exact fractions.

**Notation.** Matrices are real symmetric or complex Hermitian. ‖A‖₂ is the spectral norm, for a positive definite A the largest eigenvalue. ‖A‖_∞ is the largest row sum of absolute values. |x| is the Euclidean length. The *ratio* of A is ‖A⁻¹‖_∞ / ‖A⁻¹‖₂, and the *condition number* is κ = ‖A‖₂ ‖A⁻¹‖₂ ≥ 1. Neither changes if A is multiplied by a positive number. Indices run from 0 to n − 1.

## 1. The idea in two lines

Let M be positive semidefinite, with a kernel spanned by one vector v. For e → 0 the matrix e (M + eI)⁻¹ tends to the projection v v*/|v|², and e is the smallest eigenvalue of M + eI. So

**the ratio of M + eI tends to ‖v‖₁ ‖v‖_∞ / |v|².** (1)

Take v = (1, s, s, …, s). It is the kernel of the tridiagonal form (s x₀ − x₁)² + (x₁ − x₂)² + … + (x_(n−2) − x_(n−1))². With s = 1/√(n − 1) the number in (1) is (1 + √(n − 1))/2. It is not bounded, and the conjecture is false. The rest of the page makes this sharp.

## 2. An upper bound for all positive definite matrices

**Lemma 1.** For every positive definite n × n matrix A, ‖A⁻¹‖_∞ ≤ (1 + √n)/2 · ‖A⁻¹‖₂. For n ≥ 2 the inequality is strict.

*Proof.* Put P = A⁻¹ and N = ‖P‖₂. The eigenvalues of P are in (0, N], so those of T = 2P − N are in (−N, N], and |Tx| ≤ N |x|. Fix a row i. There are numbers ε_j of absolute value 1 with Σ_j |P_ij| = (Pε)_i. For P_ii > 0 this means ε_i = 1. So

2 Σ_j |P_ij| = (Tε)_i + N ε_i ≤ |Tε| + N ≤ N √n + N.

Suppose that equality holds. Then |Tε| = N√n and Tε = N√n e_i, where e_i is the unit vector. As T² ≤ N² and |Tε| = N|ε|, we get T²ε = N²ε, so √n T e_i = N ε. Hence T(ε − √n e_i) = −N (ε − √n e_i). For n ≥ 2 the vector ε − √n e_i is not zero. So −N is an eigenvalue of T, and 0 is one of P. This is impossible. ∎

For projections in place of A⁻¹/N the number and the use of 2P − I go back to A. Sobczyk (1941), as the review of that paper shows.

## 3. The matrices

Let n ≥ 2, 0 ≤ s ≤ 1 and e > 0. Let A = A(n, s, e) be the matrix of the form

⟨Ax, x⟩ = (s x₀ − x₁)² + Σ_(1 ≤ j ≤ n−2) (x_j − x_(j+1))² + e |x|². (2)

It is tridiagonal and positive definite. It has the eigenvector (1, s, …, s) with the eigenvalue e, and no smaller eigenvalue. So ‖A⁻¹‖₂ = 1/e. From (a − b)² ≤ 2a² + 2b² we get ‖A‖₂ ≤ 4 + e. Put L = n − 1 and

c = (1 + Ls)/(1 + Ls²).

**Lemma 2.** The ratio of A(n, s, e) is at least c / (1 + e n(n − 1)/2).

*Proof.* We give a vector u with u₀ = c/e and |(Au)_j| ≤ 1 + e n(n − 1)/2 for all j. This is enough: u = A⁻¹(Au), so u₀ ≤ ‖A⁻¹‖_∞ · max_j |(Au)_j|, and 1/e = ‖A⁻¹‖₂.

Put g = (1 − s)/(1 + Ls²). Then 0 ≤ g ≤ 1, and

g + cs = 1, c − s g L = 1. (3)

For 0 ≤ j ≤ L let w_j = g (Lj − j(j − 1)/2), and let u = (c/e)(1, s, …, s) + w. The numbers in the squares of (2) are

s u₀ − u₁ = −gL, u_j − u_(j+1) = w_j − w_(j+1) = −g(L − j) for 1 ≤ j ≤ L − 1.

Now read off the rows of A. By (3),

- row 0: (Au)₀ = s · (−gL) + e u₀ = c − s g L = 1;
- row j with 1 ≤ j ≤ L: (Au)_j = g(L − j + 1) − g(L − j) + e u_j = g + cs + e w_j = 1 + e w_j. For j = L the second term is 0, as it should be.

As w₀ = 0, all entries of Au are 1 + e w_j. For 0 ≤ j ≤ L the number Lj − j(j − 1)/2 is between 0 and its value L(L + 1)/2 at j = L. So 0 ≤ w_j ≤ n(n − 1)/2. ∎

## 4. Theorems 1 and 2

**Theorem 1.** For every n ≥ 1 the least upper bound of the ratio, over all positive definite n × n matrices and also over the tridiagonal ones only, is (1 + √n)/2.

*Proof.* The upper bound is Lemma 1. For n = 1 the ratio is 1. For n ≥ 2 take s = 1/(1 + √n). With q = √n we have L = (q − 1)(q + 1), so Ls = q − 1, Ls² = (q − 1)/(q + 1), and c = q (q + 1)/(2q) = (1 + q)/2. Let e → 0 in Lemma 2. ∎

**Theorem 2.** For all real C and b < 5/4 there is a tridiagonal positive definite matrix A with ‖A‖₂ = 1 and ‖A⁻¹‖_∞ > C ‖A⁻¹‖₂^b.

*Proof.* Take the same s and e = 2/(n(n − 1)). By Lemma 2 the ratio is at least (1 + √n)/4. The condition number satisfies κ ≤ (4 + e)/e = 1 + 2n(n − 1) ≤ 2n². So

ratio > √n/4 ≥ (κ/2)^(1/4)/4 > κ^(1/4)/5. (4)

Divide A by ‖A‖₂. The ratio and κ do not change, and now ‖A⁻¹‖₂ = κ. So ‖A⁻¹‖_∞ > κ^(5/4)/5. For n → ∞ also κ → ∞, because κ ≥ 1/e: the last diagonal entry of the undivided matrix is 1 + e, so its norm is at least 1. As b < 5/4, for large n this is more than C κ^b. ∎

**Corollary.** Let C, a, b be real, and suppose that ‖A⁻¹‖_∞ ≤ C ‖A‖₂^a ‖A⁻¹‖₂^b for all tridiagonal positive definite matrices A. Then b = a + 1 and b ≥ 5/4.

*Proof.* C must be positive. For the 1 × 1 matrix (t) the inequality says 1 ≤ C t^(a − b + 1). For t → 0 and t → ∞ this gives a − b + 1 = 0. The rest is Theorem 2. ∎

By Theorem 3 below, such a C exists for a = 1/4 and b = 5/4, and then for all b ≥ 5/4 with a = b − 1, because κ ≥ 1.

## 5. A better constant: 1/2

**Proposition.** For every number h < 1/2 there are tridiagonal positive definite matrices with κ as large as we like and ratio > h κ^(1/4).

*Proof.* We put the peak in the middle, with L further indices on both sides. Number them j = 1, …, L on each side, starting next to the peak 0. Let A belong to the form that has (s x₀ − x₁)² + (x₁ − x₂)² + … + (x_(L−1) − x_L)² for both sides, plus e |x|². As before, for 0 < s ≤ 1 we have ‖A⁻¹‖₂ = 1/e and ‖A‖₂ ≤ 4 + e.

Let 1/3 < q < 1 and e = q + 1/q − 2 = (1 − q)²/q. Put c_j = q^(L + 1/2 − j) + q^(j − L − 1/2). Then c_(j−1) − 2c_j + c_(j+1) = e c_j and c_(L+1) = c_L. So c₀ − c₁ = e (c₁ + … + c_L). Write r = (c₁ + … + c_L)/c₀.

We solve Au = (1, …, 1) with u₀ = X/e and u_j = (1 − β c_j)/e on both sides. The rows j ≥ 2 hold for every β. Row 1 holds if s u₀ is equal to (1 − β c₀)/e, that is sX = 1 − β c₀. Then s u₀ − u₁ = −β(c₀ − c₁)/e = −β r c₀. Row 0 says −2sβ r c₀ + X = 1. Together X = 1 + 2sr(1 − sX), so

X = (1 + 2sr)/(1 + 2s²r). (5)

Then u₀ is a row sum of A⁻¹, and the ratio is at least e u₀ = X. For L → ∞ we have r → q + q² + … = q/(1 − q) =: R. Choose s with 2s²R = 1. As q > 1/3, s < 1. Then X → (1 + √(2R))/2. Further κ ≤ (4 + e)/e, and

(2R)² · e/(4 + e) = 4q/(4 + e) → 1 for q → 1.

So √(2R)/κ^(1/4) is at least a number that tends to 1. For q → 1 the ratio tends to infinity, and by Theorem 3 also κ. ∎

The program compares (5) with exact solutions.

## 6. Demko's inequality with the constant 2

Say that i and j are *neighbours* if A_ij ≠ 0. Let d(i, j) be the smallest number of steps from i to j along neighbours (infinite if there is no way).

**Theorem 3.** Let A be positive definite. Suppose that for some k, for every i and every m ≥ 1, at most km indices j have d(i, j) ≤ m. Then

‖A⁻¹‖_∞ ≤ 2 √k ‖A‖₂^(1/4) ‖A⁻¹‖₂^(5/4).

*Remark on the condition.* The review counts the non-zero entries in the rows of A^m. An entry (A^m)_ij with d(i, j) > m is always 0. Entries with d(i, j) ≤ m can vanish by cancellation, so our condition asks for a little more. For a matrix with A_ij = 0 for |i − j| > b both conditions hold with k = 3b, because 2bm + 1 ≤ 3bm.

*Proof.* Write a = ‖A‖₂, μ = ‖A⁻¹‖₂ and κ = aμ ≥ 1. Fix i. Let e_i be the unit vector and g = A⁻¹e_i. We bound Σ|g_j|. All j with d(i, j) = ∞ have g_j = 0 and can be left out: A splits into blocks, and for the block of i the numbers ‖A‖₂ and ‖A⁻¹‖₂ are not larger than for A. Let D be the diagonal matrix with the entries δ_j = d(i, j). Then D e_i = 0. If A_jl ≠ 0, then δ_j − δ_l is −1, 0 or 1.

*Step 1: the commutator.* Let S be the matrix with the entries i(δ_j − δ_l)A_jl, where i is the imaginary unit. It is Hermitian. We claim

|⟨Sy, y⟩|² ≤ a |y|² ⟨Ay, y⟩ for every y. (6)

For real θ let U be the diagonal matrix with the entries exp(iθδ_j). Then f(θ) = ⟨U A U* y, y⟩ is between 0 and M = a|y|². It is the sum of A_jl exp(iθ(δ_j − δ_l)) times a number that does not depend on θ. So f(θ) = C₀ + α cos θ + β sin θ with real C₀, α, β, and f′(0) = β = ⟨Sy, y⟩. With ρ = √(α² + β²) the bounds on f say ρ ≤ C₀ and C₀ + ρ ≤ M. So

β² = (ρ + α)(ρ − α) ≤ (C₀ + α)(M − C₀ − α) ≤ f(0) M,

which is (6).

*Step 2: the weighted length.* Put y = A^(−1/2)z in (6). As |y|² ≤ μ|z|² and ⟨Ay, y⟩ = |z|², the Hermitian matrix B = A^(−1/2) S A^(−1/2) has ‖B‖₂ ≤ √(aμ). Now S = i(DA − AD). So S g = i(D e_i − A D g) = −i A D g, and D g = i A⁻¹ S g = i A^(−1/2) B A^(−1/2) e_i. Hence

|Dg| ≤ √μ · √(aμ) · √μ = μ √κ, and |g| ≤ μ. (7)

*Step 3: Cauchy–Schwarz.* Put R = √κ ≥ 1 and h(m) = R²/(R² + m²). By (7),

(Σ|g_j|)² ≤ Σ_j h(δ_j) · Σ_j (1 + δ_j²/R²)|g_j|² ≤ 2μ² Σ_j h(δ_j). (8)

*Step 4: counting.* Let N_m be the number of j with δ_j ≤ m. Then N₀ ≤ N₁ ≤ k and N_m ≤ km for m ≥ 1. The function h decreases to 0. Summation by parts gives

Σ_j h(δ_j) = Σ_(m ≥ 0) N_m (h(m) − h(m + 1)) ≤ k [h(0) − h(1) + Σ_(m ≥ 1) m (h(m) − h(m + 1))] = k [1 + h(2) + h(3) + …].

As h decreases, h(2) + h(3) + … ≤ ∫₁^∞ h(x) dx = R (π/2 − arctan(1/R)). With x = 1/R ≤ 1 the bracket is at most R (x + π/2 − arctan x). The function x − arctan x increases, so this is at most R (1 + π/4) < 2R. So Σ_j h(δ_j) ≤ 2kR, and (8) gives Σ|g_j| ≤ 2 √k μ √R = 2 √k μ κ^(1/4). ∎

**Tridiagonal matrices.** Here δ_j can be replaced by |i − j|, and each value m ≥ 1 occurs at most twice. So Σ_j h(δ_j) ≤ Σ over all integers m of R²/(R² + m²) = πR coth(πR) ≤ πR coth π. By (8) the ratio is at most √(2π coth π) κ^(1/4) < 2.52 κ^(1/4).

The Lean proof uses real vectors in Step 2 and no square root of A.

## 7. Bounded integers, and diagonal 1

Let m ≥ 1, N = 4^m, and let M be the matrix of the form

Σ_(j < m) (x_j − 2x_(j+1))² + Σ_(m ≤ j < m + N) (x_j − x_(j+1))².

M is tridiagonal with integer entries between −2 and 5. Its kernel is spanned by v = (2^m, …, 4, 2, 1, 1, …, 1), with N + 1 ones at the end. We have ‖v‖₁ ≥ 4^m, ‖v‖_∞ = 2^m and |v|² = (4^(m+1) − 1)/3 + 4^m ≤ (7/3) 4^m. By (1), the ratio of M + eI tends to at least (3/7) 2^m for e → 0.

The diagonal entries of M are between 1 and 5. Let Δ be the diagonal matrix with these entries. Then M′ = Δ^(−1/2) M Δ^(−1/2) has only ones on the diagonal, and its kernel is spanned by v′ = Δ^(1/2)v. Here ‖v′‖₁ ≥ ‖v‖₁, ‖v′‖_∞ ≥ ‖v‖_∞ and |v′|² ≤ 5|v|². So the ratio of M′ + eI tends to at least (3/35) 2^m. The matrix (M′ + eI)/(1 + e) has the same ratio and only ones on the diagonal. So also for tridiagonal matrices with diagonal 1 there is no constant.
