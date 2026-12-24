# The Perron root of the layer-cake comparison matrices of even order: the proof

This page belongs to [README.md](README.md), which also has the full references. Status (24 December 2026): refereed by another AI session, not by a human expert. Section 1 has the theorem, Section 2 the eigenvector, Section 3 three facts on one function, Section 4 the bounds, Section 5 the growth in x and n, Section 6 the consistency index, Section 7 the links to known results. Sections 1 to 5 are also in [Lean 4](lean/README.md), for even orders.

## 1. The theorem

Let x > 1 and n ≥ 2. The matrix A = LPC(x, n) has the entries a_ii = 1. For j > i the entry a_ij is x if j − i is odd, and 1/x if j − i is even. Below the diagonal a_ji = 1/a_ij. Its Perron root is λ. We use one known fact:

**(P)** A matrix with positive entries has exactly one eigenvalue with a positive eigenvector. This is its Perron root. No other eigenvalue has a larger modulus.

Put y = 1/x and

c = (x + y)/2, s = (x − y)/2, a = (n − 1)c.

Then c > s > 0 and c² − s² = 1. The numbers in (13) of the paper are r = a − s and R = a + s. So their harmonic mean is H = a − s²/a and their geometric mean is G = √(a² − s²).

For 0 < ρ < 1 let T_n(ρ) = ((1+ρ)^n − (1−ρ)^n) / ((1+ρ)^n + (1−ρ)^n). This is tanh(n artanh ρ).

**Theorem.** Let n ≥ 4 be even and x > 1.

1. The number m = λ − 1 + c satisfies m(nc − m) = c s T_n(s/m).
2. 1 + a − s²/a < λ < 1 + √(a² − s²).
3. λ is strictly increasing in x, and strictly increasing in n.

Parts 2 and 3 are Hypothesis 6, with strict inequalities. The proof below is complete in itself. Several parts also follow from known results, see Section 7.

## 2. The eigenvector

**Two identities.** Add two neighbouring rows i and i + 1 of A. For every column j other than i and i + 1, one entry is x and the other is y. So the sum of the rows has the entries x + y, except 1 + y in column i and x + 1 in column i + 1. For a vector v with the sum V of its entries this means

(Av)_i + (Av)_{i+1} = 2cV + (1 − x)v_i + (1 − y)v_{i+1}. (1)

Now subtract the last row from the first row. As n is even, all entries cancel except in the first and the last column:

(Av)_1 − (Av)_n = (1 − y)v_1 + (x − 1)v_n. (2)

**The vector.** Let m > c be a solution of

m(nc − m) = c s T_n(s/m). (3)

Put q = (m + s)/(m − s) > 1 and

v_i = 1 + (q − 1)/(1 + q^n) · (−q)^{i−1}, i = 1, …, n.

*It is positive.* We have (q − 1)q^{i−1} ≤ q^n − q^{n−1} < 1 + q^n.

*It is an eigenvector* for λ = m − c + 1. Let e = Av − λv. We need e = 0.

- The sum. As n is even, the sum of (−q)^{i−1} over i is −(q^n − 1)/(q + 1). So V = n − (q−1)/(q+1) · (q^n−1)/(q^n+1). Here (q−1)/(q+1) = s/m, and (q^n−1)/(q^n+1) = T_n(s/m). By (3), V = n − (s/m) T_n(s/m) = m/c.
- Neighbours. We have λ − 1 + x = m + s and λ − 1 + y = m − s. By (1), e_i + e_{i+1} = 2cV − (m + s)v_i − (m − s)v_{i+1}. Insert v_{i+1} − 1 = −q(v_i − 1) and (m − s)q = m + s. Then (m + s)v_i + (m − s)v_{i+1} = 2m = 2cV. So e_{i+1} = −e_i.
- First and last. By (2), e_1 − e_n = (m + s)v_n − (m − s)v_1. This is 0, because v_1 = (q^n + q)/(1 + q^n) and v_n = (1 + q^{n−1})/(1 + q^n), so v_1 = q v_n.

By the second point e_n = −e_1, as n is even. By the third point e_n = e_1. So e_1 = 0, and then e = 0.

**There is a solution.** At m = (n − 1)c the left side of (3) is (n − 1)c² > c s > c s T_n. At m = nc it is 0 < c s T_n. So (3) has a solution between them. By (P) it gives the Perron root. This proves part 1. As (P) allows only one such λ, (3) has only one solution m > c.

We have also seen

(n − 1)c < m < nc. (4)

## 3. Three facts on T_n

The addition rule of tanh is T_{k+1} = (T_k + ρ)/(1 + ρT_k), with T_0 = 0. It follows that 0 < T_k < 1 for k ≥ 1. The three facts are for 0 < ρ < 1.

**(a)** T_k ≤ kρ. Indeed T_{k+1} ≤ T_k + ρ.

**(b)** T_k ≥ kρ/D_k with D_k = 1 + (k² − 1)ρ²/3. This is true for k = 0 and k = 1. The step from k ≥ 1 to k + 1: T_{k+1} grows with T_k. So we may insert the lower bound for T_k, and T_{k+1} ≥ ρ(k + D_k)/(D_k + kρ²). This is at least (k+1)ρ/D_{k+1}, because with z = ρ²/3

(k + D_k)D_{k+1} − (k + 1)(D_k + kρ²) = z²(k² − 1)(k² + 2k) ≥ 0.

**(c)** If ρ < ρ′ < 1, then T_k(ρ) ≤ T_k(ρ′) and T_k(ρ′)/ρ′ ≤ T_k(ρ)/ρ. Write T, T′ for the two values. The first claim follows by induction from the rule, which grows with T_k and with ρ. For the second one, T_{k+1}/ρ = (T_k/ρ + 1)/(1 + ρT_k). When ρ grows, the numerator does not grow, and the denominator does not fall.

## 4. The bounds

Let t = m/c, σ = s/c < 1 and ρ = s/m = σ/t. By (4), n − 1 < t < n. Equation (3) reads t(n − t) = σT_n(ρ). Let ν = λ − 1 = m − c. Then a − ν = nc − m = c(n − t).

**Lower bound.** As σT_n < 1 and t > n − 1, we get n − t < 1/(n − 1). So t² > (n − 1/(n−1))² > n² − 2n/(n − 1) ≥ n² − n, as n ≥ 3. By (a), t(n − t) ≤ σ · nσ/t. Hence

n − t ≤ nσ²/t² < σ²/(n − 1).

Multiply by c: a − ν < s²/a. This is λ > 1 + H.

**Upper bound.** We need ν² < a² − s², that is (a − ν)(a + ν) > s². Here a + ν = c(t + n − 2). After division by c² the claim is (n − t)(t + n − 2) > σ². Insert n − t = σT_n/t and σ = tρ. The claim becomes

(T_n/ρ)(t + n − 2) > t². (5)

By (b) and ρ < 1/t, T_n/ρ ≥ n/(1 + (n² − 1)/(3t²)). So (5) follows from

g(t) = n(t + n − 2) − t² − (n² − 1)/3 > 0.

g is concave in t, and n − 1 < t < n. So it is enough to look at the two ends: g(n − 1) = (2n² − 3n − 2)/3 > 0 and g(n) = (2n² − 6n + 1)/3 > 0. ∎

## 5. The root grows

**In n.** By (4), λ = 1 − c + m < 1 + (n − 1)c for even n. For the next even order, λ > 1 + ((n + 2) − 2)c = 1 + nc. So the root grows from one even order to the next.

*With odd orders too.* For odd n all row sums are 1 + (n − 1)c, so this is the Perron root (this is in the paper). It lies between the roots of the even orders n − 1 and n + 1: the first is less than 1 + (n − 2)c, the second is more than 1 + (n − 1)c.

**In x.** Let x < x′. Mark all quantities for x′ with a prime. Let W = ρT_n(ρ). As T_n < 1 and ρ < 1, W < 1. Equation (3) divided by cm gives

t = n − W, so σ = ρ(n − W) and ν = c(n − 1 − W). (6)

So everything is an explicit function of ρ. As σ < 1 and t > n − 1, we have ρ < 1/(n − 1) ≤ 1/3.

*The growth of W.* If ρ < ρ′ then

0 ≤ W′ − W ≤ n(ρ′² − ρ²). (7)

The left side is (c). For the right side, (c) gives W′/ρ′² ≤ W/ρ². So W′ − W ≤ (W/ρ²)(ρ′² − ρ²), and W/ρ² ≤ n by (a).

*ρ grows with x.* σ = (x² − 1)/(x² + 1) grows with x, so σ < σ′. Suppose ρ′ ≤ ρ. Then by (6) and (7), with the roles exchanged,

σ − σ′ = ρ(n − W) − ρ′(n − W′) = (ρ − ρ′)(n − W′) − ρ(W − W′) ≥ (ρ − ρ′)[n − W′ − nρ(ρ + ρ′)].

Here W′ < 1 and nρ(ρ + ρ′) ≤ 2n/(n − 1)² ≤ 8/9. So the bracket is positive and σ ≥ σ′, a contradiction. Hence ρ < ρ′.

*ν grows with ρ.* From c² − s² = 1 we have c²(1 − σ²) = 1. Let B = n − 1 − W and B′ = n − 1 − W′. By (6),

ν² = B²/(1 − ρ²(B + 1)²), and the same with primes.

We must show B²(1 − ρ′²(B′ + 1)²) < B′²(1 − ρ²(B + 1)²), that is

B² − B′² < ρ′²[B(B′ + 1)]² − ρ²[B′(B + 1)]². (8)

By (7), B ≥ B′. So B′(B + 1) ≤ B(B′ + 1), and the right side of (8) is at least δ[B(B′ + 1)]² with δ = ρ′² − ρ² > 0. The left side is (W′ − W)(B + B′) ≤ nδ · 2B. So it is enough that 2n < B(B′ + 1)². As W, W′ < 1 and n ≥ 4, B > n − 2 ≥ 2 and B′ + 1 > n − 1. Then B(B′ + 1)² > 2(n − 1)² > 2n. So ν² < ν′², and λ < λ′. ∎

## 6. The consistency index

For even n ≥ 4 let CI = (λ − n)/(n − 1). The ceiling of the index for entries between 1/x and x is (x − 1)²/(2x) = c − 1. As λ − 1 = ν, we get CI = ν/(n − 1) − 1, and the loss against the ceiling is

(x − 1)²/(2x) − CI = (a − ν)/(n − 1).

By part 2, a − ν < s²/a, and a − ν > a − √(a² − s²) > s²/(2a). So, with L = (s²/c)/(n − 1)²,

**L/2 < (x − 1)²/(2x) − CI < L.** (9)

*The constant.* Fix x and let n → ∞. Then t/n → 1, nρ → σ and T_n(ρ) → tanh σ. As a − ν = cσT_n(ρ)/t, the loss divided by L tends to tanh(σ)/σ, where σ = (x² − 1)/(x² + 1). This lies between tanh 1 = 0.76 and 1. So for large n neither side of (9) has the right constant.

## 7. Known results and remarks

**The Brualdi–Li matrix.** Let n = 2k. Let B have the entry 1 where A has x, and 0 elsewhere. Take the options in the order 2k, 2k − 2, …, 2, 2k − 1, 2k − 3, …, 1. Then B becomes the Brualdi–Li matrix, a tournament matrix known since 1983. Let J be the matrix of ones and K = 2B − J + I. So K has 1 at the places of x, −1 at the places of 1/x, and 0 on the diagonal, and Kᵀ = −K. Then

A = (1 − c)I + cJ + sK. (10)

*The case x → ∞.* A/x tends to B, and s/c tends to 1. Let κ be the Perron root of B. Then m/c tends to 2κ + 1, and (3) becomes (2κ + 1)(n − 1 − 2κ) = T_n(1/(2κ + 1)). This is an equation of S. Kirkland (1996), written in another way. In the vector of Section 2, q tends to (κ + 1)/κ. This is the eigenvector in Theorem 4.8 of J. Burk and M. J. Tsatsomeros (2012).

*Part 1 from a known polynomial.* Let E be the sum of the terms of (1 + μ)^n with even powers of μ, and O the sum of the terms with odd powers. So T_n(μ) = O/E. R. Hemasinha, J. R. Weaver, S. Kirkland and J. L. Stuart (2003) found, in the form given by S. Drury,

det(I − μ(J + K)) = (1 − nμ)E + μ²O.

As J has rank one, det(I − μ(K + tJ)) = D − tμw for every t. Here D = det(I − μK), and w is the sum of the entries of the adjugate of I − μK. Both are even functions of μ, as Kᵀ = −K. Compare even and odd powers for t = 1: D = E and w = nE − μO. By (10), m = λ − 1 + c is an eigenvalue of cJ + sK. So the determinant is 0 for μ = s/m and t = c/s. This says E = (c/m)(nE − (s/m)O), which is (3).

**The lower bound from a known theorem.** The symmetric part of B + I/2 is J/2, of rank one. The rows of K have the sums 1 and −1, so the variance in their sense is 1/4. For such matrices Theorem 1 (a) of P. J. Psarrakos and M. J. Tsatsomeros (2006), which sums up earlier work, partly with J. J. McDonald, gives a bound. Take their matrix to be B + I/2 and their parameter α with 1 − 2α = s/c; then cJ + sK is 2c times their (1 − α)(B + I/2) + α(B + I/2)ᵀ. The result is

m ≥ (nc + √(n²c² − 4s²))/2.

Hence m(nc − m) ≤ s². As m > (n − 1)c = a, we get a − ν = nc − m < s²/a. This is λ > 1 + H.

**The growth from classical facts.**

- *In n.* LPC(x, n) is the upper left block of LPC(x, n + 1). The Perron root of a positive matrix is larger than the one of a smaller diagonal block. So λ grows with n, over all n.
- *In x.* Let x = e^t and f(t) = log λ, for fixed n ≥ 3. The trace of A^k is a sum of terms e^{bt}, so its logarithm is convex in t. As λ is the limit of the k-th root of this trace, f is convex. This is a case of a theorem of J. F. C. Kingman (1961). We have f(0) = log n, and f(t) > log n for t > 0, as the table is then not consistent. So for 0 < t < t′ convexity gives f(t) ≤ (1 − t/t′)f(0) + (t/t′)f(t′) < f(t′).

**The upper bound.** We did not find λ < 1 + G for all x > 1 in the works that we could read.

Other remarks:

- *The order 2.* LPC(x, 2) is consistent and its root is 2 for every x. So it does not grow with x. The paper has n ≥ 4 for the even case.
- *x < 1.* If the options are numbered in the reverse order, LPC(x, n) becomes LPC(1/x, n). So both have the same root.
- *Another route.* An earlier version of the proof got the equation in part 1 from the eigenvalues of a skew-circulant matrix and sums over cotangents. The proof here does not need them.
