# The bound |a₃a₅ − a₄²| ≤ 1 for the whole class U

This is Part 2 of the [page on Hankel determinants in the class U](README.md). Here a₂ is free.

> **Status (23 December 2026):** Proved by hand, with two small tables of numbers. **This part is not in Lean.** Another AI session refereed it in its present form, see [checking](#checking). No human expert has checked it.

## The statement

U is the class of all f(z) = z + a₂z² + a₃z³ + … that are analytic in the disk |z| < 1 with |(z/f(z))² f′(z) − 1| < 1 there. Put H₂(n) = a_n a_{n+2} − a_{n+1}², and

c₀ = 1, c_n = −H₂(n) for n ≥ 1, c_{−n} = the complex conjugate of c_n.

The special functions here are

f(z) = z/((1 − xz)(1 − yz)) with |x| = |y| = 1. (E)

**Theorem 4.** Let f ∈ U. Then the 4 × 4 matrix with the entries c_{i−j}, 0 ≤ i, j ≤ 3, is positive semidefinite. So |H₂(1)|, |H₂(2)| and |H₂(3)| are at most 1. If f is one of the functions (E), then |H₂(1)| = |H₂(2)| = |H₂(3)| = 1. If f is not one of them, then the matrix is positive definite, and |H₂(1)|, |H₂(2)| and |H₂(3)| are less than 1.

The bound |H₂(3)| = |a₃a₅ − a₄²| ≤ 1 is the main point. For n = 1 and n = 2 the bound was known before, see [prior work](README.md#prior-work).

**Corollary.** Let T₃,₃(f) be the determinant of the symmetric matrix with the rows (a₃, a₄, a₅), (a₄, a₃, a₄), (a₅, a₄, a₃). Then |T₃,₃(f)| ≤ 208 for every f ∈ U. Equality holds only for z/(1 − iz)² and z/(1 + iz)².

## The plan

Everything follows from one inequality between a₂ and a₃, the inequality (1) below. Steps 1 and 2 reduce it to an inequality (2) for one complex number n. Steps 3 and 4 prove (2), each with one small table. Steps 5 and 6 go from (1) to Theorem 4.

## Step 0: notation

Let f ∈ U. If f had a zero other than 0 in the disk, then (z/f)²f′ would have a pole there. So P = z/f is analytic, P(0) = 1, and P has no zero in the disk. We have (z/f)²f′ = P − zP′. In P − zP′ − 1 the terms with z⁰ and z¹ cancel, and its modulus is less than 1. By the Schwarz lemma it is −z²X(z) with X analytic and |X| ≤ 1. Put X(z) = X₀ + X₁z + X₂z² + … and w = a₂. Comparing coefficients,

P(z) = 1 − wz + z ∫₀^z X(u) du = 1 − wz + X₀z² + X₁z³/2 + X₂z⁴/3 + …

Conversely, if |X| ≤ 1 and this P has no zero in the disk, then z/P is in U. From f·P = z:

a₃ = w² − X₀, a₄ = w³ − 2wX₀ − X₁/2, a₅ = wa₄ − X₀a₃ − X₁w/2 − X₂/3.

We write b = X₀ = a₂² − a₃ and r = |b|, so 0 ≤ r ≤ 1. A bar means the complex conjugate. The main inequality is

|3 + r² − b̄w²| + 3|w|² ≤ 12 − (1 − r)/100. (1)

## Step 1: a zero on the circle

**We may assume that X is analytic on the closed disk and |X| < 1 there.** For 0 < λ < 1 the function f(λz)/λ is in U. It has P(λz), λ²X(λz), λw and λ²b in place of P, X, w and b. So it has the stated properties. If (1) holds for all these functions, it holds for f by λ → 1.

**We may assume that P has a zero on the circle |z| = 1.** Fix X. Let K be the set of all w for which P has no zero in the disk. As P(0) = 1, the number w is not in K exactly if w = G(z) for some z with 0 < |z| < 1, where

G(z) = 1/z + ∫₀^z X(u) du.

The set of these values is open, and it contains all numbers of large modulus, because G has a pole at 0. So K is compact, and it is not empty. Let w₀ be a boundary point of K. It is a limit of values G(z_k) with 0 < |z_k| < 1. We may assume that z_k converges, to a point ζ with |ζ| ≤ 1. Here ζ ≠ 0, because the values G(z_k) are bounded. So G(ζ) = w₀. As w₀ ∈ K, ζ is not in the open disk. So |ζ| = 1. Since P(z) = z(G(z) − w), P has the zero ζ for w = w₀.

For fixed X the left side of (1) is a subharmonic function of w, and the right side is constant. So on K the left side is largest at a boundary point.

**We may assume that this zero is 1.** Let P(ζ) = 0 with |ζ| = 1. Replace X(z) by ζ²X(ζz) and w by ζw. This is the function f(ζz)/ζ. Then b becomes ζ²b, and b̄w², |w| and r do not change. So now P(1) = 0, that is

w = 1 + m, m = ∫₀¹ X(u) du.

## Step 2: an inequality for one number

Let b = re^{iφ}; for b = 0 take φ = 0. Put

Y(z) = e^{−iφ}X(z), n = e^{−iφ}m = ∫₀¹ Y(u) du.

Y is analytic on the closed disk, |Y| < 1, and Y(0) = r < 1. We claim

|3 + r² − 4rn| ≤ 6(1 − |n|²) − (1 − r)/100. (2)

**(2) gives (1).** We have w² = (1 + m)² = (1 − m)² + 4m and b̄m = rn. So |3 + r² − b̄w²| ≤ |3 + r² − 4rn| + r|1 − m|². As |1 + m|² = 2 + 2|m|² − |1 − m|², we get from (2)

|3 + r² − b̄w²| + 3|w|² ≤ 6 − 6|m|² + r|1 − m|² + 6 + 6|m|² − 3|1 − m|² − (1 − r)/100 = 12 − (3 − r)|1 − m|² − (1 − r)/100.

This is at most the right side of (1).

## Step 3: proof of (2) for r ≤ 0.95

Write q = r². By the lemma of Schwarz and Pick, for 0 ≤ u < 1 the number Y(u) lies in the closed disk with the centre r(1 − u²)/(1 − qu²) and the radius u(1 − q)/(1 − qu²). Integrate over u. So |n − rc| ≤ ρ with

c = ∫₀¹ (1 − u²)/(1 − qu²) du = Σ_{k≥0} 2q^k/((2k+1)(2k+3)),

ρ = ∫₀¹ u(1 − q)/(1 − qu²) du = 1/2 − Σ_{k≥1} q^k/(2k(k+1)).

The series show: for 0 ≤ q < 1, c increases with q and 2/3 ≤ c < 1; ρ decreases and is positive. (At q = 1 the two series have the sums 1 and 0.) Put E = 3 + q − 4qc. Then E ≥ 3 − 3q > 0.

The function |3 + q − 4rn| + 6|n|² is subharmonic in n. So on the disk |n − rc| ≤ ρ it is largest at some n = rc + ρe^{iα}. Let T = cos α. Then

|3 + q − 4rn|² = |E − 4rρe^{iα}|² = E² + 16qρ² − 8rEρT, 6|n|² = 6qc² + 6ρ² + 12rcρT.

Use √A ≤ A/(2M) + M/2 with M = E/(3c). The terms with T are −12rcρT and +12rcρT, and they cancel. So

|3 + q − 4rn| + 6|n|² − 6 ≤ 3c(E² + 16qρ²)/(2E) + E/(6c) + 6qc² + 6ρ² − 6.

Insert E = 3 + q − 4qc in 3cE/2 and in E/(6c), and 6ρ² + 24qcρ²/E = 6ρ²(3 + q)/E. The right side becomes

VR − U, where V = (3 + q)ρ, R = 6ρ/E, U = 6 + 2q/3 − (3 + q)(3c/2 + 1/(6c)). (3)

We need VR − U ≤ −1/100 for 0 ≤ q ≤ 0.95² = 0.9025. All three functions are monotone:

- **V decreases.** In the series of (3 + q)ρ the coefficient of q is 1/2 − 3/4 < 0, and for k ≥ 2 the coefficient of q^k is −3/(2k(k+1)) − 1/(2(k−1)k) < 0.
- **U decreases.** The function 3c/2 + 1/(6c) increases with c for c > 1/3, and it is 5/4 at c = 2/3. So the derivative of (3 + q)(3c/2 + 1/(6c)) with respect to q is at least 5/4, which is more than 2/3.
- **R increases.** Let I = ∫₀¹ du/(1 − qu²) = Σ q^k/(2k+1) and J = ∫₀¹ u du/(1 − qu²) = Σ q^k/(2k+2), k ≥ 0. Then ρ = (1 − q)J. From (1 − u²)q = (1 − qu²) − (1 − q) we get qc = 1 − (1 − q)I, and so E = 4(1 − qc) − (1 − q) = (1 − q)(4I − 1). So R = 6J/(4I − 1). The coefficients of J and of 4I − 1 are positive. Their quotients are 1/6 for k = 0 and (2k+1)/(8(k+1)) for k ≥ 1, that is 1/6, 3/16, 5/24, …. These quotients increase with k. A quotient ΣB_kq^k/ΣA_kq^k of such series increases with q, because the numerator of its derivative is Σ_{j<k} (k − j)(B_kA_j − B_jA_k)q^{j+k−1} ≥ 0.

So on an interval from q′ to q″ we have VR − U ≤ V(q′)R(q″) − U(q″). Take the intervals between neighbouring rows of this table.

**Table A** (rounded to 4 decimals)

| q | c | ρ | E | U | V | R |
|---|---|---|---|---|---|---|
| 0 | 0.6667 | 0.5000 | 3.0000 | 2.2500 | 1.5000 | 1.0000 |
| 0.5 | 0.7535 | 0.3466 | 1.9929 | 1.6031 | 1.2130 | 1.0434 |
| 0.65 | 0.7930 | 0.2826 | 1.5882 | 1.3245 | 1.0317 | 1.0678 |
| 0.73 | 0.8191 | 0.2421 | 1.3382 | 1.1447 | 0.9032 | 1.0857 |
| 0.78 | 0.8381 | 0.2135 | 1.1650 | 1.0161 | 0.8071 | 1.0997 |
| 0.815 | 0.8531 | 0.1915 | 1.0339 | 0.9162 | 0.7306 | 1.1114 |
| 0.84 | 0.8649 | 0.1745 | 0.9341 | 0.8384 | 0.6702 | 1.1211 |
| 0.86 | 0.8750 | 0.1600 | 0.8499 | 0.7716 | 0.6177 | 1.1298 |
| 0.875 | 0.8832 | 0.1485 | 0.7837 | 0.7184 | 0.5756 | 1.1371 |
| 0.887 | 0.8902 | 0.1389 | 0.7287 | 0.6735 | 0.5398 | 1.1436 |
| 0.896 | 0.8956 | 0.1314 | 0.6861 | 0.6383 | 0.5118 | 1.1488 |
| 0.9025 | 0.8997 | 0.1257 | 0.6545 | 0.6120 | 0.4907 | 1.1528 |

For each row and the next one, V(row)·R(next row) − U(next row) is less than −0.014. The rounding changes this by less than 0.001. So VR − U < −1/100, and this gives (2) for r ≤ 0.95, because 1 − r ≤ 1.

## Step 4: proof of (2) for 0.95 ≤ r < 1

Let e = 1 − r, so 0 < e ≤ 0.05.

**A mean over a curve.** The function C = (1 − Y)/e is analytic on the closed disk, has a positive real part there, and C(0) = 1. By the formula of Herglotz (here Poisson's formula is enough)

C(z) = ∫ (1 − zv)/(1 + zv) dν(v),

where ν is a probability measure on the circle |v| = 1 with a continuous density. So n = 1 − eμ with

μ = ∫₀¹ C(u) du = ∫ κ(v) dν(v), κ(v) = ∫₀¹ (1 − uv)/(1 + uv) du = −1 + 2 ln(1 + v)/v.

κ is not defined at v = −1, but it has only a logarithmic pole there. As ν has a continuous density, this point has measure 0. The integral of 2/|1 + uv| over 0 ≤ u ≤ 1 also grows only like a logarithm near v = −1, so the double integral of the modulus is finite, and the integrals may be exchanged. So μ is a mean of values of κ.

**Rewriting (2).** Let μ = x − iy with real x, y. Insert n = 1 − eμ and r = 1 − e. Then 3 + r² − 4rn = e(2 + e + 4(1 − e)μ) and 6(1 − |n|²) = e(12x − 6e|μ|²). So (2), divided by e, is

|2 + e + 4(1 − e)μ| − 12x + 6ex² + 6ey² ≤ −1/100. (4)

- For |v| = 1, v ≠ −1, the real part of κ(v) is ∫₀¹ (1 − u²)/|1 + uv|² du ≥ ∫₀¹ (1 − u)/(1 + u) du = 2 ln 2 − 1 > 1/4. So x > 1/4. The real part of 2 + e + 4(1 − e)μ is 2 + 4x + e(1 − 4x). It is positive and less than 2 + 4x. So |2 + e + 4(1 − e)μ| ≤ |2 + 4μ|.
- ex ≤ |1 − n| ≤ 1 − rc + ρ by Step 3. As c increases and ρ decreases with r, this is largest at r = 0.95. The last row of Table A gives 6(1 − 0.95c + ρ) < 1.63 < 1.7. So 6ex² ≤ 1.7x.
- 6ey² ≤ 0.3y².

So (4) follows from N(μ) ≤ −1/100, where

N(μ) = |2 + 4μ| + 0.3y² − 10.3x.

N is a convex function on the plane. So the set of all μ with N(μ) ≤ −1/100 is convex and closed. It contains the mean μ if it contains all values κ(v). **So it is enough to prove N(κ(v)) ≤ −1/100 for |v| = 1, v ≠ −1.** As κ(v̄) is the conjugate of κ(v), and N does not change if y changes its sign, it is enough to take v = e^{iθ} with 0 ≤ θ < π.

**The curve.** We have ln(1 + e^{iθ}) = ln(2 cos(θ/2)) + iθ/2. So κ = x − iy with

x = −1 + 2 cos θ · ln(2 cos(θ/2)) + θ sin θ, y = 2 sin θ · ln(2 cos(θ/2)) − θ cos θ.

- x = ∫₀¹ (1 − u²)/(1 + 2u cos θ + u²) du increases with θ, and x > 0.
- The derivative of y with respect to θ is x. So y increases, from y = 0 at θ = 0.
- y = ∫₀¹ 2u sin θ/(1 + 2u cos θ + u²) du ≤ ∫₀¹ 2 sin θ/(1 + 2u cos θ + u²) du = θ < π.

Let S = √((2 + 4x)² + 16y²) + 0.3y², so N(κ) = S − 10.3x. S increases with x and with y, so it increases with θ. So for θ between θ′ and θ″ we have N(κ) ≤ S(θ″) − 10.3x(θ′). Take the intervals between neighbouring rows of this table, where τ = tan(θ/2). So cos θ = (1 − τ²)/(1 + τ²), sin θ = 2τ/(1 + τ²), 2 ln(2 cos(θ/2)) = 2 ln 2 − ln(1 + τ²) and θ = 2 arctan τ.

**Table B** (rounded to 4 decimals)

| τ | x | y | S | 10.3x |
|---|---|---|---|---|
| 0 | 0.3863 | 0.0000 | 3.5452 | 3.9788 |
| 0.41 | 0.4229 | 0.3099 | 3.9230 | 4.3561 |
| 0.6 | 0.4614 | 0.4433 | 4.2934 | 4.7520 |
| 0.78 | 0.5068 | 0.5611 | 4.7048 | 5.2201 |
| 0.97 | 0.5616 | 0.6759 | 5.1712 | 5.7850 |
| 1.2 | 0.6343 | 0.8021 | 5.7500 | 6.5329 |
| 1.5 | 0.7345 | 0.9477 | 6.4947 | 7.5656 |
| 1.92 | 0.8781 | 1.1206 | 7.4814 | 9.0442 |
| 2.6 | 1.1050 | 1.3428 | 8.9113 | 11.3814 |
| 4 | 1.5245 | 1.6588 | 11.2946 | 15.7026 |
| 7.5 | 2.3218 | 2.0788 | 15.3158 | 23.9149 |

For each row and the next one, S(next row) − 10.3x(row) is less than −0.03. The rounding changes this by at most 0.0001.

*After the last row.* There x ≥ x₁, where x₁ = 2.3218… is the last value of x in the table, and 0 ≤ y < π. So N(κ) ≤ √((2 + 4x)² + 16π²) + 0.3π² − 10.3x. This decreases with x, because the root grows by at most 4 times the growth of x. At x₁ it is less than −4.

So N(κ(v)) ≤ −1/100 for all v ≠ −1 on the circle. This proves (2) for r ≥ 0.95, and with it (1) for every f ∈ U with r < 1.

## Step 5: from (1) to Theorem 4, if r < 1

Now let f be any function in U with r < 1. Put δ = (1 − r)/100 > 0 and d = 1 − r².

**Two bounds.** (1) gives 3|w|² ≤ 12 − δ, so |w| < 2. It also gives |w² − b| < 3. To see this, write w² − b = te^{iα} with t ≥ 0, and let p = b̄e^{iα}, so |p| = r. We have b̄w² = b̄(w² − b) + r² = tp + r² and |w|² = |te^{iα} + b| = |t + p|. So (1), divided by 3, is

|1 − tp/3| + |t + p| ≤ 4 − δ/3.

Suppose t ≥ 3. As t and 3/t are real, |1 − tp/3| = (t/3)|3/t − p| ≥ |3/t − p|. So the left side is at least |3/t − p| + |t + p| ≥ t + 3/t ≥ 4. This is a contradiction. (The number w² − b is a₃. That |a₃| ≤ 3 is well known.)

**The numbers c₁, c₂, c₃.** Put

σ₀ = b, σ₁ = wX₁/2, σ₂ = X₁²/4 + X₂(w² − b)/3.

Inserting the formulas of Step 0 in c_n = a_{n+1}² − a_n a_{n+2} we get

c₁ = σ₀, c₂ = σ₁ + σ₀c₁, c₃ = σ₂ + σ₁c₁ + σ₀c₂. (5)

**The coefficients of X.** As |X| ≤ 1 and |b| < 1, the function (X − b)/(1 − b̄X) is z times an analytic function of modulus at most 1. Let this function be g + g₁z + …. Then |g| ≤ 1 and |g₁| ≤ 1 − |g|², so g₁ = (1 − |g|²)γ with |γ| ≤ 1. Solving for X gives

X₁ = dg, X₂ = d((1 − |g|²)γ − b̄g²).

**Three numbers less than 1.** Put h = wg/2, so σ₁ = dh and |h| ≤ |w|/2 < 1. Insert this in σ₂:

σ₂/d + b̄h² = g²(3 + r² − b̄w²)/12 + (1 − |g|²)γ(w² − b)/3.

By (1) its modulus is at most

|g|²(12 − δ − 3|w|²)/12 + (1 − |g|²)|w² − b|/3.

This is less than 1 − |h|² = 1 − |g|²|w|²/4. Both sides are affine functions of |g|² on [0, 1], so it is enough to look at the ends. At |g|² = 1 the left side is 1 − |w|²/4 − δ/12. At |g|² = 0 it is |w² − b|/3 < 1. So there is a number k with |k| < 1 and

σ₂/d + b̄h² = (1 − |h|²)k.

**A function with these coefficients.** Put

t₁(z) = (h + kz)/(1 + h̄kz), σ(z) = (b + zt₁(z))/(1 + b̄zt₁(z)).

As |h|, |k|, |b| < 1, both are analytic on the closed disk and have modulus less than 1 there. We have t₁ = h + (1 − |h|²)kz + … and σ = b + d(zt₁ − b̄z²t₁² + …). So the first three coefficients of σ are b, dh and d((1 − |h|²)k − b̄h²), that is σ₀, σ₁, σ₂. Let

1/(1 − zσ(z)) = 1 + e₁z + e₂z² + ….

Then e₁ = σ₀, e₂ = σ₁ + σ₀e₁ and e₃ = σ₂ + σ₁e₁ + σ₀e₂. By (5), e_n = c_n for n = 1, 2, 3.

**The matrix.** Let Φ = 2/(1 − zσ) − 1 = (1 + zσ)/(1 − zσ) = 1 + 2e₁z + 2e₂z² + …. On the closed disk Φ is analytic and its real part is positive. For −3 ≤ n ≤ 3 the number c_n is the mean of Re Φ(e^{iα}) · e^{−inα} over 0 ≤ α ≤ 2π. So for complex numbers ξ₀, …, ξ₃

Σ_{i,j} c_{i−j} ξ̄_i ξ_j = the mean of Re Φ(e^{iα}) · |ξ₀ + ξ₁e^{iα} + ξ₂e^{2iα} + ξ₃e^{3iα}|².

This is positive if not all ξ_j are 0. So the matrix is positive definite. Its principal 2 × 2 minors 1 − |c_n|² are positive. So |c_n| < 1 for n = 1, 2, 3.

## Step 6: the case r = 1

Let r = |X(0)| = 1. By the maximum principle X is the constant b. So P(z) = 1 − wz + bz² = (1 − xz)(1 − yz) with x + y = w and xy = b. P has no zero in the disk, so |x| ≤ 1 and |y| ≤ 1. As |xy| = 1, we get |x| = |y| = 1. So f is one of the functions (E).

Conversely, let f be one of the functions (E). It is in U: here X is the constant xy, and P has no zero in the disk. X₁ = X₂ = 0, so σ₁ = σ₂ = 0, and (5) gives c_n = bⁿ for n = 1, 2, 3, with b = xy and |b| = 1. So |H₂(n)| = 1. The entries of the matrix are b^{i−j}, and Σ b^{i−j} ξ̄_i ξ_j = |Σ_j b̄^j ξ_j|² ≥ 0. So the matrix is positive semidefinite. In this case r = 1, so f is not one of the functions of Step 5. This proves Theorem 4. ∎

## Proof of the corollary

The determinant is

T₃,₃(f) = (a₃ − a₅)(a₃² − 2a₄² + a₃a₅) = (a₃ − a₅)(a₃² − a₄² + H₂(3)).

A function f in U is injective in the disk. This is well known. A short proof: by Step 0, 1/f(z) = P(z)/z = 1/z − w + ∫₀^z X(u) du. If f(z) = f(v) with z ≠ v, then z and v are not 0, and 1/z − 1/v is the integral of X from z to v. Its modulus is at most |z − v|. But |1/z − 1/v| = |z − v|/|zv| > |z − v|.

So |a_n| ≤ n by the theorem of de Branges; the cases n = 3, 4, 5 that we need were proved earlier, by Löwner, by Garabedian and Schiffer, and by Pederson and Schiffer. With Theorem 4,

|T₃,₃(f)| ≤ (3 + 5)(9 + 16 + 1) = 208.

This is the argument of M. Obradović and N. Tuneski ([arXiv 2509.09385](https://arxiv.org/abs/2509.09385), Theorem 1(v)), with the bound 1 in place of 1.4846575….

**Equality.** If |T₃,₃(f)| = 208, then |a₃| = 3. By Step 5, r = 1. By Step 6, f = z/((1 − xz)(1 − yz)) with |x| = |y| = 1, and a₃ = x² + xy + y². Its modulus is 3 only if x² = xy = y², so x = y. Then a_n = nx^{n−1}, and |a₃ − a₅| = |3 − 5x²| = 8 only if x² = −1. So x = i or x = −i. In both cases a₃ = −3, a₄² = −16 and a₅ = 5, and T₃,₃(f) = (−8)(9 + 32 − 15) = −208. ∎

## What is not proved

- **All n.** For a₂ ≠ 0 and n ≥ 4 we have no proof of |H₂(n)| ≤ 1 and no counterexample. We did not find a way to extend the proof to n = 4.
- **The positivity hypothesis.** It says: for every f ∈ U and every N, the matrix with the entries c_{i−j}, 0 ≤ i, j ≤ N, is positive semidefinite. This would give |H₂(n)| ≤ 1 for all n. Theorem 4 is the case N = 3. **For a₂ ≠ 0 it is false for large N.** Example: let a = (24 − 5i)/25, b = (15 − 19i)/25 and X(z) = k(z − a)(z − b)/((1 − āz)(1 − b̄z)), with k chosen so that X(1) = 1. Then |k| = 1, and |X| ≤ 1 in the disk. Let P(z) = 1 − a₂z + z∫₀^z X with a₂ = 1 + ∫₀¹ X = 1.90424… + 0.15954…i, and f = z/P. Here s = −X. We have P(z) = 1 − z − z∫_z^1 X = (1 − z)(1 − z·m(z)), where m(z) is the mean of X over the segment from z to 1. As |z·m(z)| < 1, P has no zero in the disk, and so f ∈ U. The matrix of size 43 (N = 42) is not positive semidefinite: [check_43.py](check_43.py) has a vector v with integer entries and encloses the number Σ v̄_i c_{i−j} v_j / Σ|v_i|² in integer arithmetic; it is less than −0.0019. In this example |c_n| < 0.95 for 1 ≤ n ≤ 42. In floating point an optimiser found failures from size 28 on, and none for sizes up to 24. For a₂ = 0 it is true for every N: by formula (2) of [Part 1](README.md#the-proof) and (x − y)² = −|x − y|²xy we have c_n = ½ ∬ (xy)ⁿ |x − y|² dμ(x) dμ(y) for all n ≥ 0, so the c_n are the moments of a probability measure on the circle.

## Checking

Who has read what:

- One AI session found a proof of the bound |H₂(3)| ≤ 1 and of the positive semidefinite matrix. A second session checked every step of it, with its own programs, and asked for some repairs. They are made here.
- The second session found the cases of equality for |H₂(n)|, n = 1, 2, 3, and the bound 208. The session that wrote this page proved both again.
- The session that wrote this page also changed Steps 3 and 4: the form (3), the estimate by |2 + 4μ|, and Tables A and B, which replace a longer computation. It added the term (1 − r)/100, the cases of equality for |T₃,₃| and the remark on the hypothesis for a₂ = 0.
- On 24 December 2026 another session found the example of size 43 for the hypothesis, after that report. The session that directs this work checked the example with its own program (110 digits, least eigenvalue −0.00195). This addition has not been refereed.
- Another session refereed this page as it stood on 23 December, without that example. It checked every step by hand, also the changes and additions. It computed both tables again with exact error bounds, by its own program, and tested the statements on 30,000 random functions in floating point. It found no error in the proof and asked for three small additions to the reasons in Steps 3 and 4. They are made here.

There has been no peer review.

```sh
sh check.sh        # Part 1 and Part 2 together, less than a minute, needs Python 3.9
```

[check_n3.py](check_n3.py) reads the two tables from this page. It computes every number again between two fractions, with proved error bounds, and tests both inequalities. A pocket calculator is enough to check the tables by hand. The program also tests the formulas with exact fractions, and the statements for random functions in floating point; these are tests, not a proof. Finally it plants errors and makes sure that they are caught ([check_n3.out](check_n3.out)).
