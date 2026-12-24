# The second proof, with certified inequalities

This is a separate proof of Theorem 1 of the [paper](../paper/paper.pdf). It was found first. The proof in the paper does not use it. Two inequalities in it, Lemma A and Lemma B, are proved by programs.

```sh
sh certificate/run.sh some/directory   # less than a minute, should end with CERTIFICATE AGREES
```

| File | Contents | Output |
|---|---|---|
| [first_small.cpp](first_small.cpp), [first_large.cpp](first_large.cpp) | Lemma A, first program, for ρ ≤ 1 + 1/m and for ρ ≥ 1 + 1/m | [logs/first.log](logs/first.log) |
| [second.cpp](second.cpp) | Lemma A, second program | [logs/second.log](logs/second.log) |
| [exact.py](exact.py) | Lemma B, and two identities used in Lemma A, with exact fractions | [logs/exact.log](logs/exact.log) |

The second program was written separately, by the referee, before the first one was read. It has its own interval class, its own subdivision and other formulas near the points of equality. Its first version had a wrong factor for ρ ≥ 1 + 1/m. This was noticed in a comparison with the first program and corrected.

Both programs assume that the logarithms of the C library are accurate: to 4 units in the last place in the first program, to a relative error of 10⁻¹⁵ in the second. With a planted error (the right side of Lemma A times 0.9) both programs fail, as they should.

## Statement

Let n = 2m + 1 ≥ 3, ρ > 0, |ζ_v| ≤ 1, Σ ζ_v = 0, u = min(1, mρ/(m+1)). Then

    |∏ (1 + ρ ζ_v)| ≤ (1 + ρu)(1 + ρ² − ρu/m)^m = B,

with equality only if the ζ_v are u, once, and −u/(2m) ± i√(1 − u²/(4m²)), m times each.

Let T = 2 ln B. If some 1 + ρζ_v is 0, there is nothing to prove.

## Three factors

A maximal choice exists by compactness, and at most one of its three numbers lies inside the unit circle (Lemma 3 of the paper). So the numbers are w(a + ib), w(a − ib), −2aw with |w| = 1, 0 ≤ a ≤ 1/2, a² + b² = 1. With e = ρw the product is

    (1 + 2ae + e²)(1 − 2ae) = 1 + (1 − 4a²) e² − 2a e³.

Its modulus is at most 1 + (1 − 4a²)ρ² + 2aρ³ = (1 + ρs)(1 + ρ² − ρs) with s = 2a in [0,1]. This is largest for s = min(1, ρ/2) only. Equality forces w² = 1 and w³ = −1, so w = −1. (a = 0 is not maximal. For a = 1/2 only w³ = −1 is needed, and this gives the same three numbers.)

From now on m ≥ 2.

## Notation

Order the ζ_v by imaginary part. Let ζ₀ = x + iy be the middle one, U the m numbers above it and L the m numbers below it. Ties are broken in any way. By conjugation we may assume y ≥ 0. Put

    a = −x/(2m),  A = |a|,  b = √(1 − a²),  r = √(1 − y²),  P₀ = (1 + ρ)²,
    K = 1 + ρ² − ρx/m = 1 + ρ² + 2ρa.

For the other numbers let ζ_v = x_v + i y_v, X_v = x_v − a, d_v = 1 − |ζ_v|² ≥ 0, and s_v = y_v on U, s_v = −y_v on L. Then

1. Σ X_v = 0 over U and L, because the x_v have the sum −x.
2. Σ_L s_v − Σ_U s_v = y.
3. s_v ≥ y on U and s_v ≤ 1 on L. So (2) gives (m+1) y ≤ m.
4. z_v := d_v + 2aX_v + X_v² = b² − s_v².

Moreover A ≤ r/(2m) ≤ 1/4 and b ≥ √15/4.

## Step 1. An inequality from the odd degree

We write z⁺ = max(z, 0) and z⁻ = max(−z, 0). Then

    y (b + y) ≤ Σ_U z_v⁺ + θ Σ_L z_v⁻,   θ = (b + y)/(2b).

On U we have b − s ≤ z⁺/(b + y), because b − s = z/(b + s) and s ≥ y ≥ 0 (for s > b the left side is negative). On L we have s − b ≤ (s² − b²)/(2b) ≤ z⁻/(2b), because (s − b)² ≥ 0. Add all these. By (2) the left sides have the sum y, because b occurs m times with each sign. Multiply by b + y.

## Step 2. The inequality of the means with a remainder

Let t_v = (1 + ρ² + 2ρx_v)/K. By (1) the t_v have the sum 2m. As |1 + ρζ_v|² = K t_v − ρ² d_v > 0, also t_v > 0, and

    Σ ln|1 + ρζ_v|² = 2m ln K − Σ l_v,   l_v = t_v − 1 − ln(t_v − ρ² d_v/K) ≥ 0   (sums over U and L).

So the claim is Σ l_v ≥ H, where

    H = ln|1 + ρζ₀|² + 2m ln K − T.

For e > −1 we have e − ln(1 + e) ≥ e²/(2(1 + 2e/3)). The difference is 0 at e = 0 and has the derivative e³/((1 + e)(3 + 2e)²). Also −ln(1 − c) ≥ c. Now t_v − 1 = 2ρX_v/K, and 1 + 2(t_v − 1)/3 ≤ τ := 1/3 + 2P₀/(3K), because t_v ≤ P₀/K. Therefore

    l_v ≥ (ρ²/(K²τ)) (2X_v² + κ_v d_v),
    κ_v = K²τ/(1 + ρ² + 2ρx_v),   K²τ = K(K + 2P₀)/3.

## Step 3. A multiplier

Let ν = 2 + (3/2)ρ² for ρ ≤ 1 and ν = 4 − 1/(2ρ²) for ρ ≥ 1, so 2 < ν < 4. Let M = νy/(1 + y). As y < 1, M < 2.

**Lemma B.** κ_v ≥ M for v in U.

On U we have x_v ≤ √(1 − y_v²) ≤ r, and K ≥ 1 + ρ² − ρr/2. So it is enough that

    (1 + ρ² − ρr/2)(3(1 + ρ²) + 4ρ − ρr/2) ≥ 3M(1 + ρ² + 2ρr).

Put y = (1 − p²)/(1 + p²) with p in [0,1]. Then r = 2p/(1 + p²) and y/(1 + y) = (1 − p²)/2. After multiplication by (1 + p²)², and division by ρ⁴ with s = 1/ρ if ρ ≥ 1, this is a polynomial inequality in two variables on the unit square. `exact.py` cuts the square into 4 boxes for ρ ≤ 1 and 3 boxes for ρ ≥ 1. On each box all Bernstein coefficients are ≥ 0, in exact arithmetic. ∎

On U, z⁺ ≤ X² + 2A|X| + d. With Lemma B

    M z⁺ − (2X² + κd) ≤ −(2 − M)X² + 2MA|X| ≤ M²A²/(2 − M).

On L, z⁻ ≤ 2A|X| and κ_v ≥ 0, so Mθz⁻ − 2X² ≤ M²θ²A²/2. Multiply Step 1 by M and add:

    (K²τ/ρ²) Σ l_v ≥ M y (b + y) − m M² A² (1/(2 − M) + θ²/2).      (5)

**Lemma C.** For y > 0 the right side of (5) is greater than g y², where g = 0.9682 ν − 0.0783 ν² > 0.

Divide by y².

- The first term becomes ν(b + y)/(1 + y) = ν(1 − (1 − b)/(1 + y)). Here 1 − b = A²/(1 + b) ≤ (1 − y²)/(16 · 1.9682). So the term is at least ν(1 − 0.0318).
- As mA² ≤ (1 − y²)/(4m) ≤ (1 − y²)/8, the second term is at most (ν²/8) · [(1 − y)/(2(1 + y) − νy) + θ²(1 − y)/(2(1 + y))].
- The first fraction is at most 1/2, because ν ≤ 4.
- θ ≤ (1 + cy)/2 with c = 4/√15 < 1.0328, and (1 + cy)²(1 − y) ≤ 1.01(1 + y). The right side minus the left side is at least 0.01 − 0.0556y + 0.9989y² > 0. So the second fraction is at most 0.12625.
- 0.62625/8 < 0.0783. ∎

## Step 4. How much is needed

**Lemma A.** H ≤ g ρ²y²/(K²τ) = 3gρ²y²/(K(K + 2P₀)) for all m ≥ 2, ρ > 0, 0 ≤ y ≤ m/(m+1) and x² + y² ≤ 1.

Let μ = 1/m, Y = y² and G(x) = ln|1 + ρx| + m ln(1 + ρ² − ρx/m). Then T = 2G(u) and

    H = ln((1 + ρx)² + ρ²Y) + 2m ln K − 2G(u).

**(a) G(x) ≤ G(u) on [−1,1].** If 1 + ρx > 0, then G′(x) has the sign of mρ/(m+1) − x. If 1 + ρx < 0, then G(x) ≤ G(|x|), because

    G(|x|) − G(x) = 2 artanh(1/(ρ|x|)) − 2m artanh(ρ|x|/(m(1 + ρ²))),

m artanh(c/m) ≤ artanh(c), and 1/(ρ|x|) ≥ ρ|x|/(1 + ρ²).

**(b) The rest.** For fixed μ, ρ, x let F(Y) be the right side of Lemma A minus H. F is convex in Y, and F(0) ≥ 0 by (a). Let W = (1 + ρu)² and

    Θ = 3gW/(K(K + 2P₀)),   q = ((1 + ρx)² + ρ²Y)/W,   π² = (1 + ρx)²/W,
    J = 2m ln(K/K_u),   K_u = 1 + ρ² − ρu/m.

Then F(Y) = Θ(q − π²) − ln q − J. The programs cover the range of (μ, ρ, x) with small boxes. In the first program one of these holds on each box:

- **T:** Θπ² ≥ 1. Then F(Y) ≥ F(0) ≥ 0, because ln q ≤ ln π² + (q − π²)/π².
- **F3:** 1 − Θπ² + ln Θ − J ≥ 0. The left side is the minimum of F over all q > 0.
- **E:** Θq ≤ 1 at Y* = min(1 − x², m²/(m+1)²), and F(Y*) ≥ 0. F does not increase up to Y*.
- For ρ ≥ 1 + μ, near the places where both sides vanish, let w = 1/ρ, v = 1 − x, k₁ = 1 + w² − μw, k = k₁ + μwv, p₀ = (1 + w)².
  - **f~:** Θ ≤ 1. Then F does not increase on [0, 1 − x²]. With −ln(1 − c) ≥ c + c²/2 + c³/3 for c = 2wv/p₀, and (2/μ) ln(1 + μe) ≤ 2e − μe² + (2/3)μ²e³ for e = wv/k₁, we get F(1 − x²) ≥ v w² f~, where

        f~ = 3g(2 − v)/(k(k + 2p₀)) − 2(2 + μ)/(k₁p₀) + 2v/p₀² + 8wv²/(3p₀³) + μv/k₁² − 2μ²wv²/(3k₁³).

    The program shows f~ ≥ 0. At the corner v = 2, w = 0 it uses f~ = (2 − v)A′ + wB′ with

        A′ = 3g/(k(k + 2p₀)) − 2/p₀² − μ/k₁² − (2 + v)w(8/(3p₀³) − 2μ²/(3k₁³)),
        B′ = 2(2 + μ)(μ/k₁ − 2/p₀)/(k₁p₀) + 32/(3p₀³) − 8μ²/(3k₁³).

    `exact.py` tests both identities at 300 random points with exact fractions. The same f~ is used when Θq ≤ 1 at Y* = 1 − x² (counted as E/v).
  - **N, for v near 0:** let t = w(1 + μ) and π = 1 − v/(1 + w) > 0. By −2 ln(1 − c) ≥ 2c + c² and ln(1 + c) ≤ c, F(0) ≥ v(2(1 − t)/((1 + w)k₁) + v/p₀). By convexity F(Y) ≥ F(0) − (Y/p₀)(1/π² − Θ). This lower bound is linear in Y, and it is ≥ 0 at Y = 0, because t ≤ 1. So it is enough to check the largest Y, which is at most v(2 − v).

**The second program** uses T, F3, E and, for ρ ≥ 1 + μ, two other pieces near the places where both sides vanish:

- **S:** let Y = τv(2 − v) with τ in [0,1], h = (2(1 + w) − v − τ(2 − v))/p₀ ≥ 0 and c₁ = μvw/k₁. Then 1 − q = vh, and with the two series used for f~ we get F(Y) ≥ v·e, where

        e = 3gw²τ(2 − v)/(k(k + 2p₀)) + h(1 + vh/2 + (vh)²/3) − (2w/k₁)(1 − c₁/2 + c₁²/3).

  The program cuts [0,1] into at most 64 parts and shows e ≥ 0 on each.
- **ftilde:** Θ ≤ 1 and f~ ≥ 0, either directly or by the mean value theorem in w, starting from f~ = (2 − v)(g₄ − 2 − μ) at w = 0, where g₄ is the value of g for ν = 4.

**Which boxes.** μ is treated as a real variable.

- For ρ ≤ 1 + μ both programs cover all μ in [0, 1/2] and all x in [−1, 1].
- For ρ ≥ 1 + μ the first program covers μ = 1/2 and all μ in [0, 1/3], the second program all μ in [0, 1/2].

So every m ≥ 2 is covered. The limits m → ∞, ρ → 0 and ρ → ∞ are the closed faces μ = 0, ρ = 0 and w = 0. All runs end with PROVED. ∎

## The end

If y > 0, then (5), Lemma C and Lemma A give Σ l_v > gρ²y²/(K²τ) ≥ H, so the inequality is strict.

If y = 0, then H = 2G(x) − 2G(u) ≤ 0 ≤ Σ l_v. Equality needs x = u, because G is strictly monotone on both sides of u and (a) is strict for 1 + ρx < 0. It also needs l_v = 0 for all v, that is t_v = 1 and d_v = 0. So x_v = a and |ζ_v| = 1, which means ζ_v = a ± ib. The imaginary parts have the sum 0, so each sign occurs m times. ∎
