# Nonreal roots of the difference of two Taylor polynomials: the complete proofs

This page belongs to [README.md](README.md). Section 1 has the integral formula. Section 2 is about Conjecture 1: it is true for every r ≥ 2 except r = 3. Section 3 shows Conjecture 2 for r ≤ 4. Section 4 disproves Conjecture 2 for every r ≥ 5. Section 5 has examples.

**Setting.** 0 < a < b and r ≥ 1. The function f is real and r + 1 times continuously differentiable on (0, ∞), and f^(r+1) has no zero on [a, b]. P_c is the Taylor polynomial of f of order r at c, and

D = P_b − P_a.

The roots of D are the complex points where the two Taylor polynomials meet. D has real coefficients, so nonreal roots come in pairs z, z̄.

## 1. The integral formula

**D(x) = (1/r!) ∫_a^b f^(r+1)(t) (x − t)^r dt.** (1)

*Proof.* Differentiate P_c(x) = Σ_{k≤r} f^(k)(c)(x − c)^k/k! with respect to c. The sum telescopes, and only f^(r+1)(c)(x − c)^r/r! is left. Integrate over c from a to b. ∎

The formula is an identity of polynomials in x, so it holds for complex x too. Since f^(r+1) is continuous and has no zero on [a, b], it has constant sign there. Let w = |f^(r+1)|. Up to the factor ±1/r!, D(x) is

E(x) = ∫_a^b w(t)(x − t)^r dt, with w > 0 on [a, b].

The leading coefficient of E is W = ∫_a^b w > 0. So D has degree exactly r.

## 2. Conjecture 1

**Theorem 1.** Let r ≥ 2 and r ≠ 3. Then some pair of conjugate nonreal roots of D has real part strictly between a and b.

For r = 1 there is no nonreal root. For r = 3 the statement is false (2.3). The paper makes the conjecture for r > 3, so it is true as stated there.

### 2.1. Even r

*Proof.* For real x the integrand w(t)(x − t)^r is at least 0, and it is 0 for at most one t. So E(x) > 0, and there is no real root. (This part is in the paper of A. Horwitz, Proposition 1.)

Let m = (a + b)/2 and h = (b − a)/2, and let z₁, …, z_r be the roots with multiplicity. Then E(m)/W = Π(m − z_j). Suppose that no root has its real part in (a, b). Then |m − z_j| ≥ |m − Re z_j| ≥ h for every j, so |E(m)/W| ≥ h^r. But E(m)/W is the mean of (m − t)^r with the weight w. This is at most h^r, and smaller than h^r inside the interval, so the mean is smaller than h^r. Contradiction. ∎

For odd r this argument only gives some root with real part in (a, b), and this may be the real root. So we need more than one value of E.

### 2.2. Odd r ≥ 5

**Plan.** We move the real root to 0 and look at the reciprocals ζ of the other roots. The numbers Σζ and Σζ² can be read off from the coefficients of E. These are moments, and the inequality of Cauchy and Schwarz makes Σζ² very negative. But if no pair has its real part between a and b, then every ζ lies in one of two small discs, and Σζ² cannot be so negative.

**Step 1: the real root.** For real x we have E′(x) = r∫_a^b w(t)(x − t)^(r−1) dt > 0, because r − 1 is even. Also E(a) < 0 < E(b). So there is exactly one real root x₀, it is simple, and a < x₀ < b. (This is also in Proposition 1 of the paper.) Shift the line so that x₀ = 0. Now w lives on [−α, β] with α = x₀ − a > 0 and β = b − x₀ > 0, and ∫ w(t)t^r dt = 0.

Let z₁, …, z_{r−1} be the other roots, with multiplicity. They are not real and come in conjugate pairs. Put ζ_j = 1/z_j. **Suppose that no z_j has its real part in (−α, β).** We look for a contradiction.

**Step 2: two power sums.** For k = 0, 1, 2, 3 let

R_k = ∫_0^β w(t) t^(r−k) dt and L_k = ∫_{−α}^0 w(t) |t|^(r−k) dt.

These numbers are positive, and R₀ = L₀ because ∫ w(t)t^r dt = 0. Multiply w by a constant so that R₀ = L₀ = 1. Write

u = L₁, v = R₁, p = R₂, q = L₂.

- On the right side t ≤ β, so 1 = R₀ ≤ βv. In the same way 1 ≤ αu. So **1/α ≤ u and 1/β ≤ v.**
- By Cauchy and Schwarz R₁² ≤ R₀R₂ and R₂² ≤ R₁R₃, and the same for L. So **p ≥ v², q ≥ u², R₃ ≥ p²/v and L₃ ≥ q²/u.**

The derivatives of E at 0 are E^(k)(0) = r(r − 1)…(r − k + 1)·∫ w(t)(−t)^(r−k) dt. As r is odd,

E(0) = 0, E′(0) = r(u + v), E″(0) = −r(r − 1)(p − q), E‴(0) = r(r − 1)(r − 2)(R₃ + L₃).

On the other hand E(x)/x = E′(0) + E″(0)x/2 + E‴(0)x²/6 + … = E′(0)·Π(1 − ζ_j x). Compare the coefficients of x and x², and use Σζ_j² = (Σζ_j)² − 2Σ_{i<j}ζ_iζ_j:

Σζ_j = ((r − 1)/2)·(p − q)/(u + v), (2)

Σζ_j² = ((r − 1)²/4)·(p − q)²/(u + v)² − ((r − 1)(r − 2)/3)·(R₃ + L₃)/(u + v) ≤ (r − 1)·B(p, q)/(u + v)², (3)

with B(p, q) = ((r − 1)/4)(p − q)² − ((r − 2)/3)(u + v)(p²/v + q²/u).

**Step 3: an upper bound for Σζ².** Since (u + v)p²/v = p² + (u/v)p² and (u + v)q²/u = q² + (v/u)q², we have

−B(p, q) = ((r − 5)/12)(p² + q²) + ((r − 1)/2)·pq + ((r − 2)/3)·((u/v)p² + (v/u)q²).

As r ≥ 5, no coefficient is negative. So −B(p, q) does not become smaller when p or q grows, and with p ≥ v² and q ≥ u²

−B(p, q) ≥ −B(v², u²) = ((r − 5)/12)(u⁴ + v⁴) + ((r − 1)/2)u²v² + ((r − 2)/3)uv(u² + v²) = (u + v)²·[((r − 5)/12)(u² + v²) + ((r + 1)/6)uv].

Together with (3) this gives

Σζ_j² ≤ −(r − 1)·[((r − 5)/12)(u² + v²) + ((r + 1)/6)·uv]. (4)

**Step 4: the discs.** Let ζ = 1/z be one of the ζ_j, and let x = Re ζ. Then Re z = x/|ζ|².

- *If Re z ≤ −α,* then x < 0 and |ζ|² ≤ −x/α ≤ −ux. So Re ζ² = 2x² − |ζ|² ≥ 2x² + ux ≥ −u²/8.
- *If Re z ≥ β,* then x > 0 and |ζ|² ≤ x/β ≤ vx. So Re ζ² = 2x² − |ζ|² ≥ 2x² − vx ≥ −v²/8.

By our assumption one of the two cases holds for every j. The sum Σζ_j² is real, so it is the sum of the numbers Re ζ_j².

**Step 5: r ≥ 7.** Let M be the larger one of u and v. By step 4, Σζ_j² ≥ −(r − 1)M²/8. In (4) we have (r − 5)/12 ≥ 1/6 and uv > 0, so Σζ_j² < −(r − 1)M²/6. Contradiction.

**Step 6: r = 5.** Now (4) is too weak, and we also use (2). There are two conjugate pairs. Let x₁ and x₂ be the real parts of their ζ. By (2),

2x₁ + 2x₂ = X with X = 2(p − q)/(u + v).

By (3) and the formula for −B in step 3,

Σζ_j² ≤ −4K/(u + v)² with K = 2pq + (u/v)p² + (v/u)q². (5)

*Both pairs on the left (Re z ≤ −α).* The function 2x² + ux is convex. By step 4,

Σζ_j² ≥ 2(2x₁² + ux₁) + 2(2x₂² + ux₂) ≥ 4·(2(X/4)² + uX/4) = X²/2 + uX.

This is larger than −4K/(u + v)². To see this, multiply the difference by (u + v)²/2. We need G(p, q) > 0 for

G(p, q) = (q − p)² − u(u + v)(q − p) + 2K = (1 + 2u/v)p² + (1 + 2v/u)q² + 2pq + u(u + v)p − u(u + v)q.

Since q ≥ u², we have (1 + 2v/u)q² ≥ (u² + 2uv)q > u(u + v)q. So G(p, q) > 0. This contradicts (5).

*Both pairs on the right.* Reflect the line at 0. This exchanges the two sides.

*One pair on each side.* Let x₁ = −ξ < 0 and x₂ = η > 0, s = ξ + η and d = η − ξ = X/2 = (p − q)/(u + v). By step 4,

Σζ_j² ≥ 4ξ² − 2uξ + 4η² − 2vη = 2s² − (u + v)s + 2d² − (v − u)d ≥ −(u + v)²/8 + 2d² − (v − u)d.

This is larger than −4K/(u + v)². To see this, multiply the difference by (u + v)². We need H(p, q) > 0 for

H(p, q) = 2(p − q)² − (v² − u²)(p − q) − (u + v)⁴/8 + 4K
 = (2 + 4u/v)p² + (2 + 4v/u)q² + 4pq − (v² − u²)p + (v² − u²)q − (u + v)⁴/8.

Since p ≥ v² and q ≥ u², we have (2 + 4u/v)p² ≥ (2v² + 4uv)p and (2 + 4v/u)q² ≥ (2u² + 4uv)q. So

H(p, q) ≥ (u² + 4uv + v²)(p + q) + 4pq − (u + v)⁴/8 ≥ (u² + 4uv + v²)(u² + v²) + 4u²v² − (u + v)⁴/8 = (7/8)(u + v)⁴ > 0.

This contradicts (5). ∎

**Remark.** The proof for odd r ≥ 5 does not need a continuous weight. It works for ∫(x − t)^r dμ(t) with every finite positive measure μ on [a, b] that is not concentrated at one point. So f^(r+1) may also have zeros, if it does not change its sign on [a, b] and is not 0 everywhere there.

### 2.3. r = 3

Step 3 needs r ≥ 5. For r = 3 the coefficient (r − 5)/12 is negative, and the theorem is false. The paper gives the example f(x) = x^(3/2), a = 1, b = 36. Here is the calculation. For this f,

P_c(x) = (−c^(−3/2)x³ + 9c^(−1/2)x² + 9c^(1/2)x − c^(3/2))/16.

So 16·(P₃₆(x) − P₁(x)) = (215/216)x³ − (15/2)x² + 45x − 215 = (5/216)·(x − 6)(43x² − 66x + 1548). The roots are 6 and (33 ± 15√291·i)/43. The only pair has the real part 33/43 < 1 = a. And f⁗(x) = (9/16)x^(−5/2) has no zero.

## 3. All pairs for r = 2, 3, 4

**Theorem 2.** Let 2 ≤ r ≤ 4, and let log w be concave on [a, b], where w = |f^(r+1)|. Then every nonreal root of D has real part strictly between a and b.

For f(x) = xⁿ with n ≥ r + 1, w is a multiple of t^(n−r−1), and (n − r − 1)·log t is concave. So **Conjecture 2 holds for r ≤ 4.** (For r = 1 there are no nonreal roots.)

*Proof.* We show Re z < b. Put x = b + y, s = b − t, L = b − a and ρ(s) = w(b − s). Then

E = ∫_0^L ρ(s)(y + s)^r ds = Σ_k C(r, k) M_k y^(r−k), with M_k = ∫_0^L ρ(s) s^k ds > 0.

We have to show that nonreal roots y have Re y < 0. For the other end put x = a − y, s = t − a and ρ(s) = w(a + s). This gives the same polynomial up to sign, with another ρ that is log-concave too, and Re y < 0 means Re x > a.

**Step 1: moments.** Put c_k = M_k/k!. We claim c_k² ≥ c_{k−1}c_{k+1} for k ≥ 1.

For a continuous function g on [0, L] let Tg(u) = ∫_u^L g. Partial integration gives (k + 1)·∫ s^k Tg(s) ds = ∫ s^(k+1) g(s) ds. So c_k = T^(k+1)ρ(0).

Say that g has property H if g(u)·Tg(v) ≤ g(v)·Tg(u) for 0 ≤ u ≤ v ≤ L.

- *ρ has property H.* For s in [v, L] we have ρ(u)ρ(s) ≤ ρ(v)ρ(s − (v − u)), because log ρ is concave and v and s − (v − u) lie between u and s and have the same sum as u and s. Integrate over s from v to L. On the right this gives an integral of ρ over a part of [u, L].
- *If g has property H and g > 0 on [0, L), then g·T²g ≤ (Tg)².* Fix u, and integrate g(u)Tg(v) ≤ g(v)Tg(u) over v from u to L.
- *Then Tg has property H too.* Let u ≤ v < L. (For v = L both sides are 0.) For s in [u, v],
 g(s)·T²g(v)·Tg(v) ≤ g(v)·Tg(s)·T²g(v) ≤ Tg(s)·Tg(v)².
 Divide by Tg(v) > 0 and integrate over s from u to v: (Tg(u) − Tg(v))·T²g(v) ≤ (T²g(u) − T²g(v))·Tg(v). This is Tg(u)·T²g(v) ≤ Tg(v)·T²g(u).

So all T^kρ have property H. The second point for g = T^kρ, k ≥ 1, at u = 0 is c_{k−1}c_{k+1} ≤ c_k².

All c_k are positive, so c_{k+1}/c_k does not increase with k. Hence

**c₀c₃ ≤ c₁c₂ and c₁c₄ ≤ c₂c₃.** (6)

Divide the polynomial by M₀. So let c₀ = 1.

**Step 2: r = 2.** y² + 2c₁y + 2c₂ has nonreal roots only with real part −c₁ < 0.

**Step 3: r = 3.** Let y³ + Ay² + By + C be a real polynomial with A, C > 0, and with a nonreal root of real part p ≥ 0. Then it is (y² − 2py + m)(y + s) with m > 0. Here s = A + 2p > 0, and

AB − C = −2p(sA + m) ≤ 0.

In our case A = 3c₁, B = 6c₂, C = 6c₃. So AB − C = 18c₁c₂ − 6c₃ ≥ 12c₁c₂ > 0 by (6). Contradiction.

**Step 4: r = 4.** Let y⁴ + Ay³ + By² + Cy + E₀ be a real polynomial with A, C > 0, and with a nonreal root of real part p ≥ 0. Then it is (y² − 2py + m)(y² + sy + q) with s = A + 2p > 0, and

ABC − C² − A²E₀ = −2ps((m − q)² + AC) ≤ 0.

In our case A = 4c₁, B = 12c₂, C = 24c₃, E₀ = 24c₄. So

ABC − C² − A²E₀ = 16·(72c₁c₂c₃ − 36c₃² − 24c₁²c₄).

By (6), 36c₃² ≤ 36c₁c₂c₃ and 24c₁·c₁c₄ ≤ 24c₁c₂c₃. So the bracket is at least 12c₁c₂c₃ > 0. Contradiction. ∎

Steps 3 and 4 are the classical criterion of Routh and Hurwitz, with a proof for the direction that we need. For r = 3 and integer powers the result is due to A. Horwitz (Theorem 1 of the paper), who also allows negative powers there.

**The condition on w is needed.** For r = 3 and f(x) = x^(3/2), a = 1, b = 36 the only pair is outside (2.3). For r = 4 and f(x) = 1/x, a = 1, b = 4 it gives a pair with real part below 1. In both cases w is a negative power of t, and log w is convex.

## 4. Conjecture 2 fails for every r ≥ 5

**Theorem 3.** Let r ≥ 7 and n ≥ r + 9, or let r be 5 or 6 and n ≥ 25. Let f(x) = xⁿ. If a/b is small enough, then D has a pair of nonreal roots with real part larger than b.

**Step 1: a consequence of "no root on the right".** Let p(y) = Σ p_j y^j be a real polynomial of degree r ≥ 5. Let m = 2 for r = 5, 6, m = 3 for r = 7, 8, and so on: m is (r − 1)/2, rounded down. Suppose that p_{r−1} ≠ 0 and p_{2m+1} ≠ 0, and that all roots of p have real part ≤ 0. Then

**2m·p_{2m−3}·p_{2m+1} ≤ (m − 1)·p_{2m−1}².** (7)

*Proof.* The sum of the roots is −p_{r−1}/p_r. It is not 0, so at least one root has real part < 0.

Let Re w > 0. Then |p(−w)| < |p(w)|. Indeed, p is real, so |p(−w)| = |p(−w̄)|. For each root z we have |w − z|² − |−w̄ − z|² = −4·Re w·Re z ≥ 0, and for at least one root this is > 0. No factor |w − z| is 0. Multiply over all roots.

Now p(w) − p(−w) = 2w·O(w²) with O(u) = Σ_{k≤m} p_{2k+1}u^k. Let u be a root of O that is not real. Take w with w² = u. Then w is not purely imaginary. Choose the sign such that Re w > 0. Then p(w) = p(−w). Contradiction. So all roots u₁, …, u_m of O are real. By the inequality of Cauchy and Schwarz,

(Σu_i)² ≤ m·Σu_i² = m·((Σu_i)² − 2Σ_{i<j}u_iu_j),

that is 2m·Σ_{i<j}u_iu_j ≤ (m − 1)(Σu_i)². With Σu_i = −p_{2m−1}/p_{2m+1} and Σ_{i<j}u_iu_j = p_{2m−3}/p_{2m+1} this is (7). (It is one of Newton's inequalities.) ∎

**Step 2: binomial coefficients violate (7).** Let p_j = C(n, j) and N = n − 2m. Since

C(n, 2m−1)² / (C(n, 2m−3)·C(n, 2m+1)) = (2m + 1)(2m)(N + 3)(N + 2) / ((2m − 1)(2m − 2)(N + 1)N),

the inequality (7) fails exactly if

(2m + 1)(N + 3)(N + 2) < 2(2m − 1)(N + 1)N. (8)

- m = 2: (8) says N² − 19N − 30 > 0. This holds for N ≥ 21, that is n ≥ 25.
- m ≥ 3 and N ≥ 10: (2m + 1)/(2m − 1) ≤ 7/5, and (N + 3)(N + 2)/((N + 1)N) decreases with N. At N = 10 we have 7·13·12 = 1092 < 1100 = 10·11·10. So (8) holds. For r ≥ 7 and n ≥ r + 9 we have N ≥ 10, because r ≥ 2m + 1.

**Step 3: small a.** Let b = 1. (If f(x) = xⁿ, then stretching a, b and x by the same factor only multiplies D by a constant.) Put x = 1 + y. Then

P₁(1 + y) = Σ_{j≤r} C(n, j)y^j, and P_a(1 + y) = Σ_{j≤r} C(n, j)a^(n−j)(1 + y − a)^j.

All exponents n − j are positive. So for a → 0 every coefficient of D(1 + y) tends to C(n, j). The strict inequality of step 2 is about finitely many coefficients. So for small a the coefficients of D(1 + y) violate (7), and p_{r−1}, p_{2m+1} and p_r are not 0. By step 1, D(1 + y) has a root with real part > 0. So D has a root z with Re z > 1 = b.

This root is not real: for real x ≥ b all values (x − t)^r with t < b are positive in (1), so D(x) > 0. ∎

**Remark.** The border between r = 4 and r = 5 can be seen in a limit. For y = v/n and n → ∞ the polynomial Σ_{j≤r} C(n, j)y^j tends to 1 + v + v²/2! + … + v^r/r!, the beginning of the exponential series. For these polynomials (7) would mean (2m + 1)/(2m − 1) ≥ 2, that is m ≤ 3/2. So for r ≥ 5 they have a root with positive real part.

## 5. Examples

**f(x) = x¹², r = 7, a = 1, b = 10.** The roots are 7.1685, 7.3465 ± 1.4486i, 8.0393 ± 3.1920i and **10.1968 ± 5.8804i**.

There is a short exact proof that a root with real part > 10 exists. The leading coefficient of D is 792·(10⁵ − 1) = 79199208. Take the point z₀ = 10 + u + vi with u = 0.1968487673 and v = 5.8804196615. If all seven roots had real part ≤ 10, then |z₀ − z_j| ≥ u for all j, and |D(z₀)| ≥ 79199208·u⁷. But exact arithmetic gives |D(z₀)| < 0.14 · 79199208·u⁷.

Other examples with a = 1 (exact root count with Routh's rule, decimals rounded):

| r | n | b | pair with real part > b |
|---|---|---|---|
| 5 | 24 | 20 | 20.0057 ± 2.9417i |
| 6 | 13 | 10 | 10.0490 ± 4.0028i |
| 6 | 15 | 2 | 2.0049 ± 0.6455i |
| 7 | 12 | 10 | 10.1968 ± 5.8804i |
| 8 | 12 | 10 | 10.3386 ± 7.7003i |
| 9 | 12 | 20 | 20.3573 ± 20.3716i |
| 10 | 14 | 10 | 11.2468 ± 9.4493i |

For every r ≥ 5 Theorem 3 also shows that Theorem 1 cannot be improved to "all pairs".

The smallest n that we found is 12. For n ≤ 11, all r from 5 to n − 1 and nine ratios b/a, the exact root count gives no failure. This is a test and not a proof for all a and b.
