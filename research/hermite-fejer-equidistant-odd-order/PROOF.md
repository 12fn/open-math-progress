# Hermite–Fejér interpolation of odd order at equally spaced nodes: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Section 1 has the statement, Section 2 a periodic function, Section 3 an exact formula for the error, Sections 4 and 5 the size of its two parts, Section 6 the conclusion, and Section 7 remarks. The program [check.py](check.py) tests the formulas.

## 1. The statement

Let m ≥ 3 be odd, m = 2r + 1. Let n ≥ 1 and x_k = −1 + 2k/n for k = 0, …, n. H = H_{mn} is the polynomial of degree at most m(n + 1) − 1 with H(x_k) = x_k and H′(x_k) = … = H^(m−1)(x_k) = 0 for all k. Write

- φ(x) = (1 + x) log(1 + x) + (1 − x) log(1 − x);
- ρ(x) = (m/2) φ(x) + m log cos(π/(2m));
- x_m for the number in (0, 1) with ρ(x_m) = 0.

φ is even, φ(0) = 0, and φ increases on [0, 1] to 2 log 2. Since cos(π/(2m)) ≥ cos(π/6) > 1/2, we have ρ(0) < 0 < ρ(1). So x_m exists and is unique; ρ < 0 for |x| < x_m and ρ > 0 for x_m < |x| ≤ 1.

**Theorem.** Let m ≥ 3 be odd.

(a) x − H(x) = O(1/n) uniformly for |x| ≤ x_m. So H_{mn}(x) → x uniformly on [−x_m, x_m]. For 0 < |x| ≤ x_m the order 1/n is exact: |x − H(x)| ≥ c(x)/n for infinitely many n, with c(x) > 0.

(b) Let x_m < |x| < 1. Then limsup (1/n) log|H_{mn}(x) − x| = ρ(x) > 0. Of any two consecutive large n, at least one has |x − H(x)| ≥ c(x) n^(−3/2) e^(nρ(x)) with c(x) > 0.

So for 0 < |x| < 1 the limsup is max(0, ρ(x)). This is smaller than (m/2) φ(x), because φ(x) > 0 and log cos(π/(2m)) < 0. **The formula (1.3) of the paper is false for every odd m ≥ 3 and every x with 0 < |x| < 1**, and for 0 < |x| ≤ x_m there is no divergence at all.

(c) Let T = tan(π/(2m)) and let C(2r, r) be the middle binomial coefficient. For x_m < |x| < 1

|x − H(x)| = A(x) q_n(x) n^(−3/2) |sin(πn(1 + x)/2)|^m e^(nρ(x)) (1 + O(1/n)) + O(1/n), (4)

with q_n(x) = |x|/(x² + T²) for odd n, q_n(x) = T/(x² + T²) for even n, and

A(x) = 2/(π² r C(2r, r)) · √(2π/m) · (2 cos(π/(2m)))^(m−1) · (1 − x²)^(m/2).

## 2. A periodic function that looks like u at every integer

Let K = 4^r/C(2r, r). This is 1 divided by the mean value of sin^(2r). Put

E(t) = t − K ∫₀ᵗ sin^(2r)(πv) dv. (1)

- E has period 1, by the choice of K. So for every integer k and small u: E(k + u) = E(u) = u + O(u^(2r+1)) = u + O(u^m).
- From sin^(2r)(πv) = 4^(−r) [C(2r, r) + 2 Σ_{j=1}^{r} (−1)^j C(2r, r + j) cos(2πjv)] we get E(t) = Σ_{j=1}^{r} a_j sin(2πjt) with a_j = (−1)^(j+1) C(2r, r + j)/(πj C(2r, r)). In particular |a_r| = 1/(πr C(2r, r)) ≠ 0.
- E(t) > 0 for 0 < t < 1/2. In fact E(0) = E(1/2) = 0, and E′ = 1 − K sin^(2r)(πt) is first positive and then negative on (0, 1/2), as sin increases there. E is odd, so E vanishes only at the integers and half-integers.

For m = 3 this is E(t) = sin(2πt)/(2π).

*Here the parity of m is used.* For even m the power sin^(m−1) has mean value 0, and (1) does not work. See Section 7.

## 3. An exact formula for the error

Put y = n(1 + x)/2, so that the nodes are y = 0, 1, …, n. Let M = n + 1 and P(t) = t(t − 1)⋯(t − n). As dx/dy = 2/n,

x − H(x) = (2/n) D(y), (2)

where D is a polynomial of degree at most mM − 1 with D(k) = 0, D′(k) = 1 and D^(p)(k) = 0 for 2 ≤ p ≤ m − 1, for k = 0, …, n. So D(k + u) = u + O(u^m), as for E.

**Lemma 1.** Let σ > 0 and 0 < y < n, y not an integer. Then

D(y) = E(y) + P(y)^m · Im J / π, where J = ∫ E(t) / (P(t)^m (t − y)) dt over the line Im t = σ from left to right. (3)

*Proof.* Let F(t) = E(t)/(P(t)^m (t − y)). Integrate F counterclockwise over the rectangle with the sides Im t = ±σ, Re t = ±R. E is bounded in the strip and |P(t)^m (t − y)| ≥ |t|⁴ for large |t|, so the vertical sides give 0 in the limit R → ∞. The integral over the lower line is the complex conjugate of J, because E and P are real on the real axis. So the sum of all residues is (J̄ − J)/(2πi) = −Im J/π.

The residue at y is E(y)/P(y)^m. The pole at k: E and D agree at k up to O(u^m), and P^m has a zero of order m. So E/P^m and D/P^m have the same principal part S_k at k, and the residue of F at k is that of S_k(t)/(t − y), which is −S_k(y). As deg D < deg P^m, the partial fraction expansion is D/P^m = Σ S_k. So the sum of all residues is E(y)/P(y)^m − D(y)/P(y)^m. ∎

For m = 1 we have r = 0 and E = 0, so D = 0. This is right: ordinary interpolation reproduces x.

## 4. The integral

Put τ = T/2 = tan(π/(2m))/2 and take σ = Mτ in (3).

**Lemma 2.** Let c = cos(π/(2m)) and 0 < δ < 1. Uniformly for |x| ≤ 1 − δ

J = J₀ (1 + O(1/n)), |J₀| = |a_r| · √(2π/(mM)) · (1/(2c)) · (2ec/M)^(mM) / |x + iT| · (1 + O(1/n)). (5)

Up to a factor 1 + O(1/n), J₀ is an imaginary multiple of x + iT for odd n and a real multiple of it for even n. So, for δ ≤ |x| ≤ 1 − δ and up to a factor 1 + O(1/n),

|Im J₀| = |J₀| · |x|/|x + iT| (n odd), |Im J₀| = |J₀| · T/|x + iT| (n even). (6)

*Proof.* Write t = n/2 + Mξ + iσ with real ξ.

*The polynomial.* The numbers u_k = (k − n/2)/M are the midpoints of M equal parts of [−1/2, 1/2], and (t − k)/M = ξ + iτ − u_k. By the midpoint rule

log P(t) = M log M + M V(ξ) + O(1/M), V(ξ) = ∫_{−1/2}^{1/2} log(ξ + iτ − u) du,

up to multiples of 2πi and uniformly in ξ, because the second derivative of the integrand is at most 1/τ².

*The real part of V* is even, and for ξ > 0 its derivative ½ log[((ξ + ½)² + τ²)/((ξ − ½)² + τ²)] is positive. For |ξ| > 1/2 it is at least log(|ξ| − 1/2). So Re V has a strict minimum at 0 and grows like log|ξ|.

*At 0.* The number ½ + iτ has the argument π/(2m) and the modulus 1/(2c). So

V′(0) = log(½ + iτ) − log(−½ + iτ) = −iπ(m − 1)/m, V″(0) = 1/(τ² + ¼) = 4c²,

Re V(0) = −log(2c) − 1 + πτ(m − 1)/m.

*The function E.* On the line, E(t) = (i/2) a_r e^(−2πirt) (1 + O(e^(−2πσ))). Here e^(−2πirt) = (−1)^(rn) e^(2πrσ) e^(−2πirMξ), and 2πr = π(m − 1).

*Laplace's method.* So J = (i/2) a_r (−1)^(rn) e^(2πrσ) M^(−mM) ∫ exp(M h(ξ) + O(1/M)) · M dξ/(t − y) with h(ξ) = −iπ(m − 1)ξ − mV(ξ). We chose τ such that h′(0) = −iπ(m − 1) − mV′(0) = 0. Further h″(0) = −4mc² < 0, and Re h = −m Re V has its only maximum at 0 and falls like −m log|ξ|. We have (t − y)/M = iτ + ξ − (y − n/2)/M. This is at least τ in modulus and smooth in ξ, uniformly in y. So Laplace's method applies, uniformly for |x| ≤ 1 − δ, with a relative error O(1/M):

J = J₀(1 + O(1/M)), J₀ = [E/P^m](n/2 + iσ) · (iσ − nx/2)^(−1) · M √(2π/(4mc²M)),

because y − n/2 = nx/2. The size: e^(2πrσ) M^(−mM) e^(−mM Re V(0)) = (2ec/M)^(mM), as the terms with τ cancel. And |iσ − nx/2| = (n/2)|x − iT| (1 + O(1/n)), so M/|iσ − nx/2| = (2/|x + iT|)(1 + O(1/n)). This gives (5).

*The phase.* The zeros of P are symmetric about n/2, and (a + iσ)(−a + iσ) = −(a² + σ²). So P(n/2 + iσ) = i^M |P(n/2 + iσ)|. Hence E/P^m at n/2 + iσ is ±i^(1−mM) times a positive number, up to the factor 1 + O(e^(−2πσ)). This is ±i for even M and ±1 for odd M, since m is odd. The other factor is a positive multiple of −nx/2 − iσ. The direction of this number is that of x + iT up to the sign and up to O(1/n). For even M (odd n) the imaginary part of J₀ comes from nx/2, for odd M (even n) from σ. This is (6). ∎

For x ≠ 0 the two fractions in (6) are positive. So |Im J| = |Im J₀|(1 + O(1/n)), uniformly for δ ≤ |x| ≤ 1 − δ.

## 5. The polynomial P at y

The reflection formula of the gamma function gives |P(y)| = Γ(y + 1) Γ(n − y + 1) |sin πy|/π. With Stirling's formula, uniformly for |x| ≤ 1 − δ,

|P(y)| = n √(1 − x²) (n/(2e))ⁿ e^(nφ(x)/2) |sin πy| (1 + O(1/n)). (7)

We multiply the m-th power of (7) with (5). As (n/M)^(mM) → e^(−m) with a relative error O(1/n),

(n/(2e))^(mn) n^m (2ec/M)^(mM) = (2ec)^m c^(mn) (n/M)^(mM) = (2c)^m c^(mn) (1 + O(1/n)).

And e^(nmφ(x)/2) c^(mn) = e^(nρ(x)). Therefore, uniformly for |x| ≤ 1 − δ,

|P(y)^m J| = |a_r| √(2π/(mn)) (2c)^(m−1) (1 − x²)^(m/2) |sin πy|^m e^(nρ(x)) / |x + iT| · (1 + O(1/n)). (8)

## 6. The conclusion

By (2) and (3), n(x − H(x)) = 2E(y) + (2/π) P(y)^m Im J. If y is an integer then x is a node, and all claims with O are trivial.

**(a)** By (8) with δ = 1 − x_m the second term is O(n^(−1/2) e^(nρ(x))), uniformly for |x| ≤ x_m, and ρ ≤ 0 there. (At the ends |x| = x_m, where ρ = 0, it still tends to 0 like n^(−1/2).) As E is bounded, x − H(x) = O(1/n) uniformly. For the last claim let 0 < |x| ≤ x_m. Then n(1 + x) = 2y, and 1 + x is not an integer. So of any two consecutive n at least one has a distance of 2y to the integers above a fixed number d(x) > 0 (if both distances were small, the distance of 1 + x would be small too). For these n, |E(y)| is above a fixed positive number by Section 2, and the second term tends to 0.

**(b), (c)** Let x_m < |x| < 1. From (8) and (6) we get formula (4), where the term O(1/n) is 2E(y)/n. So limsup (1/n) log|x − H(x)| ≤ ρ(x). The number (1 + x)/2 is not an integer. As before, of any two consecutive n at least one has |sin πy| ≥ d(x) > 0. For these n the first term in (4) is at least c(x) n^(−3/2) e^(nρ(x)), and this is much larger than 1/n. So the limsup is ρ(x). ∎

A limit instead of the limsup is not possible in general: if x is rational, then x is a node for infinitely many n, and the error is 0 there.

## 7. Remarks

**The reason in one sentence.** For odd m the contributions of neighbouring nodes have opposite signs and nearly the same size, so they almost cancel, and what is left is decided by two saddle points in the complex plane above and below the middle node, at a height of about n · tan(π/(2m))/2 node distances.

**A classical relative.** The same loss occurs in Σ_k (−1)^k C(2N, k)^m. For m = 3 Dixon's identity gives the value (−1)^N (3N)!/(N!)³. This grows like 27^N, and without the signs the sum grows like 64^N. The quotient is cos(π/6)^(3·2N), the factor of our theorem for n = 2N. N. G. de Bruijn treats these sums for general exponents with the saddle point method in the book *Asymptotic Methods in Analysis*. (We quote the method from memory. That the book treats these sums is confirmed by the page [Binomial Sums](https://mathworld.wolfram.com/BinomialSums.html) of MathWorld.)

**Even m.** For even m the function sin^(m−1) in (1) has to be replaced by sin^m. Then E has the top frequency r = m/2 in place of (m − 1)/2, and the equation h′(0) = 0 becomes V′(0) = −iπ. This would need τ = 0: the saddle point falls onto the real axis, cos(π/(2m)) is replaced by 1, and the rate would be (m/2) φ(x). This agrees with the theorem of the paper. We give this only as an explanation, not as a proof.

**The upper bound of the paper.** The first half of the proof in the paper, up to (3.4), bounds the absolute value of every term. The paper writes it for even m, where the polynomials B_{1k} are positive. With |B_{1k}| in place of B_{1k} it works for every m and gives limsup ≤ (m/2) φ(x). The second half needs that the B_{1k} are positive, and for odd m this fails in general. For example, for m = 3, n = 4 and the node y = 1, the polynomial is 1 + (5/2)(y − 1) in the variable y of Section 3, and this is negative for y < 3/5.

**Large m.** −2 log cos(π/(2m)) is about π²/(4m²), and φ(x) is about x² for small x. So x_m is about π/(2m).
