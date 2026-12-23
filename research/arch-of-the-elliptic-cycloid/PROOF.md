# The arch of the elliptic cycloid: proof of Theorem 2

The notation is that of [README.md](README.md). Let 0 < a < b and 0 < s < π. We start from Theorem 1.

**The zeros of D.** D is the product of the two factors a(1 + u²) ± ic(2u cos s + (u² − 1) sin s). As quadratic polynomials in u they have the discriminant −4b². In the upper half plane they have one zero each,

r_± = i(b ∓ c cos s)/(a ± ic sin s), with imaginary part a(b ∓ c cos s)/A > 0, because A = a² + c² sin² s = |a ± ic sin s|².

The other two zeros are the conjugates. All four are different: at a common zero 1 + u² = 0, but at u = ±i the bracket is ±2i e^{±is} ≠ 0. At r_± one factor has the derivative 2ib (leading coefficient times the difference of its zeros), and the other one has the value 2a(1 + r_±²). So

D′(r_±) = 4iab(1 + r_±²).

**Residues.** Put Au + B = ab sinh x. As q = (a²b²/A) cosh² x, we get L = (4a³b³/A^{3/2}) ∫ f dx with f = cosh² x/D. The function f has period 2πi, no pole for real x, and it falls like e^{−2|x|} at both ends of the strip 0 < Im x < 2π. Integrate x·f around this strip. The two long sides together give −2πi ∫ f dx, so

∫ f dx = −Σ (residues of x·f in the strip).

Let ψ_± = arccos(1 ∓ z), with the principal value. The branch cuts of arccos are the real numbers of absolute value ≥ 1. They are not met, because Im z = (c/a) sin s > 0. As |Re z| = (c/b)|cos s| < 1, we have Re(1 ∓ z) > 0. So the real part of ψ_± is strictly between 0 and π/2. Put ζ_± = i(π/2 − ψ_±); its imaginary part is between 0 and π/2. From A = (a + ic sin s)(a − ic sin s) we get

Ar_± + B = i(b ∓ c cos s)(a ∓ ic sin s) + c² sin s cos s = iab ± c(b sin s − ia cos s) = iab(1 ∓ z) = ab sinh ζ_±.

So r_± belongs to x = ζ_± and x = iπ − ζ_±, and its conjugate to 2πi + ζ̄_± and iπ − ζ̄_±. At each such x the residue of x·f is x·A cosh x/(ab D′). (Here cosh x ≠ 0: otherwise 1 ∓ z = ±1, but z is not real. So the four points are different and the poles are simple.) Now cosh ζ_± = sin ψ_±, and the four terms add up to

L = 2 Re [ω₊ψ₊ + ω₋ψ₋], ω_± = 2ab sin ψ_± / (√A (1 + r_±²)).

**The factor ω.** From cosh² ζ_± = A q(r_±)/(a²b²) we get ω_±² = 4q(r_±)/(1 + r_±²)². By Step 2 in README.md (identities between rational functions of u, so they hold for complex u too) this is |P − E(t)|², written as a² (sin t − sin s)² + b² (cos t − cos s)², at a complex t with N(t) = 0. There sin t = ±ia/c and cos t = ∓b/c. (The sign of cos t is seen at s = 0; it cannot jump.) Multiplying out gives ω_±² = w_±².

**The sign.** For 0 < s < π the imaginary part of w_±² is ∓2a³ sin s/c ≠ 0. So w_±² never meets the cut (−∞, 0] of the square root. Hence w_± and ω_± are continuous and never 0 on the set of all (s, a, b) with 0 < s < π and 0 < a < b. This set is connected, so each of the quotients ω₊/w₊ and ω₋/w₋, which are 1 or −1, is constant. For b = 1 and c → 0, √(c/2) ω₊ → e^{−is/2} and √(c/2) ω₋ → e^{i(π−s)/2}. (Here r_± = i(1 ∓ ce^{is}) + O(c²), z = ce^{is} + O(c²), and sin ψ_± is the root of ±z(2 ∓ z) with positive real part.) Both limits have a positive real part, so ω_± = w_±. ∎

**The formula for s = 0.** L is continuous in s. For s → 0 from above, z → c/b, w₊² → (b + c)²(2b − c)/c and w₋² → −(b − c)²(2b + c)/c. Here w₋² comes from the upper half plane, so w₋ → i(b − c)√((2b + c)/c), and 1 + z comes from the upper half plane too, so arccos(1 + z) → −i arcosh(1 + c/b). The product is real, and we get the formula in README.md.
