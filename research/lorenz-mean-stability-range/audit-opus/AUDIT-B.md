# First referee report on Theorem B

**SOUND WITH FIXES**

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee audit of Theorem B (Lorenz, limsup mean(x²z) ≤ β(r−1)² up to and including r_H). I could not break it. The fixes are to
the write-up only; no mathematical claim in the theorem changes. A larger proved region is in `EXTENSION.md`.

## 1. What I checked

**Identities, from the original equations** (`01_derive.py`, exact arithmetic, written in x, y, z, r).
- The scaling, (1), (2), (4), (6), the absorbing-ball inequality, r_H, ω² = β(r_H+σ), and the characteristic polynomial at E±. All
  hold. r_H(10, 8/3) = 470/19.
- (5) from scratch, without `V_coeffs.txt`. The derivative operator on the 18 even nonconstant monomials of degree ≤ 4 has rank 18 over
  ℚ(σ,β,q), so V is unique. The solvability conditions span exactly four equations: (E1), (E3), Λ = μ²+2β²μP+β²q²H, and one
  equation linear in Θ. So (E1), (E3), Λ and Θ are sufficient, and also necessary.
- The Θ equation can always be solved: its Θ coefficient is a nonzero constant times b⁶q⁴σ⁹(2σ−β)(σ+1)(3β+2σ+2).
- The printed V is correct and its denominators contain only σ, β, q. H and H−β²p² are finite on the regions, hence so are p, Λ and Θ.
  V is therefore a genuine polynomial at every parameter. The Cramer determinant is also nonzero, with constant sign, on every region
  (`09_assembled.py`).
- The whole inequality 1−X²Z−𝓛V₁ = (c₁/Θ)[S+(ω²Θ−Λ)φ²], with V solved afresh, is exact at 68 rational parameter points. These include
  x = 1, x = 10⁻⁶, σ = β+1+10⁻³ at β = 1000, region corners, and the extension.

**Positivity program** (`02_bernstein.py`, own derivation of H, p, Θ, own method).
- Tensor Bernstein coefficients in exact integers with de Casteljau subdivision. Unbounded β is handled by β = β₀/w on 0 < w ≤ 1.
  Sub-boxes share closed faces, so there are no gaps.
- All four inequalities are proved on all four regions, for 0 < x ≤ 1. H, H−β²p² and H−βR² are strictly positive at x = 1. G is an exact quotient,
  and 1−x does not divide it again, so x near 1 is covered.
- The author's program reruns clean (47 s). I read its box logic: half-open boxes join correctly, and the lower ends 1/11, 1/6, 3/10, 9/10
  cover the closed ranges in β.
- Planted errors are rejected by my program (sign of R; Θ·1.001; m ≤ 13 in region 4; β ≥ 1/20 in region 1) and by the author's
  (`V`, `R`, `big`).

**Section 3.2 and 3.5, by hand.** The bracket argument, Λ > 0, c₁ > 0 and Θ > 0 are right. V₁ is a fixed polynomial for each parameter, so the average
along any bounded forward trajectory gives the bound. This covers the z-axis and orbits tending to 0 (mean 0) and the end point r = r_H.
x → 0 is never reached, because r > 1.

**Equality.** S = 0 forces W = D = 0 because the form in (6) is strictly positive definite, also at x = 1. Invariance then gives u = 0. This is correct,
and correct at r_H, where the φ² term vanishes. It is a statement about invariant measures, and the draft says so.

**Reformulation.** Correct for all σ > β+1 (2σ−β > 0 there), in the reading given in F6.

**Against known behaviour** (`07_orbits.py`, numerical).
- 23 parameter pairs in and near regions 1–4 and the extension. The periodic orbits born at the Hopf point were continued in amplitude, down to
  between 0.25 r_H and 0.88 r_H depending on the pair.
  All have r < r_H (subcritical), all have mean(X²Z) < 1, and all have mean(φ'²)/(ω² mean φ²) < 1. Example: σ=10, β=8/3, r = 0.769 r_H, mean 0.9245.
- The chaotic orbit at σ=10, β=8/3, r = 0.99 r_H has mean 0.952.
- The bound fails well above r_H, as it should (mean 1.04 at 4r_H and 1.06 at 8r_H for σ=10, β=8/3). No conflict with the theorem.
- Finite-time means can exceed 1 by a few percent in slow cases: for σ=2.2, β=0.1, r=r_H one start gives 1.043 at T=400 and 0.995 at T=12800. That is the
  boundary term (V(T)−V(0))/T, not a counterexample.

**Sources.** Goluskin, arXiv:1610.05335v3: Section 3.3 says x²z "appear[s] to be maximized at the nonzero equilibria" at the standard
parameters, and the conclusion calls the bound "conjectured … at the standard parameters". At r = 28 that paper found degrees 4 and 6
insufficient and degree 8 apparently sharp. This does not conflict with quartic V at r ≤ 24.74. Section 4.2.1 adds that "at some different values of β and σ we have found that
quartic V gives sharp bounds on" x²z. The draft must cite this (F4). Parker, arXiv:2401.10649, Theorem 3: globally stable for 0 ≤ ρ ≤ 12 at σ=10, β=8/3. The credit for small r is right.

## 2. Required fixes

**F1. proof.md, Section 3.1.** Θ is never printed, so (5) cannot be checked from the text. Replace "provided that κ, μ, H, P, R satisfy the two
equations (E1), (E3) below and Θ is given by the equation that is linear in Θ." with:

> provided that κ, μ, H, P, R satisfy (E1) and (E3) below and, with M = β+σ+1,
>
>     Θ = 2μ − κ² − 2βσq/M
>         + β²R (μ+4σ(σ+1)) [(σ+1)M + q(β+1−σ)] / (2σ²(σ+1)M)
>         + βμP [(σ+1)M(β(2σ−1)+2σ(σ+1)) − βq(β+1−σ)] / (2qσ²(σ+1)M)
>         + βH [q²β(β−1)(β+1−σ) + q(σ+1)(3β³+β²(3σ+8)+β(2σ²−σ+5)+2σ(σ+1)²) + 2β(σ+1)²M(β+σ+3)] / (4σ²(σ+1)M).
>
> These conditions, with the formula for Λ, are also necessary. The denominators of V contain only σ, β and q.

(Checked exactly, modulo (E1) and (E3), in `10_theta_short.py`.)

**F2. proof.md, Section 3.3.** After "explicit rational functions of (β, n, x)" add:

> The program shows that the denominators of H and of H − β²p² do not vanish on the regions, so H, p, Λ and Θ are finite there and V is a
> polynomial for every parameter value.

**F3. RESULT.md, "Numerical only".** The second bullet is weaker than the theorem above it. Replace it with:

> - Earlier semidefinite programs show small misses near σ = 40(β+1), so quartic V may not suffice for every σ.

**F4. RESULT.md and Credits: attribution.** Goluskin's statement is for the standard parameters only. In Credits replace "The conjecture, the
auxiliary-function method for this system and the mean identities are due to D. Goluskin" with:

> The conjecture at the standard parameters, the auxiliary-function method for this system and the mean identities are due to D. Goluskin

and add:

> That paper also reports, without listing the values, that quartic V gives sharp bounds on the mean of x²z at some other values of β and σ. The
> question for all parameters at which E± are linearly stable is the one studied here.

**F5. RESULT.md.** It refers to `CONJECTURES.md`, `base/` and `lean/`, which are not in the folder read here. Ship them or drop the references. State in the
Theorem B entry: "Theorem B is not formalised in Lean."

**F6. RESULT.md, "Reformulation".** As written, "mean" is ambiguous when time averages do not converge. Replace the first sentence with:

> For σ > β+1 the bound holds for every invariant probability measure if and only if ∫φ'² ≤ ω²∫φ² for every such measure. On a single
> trajectory it is equivalent to limsup mean(φ'² − ω²φ²) ≤ 0 (one limsup of the difference, not two separate limsups).

## 3. Optional
- Λ = (μ+β²P)² + β²(q²H−β²P²) > 0 is a one-line proof that needs no sign of μ. It can replace the last sentence of 3.2.
- "Largest number of boxes is 303" is the total over all factors of one quantity, counting parent boxes.
- Remark for 3.5: finite-time means may exceed the bound; only the limsup is bounded.

## 4. Not checked
Theorem A's uniqueness part and the Lean files (other referee; I only confirmed identities (1), (2)). The claim about Yue Ma. Novelty: no search was made. The old
semidefinite programs. The author's grid claim in `CONJECTURES.md` was not available.
