# Referee report on Theorem A

**SOUND WITH FIXES**

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The theorem and the Lean proof are correct. The fixes concern how the result is described: its relation to the source question and how much of it is new. PROOF.md has a one-page proof (now Section 1 of [proof.md](../proof.md)); EXTENSION.md is unreviewed.

## What the Lean file proves
- Built in a scratch copy in 15 s. No `sorry`, no added axiom; `isGreatest_mean_x2z` depends only on propext, Classical.choice and Quot.sound.
- `mean_x2z_le` is exactly the upper bound, with hypotheses σ, β > 0, σ ≤ β+1, r > 1 and a solution on [0,∞). `isGreatest_mean_x2z` adds attainment, at C₊.
- The derivative is taken within [0,∞), so it is one-sided at 0 and ordinary for t > 0. The limsup is over real T → ∞ in the extended reals, so no junk value can arise. The integrand is continuous, so the interval integral is genuine. Boundedness is proved, not assumed.
- **Not in Lean:** global existence of solutions, linear stability of C±, the equality cases, and attainment at C₋ (immediate by symmetry). PROOF.md covers all four.

## Attacks
- **θ < 0 with σ < 1 and small β.** With c = a²/(4σ) the residual coefficient (1−θ)(3+θ) is negative for θ < −3 (e.g. σ = 1/2, β = 0.01 gives θ = −33), so the first constant fails there. The Lean file uses a²/(4σ(1−θ)) for θ ≤ 0, whose residual 3−4θ is positive. The constant a²/(4σ(2−θ)) covers both signs.
- **σ = β+1.** θ = 1 and the certificate degenerates to a²φ². The bound holds, and equality still forces convergence to C±.
- **σ = 1.** The certificate is (1−Z)² alone; equality still forces convergence to C±.
- **r near 1 or large.** r enters only through q > 0. No step uses its size.
- **Linear stability.** The Routh–Hurwitz quantity is β[r(β+1−σ) + σ(σ+β+3)]. It is positive for all r > 1 exactly when σ ≤ β+1, boundary included.
- **Equality.** The limsup equals β(r−1)² if and only if the trajectory converges to C₊ or C₋, for every σ ≤ β+1.

## Is the theorem trivial in this range?
- **Trivial for β ≥ 2σ**: every trajectory converges to an equilibrium (proof in EXTENSION.md E3).
- **Elementary for σ ≤ 1**: it follows from the source's Table 5 relation, x²z-mean = β(1+σ)(r−1)·z-mean − βσ·z²-mean, and Malkus's bound on the mean of z.
- **Not trivial elsewhere.** I integrated 8320 trajectories: 10 values of β in [0.01, 40], 13 values of σ up to and including β+1, 16 values of r in [2, 10⁶], 4 starts each. In 1578 runs the motion had not settled on C± and the mean of 1 − z/(r−1) after the transient was above 10⁻³, for r as small as 10. A few of these, close to σ = β+1, may be very slow spirals into C±.
  - 290 of those runs have a clearly positive largest Lyapunov exponent. Example: β = 0.1, σ = 0.96, r = 200, exponent about 0.32 over T = 3000, coexisting with the two stable equilibria. The mean is 0.992 of the bound and stays there to T = 80000. This is numerical evidence of chaos, not a proof.
  - No non-convergent run occurred for 3σ < 2β+1, or for σ up to a quarter of the way from (2β+1)/3 to β+1.

## Did anything beat the bound?
No. Finite-time means can exceed it by O(1/T). The largest excess in these runs was 2.8·10⁻⁵ (β = 0.01, σ = 1.01, r = 10⁴). For those parameters the excess halves with each doubling of T (0.0349, 0.0174, 0.0087, 0.0044 for T = 10⁴ to 8·10⁴) and agrees at two step sizes where both were run. Extrapolation gives 0.99998.

**Other motions come close.** Unstable periodic orbits around a single equilibrium, found by shooting to 10⁻⁷ or better:

| β | σ | r | 1 − mean/bound |
|---|---|---|---|
| 1 | 1.9992 | 3000 | 7.6·10⁻⁶ |
| 0.1 | 1.0939 | 300 | 4.3·10⁻⁵ |
| 8/3 | 3.6639 | 3000 | 4.6·10⁻⁵ |
| 1 | 1.965 | 300 | 1.9·10⁻³ |

On each orbit the deficit agrees with the exact sum-of-squares formula to all printed digits. For fixed parameters there is a positive gap between the bound and every trajectory not converging to C±. That gap is not uniform in the parameters.

## Required fixes
**1. The source's open question is not answered.** Goluskin's §3.3 (p. 12) and conclusion (p. 28) conjecture the bound "at the standard parameters", (β, σ, r) = (8/3, 10, 28). There σ = 10 > β+1 = 11/3, so the theorem does not apply. Wherever the source question is mentioned, use:

> Goluskin (arXiv:1610.05335, section 3.3 and conclusion) conjectures the bound mean(x²z) ≤ β(r−1)² at the standard parameters (β, σ, r) = (8/3, 10, 28), and proves it there up to a factor 1.0000003. We prove the sharp bound in a different parameter range, σ ≤ β+1 with every r > 1. The standard parameters are outside this range, so the conjecture itself remains open here.

**2. Credit the source's remark.** Page 14 says: "at some different values of β and σ we have found that quartic V gives sharp bounds on x2 z". The certificate here is a quartic V. Add:

> Goluskin already reports, without giving parameter values or a proof, that quartic auxiliary functions give the sharp bound at some other values of β and σ. The certificate here is quartic and makes this explicit for all σ ≤ β+1.

**3. Say where the content is.** Add:

> For σ ≤ 1 the bound follows from known facts (an identity in Goluskin's Table 5 and Malkus's bound on the mean of z), and for β ≥ 2σ every trajectory converges to an equilibrium. The substantive range is 1 < σ ≤ β+1 with β < 2σ. Numerically, periodic and apparently chaotic motion exists in part of that range.

**4. State the equality case correctly.** Replace "attained at the nonzero equilibria" by:

> The value is attained exactly by the trajectories that converge to one of the two nonzero equilibria.

The Lean file proves only attainment at the equilibrium. Do not describe the "exactly" part as machine-checked.

**Optional.** Use the single constant of EXTENSION.md E1, which removes the sign split.

## Not checked
- Literature after the source paper. The web-search budget was exhausted, so there is no novelty check here. One is needed before publication.
- The published journal version. I compared with the arXiv PDF only, and page numbers refer to it.
- Whether every trajectory converges when 2σ > β and 3σ ≤ 2β+1. The numerics suggest it, and I recall literature on this but could not look it up.
- Nothing was done for σ > β+1, apart from the stability remark and one Hopf-point starting guess for the periodic orbits.

Files here: [`check_proof.py`](programs/A/check_proof.py) (all identities, passes), `OneConstant.lean` (compiles), [`trajectories.c`](programs/A/trajectories.c) (the 8320 runs; use argument 25000000). The author's two Python checks also pass.
