# Hostile referee audit: Hill positive-height-axis theorem

Audited: `../README.md`, `../proof.md` (§§1–9), `../expansion.py`, `../Tests.lean`,
`../Axis.lean`, `../Count.lean`, plus the reused base Lean files. Date 2026-12-21.

## Verdict: **SOUND WITH GAPS**

I found no mathematical error. The theorem's new ingredient is the q-independent
exceptional set E, shown finite on every (0,H] by a small-height splitting computation
instead of numerics. It checks out by hand, by their exact script, and by my independent
nonlinear KS numerics. The gaps are about presentation and significance, not
correctness. E is never located. The theorem holds only on elliptic arcs, and
numerically those stop at h ≈ 1.3185, so "the whole positive height axis" is mostly an
empty statement. The dynamics remain paper-only, with Lean covering only abstract lemmas.

## 1. How E is defined and why it is finite

- **Definition (§5).** E is the set of positive h where any of 15 real-analytic functions of
  ε = h^{3/2}/√2 vanishes. They are Δ, P(1), P(−1), four off-diagonals M03, M12, N03, N12,
  six slope evaluations P(U_ii + tU_ij) (t = ±2ε at P, t = 0 at C), the stationary-root
  test D_l, and the curvature test K_s. They are built from the 4×4 transfer matrix of
  the scaled linear equation (5) on the fixed interval φ ∈ [0, π].
- **Analyticity.** The coefficient of (5) contains (1+ε²f)^{-1/2} with f ≥ 0, so it is
  analytic on a complex neighbourhood of all of ℝ. F, M and N are therefore real-analytic
  on ℝ, including at ε = 0 and below it. The tests are polynomials in the entries and in
  their ε-derivatives, so they are analytic too. **OK.**
- **Not identically zero.** This is where the "certified nonzero value" has to come from.
  It comes from exact Taylor leading terms at ε = 0, not from numerics:
  - M = I + εC + ε²(C²/2 + D₂) + O(ε³).
  - The identity 2(S_M − I) = (M − I)²M⁻¹ removes the unknown ε³ term of M, which gives
    S_M = (1 − π²ε²/2)I + ½ε³(CD₂ + D₂C) + O(ε⁴).
  - The cubic blocks are ±[[0,9],[15,0]]π²/8 at P and the transposed pattern at C.
  - From these: Δ ~ (135π⁴/16)ε⁶, U_ij ~ ε³·const, the slope limits are √(15/9) and √(9/15),
    D_l ~ ε⁸·const, and (u'/w' + w'/u')² > 4 with limit 4, so it is nonconstant and K_s ≢ 0.

  I re-derived the cubic cancellation and the B_s, C_s and (12) identities by hand. I
  re-ran `expansion.py`, which uses exact rationals, and it passes.

  The expansion also matches my numerics. At h = 0.05 the predicted indices
  (0.99968449, 0.99969866) agree with integrated values to about 1e-9. At h = 0.2 they agree
  to 2e-5, which is consistent with an O(ε⁴) remainder. **Rigorous.**
- **Finite on (0,H].** Take [0, ε(H)], which is compact and includes 0. Zeros of a
  nonidentically-zero analytic function on it are finite. The zero at ε = 0 itself (Δ, P(1)
  and others vanish there) is isolated, so E cannot accumulate at h → 0. **OK.**
- **h → ∞.** Nothing is claimed. RESULT and CONJECTURES explicitly decline finiteness on the
  unbounded axis, and the argument gives nothing there. That is not an overclaim.
- **Dependence on q.** E does not depend on q. The q-dependent companion exclusion is
  handled separately and counted in the error term of (17).

## 2. Is E computable or given explicitly?

**Only proved finite. It is never located.** RESULT says so honestly ("specified by tests,
without numerical isolation"). I found no overclaim beyond "finite in each (0,H]".

My own uncertified numeric localisation of the points of E that matter, for 0.06 < h < 3:

| h ≈ | test | meaning |
|---|---|---|
| 0.5867 | D_l | **u_τ has a fold (maximum u_τ ≈ 0.0813)**. The τ rotation is not monotone on its first arc. |
| 0.6605 | P-slope t = +2ε (both blocks) | zero P1 crossing velocity for one root, inside the region where both indices are elliptic |
| 0.719 | K_s | inflection of the w(u) graph, where d²w/du² changes sign |
| 0.7605 | P(−1) | σ leaves through −1 |
| 0.832 | P(1) | τ leaves through +1 |
| 0.9905, 1.1195 | C-slope, P-slope t = −2ε | in the hyperbolic region, so irrelevant |
| 1.1171, 1.164 | D_l | in the hyperbolic region, so irrelevant |
| 1.2835 | P(1) | τ re-enters the elliptic range |
| 1.3085 | P(−1) | σ re-enters the elliptic range |
| 1.3185 | Δ | Krein collision of the two elliptic indices. The pair is complex beyond it. |
| 2.9275, 2.9759 | Δ, D_l | the pair becomes real hyperbolic, both indices > 1 |

The table also omits further zeros of K_s inside the hyperbolic region. They are harmless,
and my finite-difference curvature is noisy below h ≈ 0.08.

## 3. Independent numerics

My model is a KS regularization of Hill's problem, with the scripts in this directory.

- **The model.** `ks_check.py` derives Hamilton's equations of the regularized K symbolically
  with sympy. It confirms that eq. (3) equals X_K − r·i(u,w) exactly. That extra term is the
  phase vector field, which is invisible in the quotient.
- **The monodromy.** `hillks.py` gets F and M by central finite differences of the
  **nonlinear** flow (3) in s-time. It also integrates (5) separately.
  - In `compare.py` the two agree to 1e-12 to 1e-11 for h ≤ 1. The gap grows to 2.5e-5 at
    h = 3, where entries are about 10², so it is loss of conditioning.
  - Reversibility holds numerically: off-block entries of S_M are below 6e-10 over the
    whole scan, and the plus and minus blocks have the same characteristic polynomial to
    2e-11.
  - At h = 0.8 the indices are (−1.30343, 0.96761), matching the probe quoted in TARGET.
  - In the base band, h = 0.425 gives (0.70792, 0.90750), which lies inside the certified
    enclosures σ ∈ [.682, .732] and τ ∈ [.9036, .9115].
- **The index scan** (`scan.py`, `deriv.py`, 2951 points on [0.05, 3]):
  - σ is elliptic on (0, 0.7605) and (1.3085, 1.3185).
  - τ is elliptic on (0, 0.832) and (1.2835, 1.3185).
  - The pair is complex on (1.3185, 2.9275) and real hyperbolic beyond.
  - Spot samples at h = 4, 6 and 10 are strongly hyperbolic (a1 ≈ 527, 1941, 9306), with no
    sign of a return to the elliptic range.
- **Spot checks near h = 1 and h = 2 are vacuous.** At h = 1 the indices are (−2.749, 1.230),
  both hyperbolic. At h = 2 they are a complex pair. **There is no resonance at all near h = 1
  or h = 2.** I substituted the nearest out-of-band resonances (`reson.py`, `shoot*.py`):

| resonance | h* | du/dh | companion | min \|test\| | nonlinear shot |
|---|---|---|---|---|---|
| σ = 1/3 (odd) | 0.6912787 | 1.24 | elliptic, qw = 0.222 | 0.080 | P1→C1 converges. h − h* = −6.5e-6 at β = 2e-3 and −1.6e-6 at β = 1e-3, so it scales as β². |
| σ = 3/8 (0 mod 4) | 0.7210175 | 1.61 | elliptic, qw = 0.549 | 0.156 | P1→P3 converges, β² scaling |
| τ = 1/6 (2 mod 4) | 1.3096283 | 6.27 | elliptic, qw = 2.633 | 0.109 | P1→C3 converges, β² scaling |
| σ = 2/5 | 0.7350884 and 1.3119370 | 1.98 and −14.99 | elliptic | 0.15 and 0.27 | not shot |
| τ = 1/4 | 1.3176770 | 30.1 | elliptic | 0.100 (Δ) | not shot. Sits 0.0008 below the Krein point. |

For each nonlinear shot (`shoot.log`, `zcheck.log`):

- **Closure and least period.** The orbit closes after 2q transfers to about 1e-14, with
  alternating C/P hits.
- **Linear prediction.** The Newton solution matches the eigenline prediction (10) for Im c.
- **Collisions.** None. Min r > 0, and it scales as β².
- **Nonplanarity.** The third singular value of the positions is nonzero and scales with β.
- **Symmetry types.**
  - For odd q = 3, the P-hit horizontal positions are not closed under negation (gap 1e-3,
    the same size as the positions themselves), so there is no Z or R3 symmetry, as claimed.
  - For q = 6 and q = 8, Zγ(s) = γ(s + T/2) holds to 3e-6 and 2e-8 respectively, as claimed.

I did not shoot the second family of each row (P3 start, or C1→C3), and I did not shoot near
the Krein point.

## 4. Lean

- **Their checks pass.** I re-ran `run.sh` under the memory cap (Lean 4.33.1 needed elan on
  PATH). It passes, and its 37 `#print axioms` reports are identical to `verification.log`.
  There is no `sorry`, `admit`, `native_decide` or custom axiom in any of the seven files.
- **What Lean covers is abstract only.**
  - `finite_bad`: finitely many analytic functions, each nonzero somewhere, have a finite
    common zero set on a compact.
  - Vieta, slope, ratio and curvature identities.
  - An abstract companion lemma, the simple-zero lemma and the IFT branch lemma.
  - The lattice chord count and the (17) bookkeeping.
  - Base lemmas on frames, parity and tail.
- **What Lean does not cover.**
  - That the 15 Hill functions are analytic and have nonzero values. The ε-expansion is
    paper plus `expansion.py`.
  - The KS reduction, the sections, the transfer ODE, the actual shooting maps, and the
    physical geometry and period claims.

  All of that is paper. FORMAL.md states this accurately.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Significance (major framing) | "Whole positive height axis" in practice means h < 1.3185. Numerically there are no elliptic indices on (1.3185, 3], and samples up to 10 are strongly hyperbolic, so the theorem is vacuous there. No resonance exists near h = 1 or h = 2. RESULT never says this, and only the CONJECTURES aside hints at it. Not false, but it reads bigger than it is. |
| 2 | Gap (stated) | E is only proved finite. No points are enclosed or certified, so no specific out-of-band resonance is certified as lying outside E. My numerics put the nearest out-of-band resonances 0.03–0.3 in |test| away from E, but that is uncertified. |
| 3 | Minor | The fold of u_τ at h ≈ 0.587 is a real feature: the τ rotation is not monotone on (0, 0.832). The proof handles it through E and the piecewise count. RESULT's "rotations increase at small height" is correct but local. |
| 4 | Minor | E is larger than necessary. K_s also discards equal-speed points, and the slope and D_l tests vanish in hyperbolic regions. Harmless, and acknowledged. |
| 5 | Minor (labels) | The "conjectured symmetry types" use the geometric planes y=0 and x=0 rather than the printed Aydin–Batkhin subscripts. The odd-row labels differ from the conjecture as printed, as TARGET and proof §1 note. Any external claim must carry this caveat. |
| 6 | Gap (scope) | The KS quotient, section transversality, shooting maps, clearance and minimality (§§2, 6–8) are adapted from the refereed band proof and are paper-only. I checked them only through numeric spot checks of three resonances, not a line-by-line re-referee. I found no error. |
| 7 | Minor | The second family of each row and resonances near the Krein point h ≈ 1.3185 were not tested numerically. There u' is about 30, so the margins are thin. |
| 8 | Minor (process) | RESULT's reproduction command does not set PATH for elan. Inside `systemd-run --scope` it fails with `lean: not found` unless PATH is passed through. |

## Verified versus unverified

**Verified (by me)**
- Eq. (3) is Hamilton's equations of K up to the phase field (symbolic).
- Eq. (5) is the correct scaled linearization: by hand, and it agrees numerically with
  nonlinear finite differences of (3) to about 1e-11.
- The ε² mean (8), the cubic cancellation and the cubic blocks: by hand, through
  `expansion.py`, and numerically.
- The asymptotics of the indices and rotations, (9).
- Each test is nonidentically zero, from its leading Taylor term. With analyticity on ℝ,
  this makes E ∩ (0,H] finite.
- The identities (11) and (12), and the curvature implication.
- The φ(q) and 8^ω/q bounds, and the chord-count logic of §9.
- All Lean files compile, with standard axioms only.
- Numerical localisation of E on (0.06, 3), and the elliptic-arc structure.
- Three out-of-band resonances (q = 3, 6, 8, one in each row of the table), by
  nonlinear shooting. Each shows the predicted first-family type, closure, no collision,
  nonplanarity and the correct Z behaviour.

**Unverified**
- Certified enclosures of E. None exist.
- Behaviour for h > 10.
- The second family of each row.
- A line-by-line re-referee of §§2, 6–8 beyond the base audit.
- The prior-work and novelty screen. PRIOR.md admits the OpenAlex citing query hit a 429.

## Significance (honest)

The new content is real but modest.

- **What is new.** A q-independent nondegeneracy set E. Its nonidentity is proved
  analytically from an ε³ Krein-type splitting at small height, where earlier work had
  only a certified band. There is also a clean uniform resonance count with error
  O(q^{2/3} + 2^{ω(q)}).
- **How far it reaches.** The elliptic region is bounded, roughly h < 1.32 numerically. So
  this upgrades "one certified band" to "every bounded interval, all but finitely many
  heights", and that set of heights is essentially (0, 1.32).
- **What kind of result it is.** Technically it is a standard reversible-shooting plus
  analytic-genericity argument. The ε-splitting trick is the nice part.
- **What it does not do.** It gives no certified list of exceptional heights. It says
  nothing at the 6–8 physically interesting degeneracies found here: the fold, the
  inflection, the zero-velocity crossing and the Krein collision.
- **How to present it.** As a local theorem, without "entire axis" headline language.
