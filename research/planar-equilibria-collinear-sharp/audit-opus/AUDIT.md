# Hostile referee audit: sharp real equilibria near a line

Auditor: Opus (independent referee), 2026-12-21. Scope: `README.md`, `proof.md`, `lean/*.lean`, `TARGET.md`.

## Verdict: **SOUND**

The main theorem holds. Collinear sites through the origin with positive masses give exactly n+1 or n+3 equilibria. There is an open neighbourhood in all 3n coordinates with at most n+3, and n+3 is attained on a nonempty open set, which is non-collinear for n ≥ 3. I rebuilt it from source in Lean 4.33.1 + Mathlib, and it depends only on `propext, Classical.choice, Quot.sound`. My own certified root counter agrees on every resolved instance. Nothing in the formal scope is broken. The paper-only extras in §6 are not formalised, and the docs say so honestly.

## Issue table

| # | Severity | Issue | Status |
|---|---|---|---|
| 1 | Info | §6 is not in Lean: the claim that every neighbourhood of a triple zero realises all of n+1, n+2, n+3, and the lower bound n+1 throughout the neighbourhood. That section relies on the Weierstrass preparation theorem. README and RESULT say this. | Paper-only. The argument reads correctly. I spot-checked it numerically: along the family m_i = w_i(d_i²+t)^{3/2}, t>0 gives n+3 and t<0 gives n+1. |
| 2 | Info | The neighbourhood depends on the configuration (it is not uniform), and the theorem is local. My random planar configurations far from a line also gave ≤ n+3, but Arustamyan et al. show larger counts elsewhere, so nothing global is claimed. That is correctly stated. | OK |
| 3 | Minor/doc | `verify.sh` writes its build directory under `lean/` and uses an 8G scope. That is harmless. My rebuild used a copy in `audit-opus/` under a 6G scope. | OK |
| 4 | Minor | Under random perturbation near a triple zero, n+1 is the generic outcome (about 90% in my samples). n+3 needs the t-direction, and n+2 is codimension 1. This is consistent with the cubic unfolding in §6. It is not an error, but "all three counts" is a statement about specific directions. | OK |

No mathematical errors found.

## What I checked

### Lean (rebuilt)
- I copied all 13 files to `audit-opus/src`, compiled them in dependency order with `lean -o` into `audit-opus/build` (deleted after the run, see `lean_build.sh`) (under systemd-run with MemoryMax=6G), and appended `#print axioms` for both final theorems. Every unit exited 0, with no `error:`/`warning:`. All 21 axiom reports are `[propext, Classical.choice, Quot.sound]`. Grep found no `sorry/admit/native_decide/axiom/implemented_by/extern/opaque/unsafe`. Log: `lean.log`.
- **The statements are faithful.** `physical p = {X | (∀i, X ≠ c_i) ∧ X = Σ (m_i/‖X−c_i‖³)•(X−c_i)}` over ℂ as a real plane, which is exactly the TARGET system. `Good` = injective sites ∧ positive masses. `ThroughOrigin` = some unit u makes every u·c_i real, so a site at 0 is allowed. `encard` counts distinct points, and the ≤ n+3 bound also forces finiteness.
  - `arbitrary_line : 2 ≤ n → Good p → ThroughOrigin p → (encard = n+1 ∨ encard = n+3) ∧ ∃ U open, p ∈ U ∧ ∀ q ∈ U, Good q ∧ encard(q) ≤ n+3`.
  - `open_sharpness : 2 ≤ n → ∃ U open nonempty, ∀ p ∈ U, Good p ∧ encard = n+3 ∧ (3 ≤ n → Spans p)`. `Spans` = some signed triangle area of three sites is ≠ 0, i.e. non-collinear.
  - Neither statement carries an extra hypothesis. The neighbourhood is in all 3n real coordinates (the product topology on `(Fin n → ℂ) × (Fin n → ℝ)`).

### Paper proof (read line by line)
- **Axis count.** f′ = 1 + 2Σm_i/|x−a_i|³ > 0, with poles going +∞ to −∞. That gives one zero per gap, n+1 in all. Correct.
- **Lift.** G(x,s) = s/2 + Σ m_i L_i^{-1/2}, where L_i is affine in (x,s), so the domain is convex. The Hessian form ¾Σ m_i L_i^{-5/2}(k − 2a_i h)² is positive definite once two sites are distinct. So there is at most one stationary point. Off-axis zeros correspond to stationary points with s > x², which come as a pair. Degenerate axis zeros correspond to s = x². Hence n+1 or n+3, with at most one degenerate zero, and never together with a pair. Correct. I also checked the formal variant (a two-moment monotonicity argument).
- **Triple zero.** K″(0) = C − B²/A = ¾(ν − μ²) > 0, a strictly positive weighted variance (it needs ≥ 2 distinct d_i). Then h = (3/2)(ν−μ²)y³ + O(y⁵), so ∂³h > 0 persists nearby, and Rolle gives ≤ 3 roots in the box. Correct.
- **Confinement.** It combines an a-priori norm bound (‖X‖ ≤ max(R+1, M)), a near-site bound m_*/r² ≤ B₀ + M/ρ², and compactness. Correct, and the same pieces appear in Lean (`Escape.lean`).
- **Sharp family.** a_i = i − (n+1)/2, m_i = (a_i²+1)^{3/2}/n gives (x,s) = (0,1) stationary, so there is a pair at (0,±1). Simplicity persists, and moving one site vertically gives non-collinear sites. Correct.

### Independent numerics (my own code: `count.py`, `experiments.py`, log `experiments.log`)
`count.py` is a rigorous interval branch-and-bound over the box |X| ≤ 1 + Σ(|c_i| + m_i). Every IEEE op is rounded outward by one ulp. Boxes containing a site are excluded via m_i/r² ≤ K (K encloses |X − Σ_{j≠i} T_j|). Each root is isolated by a Krawczyk uniqueness test on an inflated box, and the roots found are deduplicated. If any box is left undecided, the counter reports UNRESOLVED and never guesses. As a second, independent predictor for collinear data, I ran a damped-Newton minimiser of the convex lift G and checked the sign of s − x².

All runs used seed 1, and 0 failures were flagged. A failure means any of: a collinear count outside {n+1, n+3}, disagreement with the convex-lift predictor, a perturbed count above n+3, or a perturbed count left UNRESOLVED.

| n | collinear (count: #) | ±1e-2 all 3n coords | ±1e-4 | sharp family | sharp, 1e-3 planar pert. | near triple zero (1e-3/1e-4 pert.) | random planar, far from line (info) |
|---|---|---|---|---|---|---|---|
| 2 | 3:48, 5:12 | 3:149, 5:31 | 3:144, 5:36 | 5 | 5 ×10 | 3 ×15 | 3:14, 5:1 |
| 3 | 4:42, 6:18 | 4:126, 6:54 | 4:126, 6:54 | 6 | 6 ×10 | 4 ×15 | 4:15 |
| 4 | 5:38, 7:22 | 5:123, 7:57 | 5:116, 7:64 | 7 | 7 ×10 | 5 ×15 | 5:14, 7:1 |
| 5 | 6:14, 8:26 | 6:43, 8:77 | 6:42, 8:78 | 8 | 8 ×10 | 6 ×15 | 6:11, 8:3, **10:1** |
| 6 | 7:8, 9:32 | 7:24, 9:96 | 7:24, 9:96 | 9 | 9 ×10 | 7:14, 9:1 | 7:11, 9:4 |

- Every collinear count was n+1 or n+3, and all 260 agreed with the independent convex-lift predictor (a minimiser of G with s > x² ⇔ n+3).
- Every perturbed count was ≤ n+3 and was certified.
- Along the explicit t-family at the n=2 triple zero (b = 0.37), t = 1e-3 and 1e-4 gave 5 roots (pair at (0.37, ±√t)), and t = −1e-4 and −1e-3 gave 3. Under random 1e-3 perturbation the split was 37×3 and 3×5.
- **Locality matters.** One random non-collinear n=5 configuration far from any line has **10 = n+5** certified equilibria. So the n+3 bound is genuinely local, as README.md says, and must not be quoted as global.

## Verified vs unverified

**Verified (by me):**
- The Lean build is clean, and the two final statements match TARGET with standard axioms only.
- Paper §§2–5 checked by hand.
- Collinear counts are in {n+1, n+3} for n = 2..6 on random lines (rotated, some with a site at 0, some one-signed), and they agree with the convex-lift predictor.
- Small perturbations of all 3n coordinates (ε = 1e-2, 1e-4) never exceed n+3.
- The sharp family gives n+3 and stays n+3 under 1e-3 planar perturbations.
- The t-family at a triple zero gives n+3 for t>0 and n+1 for t<0 (n=2 spot check).

**Unverified / out of scope:**
- §6 (preparation theorem, the n+2 discriminant locus, the lower bound n+1 in a neighbourhood) was checked on paper only.
- Exact triple-zero base configurations are singular, so my Krawczyk counter correctly reports them UNRESOLVED. Their count of n+1 rests on the proof and Lean, not on my numerics.
- Priority / novelty was not checked (no network).
