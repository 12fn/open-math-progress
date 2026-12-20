# Adversarial audit: 14 equal masses, planar CC with full symmetry group {id, half-turn}

Auditor: Opus 5.5 (independent referee), 2026-12-20. Target: `sweeps/celestial-14-masses/`
(RESULT.md, proof.md, point.txt, witness.json, lean/).

## Verdict: **SOUND WITH GAPS**

The mathematics holds. My own interval Krawczyk check proves that a true solution of the
central-configuration equations exists, and is unique in the slice, within 1e-20 of the given
point. The exact-symmetry argument holds on the whole enclosure with huge margins. The Lean
theorem says what is claimed, builds cleanly in 41 s, and uses only the standard axioms.
The gaps are all about framing and literature: whether C2 counts as Ferrario's "pure rotation",
and how far the catalog search reached. None of them is about correctness.

## 1. Existence: my own interval check (`krawczyk.py`, log `krawczyk.log`)

I wrote this from scratch using mpmath interval arithmetic (outward rounding) at 80 digits.
It does not import or copy interval.py or check.py.
- Unknowns are the 13 coordinates, with x_{0,y} = 0 fixed. The equations are the 13 components
  of H_a = x_a − Σ_{j≠(a,+)} (x_a − σx_c)/|x_a − σx_c|³, dropping H_{0,y}.
- I hand-derived the analytic interval Jacobian and cross-checked it against central finite
  differences at 80 digits: max error 2.7e-51. That rules out a wrong Jacobian making the
  Krawczyk test vacuous.
- The Krawczyk operator K(X) = z̃ − C f(z̃) + (I − C J(X))(X − z̃) satisfies K(X) ⊂ int X for box
  radii **1e-20** (‖I − CJ‖ = 7.9e-18, width of K = 1.6e-37), **1e-8** and **1e-4**. So there is a
  unique zero in the slice even inside a 1e-4 box. This is very robust.
- The dropped equation is handled by torque. I re-derived Σ_i q_i ∧ R_i = 0 (the self term
  vanishes and the pair terms are antisymmetric) and R_{(a,−)} = −H_a, which give
  2Σ_a x_a ∧ H_a = 0. With the other 13 components zero and x_{0,y} = 0, this reduces to
  x_{0,x}·H_{0,y} = 0, and x_{0,x} ≥ 1.4939 > 0. As a direct check, |H| over K(X) including
  H_{0,y} is ≤ 1.3e-36. So all 28 equations Σ_{j≠i}(q_i − q_j)/|q_i − q_j|³ = q_i hold, with
  Σq_i = 0 by antipodality. This is the λ = 1 normalization of unit-mass Newtonian CCs.
- The auditee's own check.py (A) and interval.py (B) also print PASS here.

## 2. Exact symmetry group, checked on the true solution's enclosure K(X)

- The seven squared pair radii have rigorous lower and upper bounds, and they are pairwise
  disjoint. The minimum gap lower bound is **0.1057**. The minimum radius² lower bound is 0.3058,
  so no point sits at the origin.
- x0·x1 ∈ [1.80790, 1.80790] (nonzero) and x0 ∧ x1 ∈ [1.39593, 1.39593] (linearly independent).
- The minimum pairwise squared distance over all 91 pairs is ≥ 0.9536, so the points are distinct.
- The group argument (proof.md §5) is correct, and it does not assume f is linear or fixes 0.
  - Taking a point v of maximum length and preimages of ±v forces f(0) = 0.
  - Distinct radii then mean f fixes every antipodal pair.
  - After normalizing f(x0) = x0, the difference |x0 − x1|² − |x0 + x1|² = −4 x0·x1 ≠ 0 forces
    f(x1) = x1.
  - Distances to 0, x0 and x1 then determine every point, so f = id.

  So the group is exactly {id, −id}. A reflection would need to fix x0 and x1 up to sign, which
  makes them orthogonal or parallel, and they are neither. Any rotation other than ±I would move
  a pair off itself, because pairs are separated by radius. Treating the configuration as an
  unordered set covers every permutation of the equal masses.

## 3. Lean

- `Half.fourteen`: Fintype.card I = 14 ∧ ∃ q : I → ℝ×ℝ, Injective q ∧ Σq = 0 ∧ Newton q ∧
  ∀ f, Sym q f ↔ f = id ∨ f = Neg.neg.
  - `Newton q` is ∀ i, Σ_{j≠i} rt(len2(q_i − q_j))³ • (q_i − q_j) = q_i, where rt = (√·)⁻¹.
    This is the correct CC equation.
  - `Sym` is ∀ u v, len2(f u − f v) = len2(u − v) ∧ f '' range q = range q. It quantifies over
    all functions and uses the **Euclidean** len2, not the sup metric on ℝ×ℝ.

  There are no hypotheses, so nothing is vacuous.
- There are no `sorry`, `axiom`, `native_decide`, `implemented_by` or kernel-bypass options. The
  only options are maxHeartbeats and maxRecDepth in Data.lean.
- I rebuilt from scratch in a copy, capped at 6G and 4 CPUs, in 41 s. Both theorems report
  `[propext, Classical.choice, Quot.sound]`, and the corrupted-inverse mutation is rejected.
  Log: `lean_build.log`.
- Data.lean `pInt` matches witness.json `center`, which matches point.txt with the 0 inserted.
  I checked this myself.

## 4. Framing

"There is no claim that fourteen is minimal" is stated, and the Limits section also excludes
counts, stability and general cyclic orders. The quoted questions are Ferrario Remark 3 ("no
central configurations with a pure rotation symmetry. Is it true in general?") and Montaldi §3.1
(equal-mass cyclic-without-dihedral is unknown). The result fits Montaldi's formulation directly.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "The answer to Ferrario's question is **no**" | Medium (framing) | C2 is the weakest cyclic case. In the plane the half-turn *is* the point reflection −I. Some readers will not count C2 as the "pure rotation" Ferrario had in mind, i.e. C_k with k ≥ 3, the analogue of the dihedral catalogs. Also, if Ferrario's "in general" allows unequal masses, Montaldi already gives cyclic-only examples, so the novel content is specifically the **equal-mass** case. Recommended headline: "answers Montaldi's equal-mass question for the cyclic group of order 2". Then say explicitly that C_k for k ≥ 3 is still open. RESULT.md does say it does not address general cyclic orders, but the headline "counterexample… suggested by Ferrario" oversells. |
| 2 | PRIOR.md / scout NOVELTY | Low–Medium (novelty) | The catalog coverage is thin. Doicu et al. (≤12) is checked. I see no mention of Moczurad–Zgliczyński's rigorous equal-mass enumerations (n = 5–7), Moeckel's or Lee–Santoprete's numerical lists, or Ferrario's own tables beyond Remark 3. A C2-only equal-mass CC at any smaller n in any catalog would pre-empt the "general" answer, though not the n = 14 witness itself. Per the novelty-gate policy, run a targeted re-audit of those catalogs for mirrorless centrally symmetric entries before publishing. |
| 3 | RESULT.md quotes | Low (procedural) | With no network, I could not re-read Ferrario's or Montaldi's text to confirm the quotes and page numbers. |
| 4 | proof.md §3 / Lean | Info | Verification A's analytic constants (2017ε, 10⁻¹⁰D, etc.) are kernel-checked through Lean, so I did not re-derive every constant by hand. My independent Krawczyk check makes the existence claim not depend on them. |
| 5 | Uniqueness scope | Info | Krawczyk gives uniqueness only within the slice box. No global count is claimed, and none is needed. |

## Files
- `krawczyk.py`, `krawczyk.log`: independent existence, symmetry and distinctness checks on the
  enclosure. mpmath was installed in a temporary venv, which has been deleted.
- `lean_build.log`: clean rebuild output. The build copy has been deleted.
