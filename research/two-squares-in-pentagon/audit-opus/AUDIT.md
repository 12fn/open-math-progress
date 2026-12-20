# Adversarial audit: two squares in a unit regular pentagon

Auditor: Opus (referee pass), 2026-12-20. Scope: RESULT.md, proof.md, NOTES.md, checks/, lean/.

## Verdict: SOUND

The claim is that the maximum is M = (5+r^2)/(2r(2+r)), with r = sqrt(5-2 sqrt5), so M ≈ 1.395256456154985. This holds for a regular pentagon of **side 1**. The construction is exact. The upper bound is proved in Lean with no sorry and only the standard axioms, and the Lean statement matches the problem. I checked the paper proof line by line and found no mathematical gaps. Two independent numerical global searches found nothing above M; the best value they found agreed with M to within 1e-12.

## Unit convention (flag)

RESULT.md, proof.md and Lean (`unitPentagon`, apothem 1/(2 tan 36°)) all use **side length 1**, and they are consistent with each other. My single-square optimum in this pentagon is 1.067395703 (θ≈81°), which agrees with the known n=1 value for a side-1 pentagon. With **circumradius 1** the answer would instead be M·2 sin36° ≈ 1.6402. RESULT.md says the table entry is "1.39526+", which matches side 1. Severity: low, and the only issue is wording. Friedman's "unit pentagon" means side 1 here.

## 1. Construction (exact): `construct_check.py` / `.out`

- I built the pentagon independently from turning angles (base (−1/2,0)–(1/2,0), CCW), not from the folder's constants.
- A = [−1/2,1/2]×[0,1] and B = [−s/2,s/2]×[1,1+s] with s = M−1 ≈ 0.395256456. Every corner satisfies all 5 edge half-planes exactly; the sympy check found no negative cross products. The bottom corners of A are pentagon vertices, and the top corners of B lie exactly on the two roof edges. Their slack's minimal polynomial is x, so the slack is exactly 0.
- Solving roof contact directly gives s = 0.395256456154985189290030080578, which agrees with M−1 to 1e-190. The sum 1+s equals the closed form to 40 digits.
- The interiors are disjoint because the line y = 1 separates them. The squares share an edge, which is allowed.

## 2. Proof review (proof.md)

| Location | Item | Finding | Severity |
|---|---|---|---|
| §2, reduction to n=(t,1), 0≤t≤p | Symmetry reduction of the separating normal | Valid. Rotations by 72° act on unoriented normals mod 180° in 36° steps, a label swap handles the sign of n, and a reflection takes [0,36°] to [0,18°]. tan18° = p. The paper gives this in one sentence, and Lean proves it in full (`step`/`quadrant`/`half`/`upper`, with `turn` = −144° plus a swap). This is **not** an unjustified reduction: it does not assume the separator is parallel to a square side or the base. | none (paper is terse) |
| §2, separation | Weak separating line from disjoint interiors | Correct (Hahn–Banach on open convex interiors, then closure). Lean `separate` proves it. | none |
| §2 multiplier table | Centers cancel | Checked by hand and numerically. The A weights sum to (−t,−1) and the B weights to (t,1). RHS = H + (r−t)/2 is correct. All multipliers are >0 for t≤p (r/2−t ≥ 0.038). | none |
| §2, final chain | (K−bt)(L_A+L_B) ≤ KM−t ≤ (K−bt)M | Holds because bM = 0.9767 < 1. | none |
| §3 (5),(6) | Elementary bounds on K(h−1) | Checked: h ≤ 1+.42k for k≤1.0199, 2.73·.42 = 1.1466 < 1.15. For f(k) at .73 and 1 I got −0.0026 (using the 1.365k² bound) and −0.12. | none |
| §3 lower square, three cases | (7) | All three are correct. The case 0≤z≤1/2 leaves one step implicit: it needs k ≤ t+d together with k ≤ 1/2, which gives 1.365k² ≤ 1.365tk + .6825d. The text says "1.365k ≤ .6825" without that line. | cosmetic |
| §3 upper square, three cases | (8) | Correct. The roof support identities W=1+r+(r−1)z+2(z−r)_+ and its mirror check out. The z≤0 case silently uses 2t−m = (2−1/r)t ≤ t. | cosmetic |
| §2 "Equality" | Uniqueness | Correct. Equality forces t=0, z_A=z_B=0 and every weighted wall to be tight. A then has its bottom corners at the base vertices, so it has side 1. B touches both roofs and the separator y=1, so it is centered with side s. This part is **paper-only**; Lean proves the value and attainment but not uniqueness (stated honestly in RESULT/faithfulness). | low |
| (4) overall | Uniform scalar estimates | I checked them independently on a 2001×4001 grid (`scalar_check.py`), computing A and B directly from the multiplier table rather than from the §3 lower bounds. The minimum gap is 0 at (t,z)=(0,0) and ≥4.6e-4 everywhere else. | none |

I found no unjustified case reductions. The proof does not assume either of the following:
- a square touches a side
- an orientation of either square

Each square's angle is free (z∈[−1,1] covers every orientation mod 90°).

## 3. Lean (lean/*.lean, faithfulness.md)

- **Independent rebuild.** I copied the sources into `audit-opus/leanbuild/` (sha256 recorded in `src.sha256`) and rebuilt them on 1 core. All 9 modules compiled. `Pent.optimum` and `Pent.exact_result` depend only on `[propext, Classical.choice, Quot.sound]`. There is no `sorry`/`admit`/`native_decide`/`axiom`/custom instance or notation (grep). Log: `leanbuild.log`. I deleted the build artefacts afterwards.
- **What the statement says.** `IsGreatest attainable ((5+r^2)/(2r(2+r)))` is the **full theorem**, not a lemma.
  - `attainable` is the set of sums sideLen a + sideLen b for arbitrary `Square` (center plus a half-edge vector (c,s), all 4 real parameters free), with positive sides, `tile ⊆ unitPentagon`, and `Disjoint (interior …) (interior …)` in the standard product topology on ℝ×ℝ.
  - `tile` is the true closed square, with half-edges (c,−s) and (s,c), so it is orthogonal and equal-length. `sideLen` = 2√(c²+s²) is correct.
  - `unitPentagon` is written with Mathlib sin/cos/tan and π/5: five unit normals 72° apart at apothem 1/(2 tan 36°), which gives side 1. I checked the normal angles (−90, −18, 54, 126, 198).
- Faithfulness.md is accurate. Uniqueness is not formalized.

## 4. Numerical attack

- **LP over angles (`lp_grid.py`, `lp_grid.out`).** Fixing both square angles and the separating normal makes the problem an exact LP in (centres, sides, offset). By SAT the normal can be restricted to the 8 signed edge normals of the two squares, and I took the max over them. I used a 1° grid over (θA,θB)∈[0,90)², which is 64,800 LPs, then Nelder–Mead refinement over 40 distinct top basins. Best = **1.3952564561550** at θA=θB∈{0,18,36,54,72}°, all symmetric copies of the claimed configuration. The difference from M is 0 at 13 digits. The next grid value is 1.3928, adjacent to the optimum.
- **Full nonlinear multistart (`slsqp_attack.py`, `slsqp_attack.out`).** 4000 random starts of SLSQP over 10 variables. The constraints were all 8 vertices in the 5 half-planes plus an explicit separating line. All 4000 finished feasible (violation <1e-10). Best = 1.3952564561560, which is M + 1.0e-12 and lies within the constraint tolerance. That run had sA=1, sB=0.3952564561557 and both angles 18°, i.e. the claimed optimum. 52% of starts reached M and the rest reached a second local maximum, 1.385768. **None exceeded M + 1e-9.**
- **Single-square sanity check.** The maximum single square is 1.067395703. Two squares (1.395256) beat it comfortably.

## 5. Other notes (non-mathematical)

- The folder's own `checks/check.py` and `checks/mutate.py` print OK when re-run.
- `lean/run.sh` pins the build to cores 0–3 with `-j 3`. That is harmless, but it ignores a one-core limit if one is in force. Low severity, reproduction only.
- I did not audit the priority/novelty claims (PRIOR.md). The construction credit goes to Viquerat (Friedman table), and RESULT.md says so.

## Files
`construct_check.py/.out`, `lp_grid.py/.out`, `slsqp_attack.py/.out`, `scalar_check.py/.out`, `leanbuild.sh`, `leanbuild.log`, `leanbuild/src.sha256`.
