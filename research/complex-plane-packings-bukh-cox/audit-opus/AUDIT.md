# Adversarial audit: complex Bukh–Cox plane lifts (N=8 in C^4, N=12 in C^5)

**Verdict: SOUND** (minor presentation and reproducibility nits only; none touch the theorem).

Claim: min over complex 2-planes of max_{i<j} |det(A_i^* A_j)| = 1/(r(1+√3)−1), r=N/4,
i.e. 1/(1+2√3) ≈ 0.2240092377 for N=8, m=4 and 1/(2+3√3) ≈ 0.1389631488 for N=12, m=5.

## 1. Problem statement and the lift

- Source match. SHORTLIST item 3 asks exactly whether complex planes attain the Bukh–Cox line bound
  for N = D+2. Here D = C(m,2) = 6 and 10, and N = 8 = 6+2 and 12 = 10+2. That matches. The RESULT correctly says
  this is a sharp special case of Jasper–King–Mixon Open Problem 9, not a solution of it.
- Lift. For orthonormal bases, Cauchy–Binet gives det(A^*B) = ⟨a1∧a2, b1∧b2⟩ in Λ²C^m ≅ C^D,
  with ‖a1∧a2‖ = 1. So every plane packing gives N unit vectors in C^D with the same coherence. Any line
  lower bound for N vectors in C^{N−2} therefore applies verbatim. The converse direction (a Plücker
  vector satisfying (1) with z12 ≠ 0 is a plane) was checked by hand: a=(1,0,−z_{2u}/z12),
  b=(0,z12,z_{1u}) give a∧b = z exactly when (1) holds. My numerics recompute a∧b = z for every witness.
- Bukh–Cox parameters. k=2, d=D: d ≡ −k (mod k²) holds (6 ≡ 10 ≡ 2 mod 4), and a SIC of 4 lines in C² exists.
  α* = (√3+1)/4 gives 1/(α*(d+2)−1) = 1/(r(1+√3)−1). Checked symbolically (audit_bound.py).
  I did not re-read the arXiv text (no network). This does not matter, because proof.md proves the inequality itself (below).

## 2. Constructions, with my own code

- **Eight (audit_eight.py).** I built the 8 Plücker vectors from the proof.md radicals, reconstructed actual
  4×2 matrices, Gram–Schmidt'd them at 60 digits (‖A^*A − I‖ < 1e−55), and computed all 28
  |det(A_i^*A_j)|. Max − target = 1.2e−61 and min − target = −1.6e−61. I also checked exactly in sympy: all Plücker
  relations vanish, every ‖z‖² = 2+4√3, and every |⟨z_i,z_j⟩|² = 4. So all 28 pairs equal 2/(2+4√3) = 1/(1+2√3) exactly.
- **Twelve (audit_twelve.py).** I took only the rounded centre X/S from twelve.txt as a start. Then I used my own
  system: FULL 4×4 block Grams (2) (not their reduced system with (3)), the Plücker relations (1) and s²=3.
  The variables are 81 reals and there are 73 equations. Gauss–Newton with an SVD pseudo-inverse at 80 digits gave Jacobian rank 71 (a 10-dimensional solution
  manifold, consistent with gauge freedom). The residual went from 1.2e−24 to 7.9e−49 to 2.1e−81, which is quadratic convergence to a genuine root.
  The root lies 5.4e−25 from the certificate centre, well inside their contraction cube (nM/S ≈ 7.1e−13), and s = +√3.
  I then built the 12 actual 5×2 isometries diag(1,1,ω,ω,ω²)^h·A_j myself (no use of their orbit formula),
  QR'd them (‖A^*A − I‖ < 1e−70), and computed all 66 determinants. Max − target = 7.9e−82 and min − target = −1.8e−81.
  So all 66 pairs equal 1/(2+3√3) and the maximum is exactly that.
- Angles: arccos gives 1.344870006610 and 1.431381998945 rad, or 0.856170837472 and 0.911246082339 when scaled. These match RESULT/intervals.txt.

## 3. Optimality over C

proof.md gives a self-contained, complex-valid proof. I checked every step:
- P = projection onto a 2-dim subspace of ker G (dim ker ≥ 2 since rank G ≤ N−2), with P_ij = y_i^*y_j and Σ y_i y_i^* = I_2.
  Σr_i² = 2, so L² ≤ 2N. Σ r_ir_j t_ij² ≤ N via AM-GM and Σ_i r_i² t_ij² = u_j^*u_j = 1.
  Σ r_ir_j t_ij⁴ ≥ L²/3 comes from Cauchy–Schwarz on the eigenvalues of Σ r_i (u_i⊗u_i)(u_i⊗u_i)^* on Sym²(C²), which has dim 3.
  All of these are valid over C. No real-only step (no sign or antipodal argument, no real Gegenbauer) is used.
- Polynomial majorant: I verified exactly in sympy that A+Bt²−ct⁴−t = c(1−t)(t−b)²(t+1+2b), so it is ≥ 0 on [0,1].
  Also A−c/3 = 1−√3/2 > 0, B > 0, c > 0 (these signs are needed for the direction of each substitution), and 2A−2c/3+B = (1+√3)/2.
- tr(GP) = 0 gives 2 ≤ μ(Σ|P_ij| − 2) ≤ μ(N(1+√3)/2 − 2), so μ ≥ 1/(r(1+√3)−1). I checked this exactly for r = 2, 3.
- A random-configuration probe (2000 samples each) never got below the bound. This is only a sanity check.

## 4. Their checkers

- verify.sh (run on a copy inside audit-opus/repro under MemoryMax=6G and 4 cores): check8, check12, angles all OK, and all 6
  negative controls were rejected. check12 margins are huge. The constant is 5.4e24 against an allowed 2.5e32, the linear error is 1.9e25 against an allowed 7e30, and the quadratic tail is 2.6e26 against an allowed 1e33.
  I re-derived the contraction argument (self-map to 5/8 of the cube, Lipschitz 1/2) and the 1+9+16+9+12+24 = 71 row count. Both are correct.
- Lean (lean/check.sh on the copy): all 12 modules built, exit 0, in 1m47s. Plane.eight_bases and Plane.twelve_bases
  depend only on propext, Classical.choice and Quot.sound. A grep found no sorry, axiom, native_decide or implemented_by. Defs/Bases are
  faithful: crossDet is the explicit 2×2 Gram determinant, minors are lexicographic, and Realized states
  det(A_i^*A_i) = d(r(1+√3)−1) and |det(A_i^*A_j)|² = d². Normalizing gives exactly the claimed modulus. Log: lean_check.log.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | lean/run, lean/check.sh | Low (repro) | `lean` is called bare inside `systemd-run --scope`. With a non-login PATH this fails with `taskset: failed to execute lean` (exit 127). Fix: use `$HOME/.elan/bin/lean` or document PATH. It passed once I added the PATH. |
| 2 | faithfulness.md / RESULT "Evidence" | Low | The lower bound, orthonormalization and coherence-to-angle steps are paper-only, not in Lean. They are disclosed. I verified them independently (§3), so nothing is unproved, but "Lean-checked" covers only attainment. |
| 3 | check12.py | Low | The per-row coefficient-mass bound 64 used in the quadratic-tail inequality is asserted in a comment, not computed by the Python checker. Lean's `Good` does check the coefficient masses, my count by hand agrees (≤48 quadratic per Gram row), and the margin is about 4000×. |
| 4 | RESULT.md, Bukh–Cox quotation | Info | I could not confirm the quoted Theorem 3(b) wording against arXiv (no network). The claim does not depend on it, because proof.md re-proves the inequality. |
| 5 | RESULT.md, comparisons | Info | The DHST and Medra–Davidson baselines are numerical tables, not optimality claims, so "beats" is a fair statement. For 12, angles.py compares against 0.9027 (the real column), which is stricter than the complex 0.9022 and fine. The DHST column interpretation is taken from NOVELTY.md and was not re-checked by me. |
| 6 | mutate.py | Info | Writes TemporaryDirectory into cwd. This is harmless but writes into the result folder when run in place. I ran it on a copy. |
| 7 | Scope | Info | Novelty is attainment only. The lower bound is the (lifted) Bukh–Cox/Magsino–Mixon–Parshall bound, so the contribution is "Bukh–Cox frames sit on Gr(2,4) and Gr(2,5) via a unitary". RESULT words it this way. A prior-art search is not part of this audit. |

No WRONG-level or gap-level defect was found. The value, the constructions, all-pairs equality and optimality over C all stand.

## Files
- audit_bound.py: exact lower-bound constants and Bukh–Cox formula check, plus a random probe
- audit_eight.py: 60-digit matrices plus exact sympy overlaps for N=8
- audit_twelve.py: 80-digit independent Newton polish plus 66 matrix determinants for N=12
- lean_check.log: Lean rebuild output
