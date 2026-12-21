# Adversarial audit: hill-q8-branch (Aydin–Batkhin §2.4.2 conj. part 2, p=1, q=8, k=4, n=2)

**Verdict: SOUND** (local claim, as stated). There are minor caveats below, and none of them is an error.

I tried to break the result in three ways: by re-deriving the analysis, by attacking the rigour of the
interval code, and by building a fully independent numerical model (my own sympy-derived standard KS
regularization, sharing no code or equations with theirs). Nothing broke. Every number I could
reproduce matches, including the crossing, both indices, the slope, all four eigen-direction table
entries (recovered indirectly from physical velocity and position ratios of the nonlinear branches) and
both families with the claimed symmetry-point locations.

## 1. Setup (pinned down)

- **Hamiltonian.** H = ½|p|² − 1/r + y p_x − x p_y + ½(r² − 3x²), and Γ = −2H. This is the standard
  spatial Hill problem (the potential is −x² + y²/2 + z²/2).
- **Base orbit.** The upper rectilinear collision orbit has max height h and Γ = 2/h − h².
  My T* = 0.60064825654681 agrees with their formula (2) to 1e-14.
- **Regularization.** KS in complex Hopf form, (a,b,v,c) ∈ ℂ², with a rotating gauge, dt/ds = 2r, and
  sections at the apex (P) and at the collision (C). I did not reuse it. My model is textbook KS
  (u, w ∈ ℝ⁴ with w = 2Lᵀp, K = r(H + Γ/2), dt/ds = r), with the physical vertical axis put on the KS
  privileged axis and Hamilton's equations generated symbolically.
- **Reversers.** R1 reflects in y=0 (fixed set y = p_x = p_z = 0). R3 reflects in x=0 (fixed set
  x = p_y = p_z = 0). Z = R1R3 is rotation by π about the vertical.
- **Crossing.** The reduced Floquet multipliers e^{±iπ/4} (stability index cos(2π/8)), a primitive
  8th root of unity. I confirmed this convention-free: the trivial eigenvalues of −Φ(half KS period)
  are +1, and the transverse pair is σ ± i√(1−σ²) with σ = 1/√2.
- **Location clause.** For q = 4n, one family has both orthogonal symmetry-plane intersections near
  z ≈ a* (= h*, the apex) and the other has both near the origin. README.md claims exactly this,
  locally, at one isolated crossing, with no global continuation, no amplitude range and no other q.
  The scope statement is honest.

## 2. Rigour review

**Analytic argument (§§3–6). Checked line by line, no errors found.**
- Return maps: M = −GF and N = −FG with G = RF⁻¹R. I re-verified the time-reversal identity for (4)
  under (B,W) ↦ (B̄, −W̄) by hand.
- The trace and discriminant identity is correct, and so is (6), Π_E U²|_E = 2D_E² − I.
- det H = (2σ² − 1)(2τ² − 1) and b₀ = 2(σ+τ)U_ij are correct (also in Lean as `det_two`).
- Row operation: (p₁, d₀p₁ − b₀p₂) applied to H(1,k) gives (a₀ + b₀k, det H), independent of k. The
  Jacobian in (k,h) is triangular with diagonal b₀ and (det H)′ = 4σσ′(2τ² − 1), both ≠ 0, so the
  analytic IFT applies.
- Evenness in e comes from Z-oddness.
- The least-period argument (P⁴X = ZX ≠ X, hence the least return count is 8) is correct. My algebra
  matches theirs, and Lean `eight` encodes the same.
- Collision clearance: the B-projection of the σ-plane of N is injective, so b ≠ 0 at every C hit for
  small e ≠ 0, and the section-uniqueness argument then excludes u = 0.
- Normal velocities are nonzero because k₀ ∓ 2h* ≠ 0.
- Distinct families: two R1-phases on a primitive orbit differ by 0 or T/2.

**Interval code. Genuinely rigorous as far as I can see.**
- All arithmetic is in Python integers with outward floor/ceil rounding (×, ÷, √ via isqrt+1).
- check.py takes 32 Taylor steps of order 32 in t = tan(φ/2). I re-derived every constant in the
  Cauchy tail:
  - |d| ≥ 7/8 and |n| ≤ 9/8 on radius-¼ disks (the minimum is at t₀ = ¼);
  - |D| > 1.9;
  - the row-sum norms 14 and 100;
  - M = 2¹⁶ > e^{3.5}·116;
  - the tail is 2¹⁶ 8⁻³³ (8/7), matching the code `65536*N/((N-4)*(N//4)**(K+1))`.
  These are checked by exact Fractions.
- The system matrix in check.py matches (4) componentwise.
- verify.py uses a Picard tube inclusion followed by a Lagrange remainder (order 19 on the tube),
  which is valid componentwise for a real autonomous polynomial ODE.
- Event isolation is by interval Newton with a certified acc < 0. Spurious earlier zeros of V are
  excluded by the bound 2 < D < 2.3, under which the second turn falls after 50/64.
- The event-time derivative −V̇/V′ and the adjugate inverse (det G = 1) are both correct.
- The collision singularity never appears: both checkers integrate only the regular linear system (4)
  along the explicit vertical orbit.
- The nondegeneracy constants are certified as enclosures over the whole interval I, not as floats:
  - σ ∈ (.70, .71) and τ ∈ (.90736, .90738);
  - dσ/dΓ ∈ (.1994, .1996), via jets over I;
  - the signs of the four off-diagonal entries;
  - the eigen-slope boxes;
  - the endpoint signs of σ − 1/√2.
- The certificate's 32 integers are only coarse witnesses (±1e-5). Both checkers use their own
  enclosures.

**Checker runs** (`systemd-run … MemoryMax=6G`, one core each):
- `check.py` gives PASS (half angle) in 7.6 s.
- `verify.py` gives PASS (ascending, KS time) in 4.8 s.
- `mutate.py` passes all 6 outcomes (both checkers accept the original and reject both corruptions on
  the expected test).
- `lean/run.sh` exits 0. All 9 theorems depend only on propext, Classical.choice and Quot.sound, with
  no sorry. The statements of `branch` and `eight` are non-vacuous.

## 3. Independent numerics (audit-opus/*.py: own KS model, scipy DOP853 at rtol 1e-13)

| Quantity | Theirs (certified) | Mine |
|---|---|---|
| h* | in [0.4253432181042, …44] | 0.42534321810435 (inside I) |
| Γ* | (4.5211682274, 4.5211682275) | 4.52116822745289 |
| other index τ | (0.90736, 0.90738); enclosure 0.90737089118… | 0.907370891187 |
| dσ/dΓ | (0.1994, 0.1996); enclosure 0.199487229… | 0.1994872367 (FD) |

I then shot the nonlinear branches in my KS model.

**Family A** starts on Fix(R1) at the apex and ends at Fix(R3) at the 2nd apex.

| x₀ | Γ − Γ* | z₀ | p_y0/x₀ |
|---|---|---|---|
| 0.02 | 1.91e-3 | 0.42476 | 2.62615 |
| 0.01 | 4.78e-4 | 0.42520 | 2.62287 |
| 0.005 | 1.19e-4 | 0.42531 | 2.62206 |
| 0.0025 | 2.98e-5 | 0.42533 | 2.62185 |

- Γ − Γ* ≈ 4.776 x₀² and z₀ → h*.
- p_y0/x₀ → k(M,0,3)/(2h*) = 2.2303/0.85069 = 2.6218, which confirms the first table entry.
- The R3 point has x = 0 and z → h*. Its ratio ẋ/y = −2.858, against the predicted
  (k(M,1,2) + 2h)/(2h) = −2.856, which confirms the second table entry.
- Full orbit at x₀ = 0.01: it closes after exactly 8 apex returns (|Δ| = 1e-13), with P⁴X = ZX.
- Apex points advance 45° per return.
- min r = 6.9e-5 > 0, and T/T* = 8.00099.

**Family B** starts on Fix(R1) at perihelion with z₀ = −β² and ends at Fix(R3) at the 2nd
perihelion.

| β | x₀/β³ | β·ẏ₀ | (Γ − Γ*)/β² |
|---|---|---|---|
| 0.1 | −2.808 | −1.371 | 7.30 |
| 0.05 | −2.779 | −1.403 | 7.73 |
| 0.025 | −2.771 | −1.412 | 7.84 |
| 0.0125 | −2.768 | −1.4135 | 7.87 |

- x₀/β³ → √2·k(N,1,2) = −2.768, which confirms the third table entry. β·ẏ₀ → −√2, as claimed.
- The R3 point is near the origin. Its normalized y/β′³ = 1.862, against √2·k(N,0,3) = 1.864, which
  confirms the fourth table entry.
- Full orbit at β = 0.025: it closes after 8 perihelia, with the half-period giving ZX.
- min r = 6.3e-4 > 0, it reaches max z = 0.424 (it travels up the vertical but has no symmetric point
  there), and T/T* = 8.010.

So both families exist and are distinct. Both are doubly symmetric (R1 and R3) and spatial, with
least period 8 covers and no collision. Their symmetry-point locations match the clause.

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Notation matters", proof §1 | Minor | The conjecture prints ρ1 and ρ2. The proof uses ρ1 and ρ3 on geometric grounds (ρ2's fixed set has z = 0). The reasoning is sound, but I had no network access and could not re-read the paper to confirm the misprint or the exact wording of the "location clause" and the definition of a*. This needs a human check against the PDF before publication. |
| 2 | proof §2 | Minor (exposition) | The KS reduction steps ("taking exterior derivatives and testing … gives the asserted factor", section charts, zero first variation by Z) are terse and only on paper. My independent KS model confirms every consequence they rely on (σ, τ, slope, all 4 k-values, both branches), so I see no error, only compressed writing. |
| 3 | README.md "settles item 6" | Minor (framing) | It settles the shortlisted local statement at one q and one crossing, which is not the conjecture part 2 in general. This is stated in "Trust and limits", but a headline reader may over-read "settles". |
| 4 | Lean fragment | Info | It is abstract linear algebra, the IFT and the period lemma only. The ODE, KS, interval and geometric passages are not formalized. This is disclosed honestly in faithfulness.md. |
| 5 | Existence neighbourhood | Info | The IFT gives no explicit amplitude range. This is disclosed. Numerically both branches persist to at least x₀ = 0.02 and β = 0.1. |
| 6 | scout/SHORTLIST probe "slope ≈ 0.15980" | Info | It does not match dσ/dΓ = 0.19949, and is presumably a different normalization. It has no bearing on the proof, and NOTES.md flags it. |

No fake passes, weakened tests, float-trusted constants or curated suites were found.

## Reproduction

The audit scripts are in this folder: `ks.py` (own KS model), `mono_const.py`, `mono.py` (crossing),
`branches.py`, `famA.py`, `famB.py`, `fullA.py` and `fullB.py`. They need numpy, scipy and sympy, and
the venv was deleted after use. Logs: run_check.log, run_verify.log, lean.log, famB.log.
