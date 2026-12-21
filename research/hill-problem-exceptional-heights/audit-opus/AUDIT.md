# Hostile audit: "All 23 exceptional heights of the vertical Hill family"

Auditor: Opus (independent referee run), 21 Dec 2026. Target: `../README.md` and `../proof.md`,
with the code in `..` (transfer.cpp, nodes.py, models.py, diagram.py, isolate.py, verify.py,
tail.py, crosscheck.py, Factors.lean). I wrote only inside `audit-opus/`.

## Verdict: **SOUND WITH GAPS**

I found no errors. Every numerical claim I could test reproduced independently. That covers
all 31 zeros, their 1e-8 brackets, every gap sign, the two collision values, the rotation
geometry and the tail signs out to h = 1e5. The code is a real validated computation,
not floats plus a tolerance. The full replay regenerates all 1,546 interval enclosures
bit-for-bit.

The gaps are in **verification depth, not in correctness**. The unbounded-tail theorem rests
on a terse paper lemma: a bidisk holomorphy bound of 1e8 in the collision layer. I checked
that lemma's key ingredients numerically but did not verify every line. The ~600 lines of
Python interval/remainder code are reviewed but not formally verified. The Lean file covers
only 7 ring identities. The headline is very likely true, and rigorous to the standard of a
conventional computer-assisted proof, conditional on those two items.

**On the red flag (DONE 27 min after the run started).** The timestamps are consistent with
honest work. TARGET.md is 06:57, transfer.cpp 07:03, the sample batches 07:04 to 07:12 and
README.md 07:21. The run built on a refereed base (equations (5) to (12) and the 15 tests)
and on an existing interval toolkit. The heavy part, 1,546 validated ODE enclosures, takes
about 8 minutes on 3 threads; I reran it. Nothing was faked or curated. The hard-coded
integers in `nodes.py` are only interpolation abscissae, and any distinct nodes would be
valid. The earlier 40% triage rating was about difficulty. The speed reflects a good method,
not a shortcut.

## 1. Rigour of the enclosures (transfer.cpp, models.py, isolate.py, verify.py)

**ODE flow, transfer.cpp: a validated Taylor integrator with a rigorous truncation bound.**
- Arithmetic is midpoint-radius balls over GMP integers at scale 2^-320. I checked the rounding
  in `*`, `div`, `inv`, `root`. Each floor is paid for by +1 or +2 units, and `quot` and
  `root` assert positivity.
- Each step is in a variable u (u = sin φ on [0, 4/5], then u = cos φ on [3/5, 0], avoiding
  the endpoint singularities). The system is X' = H X / sqrt(Q), with H and Q polynomial in
  the step variable s. Steps are bisected until two conditions hold on the complex disk
  |s| ≤ 3:
  - Q_0 − Σ_{j≥1}|Q_j| 3^j > 0, which keeps Q off zero and the principal sqrt analytic;
  - (Σ‖H_j‖3^j)² ≤ 4 × that lower bound, so the generator's row-sum norm is ≤ 2 on the disk.
- Gronwall along radii gives |X| ≤ e^6 |X_0|. Cauchy then gives |X_k| ≤ e^6|X_0|3^-k. They add
  729·3^-K·max|X_0| to every entry, which is twice the needed bound.
- I re-derived the coefficient recursion from Y = X/sqrt(Q), X' = HY, QY' = HX − Q'Y/2. It
  matches the code, including the (j − 2k)/2 factor, the index ranges and the generator signs
  (the diagonal block is −2εwL0, as in base (5)). This is a legitimate rigorous integrator.
- **Empirical check:** the true values lie inside the published balls. My 384-bit
  Gragg–Bulirsch–Stoer integrator (independent code; `indep/hp.py`, `indep/hpconv.py`) was
  converged to 1e-75 in slab 0 and 1e-81 at the tail samples. It lands well inside their balls:
  - diff/radius is 4e-20 in slab 0, 1e-27 in the t slabs and 0.08 at t ≈ 2^-50 and 2^-59;
  - an under-resolved run of mine first showed 2.6e10 × radius at t ≈ 2^-50, and refining my
    own mesh removed it, so the excess was my error, not theirs.

**Parameter dependence: rigorous Lagrange/Cauchy interpolation.**
- An entry is bounded on a complex parameter disk by exp(∫‖generator‖). I rechecked all three
  rows of the M table:
  - slab 0: integral 20.7 < 22;
  - slabs 1 to 4: 35.4 < 37;
  - t slabs: e^9·3/δ·2 ≈ 1.4e5·2^{j/2} < 20·3^9·2^{⌈j/2⌉}. Re t ≥ l/8 and |1 − t| ≤ 1 hold
    on the R0 = 11/4 disks.
- The remainder uses the residue formula with Markov bounds for ω^(r), which is correct.
- `models.py` folds higher Taylor terms into a last slot with weight (j)_k/(d)_k. I checked
  the weight monotonicity under convolution, differentiation and `strip`. I did not prove
  every line of the class.

**Isolation (isolate.py): a standard rigorous exclusion/inclusion.**
- A cell is discarded only if the interval Horner range excludes 0. A root is counted only if
  both endpoint signs are strict and the derivative enclosure excludes 0, which proves exactly
  one simple root.
- Every slab is fully covered and adjacent slabs must agree in sign. The script fails on an
  unresolved cell. This gives a certified exclusion between zeros.

## 2. Counting completeness at both ends

**h → 0 (collision-layer end of the small-parameter chart, slab 0, ε ∈ [−1/8, 1/8]).**
- The code divides each factor by a known power x^n after asserting that the enclosures of
  the removed coefficients contain 0. The *exactness* of those zeros is a paper claim from the
  base expansion.
- I re-derived the orders by hand: c 6, P(1) 4, P(−1) 0, off-diagonals and slopes 3, D 8,
  R 10, W 8, H 15. I also confirmed numerically that they are the *exact* orders, with stable
  leading ratios at h = 0.002 to 0.004. The leading coefficient of c is 205.4723, which is
  135(π²/8)², exactly the base §4 splitting.
- The stripped factors are asserted nonzero at x = 0. This closes (0, h] with no gap.

**h → ∞ (unbounded tail).** This is not finite computation alone. It combines:
- an analytic lemma: F̂ = 𝓕(w, w·log(1/w)) with 𝓕 holomorphic and |𝓕_ij| ≤ 1e8 on
  |w| ≤ 1/16, |r| ≤ 1;
- a rigorous interval fit of the ten degree ≤ 3 coefficients from 10 validated samples at
  w = 2^-45 to 2^-54, with the Cauchy tail bound;
- interval sign evaluation on w ∈ (0, 2^-20], which overlaps the last slab (t = 2^-26,
  h ≈ 512).

What I checked in the lemma:
- **The collision-layer generator J is correct.** I integrated the inner segment directly in
  chart 2, which I derived independently from (5) by conjugating with diag(1, 1, 1/ε, 1/ε). I
  compared that with integrating dZ/dlog X = J Z. They agree to 3e-13 at w = 1e-2 and 1e-3,
  and to 1e-11 at w = 1e-5 (`indep/jcheck.py`).
- **The Banach-norm claims hold** (truncated series majorants, `indep/jnorm.py`):
  - ‖1 − A²‖ = 0.0332;
  - ‖1/A‖ = 1.0170 and ‖1/k0‖ = 1.0158, both claimed < 1.018;
  - ‖k0 − 1‖ = 0.0160, claimed < 0.017;
  - ‖E‖ = 0.0008, claimed < 0.018;
  - my majorant gives ‖J‖ ≤ 0.037 against the claimed 0.07.
- The contraction for the frame G is correct as stated. I verified Π(V0 J*) = 0, the
  self-map bound 0.07(9/8)² < 1/8 and the Lipschitz constant below 1.
- The arithmetic of the outer and final bounds checks: outer integral 13.45 < 13.5,
  e^13.61 < 3^14, complex-segment contribution 0.103 < 0.11, and
  3^14·(9/8)·3·(8/7)·2 = 3.7e7 < 1e8.
- The fit's Cauchy-tail majorant 1e8·ρ^4/(1 − ρ) and the k ≥ 4 derivative majorant (monotone
  in w, 16 + ℓ0 < 30) are correct.

## 3. Independent numerics (my own code, `indep/`)

**(a) Equation (5) checked against the raw KS Hamiltonian** (`indep/ks.py`).
- I built K symbolically from base §2. I integrated Hamilton's equations and the 8×8
  variational system in regularized time s, from the apex to the collision (event
  Re(a·e^{−iθ}) = 0). I undid the common phase and extracted the (b, c) block in X coordinates.
- It matches Ψ(π/2) from (5) to a relative 1e-14 at h = 0.3, 0.7, 1, 1.3, 2, 3 and 4.
- The (b, c) block decouples exactly from (a, v).

**(b) All 15 tests directly from the base definitions.** I used my own DOP853 integration of
(5), rtol 1e-13, with analytic first and second ε-sensitivities. I formed
M = −R F^{-1} R F and N = F M F^{-1}, then the 15 tests. K_s comes from base (11) directly,
not from their RWDH factorization.

| Range | Method | Points | Result |
|---|---|---:|---|
| [0.002, 0.7] | factored double (c, P±, m, n, j±, k, D, R, W, H) | 4,000 | only the S+ zero (0.660) and the D zero (0.5867); clean leading orders |
| [0.01, 0.12] | 384-bit GBS, raw 15 tests | 80 | no sign change; signs `+++ -+-+ ------ -+` (gap 0) |
| [0.06, 57] | double, raw 15 tests | ~30,000 | **exactly 31 sign changes** |
| [3.6, 600] and [50, 600] | 384-bit, raw | 300 + 60 | no sign change; signs = last row of the table |
| [600, 1e5] | 384-bit, raw | 150 | no sign change; Δ ~ (2d*/t)² as predicted |

- **The 31 zeros, brentq-refined: all 31 lie inside the claimed open brackets
  (n/1e8, (n+1)/1e8)**, with offsets of at most 5e-9 from the bracket midpoints.
- Coincidences are confirmed: the two S+ blocks are identical functions, as are S− and S_C,
  and D_l and K_s vanish together at events 1, 11, 14 and 22. K_s has 13 zeros.
- The off-diagonals never vanish and keep the signs `-+-+`.
- Every gap-sign row of README.md matches my samples. At h = 0.5 the signs are `+++ --- -+`.
  At h = 1, 2, 3 and 4.5 they match the rows after events 10, 19, 22 and 23.
- **No extra zeros and no missing zeros.**
- Raw double K_s shows hundreds of spurious sign flips below h ≈ 0.06 and above h ≈ 57. This
  is catastrophic cancellation: K_s ~ ε^41 near 0, and the terms are huge near ∞. Both regions
  are clean at 384 bits and in the factored form.
- Other values check:
  - common index at the collisions: −0.155462 (claimed in (−1/5, 0)) and 87.28866 (claimed
    in (87, 88));
  - the maximum of w sits at h1 = 0.5867227;
  - d²w/du² < 0 on (0.2, h3), > 0 on (h3, h4) and > 0 on (h18, h19);
  - the graph slope tends to −1 at h19.

## 4. Their scripts under the memory cap

I copied the folder to `audit-opus/replay/` and ran the **full** replay under
`systemd-run --user --scope -p MemoryMax=6G taskset -c 10-13`: compile, then regenerate all
1,546 samples (about 8 minutes), then verify.py and crosscheck.py.
- **All 32 regenerated data files are byte-identical to the shipped `data/`.**
- The verification and crosscheck output is identical to the shipped logs:
  - PASS infinite tail;
  - PASS table;
  - PASS all slabs, labels, and tail;
  - PASS symplectic at 1,546 samples;
  - PASS 256 band overlaps;
  - PASS 30 joins;
  - PASS leading coefficients.
- Lean 4.33.1 checks Factors.lean: 7 lemmas, standard axioms only (`replay/lean_replay.log`).
- The short replay is implied, since it reads identical data.

## Issue table

| # | Severity | Issue | Effect |
|---|---|---|---|
| 1 | Gap (main) | The tail bidisk lemma (holomorphy of 𝓕 and the 1e8 bound) is a dense, paper-only argument with no machine check. Its constant was tuned (1e9 left a sign undecided, then 1e8 was justified). | The tail is rigorous only if the lemma is. I verified J, all norm claims and the arithmetic, and found no sign changes to h = 1e5. I did not verify every line of the holomorphy and outer complex-segment argument. A journal referee would ask for an expanded write-up. |
| 2 | Gap | The interval polynomial class in models.py (folded-tail slots, uncertain-slot products, Leibniz error terms) is trusted code with no formal verification. | Reviewed and consistent, and independent numerics agree everywhere. A subtle under-estimate could in principle hide a nearby double zero, but there is no evidence of one. |
| 3 | Minor gap | The slab-0 power stripping relies on paper order lower bounds. The code only checks that the enclosures contain 0. | I re-derived the orders and confirmed them numerically as exact. Low risk. |
| 4 | Minor gap | The a priori complex-disk bounds M are paper estimates. | Arithmetic rechecked; they hold with margin. |
| 5 | Scope | The N(q) counting consequence uses base §9 and the companion exclusion, which I did not audit. The variation sum 1 + 2w(h1) and m_J = 14 check out by bookkeeping. | It is a derived statement; the main theorem does not depend on it. |
| 6 | Presentation | "Integer interval arithmetic" undersells it: it is a validated Taylor-model-style integrator with Cauchy remainder, plus rigorous interpolation. The Lean supplement covers only ring identities, as the authors admit. | None. |
| 7 | Process | Prior-work screen is short (OpenAlex 429s). | Novelty not established; needs the standard re-audit before publishing. |

## Verified versus unverified

**Verified (by me, independently or by rerun):**
- Base (5) against the raw KS Hamiltonian flow.
- The shipped enclosures contain the true transfer (to 1e-75 or 1e-81) in all chart types,
  including the tail samples.
- The full replay is bit-identical, and every PASS reproduces.
- The integrator's truncation-bound logic, rounding and recursion.
- The M-bound arithmetic, the strip orders, J, the J-norms and the tail constant arithmetic.
- All 31 zero locations (inside the brackets), coincidences and the 23 distinct heights.
- All gap signs; no extra zeros on [0.002, 1e5] at the grid resolution.
- The collision values and the rotation-geometry statements.
- The Lean identities compile.

**Unverified (trusted):**
- Every line of the bidisk holomorphy and outer-transfer argument.
- Exhaustive correctness of models.py.
- Multiplicity and closely spaced zero pairs: my grids can't see them, their interval method
  can.
- h < 0.002 and h > 1e5 (covered only by their rigorous slab 0, the analytic tail and the base
  asymptotics).
- Base §9 and the companion exclusion.

## Rigorous versus numerical

**Rigorous computer-assisted proof, conditional on items 1 and 2:**
- the finite range (0, h ≈ 512]: validated ODE enclosures, analytic interpolation remainders
  and interval isolation with derivative-certified simplicity;
- the tail via the analytic lemma plus validated samples;
- the algebraic identities, which are Lean-checked.

**Numerical evidence only (mine):** the dense-grid sign counts and refined zero locations.
They corroborate everything but prove nothing by themselves.

## Reproduction of this audit

The venv and the compiled binary were deleted after the run. To rerun, recreate a venv with
numpy, scipy, sympy and python-flint, then run from `audit-opus/indep/`:
- `ks.py` (KS vs (5));
- `scan.py`, then `analyze.py` (sign changes);
- `refine.py` (31 zeros vs brackets);
- `scanf.py` (factored ends);
- `hpscan.py` (384-bit), then `hpsum.py`;
- `hpconv.py <file> <line> 8 16` (enclosure containment);
- `jcheck.py` and `jnorm.py` (tail lemma checks).

Raw outputs are `indep/*.npz` and `indep/hp_*.txt`. Replay logs are `replay/fullreplay.log`,
`replay/summary.txt` and `replay/lean_replay.log`.
