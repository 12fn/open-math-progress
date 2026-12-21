# Hostile referee audit: sharp large-capacity loss against the realized prophet

Auditor: Opus (independent code, written from the statement only). Date: 2026-12-21.
Target: `../proof.md` §§1–10, `../README.md`, `../certificate.json`, `../quick.json`, `../grid.cpp`, `../kernel.py`, `../certify.py`.

## Verdict: SOUND WITH GAPS

I went in expecting the "fast from a sketch" red flag to bite. It didn't. The limit theorem holds up, the rate holds up, and the certified bracket is both replayable and correct. An independent free-boundary PDE solve puts c* at **0.6480800 ± 1e-6**, inside (0.648014, 0.648348). Independently computed ρ_k for k up to 8192 converges to that value at a clean rate of roughly k^{-1/2} on the √k scale, which is faster than the proved O(k^{-1/4}(log k)^{3/4}).

What's left is a set of real but non-fatal gaps:
- The whole theorem stands on the supplied one-Poisson theorem, whose own audit was "SOUND WITH GAPS".
- There is a small numeric slip in §7 (harmless).
- The certificate's correctness rests on code I replayed but did not line-audit end to end.
- The ρ_k rate has no explicit constant.

## What I did

1. **Read §§1–10 line by line** (notes below).
2. **Independent c\*** (`cstar.c`): this solves the obstacle problem v(1,x)=x⁺, v=max(0,·), −v_t=½v_xx−c, using implicit Euler plus Brennan–Schwartz. The stopping region is one-sided, so B–S is exact for the LCP. To avoid the t=0 singularity I used Brownian scaling. x=0 at time t is in the continuation region iff c√(1−t)<c*, so c* = c√(1−t₀(c)), where t₀ is the time at which the free boundary crosses 0. The boundary was located by √v interpolation (smooth fit). Three different c values agree, which is a self-consistency check on the scaling argument itself:

| c | dx | dt | t₀ | c·√(1−t₀) |
|---|---|---|---|---|
| 0.80 | 1e-3 | 6.25e-6 | 0.3437384 | 0.6480798 |
| 1.00 | 5e-4 | 2e-6 | 0.5799922 | 0.6480801 |
| 1.40 | 1e-3 | 6.25e-6 | 0.7857106 | 0.6480797 |
| 0.75 | 5e-4 | 2e-6 | 0.2533192 | 0.6480802 |

   Coarser grids (dx=4e-3) give 0.64808–0.64810, converging monotonically. **c\* ≈ 0.648080**, which is 6.6e-5 above the certified lower end and well inside the bracket.
3. **Certificate replay:** I compiled `grid.cpp` into audit-opus/ and ran `crosscheck.py`, `certify.py quick.json` and the **full** `certify.py certificate.json` with recomputation (not `--bounds-only`) on 3 threads. Wall time was 8m56s. The log is `certify_replay.log`. All passed: 10 crosschecks, quick (0.64389, 0.66284), fine (0.648014, 0.648348), and exact rationals matching §9.
   - Consistency note: the ordinary-fee test at c=0.648105 returns origin value 0. That is *expected*, since 0.648105 > c*≈0.64808. The shifted-witness trick (x=1/131072, minus the γ-loss of 8.3e-5) is what brings the certified lower end down to 0.648014 < c*. The logic checks (see §8 notes).
4. **ρ_k from the refereed one-Poisson recursion** (`rhok.py`, my own float code): v₀=d, v_j=∫e^{-u}[v_{j-1}−g−λ]⁺, root v_{k−1}(0)=λ. I used exact exponential integration of the piecewise-linear integrand with Richardson extrapolation in h. Against the certified values from the one-Poisson grind it matches to ≤2e-8 at k=2,3,4,5,10,32. Halving h again at k=1024 moves √kλ by 1.4e-7.

| k | √k(1/ρ_k−1) | √k(1−ρ_k) | √k(1/ρ_k−1) − 0.648080 | ratio to previous |
|---:|---:|---:|---:|---:|
| 32 | 0.686015 | 0.611819 | 0.03794 | |
| 64 | 0.674076 | 0.621693 | 0.02600 | 0.685 |
| 128 | 0.665945 | 0.628926 | 0.01787 | 0.687 |
| 256 | 0.660376 | 0.634200 | 0.01230 | 0.688 |
| 512 | 0.656551 | 0.638038 | 0.00847 | 0.689 |
| 1024 | 0.653917 | 0.640822 | 0.00584 | 0.689 |
| 2048 | 0.652101 | 0.642838 | 0.00402 | 0.689 |
| 4096 | 0.650853 | 0.644301 | 0.00277 | 0.690 |
| 8192 | 0.649995 | 0.645360 | 0.00191 | 0.690 |

   - The two scaled losses bracket c\* from both sides at every k, as they must, since they differ by √kλ²/(1+λ).
   - The gap to c\*=0.648080 shrinks by a near-constant factor of 0.69 per doubling, so the error goes like k^{-0.54}.
   - Three-point geometric extrapolation from k=2048/4096/8192 gives 0.64810 ± 3e-5. That agrees with the PDE value and is inside the certified bracket.
   - **Warning on naive extrapolation:** fitting c+a/√k to k=64,128 alone gives 0.6462, which falls *outside* the bracket. The 1/√k coefficient drifts (0.214 at k=32, 0.173 at k=8192), so small-k pilots mislead. The large-k data settle it.

## Issue table

| # | Severity | Location | Issue |
|---|---|---|---|
| 1 | Gap (dependency) | §1 | Everything rests on the supplied one-Poisson all-k theorem (`../prophet-one-poisson-all-k/`). Its own Opus audit verdict was SOUND WITH GAPS: paper proof, no external referee, partial Lean. The reduction λ = max E X/Q is a correct reading of that recursion. My numerics confirm that the recursion reproduces the certified ρ_k, but they don't re-prove the reduction. |
| 2 | Minor slip | §7, interpolation error | The claim sup_{\|v−x\|≤q} φ(v) ≤ e^{9/32}φ(x) drops the q²/2 term. The correct bound is e^{9/32+1/2048} ≈ 1.3254, which is still < 4/3, so (12) survives. Should be fixed in text. |
| 3 | Gap (code trust) | §§8–9 | The bracket's rigour depends on `grid.cpp`'s indexing at block changes, fee rounding and the 128-bit accumulator. I replayed it and it matches an independent PDE to 1e-4, but I did not line-audit the C++ or the interval kernel in `kernel.py`. The internal `crosscheck.py` uses the same kernel weights, so it is not fully independent. |
| 4 | Expository | §6 rate | The O(k^{-1/4}(log k)^{3/4}) rate has unspecified constants (A₀, B₀ "sufficiently large"), so it is not effective. README.md says so honestly. Numerically the true error is ≈0.17/√k on the √k scale, much better than proved. |
| 5 | Expository | §5 | The lower-bound construction ("accept through that observed index even if quitting, then refuse the next") is compressed. The joint CLT for (grid values, W₁, W₁) and the uniform integrability are fine but stated tersely. No error found. |
| 6 | Expository | §6 Lemma (8) | The rounding-up step for past-dependent rules after η is hand-waved ("conditional backward induction as in (7)"). It is correct, by the strong Markov property and the grid argument, but deserves a line. |
| 7 | Cosmetic | TARGET pilot | The pilot "walk ratio increases 0.6161→0.6437" and "near 0.65" are consistent with c\*≈0.64808. The walk converges slowly from below (O(1/√n) lattice effect at t=0). Nothing wrong. |

## Line-by-line notes on the key steps (checked)

- **(2) λ = max E X/Q:** from v_m(0)=sup E[X−λL]=λ ⇒ E X ≤ λ(1+E L) with equality at the optimum. ✓
- **(4)** d−∫g = k−s ✓. The split at l=k−a uses g(l) ≤ e^{-a²/2k} ✓. Integration by parts with g increasing and ≤1 gives |∫g dM| ≤ 2 sup|M| ✓.
- **Drawup embedding:** B_H ~ 1−Exp(1) and E H = E B_H² = 1 ✓. B_{R_i} = i−S_i ✓. E R_T = E T ✓.
- **Upper bound (6):** on A, σ=R_T∧h=h off a negligible event, and X ≤ B_h⁺+1+4b ✓. P(A) ≤ E T/m ≤ Q/m ✓. Uniform over all rules, including short ones ✓. This is the clever part, and it's right.
- **Lemma (8):** with P(τ≥η) ≤ (z⁻²+r⁻¹)E u, the net is ≤ (−c'+c)E u ≤ 0. The unshift costs z·P(τ=1) ≤ z·Eτ ✓.
- **Rate:** b = B₀(k log k)^{1/4}(log k)^{1/2} = Θ(k^{1/4}(log k)^{3/4}), so 4b/√h gives the stated rate ✓. The additive O(λ log k) becomes V(c_k) = O(log k/k), and the lemma with z=r=k^{-1/4} needs e(z⁻²+r⁻¹) = O(log k/√k) ≤ c_k ✓.
- **Delayed fees (11):** for τ∈(t_{i−1},t_i], the fees are c(h+t_{i−1}) ≤ c(h+τ) ✓. At block changes the previous step is ¼ of the current one, which matches `rebate` in grid.cpp ✓.
- **Variance comparison (12):** (q²/8)(4/3) = 1/(6d²) = γ−1 exactly ✓ (modulo issue 2). Σ√Δ_i ≤ 3M/2 + M2^{-J} ≤ 2M ✓.
- **Shifted lower test:** G_{f/γ}(x/γ) > 0 ⇒ c\* > (c−x)/γ ≥ c/γ−x ✓. With c=0.648105, d=36, x=1/131072, this gives 0.6480140… ✓, the exact rational printed by the replay.
- **Range-exit bound:** 169/(2(1+1/1024)) > 84 ✓.

## Verified vs unverified

**Verified (by me, independently):**
- c\* = 0.648080 (±1e-6) via an independent free-boundary PDE with a scaling self-consistency check across 4 cost values. It lies in the claimed bracket.
- The full certificate (0.648014, 0.648348) and the quick certificate replayed end to end with recomputation. The exact rational outer bounds match §9.
- ρ_k from the refereed recursion for k=32…8192: √k(1/ρ_k−1) ↓ and √k(1−ρ_k) ↑ both approach 0.64808, with the error ≈ k^{-0.54}. This is consistent with the theorem and the bracket. Values at k ≤ 32 match the certified one-Poisson table to ≤2e-8.
- The logic of §§1–6 (limit, uniform upper bound, rate) and of the certification inequalities in §§7–8.

**Unverified:**
- The supplied one-Poisson reduction (taken as input. It has a separate SOUND WITH GAPS audit).
- Line-level correctness of `grid.cpp`/`kernel.py` beyond replay and agreement with my PDE.
- §10 (walk bounds (14)), apart from reading. I did not run `walk.py`.
- Explicit constants in the rate.

## Files

- `cstar.c`: independent free-boundary solver
- `rhok.py`: independent ρ_k recursion
- `rhok_sweep.log`, `rhok_fine.log`: ρ_k data
- `certify_replay.log`: full certificate replay

The venv and binaries were deleted after the run.
