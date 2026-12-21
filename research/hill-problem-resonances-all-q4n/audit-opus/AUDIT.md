# Hostile audit: hill-all-q4n (every q = 4n >= 396 on I = (.12,.13))

**Verdict: SOUND WITH GAPS.** The gaps are minor and none of them is a mathematical error. I could
not break the result. The "20 minutes" red flag does not hold up. The uniform-in-q step is not
hand-waving. All the q-dependence is exact algebra (Chebyshev identity, IFT, root-of-unity order), and
everything numerical is q-independent and certified over the whole height interval L = [.4145,.4355].
The gaps are a broken replay command, the paper-only KS/analytic layer inherited from the base case,
and partial Lean coverage.

## How the uniform-in-q step actually works (checked)

- **Chebyshev step.** Π_E U^n|_E = T_n(D_E) follows from R U R = U^{-1} plus the Chebyshev recurrence
  (exact, all n; Lean `project_cos`). Then det H = T_n(σ)T_n(τ).
  - At h*: T_n(σ) = cos(πp/2) = 0 because p is odd.
  - d/dh T_n(σ) = ±n σ_h / sin θ ≠ 0. This needs only σ_h < 0, which is certified **uniformly on L**
    (σ_h ∈ (−2.519, −2.227)), not at sampled q.
  - T_n(τ) = cos(πqY/2) ≠ 0 follows from qY ∉ Z.
  - H = c(D_E − σI) with c = T_n(τ)/(τ−σ) ≠ 0, so b₀ = c·U_ij ≠ 0 by the uniformly certified sign of
    U_ij.
  - The row-operation Jacobian is triangular with diagonal (b₀, (det H)′). I re-derived it and it is
    correct.
  - Only the IFT neighbourhood depends on q, and the claim allows that.
- **Least period.** On the σ plane U has eigenvalues e^{±2πip/q}. With gcd(p,q)=1 these have exact
  order q, so (U^m − I)v* ≠ 0 for every 0 < m < q. Because P_h^m(0) = 0 for all h, the h(e) chain term
  drops out. For fixed q the list of m is finite, so a single punctured neighbourhood works. The
  argument is correct, and it also kills odd reductions that the half-shift alone would allow (Lean
  `least`, `close`).
- **Other index.** This needs only qY(p/q) ∉ Z, which is condition (A). It is supplied by count.py for
  q < 10^6 and by the lattice and totient argument for q ≥ 10^6.

## Issue table

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | README.md reproduction, run.sh | Minor (replay) | My verbatim replay died at the Lean step with `lean: not found` (EXIT 127), because lean_env.sh needs `~/.elan/bin` on PATH. Every Python step passed. With PATH fixed, both Lean files check (audit-opus/lean.log). verification.log was produced in a different shell environment. |
| 2 | proof §2–3, §7 | Minor (inherited) | The KS reduction, section charts, analytic passage maps, collision clearance and the time-change argument are on paper only. They are copied from the base proof, which the base audit refereed SOUND with an independent KS model. Nothing new or q-dependent enters here except "finitely many hits", which is fine. |
| 3 | proof §8.2 | Minor (exposition) | The identification of the sampled F (KS-time transfer with event-time correction) with the transfer over the fixed φ-interval [0, π/2] is asserted, not written out. It is correct: the φ endpoints are fixed, and event and phase corrections have no transverse first-order effect. |
| 4 | FORMAL.md / Lean | Info | Lean covers only the abstract lemmas: IFT branch, Chebyshev projection, `close`, `least`, `modes`, the three-point lattice separation, the q^{1/6} comparison and the pair lemma. There is no bridge from the Python intervals to Lean. This is disclosed accurately. |
| 5 | "cutoff sharp" | Info (wording) | Sharpness means (A) fails at q = 392, because 48, 49 and 50 all share a factor with 392 (392 = 8·49). That is literally true and sufficient for "every q ≥ N". It says nothing about other mechanisms at q = 392. |
| 6 | §8.2 remainder (11) | Checked, no issue | Rolle gives 16−k zeros of e^{(k)} inside the node hull, and L equals the node hull exactly, so the factors are ≤ .021. The constants 1, 16 and 240 equal 16!/(16−k)!, and Cauchy gives |f^{(16)}| ≤ 16!·3000·5^{16}. |

## Verified (by me)

1. **Complex-disk bound |F| < 3000 on |h − h0| ≤ 1/5.**
   - I re-derived the 4×4 real system with W scaled by 1/4. The row sums are ≤ 4 + 2|h| and
     (|g| + 9|h|²)/4 + 2|h|.
   - |D²| ≥ 2/.64 − 2(.64)² > 2.25. The holomorphic √ exists because |h³| < 1.
   - The exponent is 5.28·(π/2)/1.5 < 6. The final bound 4e^{5.53} ≈ 1007 < 3000.
   - The φ endpoints are fixed, so there is no complex event-time problem.
2. **Interpolation code.**
   - enclose.py: the Newton coalescing-node table, the shift to powers of h − .425, the Horner
     2-jet, and the Two.root / product rules are all correct.
   - Outward rounding is correct: base Box floor/ceil, `fuzz` uses ceil, and sample boxes are exact
     because U % SCALE == 0.
   - The formulas for Y′ and Y″ (including the factor 2π ∈ [6, 44/7]) and the returns/J₀/R sign pattern
     all check out.
   - The cells cover L exactly (420 cells, each 1/20000 wide).
3. **Full replay** (audit-opus/run_full.log): both integrators PASS on all 8 nodes, enclose PASS,
   count PASS {pair 249865, Taylor 36}, crosscheck PASS on 16800 cells, negative controls PASS. Lean
   General and Counting exit 0 with axioms ⊆ {propext, Classical.choice, Quot.sound} and no sorryAx.
4. **Number theory, with my own code** (audit-opus/mycount.py, log mycount.log).
   - q = 392: candidates [48, 49, 50], none coprime.
   - For every 4 | q in [396, 10^6) there is a coprime p ∈ qI. Using my own float Y, there is always a
     coprime p with qY at distance ≥ .036 from Z. The worst case is q = 616, against a Taylor
     enclosure width of about 0.01.
   - Exactly 36 q lack a coprime pair p, p+2: 396 … 792, 900, 1020, 1260. This matches their 36.
   - The largest multiple of 4 below 396 that fails (A) is 392. Others fail too (376, 360, …).
5. **Asymptotics, §5.1–5.2, re-derived by hand.**
   - Concavity gives no 3 lattice points in any window of width q^{1/3}, hence ≤ 2⌈q^{2/3}/100⌉
     exceptions.
   - Inclusion–exclusion error ≤ 2^s.
   - φ(q) ≥ q^{5/6}/3.
   - 8^s/q ≤ 128/105 < (5/4)³.
   - At q = 10^6 the final inequality is .0333 > .0327. It is tight but correct, and monotone in q.
6. **Taylor fallback in count.py.** The scaling by 6.4·10^6·q is correct. Y″/2 ∈ (−1.8, −1.4) is
   implied by the certified (−3.515, −2.937). The strict-bounds floor test is valid.
7. **My own numerics** (audit-opus/ks.py: a textbook R⁴ KS model, sympy-generated, dt/ds = r, which
   shares no equations with theirs).

   **Indices across L.**
   - σ(.4145) = .732057 and σ(.4355) = .682265, inside their certified endpoint boxes.
   - σ(h*_8) = 1/√2 exactly and τ = .9073709.
   - Over L: σ_h ∈ [−2.514, −2.231], τ_h ∈ [−.373, −.355], Y′ ∈ [.2409, .2769] and
     Y″ ∈ [−3.39, −3.18]. All of these sit inside the certified boxes.

   **Spot checks** (spot.log):

   | q, p | h* | qY | dist to Z | T_n(τ) | (det H)′ |
   |---|---|---|---|---|---|
   | 400, 49 | .4206394 | 27.355 | .35 | .529 | −176 |
   | 400, 51 | .4299933 | 27.871 | .13 | .980 | 333 |
   | 1000, 121 | .4177907 | 67.984 | .016 | .9997 | −824 |
   | 1000, 123 | .4215845 | 68.520 | .48 | .685 | 569 |
   | 1000, 127 | .4290675 | 69.553 | .45 | −.763 | −647 |
   | 1000, 129 | .4327582 | 70.050 | .050 | −.997 | 852 |

   All of these are nondegenerate.

   **Nonlinear branch actually shot** (shoot.py, my KS model, apex family, Fix(R1) → Fix(R3) after n
   apex passages). Newton converged quadratically in both cases.

   | | q = 400, p = 49, x0 = 1e-3 | q = 1000, p = 123, x0 = 5e-4 |
   |---|---|---|
   | Closure after q apexes | 1.5e-10 | 4.4e-10 |
   | Nearest earlier return | 5.4e-5 (m = 49) | 1.1e-5 (m = 187) |
   | Min r | 6.9e-6 | 6.5e-6 |
   | z0 − h* | −1.5e-6 | −3.7e-7 |
   | Implied k | 2.253 | 2.248 |

   In both cases the least return count is q, the orbit is collision-free, the R3 point sits at the
   apex, and the 2n-th apex state equals Z(start). The implied k lies inside the certified M0 box
   (2.176, 2.290).

## Not verified / taken on trust

- The KS-sections and analytic-passage layer (§2) and the collision-time limits (§7). These are on paper,
  inherited from the base case, and were refereed there.
- I did not independently re-derive verify.py / check.py internals beyond the constants re-checked
  in samples.py. The base audit did that. Two independent integrators both validate the samples.
- The collision (C-section) family at large q. I shot only the apex family, at q = 400 and q = 1000.
- Everything is local: amplitude neighbourhoods are q-dependent and unquantified, as stated. There is no
  global continuation and no stability claim.
- The literature/novelty status (PRIOR.md) is not assessed here.
