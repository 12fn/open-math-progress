# Hostile audit: hill-all-symmetry-types (all local symmetry types, both rotations, h in L = [.4145,.4355])

**Verdict: SOUND WITH GAPS.** I found no mathematical error. The gaps are inherited paper-only
layers, wording that oversells generality, and a conjecture text I could not check offline.

On the "under an hour" red flag: the speed is explained by how little is actually new. Over the
refereed q = 4n base, the new content is three things:
- a one-line symplectic-orthogonality lemma that swaps the slopes;
- the bookkeeping of (d, δ) per q mod 4;
- one extra interval script (directions.py).

All of the hard certified numerics are reused from base and were refereed there. I re-derived the new
algebra by hand. I also confirmed it end to end with my own independent shooting code, in a KS model
that shares no equations with theirs.

## How "every p/q" is handled (checked)

All q-dependence is exact algebra. Everything numerical is q-independent and is certified uniformly
on L.

- **Uniform inputs.**
  - The certified inputs are σ ∈ (.6822,.7322), τ ∈ (.9036,.9115), σ_h < 0, τ_h < 0 and σ ≠ τ.
  - The eight slope boxes are also certified on L.
  - I replayed checks.sh. It ends with PASS certified computation (checks_replay.log, 85 s).
  - The interval `inv()` requires a positive argument, so the sign tests on U_03 and U_12 are genuine.
- **Slope swap (§4).**
  - S_U is Ω-self-adjoint, so distinct eigenspaces are Ω-orthogonal.
  - The pairing of (1,0,0,k) with (0,1,l,0) under J₀ is l − k. I recomputed this. So the plus slope
    for σ equals the minus slope for τ.
  - My shooting confirms it numerically. The implied k_τ(M,E+) is −3.282 and k_τ(M,E−) is 2.233,
    against σ's +2.276 and −3.303.
- **Endpoint frames (§5, eq. 9–11).**
  - I checked that B H_d = H_d U^{-d} A follows from B F = F M^{-1} A for d = 2m+1. For d = 2m it
    follows from H_d = U^m.
  - I checked that A L(t) = L(−t) A follows from R U R = U^{-1}. Then H_d x_v = cos α b⁺ + sin α b⁻,
    with α = dθ/2.
  - The forbidden component is sin(πqv) when (d,δ) = (q,+1), and cos(πqv/2) when (d,δ) = (q/2,−1).
  - Both vanish simply at v = p/q: in the even case p is odd by reduction, and the derivative is
    ±πd·u′ ≠ 0.
  - The companion factor is nonzero exactly under qw ∉ Z (respectively, qw not an odd integer).
  - For 4 | q this is base's T_{q/4}(σ)T_{q/4}(τ), since cos(πqv/2) = T_{q/4}(cos 2πv).
- **Division and IFT.** Φ(0,k,h) = (k a_w, a_u). The Jacobian in (k,h) is diag(a_w, a_u′), and the
  evenness comes from Z. Correct.
- **Least period.** The multipliers on the selected plane are primitive q-th roots, so
  (U^m − I)x_u ≠ 0 for 0 < m < q. Finitely many m, so this is uniform. Correct.
- **Odd case: no second reflection.** A Z-symmetry would act as a half-period shift, which would be a
  fixed-point-free involution of the q P-hits. q is odd, so this is impossible. Correct.
- **Even rows: distinct families.** The R1-fixed phases differ by T/2 and are Z-related, so both lie
  at the same height. Family A has its R1 points at the apex and family B has them at the origin.
  Correct.

## Issue table

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | Statement, "every p/q, q > 2" | Wording / info | On L the first rotation ξ only ranges over (.1193,.1305) and the second over (.0675,.0704). The theorem is vacuous for every q < 8 (ξ) and every q < 29 (τ). The smallest odd q is 23 (3/23, h* = .43539, at the band edge), then 25. The smallest 2 mod 4 is 54 (7/54) for ξ and 74 (5/74) for τ. **The requested q = 5, 6, 7 spot-checks are impossible: those resonances do not occur in this height band.** "All q > 2" is true but inflates the apparent generality. |
| 2 | Consistency with Aydin–Batkhin | Unverified | Only the q = 4n location clause is quoted locally. I could not check the odd and 4n+2 clauses against the primary text, since I had no network. The ρ2 → ρ3 correction is carried over from the refereed q = 8 sweep and is geometrically forced, because a ρ2 point has z = 0. The table matches the standard reversible parity rule and my recollection of the conjecture. That recollection is not a citation. |
| 3 | Hypothesis (1) | Info | Double resonances are excluded by hypothesis, not shown to be absent. Across all 72 crossings with q ≤ 130 (both rotations), min \|a_w\| = .024 (ξ = 9/73). None is near-degenerate enough to matter. |
| 4 | §2, §6–7 | Minor (inherited) | The KS sections, analytic passage maps, collision clearance and the time-change bijection are on paper. They were refereed in base. Lean covers only the abstract algebra: Frames, Shooting, Parity and Tail all compile, exit 0, no sorry. There is no bridge from the intervals to Lean, and this is disclosed. |
| 5 | Neighbourhoods | Info | The amplitude neighbourhoods depend on q and are unquantified. There is no uniform-in-q amplitude, no global continuation and no stability claim. This is disclosed. |
| 6 | Significance | Info | See the note below. The q-mod-4 table is what classical reversible period-q bifurcation theory predicts. The result is an instance plus certification, not a new mechanism. |

## Verified by me

1. **Replays.**
   - The checks.sh replay passes. It includes directions.py (all 8 slopes on 420 cells),
     denominators.py {pair 7,999,440, Taylor 49} and prefix.py.
   - The Lean files Frames, Shooting, Parity and Tail compile with exit 0, using only the standard
     axioms (lean.log).
2. **Spectral data, in my own KS model** (ks.py: textbook R⁴ KS, sympy-generated, dt/ds = r).
   - σ(.4145) = .732057, σ(.4355) = .682265, τ ∈ [.9037,.9114].
   - Y(1/8) = .069043, Y′ = .2582, Y″ ∈ [−3.39,−3.18]. All are inside the certified boxes (scan.log,
     mycount.log).
3. **All resonance crossings with q ≤ 130, both rotations** (linear.log, 72 crossings).
   - Each one has u′ > 0: about .52–.55 for ξ and .13–.14 for τ, per unit h.
   - Each has a nonzero companion factor a_w.
4. **Nonlinear symmetric shooting** (shoot.py, cases.py, logs c2–c5 and cases1).
   - Setup: start at P1 or P3 with x₀ = 1e-3. Transfers are counted by zeros of ż. The target is
     R1- or R3-fixed after d transfers, solved by a 2×2 Newton.
   - Every family converged quadratically. Closure after q returns was 1e-12–1e-11 (4e-8 for
     13/101 family A).
   - Least return count = q (nearest earlier return ≥ 1e-4). The orbits are collision-free
     (min r ≈ 6e-7–1e-6) and nonplanar.
   - Period → qT(h*) to 1e-4 relative.
   - Columns in the table: "Hits" is the set of symmetric points found over one period, at time
     fractions of the least period. "q·T(h*)" is the vertical-orbit prediction.

   | Rotation, p/q | Class | Family | Hits at time fractions | Period / q·T(h*) |
   |---|---|---|---|---|
   | ξ 3/25 | odd | A | P1 (0), C1 (½) only | 14.54149 / 14.54148 |
   | ξ 3/25 | odd | B | P3 (0), C3 (½) only | same |
   | ξ 13/101 | odd | A, B | P1 → C1 and P3 → C3, at ½ | 62.0690 / 62.0689 |
   | τ 2/29 | odd | A, B | P1 → C1 and P3 → C3, at ½ | 17.38597 / 17.38607 |
   | ξ 7/54 | 2 mod 4 | A | P1 (0, ½), C3 (¼, ¾) | 33.36923 / 33.36919 |
   | ξ 7/54 | 2 mod 4 | B | P3 (0, ½), C1 (¼, ¾) | same |
   | τ 7/102 | 2 mod 4 | A, B | P1 ↔ C3 and P3 ↔ C1, at ¼ | 60.6521 / 60.6525 |
   | τ 3/44 | 0 mod 4 | A | P1 (0, ½), P3 (¼, ¾) | 25.88402 / 25.88416 |

   - In the odd cases, no point of the other reflection ever appears. This confirms the "second
     reflection absent" claim.
   - **Negative controls.** I shot the wrong type: P1 → C3 at odd q = 25, and P1 → C1 at q = 54. In
     both cases Newton ran away from h* (Γ off by about 8 and about 500). There is no local solution,
     as the sine/cosine factor ±1 predicts.
5. **Cutoff, with my own float Y** (mycount.py). For every q in [511, 200000] there is a coprime
   p ∈ (.12q,.13q) with qY(p/q) at least .0165 from Z. The worst case is q = 642. At q = 510 there is
   no coprime candidate.
6. **Hand checks of §8.** I checked the following:
   - the three-point concavity lattice bound;
   - the inclusion–exclusion error 2^ω;
   - φ(q) ≥ q^{5/6}/3;
   - 8⁴/210 < 27;
   - the t = 14 inequality: (14/300 − 1/50)·196 = 5.23 > 3.005.

## Not verified / taken on trust

- The base certified integrators and the analytic error constants. They were refereed in base, and I
  replayed them but did not re-derive them.
- The KS-section/analytic layer and the collision-time limits in §7. These are paper only.
- The 0 mod 4 family B (C1 → C3) for the τ rotation. I did not shoot it, because it would need a
  start at collision. Base shot it for σ at q = 8.
- The exact wording of the odd and 4n+2 clauses of the Aydin–Batkhin conjecture (no network).
- Prior-work and novelty status. PRIOR.md is a short screen and makes no priority claim.

## Significance (honest)

The result is correct and does what TARGET asked: both rotations, all three parity classes, every
occurring denominator on L, and a sharp cutoff of 511 for existence on (.12,.13).

It is not deep, though. Once the q-independent spectral data are certified on a height band (which
was the base's work), the conclusion follows from textbook reversible-bifurcation algebra:
- the symmetric period-q bifurcation at a simple Krein-type crossing p/q, with a nonresonant companion;
- the parity rule of the "Rimmer/Vanderbauwhede type" for reversible maps;
- the q mod 4 split, which comes from the sign of the endpoint reverser.

The new ingredients over base are the slope swap and the sign bookkeeping. That is why it took under
an hour. Its real value is as a certified, all-denominator local confirmation of the A–B parity
pattern on one height band. It is not a proof of the conjecture, which ranges over other heights and
global families. It is fine to publish as a computer-assisted local theorem, positioned as an
application of standard theory. If the paper claims this as a new mechanism, it needs a citation to
the classical reversible-map parity results (Rimmer-type). The grind itself does not make that claim.
