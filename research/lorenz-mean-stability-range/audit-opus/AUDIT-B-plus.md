# Second referee report on Theorem B, on the larger range

**SOUND WITH FIXES**

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Hostile referee report on the larger range of Theorem B, 22 December 2026. The referee is an AI, separate from the one who found
the multipliers for the larger range. Both fixes are to the write-up. I found no error in the mathematics.

## Reading under which the claim holds
- "The bound" is limsup_{T→∞} (1/T)∫₀ᵀ x²z dt ≤ β(r−1)² on **every** trajectory, for each fixed (σ, β, r) with σ > β+1, 1 < r ≤ r_H and one of (a)–(e).
  All printed end points are included: r = r_H, σ = 60 at β = 8/3, and so on. r = 1 is excluded.
- E± attain the bound, so it is the exact maximum.
- The Corollary holds if "linearly stable" means asymptotically (all eigenvalues in Re < 0). It also holds if it means that linearised solutions
  do not grow. That second reading adds only r = r_H when σ > β+1, which the theorem includes.
- The Corollary is false if read as "for all r > 1". For r > r_H the points E± are unstable and the theorem says nothing. In a floating-point run
  at 1.5 r_H the mean exceeded the bound by about 1% for some parameters.
- For β = 8/3 the Corollary uses Theorem A when σ ≤ β+1 and case (e) otherwise.
- The result is computer-assisted. Lean covers a smaller range (below).

## What was checked
1. **Identity (5) and Θ** (`r1_identity.py`, no author code). Starting from the original vector field, I solved for the quartic V with unknown coefficients.
   V is unique, and there are exactly 4 compatibility conditions. They span the same space as the printed (E1), (E3), Λ and Θ. A changed Θ is rejected.
   Identities (4) and (6), ω² = β(r_H+σ) and the Hurwitz condition are exact. All denominators in V are positive for σ > β+1.
2. **Positivity on the 13 cells** (`r2_quant.py`, `r3_sturm.py`; logs `r3_a.log`, `r3_b.log`, `r3_c.log`). My method differs from both earlier ones, which
   used Möbius substitution and Bernstein coefficients: I blow up the corner σ = β+1, r = 1, take exact lower envelopes on tiles in two variables, and
   apply Sturm's theorem in the third. All four conditions in (7) hold on all 13 cells, taken as **closed** ranges, with unbounded β in case (a).
3. **Assembled inequality at points** (`r4_points.py`). At 1500 random rational parameter points in each of (a)–(e), V was solved from the vector field and
   the final expression written exactly as a nonnegative form. All 7500 passed. Every cell was used and no point was uncovered.
4. **Tests that must fail** (`r5_controls.py`). Rejected with exact bad points or values: cells 2, 5, 6, 8, 9 and 13 widened beyond their ranges, ρ with the wrong sign,
   c with the wrong sign, Θ multiplied by 1.001. At β = 8/3, σ = 60, r = r_H, only ρ near −0.818 to −0.814 works (the table has −0.816). At σ = 61 and 62
   no ρ on the tested grid works, so 60 is close to the limit of this family. One widened cell (cell 10 down to β = 15) still passed. That row
   really works there, so it is not a missed failure.
5. **Author's programs, read and rerun.** All pass, and all planted errors are rejected. Boxes are half-open, join exactly and include the half-line's
   finite end. Floating point only chooses which side to split. Positivity comes from nonnegative coefficients with a positive constant, so it holds on whole boxes.
   Denominators are proved nonzero. x = 1 (r = r_H) is included, and the factor 1−x is divided out before testing.
6. **From the pointwise inequality to the time average.** The absorbing-ball estimate is right, trajectories are bounded, V is a fixed polynomial for
   each parameter value, and c₁/Θ > 0. So (V(T)−V(0))/T → 0 and the bound follows. No uniformity in the parameters is needed.
7. **Floating-point trajectories** (`r6_flow.py`) at 14 corner parameter pairs with r ≤ r_H. No violation, apart from finite-time excesses up to 4e−4 (relative). Not proof.
8. **Credits.** Goluskin (arXiv:1610.05335) and Parker (arXiv:2401.10649) were read; the draft describes them correctly.

## Lean: what it really proves
`LorenzMean.isGreatest_mean_x2z_hopf`: for real sg, bt, r with 3/10 ≤ bt, bt+1 < sg ≤ 2(bt+1) and 1 < r ≤ sg(sg+bt+3)/(sg−bt−1), the number bt(r−1)² is the
greatest element (`IsGreatest`, in the extended reals) of the set of values limsup (1/T)∫₀ᵀ x²z over all solutions of the Lorenz equations on t ≥ 0.
Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no added axioms, no `native_decide`.

- It does not cover the rest of Theorem B, the uniqueness statements, or linear stability. r_H appears only as a formula. The prose says no more than this.
- **How I built it.** Under my 3 GB cap the author's `LorenzR.lean` was killed for lack of memory, twice, so I have not compiled that file as written.
  I moved its four heavy algebraic steps into separate lemmas (`lean-split/`), leaving the statement of `params` unchanged. Everything else, including
  `LorenzH.lean`, is the author's file byte for byte. This version compiles and gives the axiom list above.

## Required fixes
**F1. `RESULT.md`, Theorem B.** Replace

> The first version was refereed.
>     The larger range has not had a separate referee.

with

> The first version was refereed. A second AI referee, who did not find the multipliers, then checked the full range: identity (5) and Θ were
> re-derived from the vector field, and the positivity conditions were proved again by a different exact method (Sturm sequences).

**F2. `proof.md`, opening paragraph.** The Corollary needs the converse, which the text does not state. Replace

> The points E± are linearly stable when σ ≤ β+1, or when σ > β+1 and r < r_H.

with

> The points E± are linearly (asymptotically) stable exactly when σ ≤ β+1, or σ > β+1 and r < r_H. At r = r_H there is a purely imaginary pair ±iω.

## Optional
- `RESULT.md`, after "build with `lean/build.sh`": add "(`LorenzR.lean` needs more than 3 GB of memory)".

## Not checked
- Novelty and priority, including Yue Ma's repository (GitHub was off limits). `RESULT.md` already calls novelty provisional.
- The semidefinite programs behind "small misses near σ = 40(β+1)", and `CONJECTURES.md`.
- Theorem A's proof beyond a read-through, since the earlier referee covered it.
- Whether any other method reaches beyond (a)–(e). My tests show only that these multipliers stop near there.
