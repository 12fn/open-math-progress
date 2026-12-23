SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Claude (Opus 5.6), 22 December 2026. Hostile, independent pass. No mathematical error found. One statement in
`RESULT.md` is false as literally worded (the word "unique" in Theorem 5). The other fixes are small.

## Required fixes

**F1. Uniqueness of σ\*(β) (RESULT.md, "Large r", and proof.md, Theorem 5).** As worded, σ\* is "the unique number such that for
σ > σ\* the bound fails for large r". Any larger number has that property too, so this is not unique, and the proof does not
show that σ\* is the smallest such number. What is proved is that cZ̄ = 1 has a unique root.

Replace the first sentence of the RESULT.md bullet with:

> For every β > 0 let σ\*(β) be the unique root σ > (2β+1)/3 of the equation cZ̄ = 1 in Section 6 of `proof.md`. Then σ\*(β) > β+1, and
> for every σ > σ\*(β) the bound fails for all sufficiently large r, on an open set of initial conditions. We do not prove
> that the bound holds for 1 < σ ≤ σ\*(β) (Conjecture 3).

Replace the first two sentences of Theorem 5 in proof.md with:

> Fix β > 0. For σ > (2β+1)/3 (that is, λ > 2/3) the equation cZ̄ = 1 has exactly one root σ = σ\*(β), and σ\*(β) > β + 1. For
> every σ > σ\*(β) the bound (B) fails for all sufficiently large r, on an open set of initial conditions.

(The present third sentence, on σ < σ\*(β) with λ > 2/3, is correct and stays. Delete "At σ = σ\*(β), cZ̄ = 1", which is now the definition.)

**F2. Say that the Theorem 4 orbit is unstable near the threshold.** A reader who simulates at r = 36 will not see the violation. My shooting
gives half-period multipliers −2.114 at r = 36, −1.46 at r = 200, and −0.69 at r = 400. The cited paper puts the end of the stable range near ρ = 313.
Append to the Gaps bullet on Theorem 4 in RESULT.md:

> Numerically the orbit of Theorem 4 is unstable for r below about 313, so near r = 36 typical trajectories do not show the
> violation. Theorem 4 needs only that the orbit exists.

**F3. Labels in `checks/check_hopf.py`.** The script prints "limit formula (6.2)" and "modulus equation (6.1)", but proof.md
numbers these (6.1) and (6.3). Change the two printed strings to "limit formula (6.1): OK" and "modulus equation (6.3): OK".

## What was checked

**Sources.** arXiv:1610.05335 (Goluskin): both quotations are exact (conclusion, p. 27, and §4.2.1). arXiv:2302.14525: the authors are
Ovsyannikov, Rademacher, Welter and Lu, as cited. Prop. 2.3 says: for every λ = (σ+1)/(β+2) > 2/3 and ε small there is a locally asymptotically stable
symmetric periodic orbit, the unique one in an O(ε)-neighbourhood of an explicit solution whose parameters solve (24). Their proof shows
that the right side of (27) decreases in k₁, so m = k₁² decreases as λ grows, as proof.md uses. Section 3 gives the averages of Z, Z² and Z³ (eq. 40),
not of X²Z. All of this matches the text. Their (24), (26), (40) and our (6.1)–(6.3) agree to 12 digits or more at (10,8/3), (3,1), (6,4).
DLMF 19.9.8 says k′ < E/K, as used. The abstract of Parker (arXiv:2401.10649) confirms r ≤ 12 at σ = 10, β = 8/3.

**Section 0.** Every identity was re-derived by hand. W′ and its bound are right for every starting point, so trajectories
that start far away are covered. The division by m(z) in 0.4 is guarded.

**Theorem 1.** 1 − (1+σ)Z + σZ² = σ(1−Z)² + (1−σ)(1−Z), plus limsup M(Z) ≤ 1. Correct. At σ = 1 the second term is absent and the
proof still works.

**Theorem 2.** I wrote my own exact checker (`programs/sos.py`, python-flint `fmpq_mpoly`). For all ten files the identity (C) holds, every Gram
matrix is positive definite, and every basis element vanishes at E±. The r-intervals are [1,24.5], [24,25], [25,29], [29,30], [30,32], [32,34],
[34,34.5], [34.5,35], [35,35.25], [35.25,35.5]. They cover (1, 35.5] with no gap. At a fixed q > 0, (C) averaged along a bounded trajectory gives (B),
and dividing by q/q₁ > 0 is legitimate. q = 0 is never used.

**Theorem 3.** The span condition holds at i = N in every file, and at i = 0 in every file with q₀ > 0, so S vanishes only at E±.
Both directions of the time-fraction statement, the support claim for invariant measures (recurrence plus 0.1) and the σ ≤ 1 paragraph are correct.
The statement is about averages along a sequence T_n. It should not be shortened to "limsup equality means the trajectory stays near E± at all large times".

**Section 4.** The argument is correct. The mean of the quadratic part is 0 to 1e-15 at (10,8/3), (16,4), (5,1), (100,2).

**Theorem 4 (first independent check).**
- By hand: the scaling (5.1) and x²z/(βq²) = a²c/β; Lemma 5.1; the derivative columns; the reason why columns |k| > 2K reach only modes > K; the three
  tail bounds; the list of second-derivative couplings (each pair of components occurs once, so a maximum is right, and 2β > 2 covers (b,b)); the
  contraction conditions; injectivity of A; conjugation symmetry; w > 0 and b₁ ≠ 0, so the orbit is real and nonconstant with finite positive
  period 2π/w; the error term 11R + 10(2‖c̄‖R + R²). The box at ε = 0 is valid because F is regular there and Lemma 5.1 is used only for ε > 0.
  The code matches the text. No gap found.
- My own validation (`programs/val.py`, `val2.py`): my own approximate solutions, K = 44, s-degree 5, other boxes. The Jacobian was obtained from F by exact
  polarisation, so no derivative formula was copied. It proves N > 1 on all of (0, 0.16935], with N − 1 ≥ 1.0579e-5 at the end
  (author: 1.058e-5), and goes a little further (see EXTENSION.md).
- My own 40-digit shooting (`programs/shoot.py`), started from a forward simulation at r = 1000, not from the certificate. N = mean(x²z)/(β(r−1)²):

| r | 35.8683 | 36 | 40 | 100 | 1000 |
|---|---|---|---|---|---|
| N | 1.0000108467 | 1.0003828315 | 1.0100798969 | 1.0492078950 | 1.0627816359 |

  At r = 35.868206, N − 1 = 1.05798e-5. N − 1 changes sign at r ≈ 35.8645, and N → 1.0638478 as r → ∞, which equals (6.1).
- The author's checker, rerun on a scratch copy, reproduces its log.

**Theorem 5.** (6.1), (6.2), (6.3), the derivative of R and its sign were re-derived by hand. All five printed values of σ\* are reproduced.
cZ̄ is increasing on a grid for β from 0.01 to 100. Simulation at β = 8/3: N = 0.98677 for σ = 3.9 and 1.00785 for σ = 4.2, at r = 10⁵. "Open set of initial
conditions" is correct, because the basin of an asymptotically stable orbit is open and every trajectory in it has the orbit's mean.

**Lean.** I recompiled all 13 modules from source in a scratch folder: exit 0 for all, 15 minutes, axioms propext, Classical.choice, Quot.sound only. No
`sorry`, `native_decide`, added axiom or macro. `isGreatest_mean_x2z_full` says: for 1 < r ≤ 71/2, β(r−1)² is the greatest element of the set of
limsup means (in EReal) over all solutions on [0, ∞). This is what the prose claims. Boundedness is proved, not assumed. Theorems 1, 3, 4 and 5 are
not in Lean, and the prose says so.

## Not checked

- Anything on GitHub, so the credit to Yue Ma and the novelty for r ≠ 28 stay unverified. aiXiv returned HTTP 503. Stack Exchange was not queried.
- The proof of Prop. 2.3 in the cited paper, beyond reading it.
- The numerical evidence for Conjectures 1–3 and the mutation test, which were not rerun.
- `lean/LorenzMean.lean` (the older 49/2 file). The full build supersedes it.
