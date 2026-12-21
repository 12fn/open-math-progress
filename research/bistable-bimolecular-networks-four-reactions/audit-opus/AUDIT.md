# Adversarial audit (Opus): bistable bimolecular (2,4,2) networks

**Verdict: SOUND WITH GAPS.** Every positive (the existence side) is verified exactly. The
non-existence side rests on the paper proof. I re-derived §2 and §3 of that proof and found
them correct. I sanity-checked §1 but did not re-derive it line by line. A random-rate search
across all 27,195 networks found **no** bistable network outside the 50, but it is evidence,
not proof. The "certified computation" framing in README.md overstates what the scripts do.

## 1. What class is enumerated, and the definition used

* Two species X, Y. The complexes are {0, X, Y, 2X, X+Y, 2Y}, giving 30 irreversible arrows
  s→t with s≠t. A network is a set of 4 **distinct irreversible** arrows whose reaction vectors
  have rank 2. So a reversible pair counts as 2 reactions, and repeated sources are allowed.
  C(30,4) = 27,405, with 210 of rank 1 and **27,195 of rank 2**. I recomputed these counts
  independently and they match. The class matches BBH's "(2,4,2) bimolecular" as quoted
  (species, reactions, rank).
* "Bistable" means that for one choice of positive rates there are ≥2 distinct equilibria in
  the closed quadrant, each asymptotically stable **relative to the quadrant**. Nonhyperbolic
  equilibria are allowed, and there is no genericity or positive-fold requirement. This is the
  natural reading of BBH §7 and is *broader* than BBH Lemma 27 (positive folds only), so it is
  the right target.
  **Gap:** I could not re-read BBH (no network). The quote of §7 p.22 and the attributions
  (Remark 26(d), Table 1, Lemma 27) are taken on trust from README.md and the scout notes.

## 2. Enumeration logic and decision procedure

* `check.py` is **not** an independent decision procedure. It contains no resultants, no
  Sturm sequences and no root isolation over all rates. It encodes the *necessary conditions
  derived in proof.md*: the source-shape tags R/L/P/C, the cubic coefficient inequality, the
  sign tests in `eligible()`, and even an assertion `need((a,c,d)==(-1,0,-1)...)` hard-coding
  a step of §3.2. It then checks that exactly the 50 networks survive. That is a useful
  consistency check of the case bookkeeping. But **every non-existence claim is only as good
  as proof.md**, and README.md's "derives the surviving labels ... No floating point search"
  wording invites a stronger reading than is warranted.
* **Existence** is rigorous: explicit integer rates, F(1,1)=0, and exact Routh–Hurwitz at
  (1,1). The origin is either Hurwitz (30 networks) or, in the singular class (20 networks),
  shown stable by the Lyapunov function V = x+3y.
* **Non-existence** is a paper proof covering all rates (§§1–3):
  - §2 (a nonzero axis point is never in a stable pair): I re-derived it. Correct, including
    the h ≡ 0, h0 = 0 and both-axes cases.
  - §3 (origin plus interior): I re-derived the attraction conditions a,d≥0, ad≥bc, the bound
    b>0 via Lz*≠0, the singular case (W = mx+y, the H′(r*)<0 step, the wedge test giving
    A<0, B>0, C<0, and hence the 2X, X+Y, 2Y, Y sources and the ray list), and the invertible
    case (one quadratic source gives det J = −det L < 0; X→0 and Y→2X are forced; the increasing
    and loss arrow bookkeeping). All correct as far as I checked. The labelled counts 3/10/12
    ×2 = 50 match.
  - §1 (two interior attractors): I checked the ≤3-source log-linear argument and the
    quadratic-eliminant shapes. I did **not** fully re-derive the cubic case (the padding to a
    3rd coordinate and the A,B,C,D inequalities). It was not contradicted numerically: there
    were 0 I+I hits.
  - Boundary and degenerate cases are handled explicitly: lines of equilibria, singular and
    nilpotent L, and repeated sources. Nonhyperbolic interior equilibria are handled by the
    weak determinant inequality and the eliminant-derivative argument.

## 3. Independent re-checks (my code, under the 6G scope, ≤4 cores)

**Positives (`exact50.py`, Fractions).** For each of the 50 labelled survivors I mapped its
arrows onto the class witness (species swap plus parallel-arrow rate rescale) and verified
exactly that F(1,1)=0 and that J(1,1) has tr<0 and det>0. For the origin I checked exactly
either that L is Hurwitz (30 networks) or the Lyapunov polynomial (20 networks): V′ has no
constant or x-linear term, a negative y-linear term, a negative x² term and a y² term ≤ 0.
That gives V′<0 on a punctured quadrant neighbourhood, hence quadrant-relative asymptotic
stability. An LSODA spot check converged to both equilibria. **50/50 pass, 0 failures.**

**Negatives (`search.py` / `search2.py`, independent method).** For every one of the 27,195
rank-2 networks I drew random log-uniform rates in [1e-3, 1e3]: 1,500 samples for indices
0–3128 and 13598–18428, and 400 for the rest. All nonnegative equilibria were computed by a
method different from the proof:
* interior points by parametrising the positive cone of ker N and solving the scalar toric
  equation c·ln w(t) = c·ln k;
* axis points on invariant axes;
* the origin.
Hyperbolic Routh–Hurwitz was used for stability, and nonhyperbolic cases were flagged.
* Hits with two certainly-stable hyperbolic equilibria: **exactly 30 networks, all of them
  among their 50**: the 15+15 Hurwitz-origin ones, all of kind origin+interior. There were
  **no hits on any declared negative**. There were no interior+interior hits and no axis hits.
* 1,330 networks had a "maybe" (one equilibrium nonhyperbolic, nearly always a structurally
  singular origin, "I+O?"). For these I simulated the ODE from 7 small initial conditions out
  to t=1e8. This flagged the singular-class positives correctly. It also flagged **13
  repeated-source or nilpotent networks** outside the 50: XAXBM0BX, XBA0MYBA, XMA0MABY,
  XMAMBYBA, XMAMMBBX, XMMBBXBY, XMMYBXBY, XBABBXBM, YAAYAMMX, YMAXABBA, YMAXMBB0, YMAXMBBM and
  YMAXMBBX.
  Longer integration (to 1e12) shows the trajectories plateauing at tiny nonzero equilibria
  or escaping on timescales beyond the horizon. These are artefacts of my criterion. I
  analysed four of them by hand:
  - **XAXBM0BX:** the centre manifold gives ẏ ≈ 2k4k1/(k2−k1)·y² > 0, so the origin is unstable.
  - **XYXAMXBX:** the origin is centre-manifold stable iff k1 > 2k2, but the interior
    equilibrium needs m < 1/2, i.e. k1 < 2k2. These are incompatible, which is exactly §3.1's
    wedge argument.
  - **YAAYAMMX:** H(r) is linear and decreasing, so the wedge test fails and W = x/2+y grows
    near 0.
  - **YMAXMBB0:** L is nilpotent. On the slow curve y ≈ (k2+k3)x²/k1, ẋ ≈ k3x² > 0, so the
    origin is unstable.
  All four agree with the proof's exclusion. I did not hand-analyse the other 9, but all show
  the same numerical signature, and the paper's §3 argument covers them.
* The search is limited to rates in [1e-3, 1e3]. It cannot see codimension-≥1 rate sets, such
  as a nonhyperbolic interior attractor exactly at a fold.

**Their tooling:** `check.py` verified 27,195 rank-2 networks and 50 survivors. `mutate.py`
rejected all mutations. `generate.py --compare` regenerated both files exactly. Lean (run in a copy) built Algebra and Tables: 11 theorems on [propext, Classical.choice, Quot.sound], `tables` axiom-free (log:
`lean_run.log`. A grep for sorry, native_decide and axiom found nothing.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md "Certificates and independent verification" | Medium | check.py is not independent of the proof: it re-implements the proof's necessary conditions, including hard-coded asserts, and checks the bookkeeping. Non-existence rests entirely on proof.md. This should be stated plainly; currently it reads like a certified exhaustive computation. |
| 2 | proof.md §1, cubic case | Medium (unverified, not known wrong) | The homogenisation/padding step and the coefficient inequalities (c ≥ −a, b ≥ −d, then BC ≤ AD) are dense, and I did not fully re-derive them. Lean covers "the cubic obstruction" only as an algebraic lemma under stated hypotheses, and the ODE bridge is not formalised (as the authors admit). It needs a careful human read before publication. |
| 3 | proof.md §3.1 wedge test | Low | The argument is correct but terse: a trajectory with r<R stays in x<ε and tends to 0. It uses Lyapunov stability and the positivity of x; one more sentence on why x(t) stays positive would help. Numerically it is the decisive step for the repeated-source networks (see XYXAMXBX above). |
| 4 | README.md, BBH quote and attribution | Low | Not re-verified by me (no network). The scout notes agree. |
| 5 | Scope wording | Info | "Exactly 50 labelled arrow sets" counts irreversible 4-arrow sets including repeated sources. That is fine, but note that reversible pairs count as two reactions. |

**Bottom line:** I found nothing wrong. The 50 positives are certainly bistable. The 10-class
exhaustion is very likely true: the proof's §§2–3 check out, and no counterexample turned up
in about 11M random rate draws. The one dense step (the §1 cubic case) wants a second careful
read, and the computational claims should be toned down.
