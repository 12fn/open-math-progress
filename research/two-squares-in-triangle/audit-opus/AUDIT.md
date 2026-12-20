# Audit (Opus referee): two free squares in a unit equilateral triangle

**Verdict: SOUND.** I couldn't break it. The bound s+t <= 18-10*sqrt3 is correct, the proof checks out line by line, the Lean build passes from a clean copy, and about 148k independent numerical optimisations never exceed the value beyond floating-point tolerance.

## What I checked

1. **The construction is exact.** With q=2r-3, r=sqrt3: q(2+r)=r, so q is the classical largest square. q^2=21-12r, so q+q^2=18-10r=0.679491924311227... The cut triangle has side 1-2q/r=q, so the second square is q^2. `python3 check.py` printed PASS (exact Q(sqrt3) arithmetic).
2. **proof.md, line by line.** Every step holds:
   - §1, inequality (1). Max|a_1|>=cos30 holds. The same-sign argument holds. The identity Y^2-(2+r)^2(1-X)^2=(8+4r)(X-r/2)(1-X) holds, using (3+2r)/(4+2r)=r/2. Summing the wall constraints gives s<=q.
   - §2. The reduction d=a+xb, -d=c+(1-x)b with x in [0,1] is correct, and so is the swap to x<=1/2. In (2), the weighted wall sum minus the half-width, plus separation (min_A d.p + min_B(-d).p >= 0), gives sP+tQ<=6R=r.
   - §3. F=2(X+Y) holds, from the sum of pairwise differences being twice the span. X^2+Y^2>=1 holds. XY>=|det(u,yv)|=ry/2 holds, from the box-area argument, which I re-derived. The constants are fine: M+M^2/8=1.645<r, and M=1.4>3q=1.3923, a tight but valid margin given q<7/15. The bound (3) follows from the L triangle inequality, L(b)<=sqrt2, c+b=-a, and (1).
   - §4. All coefficients are nonnegative. The chain collapses to r>=r+qx(M-Dq), which forces x=0 and s+t=q+q^2. Equality then forces t=q^2, s=q and L_A(a)=1, so A sits on wall a and B lies in the cut-off triangle of side q.
3. **Case coverage.** Coverage comes from the free separating direction d, not from enumerating relative positions. Any d is a nonnegative combination a+xb after relabelling the three normals. The ordering allows ties, and Lean's `ordered` handles ties too. The swap covers x>1/2. So every relative position and every pair of orientations is covered.
4. **Lean.** The statement is faithful. `Square` has an arbitrary centre, an arbitrary unit edge vector and side s>0. `body` is the closed square. `Packed` means both bodies lie in the closed triangle and their topological interiors are disjoint. `optimum : IsGreatest sums (18-10*sqrt3)` gives both membership and the bound on all pairs. I grepped for sorry, admit, axiom, native_decide and opaque: no hits. I rebuilt a copy in `leancopy/` with Lean v4.33.1 (log in `lean_check.log`), and all three theorems report exactly `[propext, Classical.choice, Quot.sound]`, exit 0.
5. **Numerical attack, my own code.**
   - `optimize.py` runs SLSQP over 10 variables: two centres, two angles, two sizes, plus a separating line (angle and offset). The constraints are 24 vertex-in-triangle constraints and 8 separation constraints. Separation by a line is exact for convex bodies. I ran 40,000 random starts across seeds 11 and 12, plus a 50-start smoke test.
     - **Result:** the best values are 0.679491924311326 and 0.679491924311269, an excess of at most 2.0e-12. This excess comes from the 1e-12 feasibility tolerance. Each optimum violates a separation constraint by about 8e-13, and `repair.py` shows that shrinking it already drops the value below the target. The optima found are exactly the claimed layouts: s=0.46410161514, t=0.21539030917, with edges aligned to walls at 0°, 30° or 60°.
   - `lpgrid.py` is a second, independent check. With both rotations and the separator direction fixed, the problem is an LP. I gridded θA, θB over [0,90) and φ over [0,360) at 3° steps, about 108k exactly feasible HiGHS LPs.
     - **Result:** the maximum is 0.679491924311227, matching the target to -1.8e-15, attained only at aligned angles. The best off-alignment cell gives 0.67680.
   - Nothing beats 0.67949192431122706.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md, "Precise theorem" (the list of all maximizers) | Minor | Lean's `equality_layout` proves only necessary contact and alignment conditions. The step from those conditions to "these are exactly the placements", and the converse for every choice of side, are argued only in the paper. RESULT.md already says so. The paper argument (§1 uniqueness after fixing the supporting wall) is correct. |
| 2 | proof.md §1, equality case of (1) | Cosmetic | "Equality holds precisely when..." is proved terse but correct. The X=r/2 branch needs b_1c_1=0, which follows from same-sign plus |b_1-c_1|=|b_1+c_1|. Only the inequality is used for the bound. |
| 3 | proof.md §3 vs Box.lean | Cosmetic | The paper uses L(b)<=sqrt2 with D=3. Lean uses L<=3/2 (`fee_far`), which gives the same D=3. This is consistent, but the paper and Lean differ slightly. |
| 4 | RESULT.md and PRIOR_WORK.md, attribution and novelty | Not audited | I had no network, so I could not confirm Friedman's June 2026 credit or the absence of a prior proof. This is a priority question only and does not affect correctness. |

None of these affect the theorem.
