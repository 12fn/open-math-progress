# oeis-a259899.R1.H3

[Left to Solve](https://lefttosolve.com/p/oeis-a259899.R1.H3) · [OEIS A259899](https://oeis.org/A259899)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T10:23:12Z
- Time spent · 125 min
- Outcome · no-reduction → released (gap)

**Approach.** Use the spectral identity and unimodality to characterize first maxima. Locate each switch by the Gaussian expansion of the binomial reflection formula. Certify the initial range by continued fractions and quadratic residue tests. Compare the remaining switches by rational chords, recurrence of second differences, and integer determinants on four heights.

**Where it broke.** HeightSwitch.Wide.integer_test leaves a one-sided inhomogeneous approximation problem at square indices. With s=K², q=shiftQ(s), L=h+2, x=(L²−q)/s and n=ceil(x)−1, one must exclude L²(x−n)≤cutoff (−2) and verify lateTest below cutoff 2. The positive correction allows an isolated early switch if this positive fractional part is small enough. The determinant bound in HeightSwitch.Four.common_step gives no contradiction for d=tL with 32t>L².

**Salvage.** `HeightSwitch.Local.comparison`, `HeightSwitch.Local.pass_iff`, `HeightSwitch.Local.h3_iff_law`, `HeightSwitch.Local.exact_gap`, `HeightSwitch.Local.prefix200`, `HeightSwitch.Local.left_always`, `HeightSwitch.Dilation.first_spec`, `HeightSwitch.Dilation.first_le`, `HeightSwitch.Dilation.as_ceil`, `HeightSwitch.Dilation.first_bounds`, `HeightSwitch.Dilation.asymptotic_lower`, `HeightSwitch.Dilation.h3_first`, `HeightSwitch.Dilation.on_law`, `HeightSwitch.Dilation.dilate_phase`, `HeightSwitch.Dilation.x_mul`, `HeightSwitch.Dilation.large`, `HeightSwitch.Dilation.match_gain`, `HeightSwitch.Dilation.pair_repeat`, `HeightSwitch.Dilation.from_pairs`, `HeightSwitch.Dilation.integer_criterion`, `HeightSwitch.Gaps.bad_sharp`, `HeightSwitch.Gaps.bad_residual`, `HeightSwitch.Gaps.area`, `HeightSwitch.Gaps.on_line`, `HeightSwitch.Gaps.line_step`, `HeightSwitch.Gaps.unbounded_impossible`, `HeightSwitch.Gaps.long_intervals`, `HeightSwitch.Gaps.choose_scale`, `HeightSwitch.Gaps.integer_separation`, `HeightSwitch.Gaps.rational_finite`, `HeightSwitch.Gaps.dense_irrational`, `HeightSwitch.Gaps.scale_forbidden`, `HeightSwitch.Gaps.no_small_approx`, `HeightSwitch.Gaps.bounded_type`, `HeightSwitch.Gaps.multiplicative_gap`, `HeightSwitch.Gaps.gap_alternative`, `HeightSwitch.Envelope.small_check`, `HeightSwitch.Envelope.slope_bounds`, `HeightSwitch.Envelope.small_residual`, `HeightSwitch.Envelope.previous_grid`, `HeightSwitch.Envelope.lower_aux`, `HeightSwitch.Envelope.lower_residual`, `HeightSwitch.Envelope.upper_residual`, `HeightSwitch.Envelope.bracket`, `HeightSwitch.Envelope.exact_prediction`, `HeightSwitch.Envelope.prediction_mono`, `HeightSwitch.Envelope.necessary`, `HeightSwitch.Envelope.sufficient`, `HeightSwitch.Envelope.uniform_envelope`, `HeightSwitch.Wide.Bounds.S_pos`, `HeightSwitch.Wide.Bounds.Fits.whole`, `HeightSwitch.Wide.Bounds.Fits.add`, `HeightSwitch.Wide.Bounds.Fits.neg`, `HeightSwitch.Wide.Bounds.Fits.sub`, `HeightSwitch.Wide.Bounds.down_le`, `HeightSwitch.Wide.Bounds.le_up`, `HeightSwitch.Wide.Bounds.Fits.div`, `HeightSwitch.Wide.Bounds.mul_corners`, `HeightSwitch.Wide.Bounds.Fits.mul`, `HeightSwitch.Wide.Lattice.powers_ok`, `HeightSwitch.Wide.Lattice.series_ok`, `HeightSwitch.Wide.Lattice.iter_ok`, `HeightSwitch.Wide.Lattice.binary_ok`, `HeightSwitch.Wide.Lattice.series_accuracy`, `HeightSwitch.Wide.Lattice.ev_ok`, `HeightSwitch.Wide.Lattice.ev_power`, `HeightSwitch.Wide.Lattice.baseB_ok`, `HeightSwitch.Wide.Lattice.testB_ok`, `HeightSwitch.Wide.Lattice.first_ok`, `HeightSwitch.Wide.Lattice.sign_cert`, `HeightSwitch.Wide.Lattice.far_terms`, `HeightSwitch.Wide.Lattice.far_fit`, `HeightSwitch.Wide.Lattice.base_eval`, `HeightSwitch.Wide.Lattice.test_eval`, `HeightSwitch.Wide.Lattice.neg_of_cert`, `HeightSwitch.Wide.Lattice.pos_of_cert`, `HeightSwitch.Wide.Lattice.val_ok`, `HeightSwitch.Wide.Lattice.val_s`, `HeightSwitch.Wide.Lattice.val_q`, `HeightSwitch.Wide.Lattice.fine_bounds`, `HeightSwitch.Wide.Lattice.covered`, `HeightSwitch.Wide.Lattice.deep`, `HeightSwitch.Wide.Lattice.bit_ok`, `HeightSwitch.Wide.Lattice.square_ok`, `HeightSwitch.Wide.Lattice.clearRun_spec`, `HeightSwitch.Wide.Lattice.excluded`, `HeightSwitch.Wide.Lattice.band_impossible`, `HeightSwitch.Wide.Lattice.mul_interval`, `HeightSwitch.Wide.Lattice.threat_impossible`, `HeightSwitch.Wide.Lattice.scan_safe`, `HeightSwitch.Wide.Lattice.threat_of_small`, `HeightSwitch.Wide.Lattice.block_safe`, `HeightSwitch.Wide.Lattice.Safe.join`, `HeightSwitch.Wide.Lattice.band0`, `HeightSwitch.Wide.Lattice.band300`, `HeightSwitch.Wide.Lattice.band600`, `HeightSwitch.Wide.Lattice.band900`, `HeightSwitch.Wide.Lattice.band1200`, `HeightSwitch.Wide.Lattice.band1500`, `HeightSwitch.Wide.Lattice.band1800`, `HeightSwitch.Wide.Lattice.band2100`, `HeightSwitch.Wide.Lattice.band2400`, `HeightSwitch.Wide.Lattice.band2700`, `HeightSwitch.Wide.Lattice.band3000`, `HeightSwitch.Wide.Lattice.band3300`, `HeightSwitch.Wide.Lattice.band3600`, `HeightSwitch.Wide.Lattice.band3900`, `HeightSwitch.Wide.Lattice.band4200`, `HeightSwitch.Wide.Lattice.band4500`, `HeightSwitch.Wide.Lattice.band4800`, `HeightSwitch.Wide.Lattice.band5100`, `HeightSwitch.Wide.Lattice.band5400`, `HeightSwitch.Wide.Lattice.band5700`, `HeightSwitch.Wide.Lattice.band6000`, `HeightSwitch.Wide.Lattice.band6300`, `HeightSwitch.Wide.Lattice.band6600`, `HeightSwitch.Wide.Lattice.band6900`, `HeightSwitch.Wide.Lattice.band7200`, `HeightSwitch.Wide.Lattice.band7500`, `HeightSwitch.Wide.Lattice.band7800`, `HeightSwitch.Wide.Lattice.cover_end`, `HeightSwitch.Wide.Lattice.grid_prefix`, `HeightSwitch.Wide.Lattice.known_prefix`, `HeightSwitch.Wide.Lattice.long_prefix`, `HeightSwitch.Wide.Lattice.certified_1000`, `HeightSwitch.Wide.Lattice.certified_4096`, `HeightSwitch.Wide.through_1000`, `HeightSwitch.Wide.through_4096`, `HeightSwitch.Wide.power_limit`, `HeightSwitch.Wide.integer_test`, `HeightSwitch.RationalTest.exp_pair`, `HeightSwitch.RationalTest.lower_lim`, `HeightSwitch.RationalTest.upper_lim`, `HeightSwitch.RationalTest.error_lim`, `HeightSwitch.RationalTest.bmono`, `HeightSwitch.RationalTest.cmono`, `HeightSwitch.RationalTest.bcont`, `HeightSwitch.RationalTest.ccont`, `HeightSwitch.RationalTest.bfull`, `HeightSwitch.RationalTest.cfull`, `HeightSwitch.RationalTest.bsum`, `HeightSwitch.RationalTest.csum`, `HeightSwitch.RationalTest.tail_est`, `HeightSwitch.RationalTest.best`, `HeightSwitch.RationalTest.cest`, `HeightSwitch.RationalTest.base_sign`, `HeightSwitch.RationalTest.cast_test`, `HeightSwitch.RationalTest.Test.correct`, `HeightSwitch.RationalTest.b_limit`, `HeightSwitch.RationalTest.c_limit`, `HeightSwitch.RationalTest.exp_stage`, `HeightSwitch.RationalTest.base_stage`, `HeightSwitch.RationalTest.nearby_rat`, `HeightSwitch.RationalTest.open_shift`, `HeightSwitch.RationalTest.shift_stage`, `HeightSwitch.RationalTest.arbitrary_precision`, `HeightSwitch.RationalTest.cutQ_real`, `HeightSwitch.RationalTest.from_residual`, `HeightSwitch.RationalTest.grid_cross`, `HeightSwitch.RationalTest.transfer_upper`, `HeightSwitch.RationalTest.excludes`, `HeightSwitch.RationalTest.perturb`, `HeightSwitch.RationalTest.rational_bounds`, `HeightSwitch.RationalTest.height_min`, `HeightSwitch.RationalTest.enough`, `HeightSwitch.RationalTest.exact_certificate`, `HeightSwitch.Chords.low_cast`, `HeightSwitch.Chords.high_cast`, `HeightSwitch.Chords.chord_cast`, `HeightSwitch.Chords.square_between`, `HeightSwitch.Chords.low_eq`, `HeightSwitch.Chords.high_gt`, `HeightSwitch.Chords.low_test`, `HeightSwitch.Chords.low_error`, `HeightSwitch.Chords.replicate`, `HeightSwitch.Chords.strict_chords`, `HeightSwitch.Chords.high_near`, `HeightSwitch.Chords.anchored_gt`, `HeightSwitch.Chords.anchored_lt`, `HeightSwitch.Chords.anchor_criterion`, `HeightSwitch.Chords.bounded_pairs`, `HeightSwitch.Chords.no_minimum`, `HeightSwitch.Dual.triples`, `HeightSwitch.Dual.largeD`, `HeightSwitch.Dual.largeH`, `HeightSwitch.Dual.dpos`, `HeightSwitch.Dual.hpos`, `HeightSwitch.Dual.use_box`, `HeightSwitch.Dual.approx`, `HeightSwitch.Dual.z_bound`, `HeightSwitch.Dual.integral`, `HeightSwitch.Dual.exclude`, `HeightSwitch.Dual.two_terms`, `HeightSwitch.Dual.spacing`, `HeightSwitch.Dual.close_of_bad`, `HeightSwitch.Dual.distinct_heights`, `HeightSwitch.RowGap.good`, `HeightSwitch.RowGap.bound`, `HeightSwitch.RowGap.lower_bound`, `HeightSwitch.RowGap.small`, `HeightSwitch.RowGap.separation`, `HeightSwitch.RowGap.strict_short`, `HeightSwitch.Repeat.joint_return`, `HeightSwitch.Repeat.joint_tiny`, `HeightSwitch.Repeat.steps`, `HeightSwitch.Repeat.forward`, `HeightSwitch.Repeat.joint_phase`, `HeightSwitch.Repeat.translate`, `HeightSwitch.Repeat.min_error`, `HeightSwitch.Repeat.letters`, `HeightSwitch.Repeat.local_recurrence`, `HeightSwitch.Repeat.prefix_recurs`, `HeightSwitch.Repeat.of_formula`, `HeightSwitch.Repeat.affine`, `HeightSwitch.Repeat.near_top`, `HeightSwitch.Repeat.flat`, `HeightSwitch.Repeat.of_recurrent`, `HeightSwitch.Repeat.recurrence_criterion`, `HeightSwitch.Repeat.twice_criterion`, `HeightSwitch.Uniform.Grade.fixed`, `HeightSwitch.Uniform.Grade.whole`, `HeightSwitch.Uniform.Grade.neg`, `HeightSwitch.Uniform.Grade.div`, `HeightSwitch.Uniform.Grade.add`, `HeightSwitch.Uniform.Grade.sub`, `HeightSwitch.Uniform.Grade.mul`, `HeightSwitch.Uniform.eval_grade`, `HeightSwitch.Uniform.origin`, `HeightSwitch.Uniform.accurate_pair`, `HeightSwitch.Uniform.base_bound`, `HeightSwitch.Uniform.assemble`, `HeightSwitch.Uniform.inputs`, `HeightSwitch.Uniform.sample_error`, `HeightSwitch.Uniform.pair_error`, `HeightSwitch.Uniform.State.near`, `HeightSwitch.Uniform.State.piece_bound`, `HeightSwitch.Uniform.small_block`, `HeightSwitch.Uniform.compare_block`, `HeightSwitch.Uniform.cost`, `HeightSwitch.Uniform.decay`, `HeightSwitch.Uniform.compare`, `HeightSwitch.Uniform.state_of_small`, `HeightSwitch.Uniform.down_scaled`, `HeightSwitch.Uniform.up_scaled`, `HeightSwitch.Uniform.big`, `HeightSwitch.Uniform.cpos`, `HeightSwitch.Uniform.frac_pos`, `HeightSwitch.Uniform.small_frac`, `HeightSwitch.Uniform.down_eq`, `HeightSwitch.Uniform.spread`, `HeightSwitch.Uniform.overlap`, `HeightSwitch.Uniform.common`, `HeightSwitch.Uniform.violated`, `HeightSwitch.Uniform.up_eq`, `HeightSwitch.Uniform.nonlocal`, `HeightSwitch.Uniform.directed`, `HeightSwitch.Uniform.backwards`, `HeightSwitch.Uniform.near_height`, `HeightSwitch.Uniform.distant`, `HeightSwitch.Uniform.onset`, `HeightSwitch.Uniform.fraction_bound`, `HeightSwitch.Uniform.small_error`, `HeightSwitch.Uniform.denominator`, `HeightSwitch.Uniform.must_converge`, `HeightSwitch.Uniform.top_bot`, `HeightSwitch.Uniform.band`, `HeightSwitch.Uniform.tight`, `HeightSwitch.Uniform.full_band`, `HeightSwitch.Uniform.floors`, `HeightSwitch.Uniform.after_mode`, `HeightSwitch.Uniform.criterion`, `HeightSwitch.Uniform.sandwich`, `HeightSwitch.Wide.prefix_4096`, `HeightSwitch.Four.joint`, `HeightSwitch.Four.hit`, `HeightSwitch.Four.trip`, `HeightSwitch.Four.rem_eq`, `HeightSwitch.Four.ceil_correct`, `HeightSwitch.Four.jump`, `HeightSwitch.Four.echo`, `HeightSwitch.Four.limit_four`, `HeightSwitch.Four.progression_criterion`, `HeightSwitch.Four.irrational_criterion`, `HeightSwitch.Four.first_pos`, `HeightSwitch.Four.win_mode`, `HeightSwitch.Four.ends`, `HeightSwitch.Four.forward_order`, `HeightSwitch.Four.lengths`, `HeightSwitch.Four.right_positive`, `HeightSwitch.Four.left_small`, `HeightSwitch.Four.transport`, `HeightSwitch.Four.convex`, `HeightSwitch.Four.huge_pos`, `HeightSwitch.Four.strong`, `HeightSwitch.Four.curved`, `HeightSwitch.Four.integer_area`, `HeightSwitch.Four.identity`, `HeightSwitch.Four.small_area`, `HeightSwitch.Four.size`, `HeightSwitch.Four.ordered`, `HeightSwitch.Four.moderate`, `HeightSwitch.Four.far_criterion`, `HeightSwitch.Four.area0`, `HeightSwitch.Four.area0_bound`, `HeightSwitch.Four.first_lower`, `HeightSwitch.Four.curved0`, `HeightSwitch.Four.large_first`, `HeightSwitch.Four.lower`, `HeightSwitch.Four.upper`, `HeightSwitch.Four.width_bound`, `HeightSwitch.Four.aligned_iff`, `HeightSwitch.Four.integer_obstruction`, `HeightSwitch.Four.integral_multiple`, `HeightSwitch.Four.multiple_bound`, `HeightSwitch.Four.common_step`, `HeightSwitch.Four.cubic`, `HeightSwitch.Four.jump_multiple`, `HeightSwitch.Four.echo_multiple`, `HeightSwitch.Four.last_test`, `HeightSwitch.Variation.continuous_shift`, `HeightSwitch.Variation.hit`, `HeightSwitch.Variation.interval`, `HeightSwitch.Variation.nearby`

**Closeness (self-estimate).** 60/100

**Recorded Lean result.** unsolved goals
K : ℝ
hk : 0 < K
hm : IsMaxOn S_oeis_a259899.heightDensity (Set.Ioi 0) K
right✝ : 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
h : ℕ
hh : 18 * 10 ^ 2047 < h + 2
⊢ HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
    (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)

**Dead-end summary.**

DEAD END: An isolated one-row advance of a switch remains possible in the estimates.

Let T(n,h) count Dyck paths of exact height h. Put s=K² for the positive maximizer of heightDensity and q=shiftQ(s). Numerically s≈2.6799698595286613 and q≈3.5934147640689834. For L≥3 put

    B(L) = min {n > L−2 | T(n,L−2) < T(n,L−1)},
    x(L) = (L²−q)/s.

The spectral identity and unimodality identify a column passing both tests with the first maximum. The forced prediction is floor(√(sn+q)−1). It always passes the left test. The exact remaining condition is B(L)≥x(L) for every L≥3. In fact x(L)−1≤B(L)<x(L)+1. This allows only the intended row ceil(x(L)) and possibly the preceding row. These assertions are in HeightSwitch.Local and HeightSwitch.Dilation.

### What remains after finite verification

HeightSwitch.Wide.through_4096 gives the conjunction in H3 for all 1≤n≤10^4096 with one choice of K,q. A continued fraction sieve on L² excludes early switches through L=18·10^2047. For larger L, let n=ceil(x(L))−1 and g=L²(x(L)−n). Thus the positive fractional part used here is 1 at integers. Write c₋ and c₊ for HeightSwitch.Threshold.cutoff (−2) and cutoff 2. Both are approximately 0.104712951923453954, with c₊−c₋=4·10^(−160).

By HeightSwitch.Wide.integer_test, the exact remaining goal at each such L is

    c₋ < g  and  (g < c₊ implies T(n,L−1) ≤ T(n,L−2)).

The second comparison is equivalent to an integer binomial sum being nonnegative. A single g≤c₋ at the true constants would refute H3. No such L is known here. The sign of the first correction is positive, so a sharper bound on higher-order terms alone still leaves this interval. Even excluding infinitely many failures would leave open the possibility of one.

### Limits of the approaches

* HeightSwitch.Variation.interval shows that for any 2≤a<b≤3 and any 0<y<1, every sufficiently large L admits some u in [a,b] with grid(u,L−2)=y. The full dependence q=shiftQ(u) is retained. In particular a fixed interval about the true s cannot certify the grid lower bound at all heights. Those perturbed u need not maximize the density.
* HeightSwitch.Uniform.sandwich encloses every modal height between two explicit floors with radicand corrections differing by at most 3·10^370/(n+5/2)². HeightSwitch.RowGap.separation implies two exceptional rows must differ by more than 10^4096. Neither bound excludes one exceptionally small positive residual.
* HeightSwitch.Four.last_test removes both real parameters. Write D(L,d)=B(L+3d)−3B(L+2d)+3B(L+d)−B(L). Call d aligned if some integer z satisfies |d B(J)−z J²|≤3d for all J≥3. Then H3 is equivalent to excluding D(L,tL)=4, and also 1 for aligned tL, for all L≥10^2048 and 32t>L². Unconditionally −3≤D≤4. An integer determinant divisible by gcd(L,d) forces D≤3 when 32d≤gcd(L,d)L². Beyond this range its size can exceed that divisor and its vanishing no longer follows. A single early switch would give arbitrarily large witnessing steps, so a finite extension cannot complete this argument.

The standalone deductions are in salvage.lean. The calculations and proofs of the reductions are in proof.md. None of the reductions proves H3 or supplies a counterexample.

**Logged details.**

- 2026-12-14T10:23:13Z · released · 125m

**Lean files.** [`All.lean`](lean/All.lean), [`Area.lean`](lean/Area.lean), [`Ax2.lean`](lean/Ax2.lean), [`AxRec.lean`](lean/AxRec.lean), [`Bands.lean`](lean/Bands.lean), [`Bench.lean`](lean/unverified/Bench.lean), [`BigFinal.lean`](lean/BigFinal.lean), [`Blocks.lean`](lean/Blocks.lean), [`Both.lean`](lean/Both.lean), [`Boxes.lean`](lean/Boxes.lean), [`Bridge.lean`](lean/Bridge.lean), [`CheckRat.lean`](lean/CheckRat.lean), [`CheckSplit.lean`](lean/CheckSplit.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`Chk.lean`](lean/unverified/Chk.lean), [`Chords.lean`](lean/Chords.lean), [`Combined.lean`](lean/Combined.lean), [`Common.lean`](lean/Common.lean), [`Counter.lean`](lean/Counter.lean), [`Cross.lean`](lean/Cross.lean), [`Curved.lean`](lean/Curved.lean), [`DB.lean`](lean/unverified/DB.lean), [`DBT.lean`](lean/DBT.lean), [`DBlocks.lean`](lean/DBlocks.lean), [`DBoxes.lean`](lean/DBoxes.lean), [`DChords.lean`](lean/DChords.lean), [`DCommon.lean`](lean/DCommon.lean), [`DCounter.lean`](lean/DCounter.lean), [`DDual.lean`](lean/DDual.lean), [`DExtent.lean`](lean/DExtent.lean), [`DF.lean`](lean/DF.lean), [`DFraction.lean`](lean/DFraction.lean), [`DG.lean`](lean/DG.lean), [`DGT.lean`](lean/DGT.lean), [`DGrade.lean`](lean/DGrade.lean), [`DInputs.lean`](lean/DInputs.lean), [`DJet.lean`](lean/DJet.lean), [`DP.lean`](lean/DP.lean), [`DPair.lean`](lean/DPair.lean), [`DPhase.lean`](lean/DPhase.lean), [`DPrefix.lean`](lean/DPrefix.lean), [`DProximity.lean`](lean/DProximity.lean), [`DRational.lean`](lean/DRational.lean), [`DResults.lean`](lean/DResults.lean), [`DReturn.lean`](lean/DReturn.lean), [`DRows.lean`](lean/DRows.lean), [`DS.lean`](lean/DS.lean), [`DScreen.lean`](lean/DScreen.lean), [`DSqueeze.lean`](lean/DSqueeze.lean), [`DTight.lean`](lean/DTight.lean), [`DTorus.lean`](lean/DTorus.lean), [`DTotal2.lean`](lean/DTotal2.lean), [`DWord.lean`](lean/DWord.lean), [`Divisor.lean`](lean/Divisor.lean), [`Dual.lean`](lean/Dual.lean), [`Extent.lean`](lean/Extent.lean), [`Facts.lean`](lean/unverified/Facts.lean), [`Fast.lean`](lean/unverified/Fast.lean), [`FinalAudit.lean`](lean/FinalAudit.lean), [`Finite.lean`](lean/Finite.lean), [`First.lean`](lean/First.lean), [`Four.lean`](lean/Four.lean), [`FourD.lean`](lean/FourD.lean), [`Fraction.lean`](lean/Fraction.lean), [`Gaps.lean`](lean/Gaps.lean), [`Grade.lean`](lean/Grade.lean), [`Inputs.lean`](lean/Inputs.lean), [`Inspect.lean`](lean/Inspect.lean), [`Integral.lean`](lean/Integral.lean), [`Jet.lean`](lean/Jet.lean), [`Last.lean`](lean/Last.lean), [`LastAudit.lean`](lean/unverified/LastAudit.lean), [`Latest.lean`](lean/Latest.lean), [`Micro.lean`](lean/Micro.lean), [`More.lean`](lean/unverified/More.lean), [`Multiple.lean`](lean/Multiple.lean), [`Old.lean`](lean/Old.lean), [`Opt.lean`](lean/Opt.lean), [`Pair.lean`](lean/Pair.lean), [`Pending.lean`](lean/unverified/Pending.lean), [`Phase.lean`](lean/Phase.lean), [`Prec.lean`](lean/Prec.lean), [`Prefix.lean`](lean/Prefix.lean), [`Proximity.lean`](lean/Proximity.lean), [`QCheck.lean`](lean/unverified/QCheck.lean), [`Quick.lean`](lean/unverified/Quick.lean), [`RDefs.lean`](lean/RDefs.lean), [`Rational.lean`](lean/Rational.lean), [`ReduceTest.lean`](lean/unverified/ReduceTest.lean), [`ReductionSteps.lean`](lean/ReductionSteps.lean), [`Results.lean`](lean/Results.lean), [`Return.lean`](lean/Return.lean), [`Reverse.lean`](lean/Reverse.lean), [`Roots.lean`](lean/Roots.lean), [`Rows.lean`](lean/Rows.lean), [`Scale.lean`](lean/Scale.lean), [`Screen.lean`](lean/Screen.lean), [`Sieve.lean`](lean/unverified/Sieve.lean), [`Sign.lean`](lean/Sign.lean), [`Small.lean`](lean/Small.lean), [`Sparse.lean`](lean/Sparse.lean), [`Spectrum.lean`](lean/Spectrum.lean), [`Split.lean`](lean/Split.lean), [`Squeeze.lean`](lean/Squeeze.lean), [`Stride.lean`](lean/Stride.lean), [`SwitchErr.lean`](lean/SwitchErr.lean), [`T.lean`](lean/T.lean), [`Third.lean`](lean/Third.lean), [`ThirdD.lean`](lean/ThirdD.lean), [`Tight.lean`](lean/Tight.lean), [`Torus.lean`](lean/Torus.lean), [`Total.lean`](lean/Total.lean), [`Total2.lean`](lean/Total2.lean), [`Trip.lean`](lean/Trip.lean), [`TripD.lean`](lean/TripD.lean), [`Variation.lean`](lean/unverified/Variation.lean), [`Vary.lean`](lean/unverified/Vary.lean), [`Word.lean`](lean/Word.lean), [`attempt.lean`](lean/unverified/attempt.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`All.lean`](lean/All.lean)

**verified.**

- `OMA.R_oeis_a259899_R1.least_peak` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1.least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
  (shape : ∀ (i j : ℕ), 1 ≤ i → i < j → j < n → g (i + 1) ≤ g i → g (j + 1) ≤ g j)
  (left : ∀ (k : ℕ), k + 2 = m → g (k + 1) < g (k + 2)) (right : ∀ (k : ℕ), k + 1 = m → m < n → g (k + 2) ≤ g (k + 1)) :
  sInf {j | 1 ≤ j ∧ j ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `HeightSwitch.left` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 133 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 136 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 163 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 216 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 219 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  (HeightSwitch.P n h (t + 1) i).card = (HeightSwitch.P n h t (i - 1)).card + (HeightSwitch.P n h t (i + 1)).card
```

- `HeightSwitch.P_card` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : (HeightSwitch.P n h t i).card = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) :
  OMA.S_oeis_a259899.dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < OMA.S_oeis_a259899.dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 461 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  OMA.S_oeis_a259899.dyckHeightCount (n + 1) h * OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤
    OMA.S_oeis_a259899.dyckHeightCount n h * OMA.S_oeis_a259899.dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.dyckHeightCount m h * OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤
    OMA.S_oeis_a259899.dyckHeightCount n h * OMA.S_oeis_a259899.dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1)) :
  OMA.S_oeis_a259899.dyckHeightCount m h < OMA.S_oeis_a259899.dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.dyckHeightCount m i * OMA.S_oeis_a259899.dyckHeightCount n j ≤
    OMA.S_oeis_a259899.dyckHeightCount n i * OMA.S_oeis_a259899.dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ OMA.S_oeis_a259899.modalHeight n ∧
    OMA.S_oeis_a259899.modalHeight n ≤ n ∧
      ∀ (k : ℕ),
        1 ≤ k →
          k ≤ n →
            OMA.S_oeis_a259899.dyckHeightCount n k ≤
              OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `HeightSwitch.mode_strict` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < OMA.S_oeis_a259899.modalHeight n) :
  OMA.S_oeis_a259899.dyckHeightCount n k < OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `HeightSwitch.mode_mono` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.modalHeight n ≤ OMA.S_oeis_a259899.modalHeight m
```

- `HeightSwitch.peak` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl :
    ∀ (i : ℕ), 1 ≤ i → i < k → OMA.S_oeis_a259899.dyckHeightCount n i < OMA.S_oeis_a259899.dyckHeightCount n (i + 1))
  (hr :
    ∀ (i : ℕ), k ≤ i → i < n → OMA.S_oeis_a259899.dyckHeightCount n (i + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n i) :
  OMA.S_oeis_a259899.modalHeight n = k
```

- `HeightSwitch.win_iff` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : OMA.S_oeis_a259899.modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

782 more declarations are in [`All.lean`](lean/All.lean).

### [`Area.lean`](lean/Area.lean)

**verified (not standalone, imports `Curved.lean`).**

- `HeightSwitch.Four.integer_area` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.integer_area (s : ℝ) (L d : ℕ) :
  have a := HeightSwitch.Four.r s (L + d) + 1;
  have b := HeightSwitch.Four.r s (L + 2 * d);
  have c := HeightSwitch.Four.r s (L + 3 * d) + 1;
  ∃ z, ↑z = ↑d * (4 * b - 3 * a - c) - 2 * (↑L + ↑d) * (c - 2 * b + a)
```

- `HeightSwitch.Four.identity` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.identity (s : ℝ) (L d : ℕ) :
  ↑(HeightSwitch.Four.third L d) =
    HeightSwitch.Four.r s L - 3 * HeightSwitch.Four.r s (L + d) + 3 * HeightSwitch.Four.r s (L + 2 * d) -
      HeightSwitch.Four.r s (L + 3 * d)
```

- `HeightSwitch.Four.small_area` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.small_area {L d u a b c : ℝ} (hl : HeightSwitch.Four.huge ≤ L) (hd : 0 ≤ d) (hd' : 32 * d ≤ L ^ 2)
  (hu : L ^ 2 * u < 0.105) (hb : L ^ 2 * b < 0.105) (ha : 0 < a) (hc : 0 < c) (ht : 3 * a + c ≤ u + 3 * b) :
  |d * (4 * b - 3 * a - c) - 2 * (L + d) * (c - 2 * b + a)| < 1
```

- `HeightSwitch.Four.size` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.size {L d : ℕ} (h : 10 ^ 2048 ≤ L) (ht : L + HeightSwitch.Dual.D < L + 3 * d) :
  HeightSwitch.Four.huge ≤ ↑L ∧ HeightSwitch.Four.huge ≤ ↑d
```

### [`Ax2.lean`](lean/Ax2.lean)

**verified (not standalone, imports `Squeeze.lean`).**

No named theorems or lemmas found.

### [`AxRec.lean`](lean/AxRec.lean)

**verified (not standalone, imports `Return.lean`).**

No named theorems or lemmas found.

### [`Bands.lean`](lean/Bands.lean)

**verified (not standalone, imports `Sign.lean`).**

- `HeightSwitch.Wide.Lattice.clearRun_spec` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ}
  (ht : HeightSwitch.Wide.Lattice.clearRun A B M v d j = true) (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) :
  HeightSwitch.Wide.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Wide.Lattice.excluded` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B ^ 2 < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Wide.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Wide.Lattice.band_impossible` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Wide.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S)
  (h₂ :
    2 * ↑A ^ 2 * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S) ≤
      2 * ↑A ^ 2 * HeightSwitch.Wide.Lattice.upper p M B + ↑p * HeightSwitch.Wide.Bounds.S) :
  False
```

- `HeightSwitch.Wide.Lattice.mul_interval` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Wide.Lattice.threat_impossible` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_impossible {s q : ℝ}
  (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B) (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (he : HeightSwitch.Wide.Lattice.Threat s q L) : False
```

- `HeightSwitch.Wide.Lattice.scan_safe` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Wide.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L)
  (hr : L < HeightSwitch.Wide.Lattice.scan c A fuel) : ¬HeightSwitch.Wide.Lattice.Threat s q L
```

- `HeightSwitch.Wide.Lattice.threat_of_small` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Wide.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Wide.Lattice.block_safe` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.block_safe {i j : ℕ} (h : HeightSwitch.Wide.Lattice.Block i j) (L : ℕ) :
  HeightSwitch.Wide.Lattice.Safe L i j
```

- `HeightSwitch.Wide.Lattice.Safe.join` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.Safe.join {i j k L : ℕ} (h : HeightSwitch.Wide.Lattice.Safe L i j)
  (g : HeightSwitch.Wide.Lattice.Safe L j k) : HeightSwitch.Wide.Lattice.Safe L i k
```

- `HeightSwitch.Wide.Lattice.band0` · line 225 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band0 : HeightSwitch.Wide.Lattice.Block 0 160
```

- `HeightSwitch.Wide.Lattice.band160` · line 228 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band160 : HeightSwitch.Wide.Lattice.Block 160 320
```

- `HeightSwitch.Wide.Lattice.band320` · line 231 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band320 : HeightSwitch.Wide.Lattice.Block 320 480
```

- `HeightSwitch.Wide.Lattice.band480` · line 234 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band480 : HeightSwitch.Wide.Lattice.Block 480 640
```

- `HeightSwitch.Wide.Lattice.band640` · line 237 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band640 : HeightSwitch.Wide.Lattice.Block 640 800
```

- `HeightSwitch.Wide.Lattice.band800` · line 240 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band800 : HeightSwitch.Wide.Lattice.Block 800 960
```

- `HeightSwitch.Wide.Lattice.band960` · line 243 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band960 : HeightSwitch.Wide.Lattice.Block 960 1120
```

- `HeightSwitch.Wide.Lattice.band1120` · line 246 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1120 : HeightSwitch.Wide.Lattice.Block 1120 1280
```

- `HeightSwitch.Wide.Lattice.band1280` · line 249 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1280 : HeightSwitch.Wide.Lattice.Block 1280 1440
```

- `HeightSwitch.Wide.Lattice.band1440` · line 252 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1440 : HeightSwitch.Wide.Lattice.Block 1440 1600
```

- `HeightSwitch.Wide.Lattice.band1600` · line 255 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1600 : HeightSwitch.Wide.Lattice.Block 1600 1760
```

- `HeightSwitch.Wide.Lattice.band1760` · line 258 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1760 : HeightSwitch.Wide.Lattice.Block 1760 1921
```

- `HeightSwitch.Wide.Lattice.covered` · line 262 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.covered : 18 * (10 ^ 249) ^ 2 * 10 < HeightSwitch.Wide.Lattice.limit
```

### [`Bench.lean`](lean/unverified/Bench.lean)

**unverified (not standalone, imports `Sign.lean`) — fails.**

First error

> Unknown constant `Nat.decidableLe`

No named theorems or lemmas found.

### [`BigFinal.lean`](lean/BigFinal.lean)

**verified (not standalone, imports `DPrefix.lean`).**

- `HeightSwitch.Wide.prefix_4096` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.prefix_4096 : HeightSwitch.Repeat.RepeatsThrough (10 ^ 2048)
```

### [`Blocks.lean`](lean/Blocks.lean)

**verified (not standalone, imports `Pair.lean`).**

- `HeightSwitch.Uniform.State.near` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.near {s : ℝ} {n h : ℕ} (h₁ : HeightSwitch.Uniform.State s n h) :
  |(↑h + 2) ^ 2 - s * HeightSwitch.width n - HeightSwitch.Uniform.bias0 s| ≤ (HeightSwitch.width n)⁻¹
```

- `HeightSwitch.Uniform.State.piece_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.piece_bound {s : ℝ} {n h j r : ℕ} (h₁ : HeightSwitch.Uniform.State s n h) (hr : r ≤ j)
  (hu : HeightSwitch.Uniform.base (↑j + 1) ^ 21 ≤ HeightSwitch.width n) :
  HeightSwitch.width n * |HeightSwitch.piece s n h j r - HeightSwitch.Uniform.centerVal s (↑j + 1) ↑r| ≤
    HeightSwitch.Uniform.bound s (↑j + 1)
```

- `HeightSwitch.Uniform.small_block` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.small_block {s : ℝ} {n h j : ℕ} {M : ℝ} (h₁ : HeightSwitch.Uniform.State s n h) (hM : 0 ≤ M)
  (hu : M ≤ HeightSwitch.Uniform.base (↑j + 1) ^ 21) :
  M * |HeightSwitch.measured s n h j| ≤ (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1)
```

- `HeightSwitch.Uniform.compare_block` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.compare_block {s : ℝ} {n h N H : ℕ} (h₁ : HeightSwitch.Uniform.State s n h)
  (h₂ : HeightSwitch.Uniform.State s N H) (hn : n ≤ N) (j : ℕ) :
  HeightSwitch.width n * |HeightSwitch.measured s n h j - HeightSwitch.measured s N H j| ≤
    2 * (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1)
```

### [`Both.lean`](lean/Both.lean)

**verified (not standalone, imports `Reverse.lean`).**

- `HeightSwitch.Four.large_first` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.large_first {L d a : ℝ} (h : (10 ^ 128) ^ 16 ≤ L + d) (hl : 0 ≤ L) (_ha : 0 < a)
  (h₁ : 8e-2 < (L ^ 2 + 10) * a) (h₂ : (L + d) ^ 2 * a < 0.42) : HeightSwitch.Four.huge ≤ L
```

- `HeightSwitch.Four.lower` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.lower (L d : ℕ) (hl : 3 ≤ L) : -3 ≤ HeightSwitch.Four.third L d
```

- `HeightSwitch.Four.upper` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.upper (L d : ℕ) (hl : 3 ≤ L) : HeightSwitch.Four.third L d ≤ 4
```

### [`Boxes.lean`](lean/Boxes.lean)

**verified (not standalone, imports `Rational.lean`).**

- `HeightSwitch.RationalTest.cast_test` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cast_test (l u r v : ℚ) (m n k : ℕ) :
  HeightSwitch.RationalTest.Test l u r v m n k ↔ HeightSwitch.RationalTest.Test (↑l) (↑u) (↑r) (↑v) m n k
```

- `HeightSwitch.RationalTest.Test.correct` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.Test.correct {K l u r v : ℝ} {m n k : ℕ} (h : HeightSwitch.RationalTest.Test l u r v m n k)
  (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  l < K ^ 2 ∧ K ^ 2 < u ∧ r < HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) < v
```

- `HeightSwitch.RationalTest.b_limit` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.b_limit {z w : ℕ → ℝ} {a b : ℝ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
  (x : ℝ) (m : ℕ) :
  Tendsto (fun k => HeightSwitch.RationalTest.B x (z k) (w k) m) atTop (𝓝 (HeightSwitch.RationalTest.B x a b m))
```

- `HeightSwitch.RationalTest.c_limit` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.c_limit {z w : ℕ → ℝ} {a b : ℝ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
  (x y t : ℝ) (m : ℕ) :
  Tendsto (fun k => HeightSwitch.RationalTest.C x y t (z k) (w k) m) atTop (𝓝 (HeightSwitch.RationalTest.C x y t a b m))
```

- `HeightSwitch.RationalTest.exp_stage` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8 / 3 ≤ l) (hl' : l ≤ 11 / 4) (hu : 8 / 3 ≤ u)
  (hu' : u ≤ 11 / 4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
  (lb : HeightSwitch.RationalTest.B l (rexp (-l)) (rexp (-l)) m + HeightSwitch.RationalTest.errorAt ℝ m < 0)
  (ub : HeightSwitch.RationalTest.errorAt ℝ m < HeightSwitch.RationalTest.B u (rexp (-u)) (rexp (-u)) m)
  (lc : HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C l u r (rexp (-u)) (rexp (-l)) n)
  (uc : HeightSwitch.RationalTest.C u l v (rexp (-l)) (rexp (-u)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0) :
  ∃ k, HeightSwitch.RationalTest.Test l u r v m n k
```

- `HeightSwitch.RationalTest.base_stage` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.base_stage {l u : ℝ} (hl : 8 / 3 ≤ l) (hl' : l ≤ 11 / 4) (hu : 8 / 3 ≤ u) (hu' : u ≤ 11 / 4)
  (h₁ : HeightSwitch.RationalTest.base l < 0) (h₂ : 0 < HeightSwitch.RationalTest.base u) :
  ∃ m,
    HeightSwitch.RationalTest.B l (rexp (-l)) (rexp (-l)) m + HeightSwitch.RationalTest.errorAt ℝ m < 0 ∧
      HeightSwitch.RationalTest.errorAt ℝ m < HeightSwitch.RationalTest.B u (rexp (-u)) (rexp (-u)) m
```

- `HeightSwitch.RationalTest.nearby_rat` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
  (h : ∀ᶠ (y : ℝ × ℝ) in 𝓝 (x, x), P y) : ∃ l u, a < ↑l ∧ ↑l < x ∧ x < ↑u ∧ ↑u < b ∧ P (↑l, ↑u)
```

- `HeightSwitch.RationalTest.open_shift` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.open_shift {x r v : ℝ} {n : ℕ}
  (h₁ : HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C x x r (rexp (-x)) (rexp (-x)) n)
  (h₂ : HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0) :
  ∀ᶠ (y : ℝ × ℝ) in 𝓝 (x, x),
    HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C y.1 y.2 r (rexp (-y.2)) (rexp (-y.1)) n ∧
      HeightSwitch.RationalTest.C y.2 y.1 v (rexp (-y.1)) (rexp (-y.2)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0
```

- `HeightSwitch.RationalTest.shift_stage` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.shift_stage {x r v : ℝ} (hl : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (hr : 3 ≤ r)
  (hr' : r < HeightSwitch.shiftQ x) (hv : HeightSwitch.shiftQ x < v) (hv' : v ≤ 4) :
  ∃ n,
    HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C x x r (rexp (-x)) (rexp (-x)) n ∧
      HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0
```

- `HeightSwitch.RationalTest.arbitrary_precision` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.arbitrary_precision {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (he : 0 < ε) :
  ∃ l u r v m n k,
    HeightSwitch.RationalTest.Test l u r v m n k ∧
      K ^ 2 - ε < ↑l ∧ ↑u < K ^ 2 + ε ∧ HeightSwitch.shiftQ (K ^ 2) - ε < ↑r ∧ ↑v < HeightSwitch.shiftQ (K ^ 2) + ε
```

### [`Bridge.lean`](lean/Bridge.lean)

**verified (not standalone, imports `Old.lean`, `Spectrum.lean`).**

- `HeightSwitch.Local.comparison` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Local.comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
  2 * HeightSwitch.Local.F n (k + 1) < HeightSwitch.Local.F n k + HeightSwitch.Local.F n (k + 2) ↔
    dyckHeightCount n (k + 1) < dyckHeightCount n (k + 2)
```

- `HeightSwitch.Local.pass_iff` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Local.pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) : HeightSwitch.Local.Pass n v ↔ ↑(modalHeight n) = v
```

- `HeightSwitch.Local.h3_iff_law` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Local.h3_iff_law : H3 ↔ HeightSwitch.Law
```

- `HeightSwitch.Local.exact_gap` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Local.exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Local.prefix200` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Local.prefix200 :
  ∃ K q,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧ ∀ (n : ℕ), 1 ≤ n → n ≤ 10 ^ 200 → HeightSwitch.Local.Pass n ⌊√(K ^ 2 * ↑n + q) - 1⌋
```

- `HeightSwitch.Local.left_always` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Local.left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n) :
  ∃ m, 1 ≤ m ∧ m ≤ n ∧ ↑m = HeightSwitch.guess (K ^ 2) n ∧ HeightSwitch.Local.Left n m
```

### [`CheckRat.lean`](lean/CheckRat.lean)

**verified (not standalone, imports `Counter.lean`).**

No named theorems or lemmas found.

### [`CheckSplit.lean`](lean/CheckSplit.lean)

**verified (not standalone, imports `Sign.lean`).**

- `HeightSwitch.Wide.Lattice.clearRun_spec` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ}
  (ht : HeightSwitch.Wide.Lattice.clearRun A B M v d j = true) (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) :
  HeightSwitch.Wide.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Wide.Lattice.excluded` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B ^ 2 < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Wide.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Wide.Lattice.band_impossible` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Wide.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S)
  (h₂ :
    2 * ↑A ^ 2 * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S) ≤
      2 * ↑A ^ 2 * HeightSwitch.Wide.Lattice.upper p M B + ↑p * HeightSwitch.Wide.Bounds.S) :
  False
```

- `HeightSwitch.Wide.Lattice.mul_interval` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Wide.Lattice.threat_impossible` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_impossible {s q : ℝ}
  (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B) (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (he : HeightSwitch.Wide.Lattice.Threat s q L) : False
```

- `HeightSwitch.Wide.Lattice.scan_safe` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Wide.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L)
  (hr : L < HeightSwitch.Wide.Lattice.scan c A fuel) : ¬HeightSwitch.Wide.Lattice.Threat s q L
```

- `HeightSwitch.Wide.Lattice.threat_of_small` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Wide.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Wide.Lattice.block_safe` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.block_safe {i j : ℕ} (h : HeightSwitch.Wide.Lattice.Block i j) (L : ℕ) :
  HeightSwitch.Wide.Lattice.Safe L i j
```

- `HeightSwitch.Wide.Lattice.Safe.join` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.Safe.join {i j k L : ℕ} (h : HeightSwitch.Wide.Lattice.Safe L i j)
  (g : HeightSwitch.Wide.Lattice.Safe L j k) : HeightSwitch.Wide.Lattice.Safe L i k
```

- `HeightSwitch.Wide.Lattice.grid_prefix` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.grid_prefix (band0 : HeightSwitch.Wide.Lattice.Block 0 160)
  (band160 : HeightSwitch.Wide.Lattice.Block 160 320) (band320 : HeightSwitch.Wide.Lattice.Block 320 480)
  (band480 : HeightSwitch.Wide.Lattice.Block 480 640) (band640 : HeightSwitch.Wide.Lattice.Block 640 800)
  (band800 : HeightSwitch.Wide.Lattice.Block 800 960) (band960 : HeightSwitch.Wide.Lattice.Block 960 1120)
  (band1120 : HeightSwitch.Wide.Lattice.Block 1120 1280) (band1280 : HeightSwitch.Wide.Lattice.Block 1280 1440)
  (band1440 : HeightSwitch.Wide.Lattice.Block 1440 1600) (band1600 : HeightSwitch.Wide.Lattice.Block 1600 1760)
  (band1760 : HeightSwitch.Wide.Lattice.Block 1760 1921) {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (h : ℕ) (hh : 100 < h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Wide.Lattice.known_prefix` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.known_prefix (band0 : HeightSwitch.Wide.Lattice.Block 0 160)
  (band160 : HeightSwitch.Wide.Lattice.Block 160 320) (band320 : HeightSwitch.Wide.Lattice.Block 320 480)
  (band480 : HeightSwitch.Wide.Lattice.Block 480 640) (band640 : HeightSwitch.Wide.Lattice.Block 640 800)
  (band800 : HeightSwitch.Wide.Lattice.Block 800 960) (band960 : HeightSwitch.Wide.Lattice.Block 960 1120)
  (band1120 : HeightSwitch.Wide.Lattice.Block 1120 1280) (band1280 : HeightSwitch.Wide.Lattice.Block 1280 1440)
  (band1440 : HeightSwitch.Wide.Lattice.Block 1440 1600) (band1600 : HeightSwitch.Wide.Lattice.Block 1600 1760)
  (band1760 : HeightSwitch.Wide.Lattice.Block 1760 1921) {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  {h : ℕ} (hh : 1 ≤ h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Wide.Lattice.long_prefix` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.long_prefix (band0 : HeightSwitch.Wide.Lattice.Block 0 160)
  (band160 : HeightSwitch.Wide.Lattice.Block 160 320) (band320 : HeightSwitch.Wide.Lattice.Block 320 480)
  (band480 : HeightSwitch.Wide.Lattice.Block 480 640) (band640 : HeightSwitch.Wide.Lattice.Block 640 800)
  (band800 : HeightSwitch.Wide.Lattice.Block 800 960) (band960 : HeightSwitch.Wide.Lattice.Block 960 1120)
  (band1120 : HeightSwitch.Wide.Lattice.Block 1120 1280) (band1280 : HeightSwitch.Wide.Lattice.Block 1280 1440)
  (band1440 : HeightSwitch.Wide.Lattice.Block 1440 1600) (band1600 : HeightSwitch.Wide.Lattice.Block 1600 1760)
  (band1760 : HeightSwitch.Wide.Lattice.Block 1760 1921) {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (n : ℕ) (hn : 1 ≤ n) (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Wide.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Wide.Lattice.certified_1000` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.certified_1000 (band0 : HeightSwitch.Wide.Lattice.Block 0 160)
  (band160 : HeightSwitch.Wide.Lattice.Block 160 320) (band320 : HeightSwitch.Wide.Lattice.Block 320 480)
  (band480 : HeightSwitch.Wide.Lattice.Block 480 640) (band640 : HeightSwitch.Wide.Lattice.Block 640 800)
  (band800 : HeightSwitch.Wide.Lattice.Block 800 960) (band960 : HeightSwitch.Wide.Lattice.Block 960 1120)
  (band1120 : HeightSwitch.Wide.Lattice.Block 1120 1280) (band1280 : HeightSwitch.Wide.Lattice.Block 1280 1440)
  (band1440 : HeightSwitch.Wide.Lattice.Block 1440 1600) (band1600 : HeightSwitch.Wide.Lattice.Block 1600 1760)
  (band1760 : HeightSwitch.Wide.Lattice.Block 1760 1921)
  (covered : 18 * (10 ^ 249) ^ 2 * 10 < HeightSwitch.Wide.Lattice.limit) {K : ℝ} (hk : 0 < K)
  (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10 ^ 200) ^ 5) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified (not standalone, imports `Gaps.lean`) — fails.**

First error

> Unknown identifier `HeightSwitch.Treshold.edge_bounds`

No named theorems or lemmas found.

### [`Chk.lean`](lean/unverified/Chk.lean)

**unverified (not standalone, imports `Extent.lean`) — fails.**

First error

> Unknown constant `Rat.den_div_dvd`

No named theorems or lemmas found.

### [`Chords.lean`](lean/Chords.lean)

**verified (not standalone, imports `Counter.lean`).**

- `HeightSwitch.Chords.low_cast` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_cast (n : ℕ) : ↑(HeightSwitch.Chords.low n) = (↑(modalHeight n) + 1) ^ 2
```

- `HeightSwitch.Chords.high_cast` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.high_cast (n : ℕ) : ↑(HeightSwitch.Chords.high n) = (↑(modalHeight n) + 2) ^ 2
```

- `HeightSwitch.Chords.chord_cast` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.chord_cast (i j : ℕ) :
  ↑(HeightSwitch.Chords.chord i j) = (↑(HeightSwitch.Chords.high j) - ↑(HeightSwitch.Chords.low i)) / (↑j - ↑i)
```

- `HeightSwitch.Chords.square_between` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.square_between {n L : ℕ} (h : ↑(HeightSwitch.Chords.low n) < ↑L ^ 2) :
  ↑(HeightSwitch.Chords.high n) ≤ ↑L ^ 2
```

- `HeightSwitch.Chords.low_eq` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_eq {K : ℝ} (n : ℕ) :
  ↑(HeightSwitch.Chords.low n) - K ^ 2 * ↑n - HeightSwitch.shiftQ (K ^ 2) = HeightSwitch.Gaps.R (K ^ 2) n
```

- `HeightSwitch.Chords.high_gt` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.high_gt {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) < ↑(HeightSwitch.Chords.high n)
```

- `HeightSwitch.Chords.low_test` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n ↔
    ↑(HeightSwitch.Chords.low n) ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)
```

- `HeightSwitch.Chords.low_error` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  ↑n * (↑(HeightSwitch.Chords.low n) - K ^ 2 * ↑n - HeightSwitch.shiftQ (K ^ 2)) < 0.105
```

- `HeightSwitch.Chords.replicate` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.replicate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i : ℕ} (hi : 1 ≤ i)
  (he : K ^ 2 * ↑i + HeightSwitch.shiftQ (K ^ 2) < ↑(HeightSwitch.Chords.low i)) :
  ∃ j, i < j ∧ ↑(HeightSwitch.Chords.chord i j) ≤ K ^ 2
```

- `HeightSwitch.Chords.strict_chords` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.strict_chords {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔ ∀ (i j : ℕ), 1 ≤ i → i < j → K ^ 2 < ↑(HeightSwitch.Chords.chord i j)
```

- `HeightSwitch.Chords.high_near` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.high_near {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (N : ℕ) :
  ∃ j, N + 1 < j ∧ ↑(HeightSwitch.Chords.high j) ≤ K ^ 2 * ↑j + 10
```

- `HeightSwitch.Chords.anchored_gt` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.anchored_gt {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {j : ℕ} (hj : 1 < j) :
  K ^ 2 < ↑(HeightSwitch.Chords.chord 1 j)
```

- `HeightSwitch.Chords.anchored_lt` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.anchored_lt {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {x : ℚ}
  (hx : K ^ 2 < ↑x) : ∃ j, 1 < j ∧ HeightSwitch.Chords.chord 1 j < x
```

- `HeightSwitch.Chords.anchor_criterion` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.anchor_criterion : H3 ↔ HeightSwitch.Chords.Anchor
```

- `HeightSwitch.Chords.bounded_pairs` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.bounded_pairs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {x : ℚ}
  (hx : ↑x < K ^ 2) : ∃ N, ∀ (i j : ℕ), 1 ≤ i → i < j → HeightSwitch.Chords.chord i j ≤ x → i < N ∧ j < N
```

- `HeightSwitch.Chords.no_minimum` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.no_minimum : H3 ↔ HeightSwitch.Chords.Improve
```

### [`Combined.lean`](lean/Combined.lean)

**verified.**

- `OMA.R_oeis_a259899_R1.least_peak` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1.least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
  (shape : ∀ (i j : ℕ), 1 ≤ i → i < j → j < n → g (i + 1) ≤ g i → g (j + 1) ≤ g j)
  (left : ∀ (k : ℕ), k + 2 = m → g (k + 1) < g (k + 2)) (right : ∀ (k : ℕ), k + 1 = m → m < n → g (k + 2) ≤ g (k + 1)) :
  sInf {j | 1 ≤ j ∧ j ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `HeightSwitch.left` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 133 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 136 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 163 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 216 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 219 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  (HeightSwitch.P n h (t + 1) i).card = (HeightSwitch.P n h t (i - 1)).card + (HeightSwitch.P n h t (i + 1)).card
```

- `HeightSwitch.P_card` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : (HeightSwitch.P n h t i).card = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) :
  OMA.S_oeis_a259899.dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < OMA.S_oeis_a259899.dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 461 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  OMA.S_oeis_a259899.dyckHeightCount (n + 1) h * OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤
    OMA.S_oeis_a259899.dyckHeightCount n h * OMA.S_oeis_a259899.dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.dyckHeightCount m h * OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤
    OMA.S_oeis_a259899.dyckHeightCount n h * OMA.S_oeis_a259899.dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1)) :
  OMA.S_oeis_a259899.dyckHeightCount m h < OMA.S_oeis_a259899.dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.dyckHeightCount m i * OMA.S_oeis_a259899.dyckHeightCount n j ≤
    OMA.S_oeis_a259899.dyckHeightCount n i * OMA.S_oeis_a259899.dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ OMA.S_oeis_a259899.modalHeight n ∧
    OMA.S_oeis_a259899.modalHeight n ≤ n ∧
      ∀ (k : ℕ),
        1 ≤ k →
          k ≤ n →
            OMA.S_oeis_a259899.dyckHeightCount n k ≤
              OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `HeightSwitch.mode_strict` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < OMA.S_oeis_a259899.modalHeight n) :
  OMA.S_oeis_a259899.dyckHeightCount n k < OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `HeightSwitch.mode_mono` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.modalHeight n ≤ OMA.S_oeis_a259899.modalHeight m
```

- `HeightSwitch.peak` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl :
    ∀ (i : ℕ), 1 ≤ i → i < k → OMA.S_oeis_a259899.dyckHeightCount n i < OMA.S_oeis_a259899.dyckHeightCount n (i + 1))
  (hr :
    ∀ (i : ℕ), k ≤ i → i < n → OMA.S_oeis_a259899.dyckHeightCount n (i + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n i) :
  OMA.S_oeis_a259899.modalHeight n = k
```

- `HeightSwitch.win_iff` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : OMA.S_oeis_a259899.modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

737 more declarations are in [`Combined.lean`](lean/Combined.lean).

### [`Common.lean`](lean/Common.lean)

**verified (not standalone, imports `Screen.lean`).**

- `HeightSwitch.Uniform.big` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.big : 10 ^ 7 < HeightSwitch.Uniform.C
```

- `HeightSwitch.Uniform.cpos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.cpos : 0 < HeightSwitch.Uniform.C
```

- `HeightSwitch.Uniform.frac_pos` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.frac_pos (n : ℕ) : 0 < HeightSwitch.Uniform.C / HeightSwitch.width n
```

- `HeightSwitch.Uniform.small_frac` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.small_frac {n : ℕ} (hn : n < 10 ^ 6) : 1 ≤ HeightSwitch.Uniform.C / HeightSwitch.width n
```

- `HeightSwitch.Uniform.down_eq` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.downR s n = HeightSwitch.residual s n (modalHeight n - 1)
```

- `HeightSwitch.Uniform.spread` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.spread {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j a b : ℕ}
  (h₁ : HeightSwitch.Uniform.State (K ^ 2) i a) (h₂ : HeightSwitch.Uniform.State (K ^ 2) j b) :
  HeightSwitch.adjustment (K ^ 2) j b - HeightSwitch.adjustment (K ^ 2) i a ≤
    HeightSwitch.Uniform.C / HeightSwitch.width i + HeightSwitch.Uniform.C / HeightSwitch.width j
```

- `HeightSwitch.Uniform.overlap` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.overlap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) :
  HeightSwitch.width i * HeightSwitch.Uniform.downR (K ^ 2) i - HeightSwitch.Uniform.C / HeightSwitch.width i ≤
    HeightSwitch.width j * HeightSwitch.Uniform.up (K ^ 2) j + HeightSwitch.Uniform.C / HeightSwitch.width j
```

- `HeightSwitch.Uniform.common` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.common {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ c, HeightSwitch.Uniform.Common (K ^ 2) c
```

### [`Counter.lean`](lean/Counter.lean)

**verified (not standalone, imports `Boxes.lean`).**

- `HeightSwitch.RationalTest.cutQ_real` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cutQ_real (i : ℤ) : ↑(HeightSwitch.RationalTest.cutQ i) = HeightSwitch.Threshold.cutoff i
```

- `HeightSwitch.RationalTest.from_residual` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.from_residual {K : ℝ} (hk : 0 < K) {h n : ℕ}
  (h₀ : K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) < (↑h + 2) ^ 2)
  (h₁ : (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * HeightSwitch.Threshold.cutoff 2) :
  n = HeightSwitch.previous (K ^ 2) h
```

- `HeightSwitch.RationalTest.grid_cross` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  (hh : 2 ≤ h) (hn : n = HeightSwitch.previous (K ^ 2) h) (c : ℝ) :
  (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * c ↔ HeightSwitch.grid (K ^ 2) h < c
```

- `HeightSwitch.RationalTest.transfer_upper` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.transfer_upper {K l r t : ℝ} (hl : l ≤ K ^ 2) (hr : r ≤ HeightSwitch.shiftQ (K ^ 2))
  (ht : 0 ≤ t) {h n : ℕ} (hu : (↑h + 2) ^ 2 * ((↑h + 2) ^ 2 - l * ↑n - r) < l * t) :
  (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * t
```

- `HeightSwitch.RationalTest.excludes` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  {l u r v : ℚ} {a b k : ℕ} (hf : HeightSwitch.RationalTest.forbidden h n l u r v a b k) : ¬H3
```

- `HeightSwitch.RationalTest.perturb` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.perturb {s q t N X : ℝ} (h₀ : s * N + q < X) (h₁ : X * (X - s * N - q) < s * t) :
  ∃ ε, 0 < ε ∧ (s + ε) * N + (q + ε) < X ∧ X * (X - (s - ε) * N - (q - ε)) < (s - ε) * t
```

- `HeightSwitch.RationalTest.rational_bounds` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  {i : ℤ} (hi : 0 ≤ HeightSwitch.Threshold.cutoff i) (h₀ : K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) < (↑h + 2) ^ 2)
  (h₁ : (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * HeightSwitch.Threshold.cutoff i) :
  ∃ l u r v a b k,
    HeightSwitch.RationalTest.Test l u r v a b k ∧
      u * ↑n + v < (↑h + 2) ^ 2 ∧ (↑h + 2) ^ 2 * ((↑h + 2) ^ 2 - l * ↑n - r) < l * HeightSwitch.RationalTest.cutQ i
```

- `HeightSwitch.RationalTest.height_min` · line 125 · verified · axioms `propext`

```lean
HeightSwitch.RationalTest.height_min {h : ℕ} (hh : 18 * 10 ^ 499 < h + 2) : 18 * 10 ^ 99 < h + 2
```

- `HeightSwitch.RationalTest.enough` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.RationalTest.NoCounter) {h : ℕ} (hh : 18 * 10 ^ 499 < h + 2) : HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.RationalTest.exact_certificate` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.exact_certificate : H3 ↔ HeightSwitch.RationalTest.NoCounter
```

### [`Cross.lean`](lean/Cross.lean)

**verified (not standalone, imports `ThirdD.lean`).**

- `HeightSwitch.Four.first_pos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.first_pos {J : ℕ} (h : 3 ≤ J) : 2 ≤ HeightSwitch.Dilation.first J
```

- `HeightSwitch.Four.win_mode` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.win_mode {J : ℕ} (h : 3 ≤ J) :
  J ≤ modalHeight (HeightSwitch.Dilation.first J) + 1 ∧ modalHeight (HeightSwitch.Dilation.first J - 1) + 2 ≤ J
```

- `HeightSwitch.Four.ends` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.ends {s : ℝ} (hs : 0 < s) {J : ℕ} (h : 3 ≤ J) :
  s * HeightSwitch.Four.r s J ≤ HeightSwitch.Uniform.downR s (HeightSwitch.Dilation.first J) ∧
    HeightSwitch.Uniform.up s (HeightSwitch.Dilation.first J - 1) ≤ s * (HeightSwitch.Four.r s J + 1)
```

- `HeightSwitch.Four.forward_order` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.forward_order {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L J : ℕ} (hl : 3 ≤ L)
  (hj : 3 ≤ J) (he : HeightSwitch.Four.r (K ^ 2) J + 1 ≤ HeightSwitch.Four.r (K ^ 2) L) :
  10 ^ 2048 ≤ L ∧ L + HeightSwitch.Dual.D < J
```

### [`Curved.lean`](lean/Curved.lean)

**verified (not standalone, imports `SwitchErr.lean`).**

- `HeightSwitch.Four.convex` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.convex {A B D x y z c e : ℝ} (ha : 0 < A) (hb : A < B) (hd : B < D) (hx : c - e ≤ A * x)
  (hy : B * y ≤ c + e) (hz : c - e ≤ D * z) (he : (D - A) * y = (D - B) * x + (B - A) * z) :
  (c - e) * ((B - A) * (D - B)) ≤ 2 * e * (A * D)
```

- `HeightSwitch.Four.huge_pos` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.huge_pos : 0 < HeightSwitch.Four.huge
```

- `HeightSwitch.Four.strong` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.strong {L d : ℝ} (hl : HeightSwitch.Four.huge ≤ L) (hd : HeightSwitch.Four.huge ≤ d) :
  HeightSwitch.Four.eps L < 1e-2 ∧ 18 * HeightSwitch.Four.eps L * (L + d) ^ 2 < 7e-2 * d ^ 2
```

- `HeightSwitch.Four.curved` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.curved {L d c x y z : ℝ} (hl : HeightSwitch.Four.huge ≤ L) (hd : HeightSwitch.Four.huge ≤ d)
  (hc : 8e-2 ≤ c) (hx : c - HeightSwitch.Four.eps L ≤ (L + d) ^ 2 * x)
  (hy : (L + 2 * d) ^ 2 * y ≤ c + HeightSwitch.Four.eps L) (hz : c - HeightSwitch.Four.eps L ≤ (L + 3 * d) ^ 2 * z) :
  d * (4 * y - 3 * x - z) - 2 * (L + d) * (z - 2 * y + x) ≠ 0
```

### [`DB.lean`](lean/unverified/DB.lean)

**unverified (not standalone, imports `DG.lean`) — fails.**

First error

> Tactic `decide` proved that the proposition
>   (limit - 1) ^ 2 < start 8022
> is false

- `band0` · line 10 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 300
```

- `band300` · line 13 · unverified · axioms unavailable

```lean
lemma band300 : Block 300 600
```

- `band600` · line 16 · unverified · axioms unavailable

```lean
lemma band600 : Block 600 900
```

- `band900` · line 19 · unverified · axioms unavailable

```lean
lemma band900 : Block 900 1200
```

- `band1200` · line 22 · unverified · axioms unavailable

```lean
lemma band1200 : Block 1200 1500
```

- `band1500` · line 25 · unverified · axioms unavailable

```lean
lemma band1500 : Block 1500 1800
```

- `band1800` · line 28 · unverified · axioms unavailable

```lean
lemma band1800 : Block 1800 2100
```

- `band2100` · line 31 · unverified · axioms unavailable

```lean
lemma band2100 : Block 2100 2400
```

- `band2400` · line 34 · unverified · axioms unavailable

```lean
lemma band2400 : Block 2400 2700
```

- `band2700` · line 37 · unverified · axioms unavailable

```lean
lemma band2700 : Block 2700 3000
```

- `band3000` · line 40 · unverified · axioms unavailable

```lean
lemma band3000 : Block 3000 3300
```

- `band3300` · line 43 · unverified · axioms unavailable

```lean
lemma band3300 : Block 3300 3600
```

- `band3600` · line 46 · unverified · axioms unavailable

```lean
lemma band3600 : Block 3600 3900
```

- `band3900` · line 49 · unverified · axioms unavailable

```lean
lemma band3900 : Block 3900 4200
```

- `band4200` · line 52 · unverified · axioms unavailable

```lean
lemma band4200 : Block 4200 4500
```

- `band4500` · line 55 · unverified · axioms unavailable

```lean
lemma band4500 : Block 4500 4800
```

- `band4800` · line 58 · unverified · axioms unavailable

```lean
lemma band4800 : Block 4800 5100
```

- `band5100` · line 61 · unverified · axioms unavailable

```lean
lemma band5100 : Block 5100 5400
```

- `band5400` · line 64 · unverified · axioms unavailable

```lean
lemma band5400 : Block 5400 5700
```

- `band5700` · line 67 · unverified · axioms unavailable

```lean
lemma band5700 : Block 5700 6000
```

- `band6000` · line 70 · unverified · axioms unavailable

```lean
lemma band6000 : Block 6000 6300
```

- `band6300` · line 73 · unverified · axioms unavailable

```lean
lemma band6300 : Block 6300 6600
```

- `band6600` · line 76 · unverified · axioms unavailable

```lean
lemma band6600 : Block 6600 6900
```

- `band6900` · line 79 · unverified · axioms unavailable

```lean
lemma band6900 : Block 6900 7200
```

- `band7200` · line 82 · unverified · axioms unavailable

```lean
lemma band7200 : Block 7200 7500
```

- `band7500` · line 85 · unverified · axioms unavailable

```lean
lemma band7500 : Block 7500 7800
```

- `band7800` · line 88 · unverified · axioms unavailable

```lean
lemma band7800 : Block 7800 8022
```

- `cover_end` · line 91 · unverified · axioms unavailable

```lean
lemma cover_end : (limit-1)^2 < start 8022
```

### [`DBT.lean`](lean/DBT.lean)

**verified (not standalone, imports `DGT.lean`).**

- `HeightSwitch.Wide.Lattice.band0` · line 10 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band0 : HeightSwitch.Wide.Lattice.Block 0 300
```

- `HeightSwitch.Wide.Lattice.band300` · line 13 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band300 : HeightSwitch.Wide.Lattice.Block 300 600
```

- `HeightSwitch.Wide.Lattice.band600` · line 16 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band600 : HeightSwitch.Wide.Lattice.Block 600 900
```

- `HeightSwitch.Wide.Lattice.band900` · line 19 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band900 : HeightSwitch.Wide.Lattice.Block 900 1200
```

- `HeightSwitch.Wide.Lattice.band1200` · line 22 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1200 : HeightSwitch.Wide.Lattice.Block 1200 1500
```

- `HeightSwitch.Wide.Lattice.band1500` · line 25 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1500 : HeightSwitch.Wide.Lattice.Block 1500 1800
```

- `HeightSwitch.Wide.Lattice.band1800` · line 28 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1800 : HeightSwitch.Wide.Lattice.Block 1800 2100
```

- `HeightSwitch.Wide.Lattice.band2100` · line 31 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band2100 : HeightSwitch.Wide.Lattice.Block 2100 2400
```

- `HeightSwitch.Wide.Lattice.band2400` · line 34 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band2400 : HeightSwitch.Wide.Lattice.Block 2400 2700
```

- `HeightSwitch.Wide.Lattice.band2700` · line 37 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band2700 : HeightSwitch.Wide.Lattice.Block 2700 3000
```

- `HeightSwitch.Wide.Lattice.band3000` · line 40 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band3000 : HeightSwitch.Wide.Lattice.Block 3000 3300
```

- `HeightSwitch.Wide.Lattice.band3300` · line 43 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band3300 : HeightSwitch.Wide.Lattice.Block 3300 3600
```

- `HeightSwitch.Wide.Lattice.band3600` · line 46 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band3600 : HeightSwitch.Wide.Lattice.Block 3600 3900
```

- `HeightSwitch.Wide.Lattice.band3900` · line 49 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band3900 : HeightSwitch.Wide.Lattice.Block 3900 4200
```

- `HeightSwitch.Wide.Lattice.band4200` · line 52 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band4200 : HeightSwitch.Wide.Lattice.Block 4200 4500
```

- `HeightSwitch.Wide.Lattice.band4500` · line 55 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band4500 : HeightSwitch.Wide.Lattice.Block 4500 4800
```

- `HeightSwitch.Wide.Lattice.band4800` · line 58 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band4800 : HeightSwitch.Wide.Lattice.Block 4800 5100
```

- `HeightSwitch.Wide.Lattice.band5100` · line 61 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band5100 : HeightSwitch.Wide.Lattice.Block 5100 5400
```

- `HeightSwitch.Wide.Lattice.band5400` · line 64 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band5400 : HeightSwitch.Wide.Lattice.Block 5400 5700
```

- `HeightSwitch.Wide.Lattice.band5700` · line 67 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band5700 : HeightSwitch.Wide.Lattice.Block 5700 6000
```

- `HeightSwitch.Wide.Lattice.band6000` · line 70 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band6000 : HeightSwitch.Wide.Lattice.Block 6000 6300
```

- `HeightSwitch.Wide.Lattice.band6300` · line 73 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band6300 : HeightSwitch.Wide.Lattice.Block 6300 6600
```

- `HeightSwitch.Wide.Lattice.band6600` · line 76 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band6600 : HeightSwitch.Wide.Lattice.Block 6600 6900
```

- `HeightSwitch.Wide.Lattice.band6900` · line 79 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band6900 : HeightSwitch.Wide.Lattice.Block 6900 7200
```

- `HeightSwitch.Wide.Lattice.band7200` · line 82 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band7200 : HeightSwitch.Wide.Lattice.Block 7200 7500
```

- `HeightSwitch.Wide.Lattice.band7500` · line 85 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band7500 : HeightSwitch.Wide.Lattice.Block 7500 7800
```

- `HeightSwitch.Wide.Lattice.band7800` · line 88 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band7800 : HeightSwitch.Wide.Lattice.Block 7800 8023
```

- `HeightSwitch.Wide.Lattice.cover_end` · line 91 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.cover_end : (HeightSwitch.Wide.Lattice.limit - 1) ^ 2 < HeightSwitch.Wide.Lattice.start 8023
```

### [`DBlocks.lean`](lean/DBlocks.lean)

**verified (not standalone, imports `DPair.lean`).**

- `HeightSwitch.Uniform.State.near` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.near {s : ℝ} {n h : ℕ} (h₁ : HeightSwitch.Uniform.State s n h) :
  |(↑h + 2) ^ 2 - s * HeightSwitch.width n - HeightSwitch.Uniform.bias0 s| ≤ (HeightSwitch.width n)⁻¹
```

- `HeightSwitch.Uniform.State.piece_bound` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.piece_bound {s : ℝ} {n h j r : ℕ} (h₁ : HeightSwitch.Uniform.State s n h) (hr : r ≤ j)
  (hu : HeightSwitch.Uniform.base (↑j + 1) ^ 21 ≤ HeightSwitch.width n) :
  HeightSwitch.width n * |HeightSwitch.piece s n h j r - HeightSwitch.Uniform.centerVal s (↑j + 1) ↑r| ≤
    HeightSwitch.Uniform.bound s (↑j + 1)
```

- `HeightSwitch.Uniform.small_block` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.small_block {s : ℝ} {n h j : ℕ} {M : ℝ} (h₁ : HeightSwitch.Uniform.State s n h) (hM : 0 ≤ M)
  (hu : M ≤ HeightSwitch.Uniform.base (↑j + 1) ^ 21) :
  M * |HeightSwitch.measured s n h j| ≤ (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1)
```

- `HeightSwitch.Uniform.compare_block` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.compare_block {s : ℝ} {n h N H : ℕ} (h₁ : HeightSwitch.Uniform.State s n h)
  (h₂ : HeightSwitch.Uniform.State s N H) (hn : n ≤ N) (j : ℕ) :
  HeightSwitch.width n * |HeightSwitch.measured s n h j - HeightSwitch.measured s N H j| ≤
    2 * (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1)
```

### [`DBoxes.lean`](lean/DBoxes.lean)

**verified (not standalone, imports `DRational.lean`).**

- `HeightSwitch.RationalTest.cast_test` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cast_test (l u r v : ℚ) (m n k : ℕ) :
  HeightSwitch.RationalTest.Test l u r v m n k ↔ HeightSwitch.RationalTest.Test (↑l) (↑u) (↑r) (↑v) m n k
```

- `HeightSwitch.RationalTest.Test.correct` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.Test.correct {K l u r v : ℝ} {m n k : ℕ} (h : HeightSwitch.RationalTest.Test l u r v m n k)
  (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  l < K ^ 2 ∧ K ^ 2 < u ∧ r < HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) < v
```

- `HeightSwitch.RationalTest.b_limit` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.b_limit {z w : ℕ → ℝ} {a b : ℝ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
  (x : ℝ) (m : ℕ) :
  Tendsto (fun k => HeightSwitch.RationalTest.B x (z k) (w k) m) atTop (𝓝 (HeightSwitch.RationalTest.B x a b m))
```

- `HeightSwitch.RationalTest.c_limit` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.c_limit {z w : ℕ → ℝ} {a b : ℝ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
  (x y t : ℝ) (m : ℕ) :
  Tendsto (fun k => HeightSwitch.RationalTest.C x y t (z k) (w k) m) atTop (𝓝 (HeightSwitch.RationalTest.C x y t a b m))
```

- `HeightSwitch.RationalTest.exp_stage` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8 / 3 ≤ l) (hl' : l ≤ 11 / 4) (hu : 8 / 3 ≤ u)
  (hu' : u ≤ 11 / 4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
  (lb : HeightSwitch.RationalTest.B l (rexp (-l)) (rexp (-l)) m + HeightSwitch.RationalTest.errorAt ℝ m < 0)
  (ub : HeightSwitch.RationalTest.errorAt ℝ m < HeightSwitch.RationalTest.B u (rexp (-u)) (rexp (-u)) m)
  (lc : HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C l u r (rexp (-u)) (rexp (-l)) n)
  (uc : HeightSwitch.RationalTest.C u l v (rexp (-l)) (rexp (-u)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0) :
  ∃ k, HeightSwitch.RationalTest.Test l u r v m n k
```

- `HeightSwitch.RationalTest.base_stage` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.base_stage {l u : ℝ} (hl : 8 / 3 ≤ l) (hl' : l ≤ 11 / 4) (hu : 8 / 3 ≤ u) (hu' : u ≤ 11 / 4)
  (h₁ : HeightSwitch.RationalTest.base l < 0) (h₂ : 0 < HeightSwitch.RationalTest.base u) :
  ∃ m,
    HeightSwitch.RationalTest.B l (rexp (-l)) (rexp (-l)) m + HeightSwitch.RationalTest.errorAt ℝ m < 0 ∧
      HeightSwitch.RationalTest.errorAt ℝ m < HeightSwitch.RationalTest.B u (rexp (-u)) (rexp (-u)) m
```

- `HeightSwitch.RationalTest.nearby_rat` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
  (h : ∀ᶠ (y : ℝ × ℝ) in 𝓝 (x, x), P y) : ∃ l u, a < ↑l ∧ ↑l < x ∧ x < ↑u ∧ ↑u < b ∧ P (↑l, ↑u)
```

- `HeightSwitch.RationalTest.open_shift` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.open_shift {x r v : ℝ} {n : ℕ}
  (h₁ : HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C x x r (rexp (-x)) (rexp (-x)) n)
  (h₂ : HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0) :
  ∀ᶠ (y : ℝ × ℝ) in 𝓝 (x, x),
    HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C y.1 y.2 r (rexp (-y.2)) (rexp (-y.1)) n ∧
      HeightSwitch.RationalTest.C y.2 y.1 v (rexp (-y.1)) (rexp (-y.2)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0
```

- `HeightSwitch.RationalTest.shift_stage` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.shift_stage {x r v : ℝ} (hl : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (hr : 3 ≤ r)
  (hr' : r < HeightSwitch.shiftQ x) (hv : HeightSwitch.shiftQ x < v) (hv' : v ≤ 4) :
  ∃ n,
    HeightSwitch.RationalTest.errorAt ℝ n < HeightSwitch.RationalTest.C x x r (rexp (-x)) (rexp (-x)) n ∧
      HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n + HeightSwitch.RationalTest.errorAt ℝ n < 0
```

- `HeightSwitch.RationalTest.arbitrary_precision` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.arbitrary_precision {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (he : 0 < ε) :
  ∃ l u r v m n k,
    HeightSwitch.RationalTest.Test l u r v m n k ∧
      K ^ 2 - ε < ↑l ∧ ↑u < K ^ 2 + ε ∧ HeightSwitch.shiftQ (K ^ 2) - ε < ↑r ∧ ↑v < HeightSwitch.shiftQ (K ^ 2) + ε
```

### [`DChords.lean`](lean/DChords.lean)

**verified (not standalone, imports `DCounter.lean`).**

- `HeightSwitch.Chords.low_cast` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_cast (n : ℕ) : ↑(HeightSwitch.Chords.low n) = (↑(modalHeight n) + 1) ^ 2
```

- `HeightSwitch.Chords.high_cast` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.high_cast (n : ℕ) : ↑(HeightSwitch.Chords.high n) = (↑(modalHeight n) + 2) ^ 2
```

- `HeightSwitch.Chords.chord_cast` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.chord_cast (i j : ℕ) :
  ↑(HeightSwitch.Chords.chord i j) = (↑(HeightSwitch.Chords.high j) - ↑(HeightSwitch.Chords.low i)) / (↑j - ↑i)
```

- `HeightSwitch.Chords.square_between` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.square_between {n L : ℕ} (h : ↑(HeightSwitch.Chords.low n) < ↑L ^ 2) :
  ↑(HeightSwitch.Chords.high n) ≤ ↑L ^ 2
```

- `HeightSwitch.Chords.low_eq` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_eq {K : ℝ} (n : ℕ) :
  ↑(HeightSwitch.Chords.low n) - K ^ 2 * ↑n - HeightSwitch.shiftQ (K ^ 2) = HeightSwitch.Gaps.R (K ^ 2) n
```

- `HeightSwitch.Chords.high_gt` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.high_gt {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) < ↑(HeightSwitch.Chords.high n)
```

- `HeightSwitch.Chords.low_test` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n ↔
    ↑(HeightSwitch.Chords.low n) ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)
```

- `HeightSwitch.Chords.low_error` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.low_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  ↑n * (↑(HeightSwitch.Chords.low n) - K ^ 2 * ↑n - HeightSwitch.shiftQ (K ^ 2)) < 0.105
```

- `HeightSwitch.Chords.replicate` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.replicate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i : ℕ} (hi : 1 ≤ i)
  (he : K ^ 2 * ↑i + HeightSwitch.shiftQ (K ^ 2) < ↑(HeightSwitch.Chords.low i)) :
  ∃ j, i < j ∧ ↑(HeightSwitch.Chords.chord i j) ≤ K ^ 2
```

- `HeightSwitch.Chords.strict_chords` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.strict_chords {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔ ∀ (i j : ℕ), 1 ≤ i → i < j → K ^ 2 < ↑(HeightSwitch.Chords.chord i j)
```

- `HeightSwitch.Chords.high_near` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.high_near {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (N : ℕ) :
  ∃ j, N + 1 < j ∧ ↑(HeightSwitch.Chords.high j) ≤ K ^ 2 * ↑j + 10
```

- `HeightSwitch.Chords.anchored_gt` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.anchored_gt {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {j : ℕ} (hj : 1 < j) :
  K ^ 2 < ↑(HeightSwitch.Chords.chord 1 j)
```

- `HeightSwitch.Chords.anchored_lt` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.anchored_lt {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {x : ℚ}
  (hx : K ^ 2 < ↑x) : ∃ j, 1 < j ∧ HeightSwitch.Chords.chord 1 j < x
```

- `HeightSwitch.Chords.anchor_criterion` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.anchor_criterion : H3 ↔ HeightSwitch.Chords.Anchor
```

- `HeightSwitch.Chords.bounded_pairs` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.bounded_pairs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {x : ℚ}
  (hx : ↑x < K ^ 2) : ∃ N, ∀ (i j : ℕ), 1 ≤ i → i < j → HeightSwitch.Chords.chord i j ≤ x → i < N ∧ j < N
```

- `HeightSwitch.Chords.no_minimum` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Chords.no_minimum : H3 ↔ HeightSwitch.Chords.Improve
```

### [`DCommon.lean`](lean/DCommon.lean)

**verified (not standalone, imports `DScreen.lean`).**

- `HeightSwitch.Uniform.big` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.big : 10 ^ 7 < HeightSwitch.Uniform.C
```

- `HeightSwitch.Uniform.cpos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.cpos : 0 < HeightSwitch.Uniform.C
```

- `HeightSwitch.Uniform.frac_pos` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.frac_pos (n : ℕ) : 0 < HeightSwitch.Uniform.C / HeightSwitch.width n
```

- `HeightSwitch.Uniform.small_frac` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.small_frac {n : ℕ} (hn : n < 10 ^ 6) : 1 ≤ HeightSwitch.Uniform.C / HeightSwitch.width n
```

- `HeightSwitch.Uniform.down_eq` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.downR s n = HeightSwitch.residual s n (modalHeight n - 1)
```

- `HeightSwitch.Uniform.spread` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.spread {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j a b : ℕ}
  (h₁ : HeightSwitch.Uniform.State (K ^ 2) i a) (h₂ : HeightSwitch.Uniform.State (K ^ 2) j b) :
  HeightSwitch.adjustment (K ^ 2) j b - HeightSwitch.adjustment (K ^ 2) i a ≤
    HeightSwitch.Uniform.C / HeightSwitch.width i + HeightSwitch.Uniform.C / HeightSwitch.width j
```

- `HeightSwitch.Uniform.overlap` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.overlap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) :
  HeightSwitch.width i * HeightSwitch.Uniform.downR (K ^ 2) i - HeightSwitch.Uniform.C / HeightSwitch.width i ≤
    HeightSwitch.width j * HeightSwitch.Uniform.up (K ^ 2) j + HeightSwitch.Uniform.C / HeightSwitch.width j
```

- `HeightSwitch.Uniform.common` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.common {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ c, HeightSwitch.Uniform.Common (K ^ 2) c
```

### [`DCounter.lean`](lean/DCounter.lean)

**verified (not standalone, imports `DBoxes.lean`).**

- `HeightSwitch.RationalTest.cutQ_real` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cutQ_real (i : ℤ) : ↑(HeightSwitch.RationalTest.cutQ i) = HeightSwitch.Threshold.cutoff i
```

- `HeightSwitch.RationalTest.from_residual` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.from_residual {K : ℝ} (hk : 0 < K) {h n : ℕ}
  (h₀ : K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) < (↑h + 2) ^ 2)
  (h₁ : (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * HeightSwitch.Threshold.cutoff 2) :
  n = HeightSwitch.previous (K ^ 2) h
```

- `HeightSwitch.RationalTest.grid_cross` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  (hh : 2 ≤ h) (hn : n = HeightSwitch.previous (K ^ 2) h) (c : ℝ) :
  (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * c ↔ HeightSwitch.grid (K ^ 2) h < c
```

- `HeightSwitch.RationalTest.transfer_upper` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.transfer_upper {K l r t : ℝ} (hl : l ≤ K ^ 2) (hr : r ≤ HeightSwitch.shiftQ (K ^ 2))
  (ht : 0 ≤ t) {h n : ℕ} (hu : (↑h + 2) ^ 2 * ((↑h + 2) ^ 2 - l * ↑n - r) < l * t) :
  (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * t
```

- `HeightSwitch.RationalTest.excludes` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  {l u r v : ℚ} {a b k : ℕ} (hf : HeightSwitch.RationalTest.forbidden h n l u r v a b k) : ¬H3
```

- `HeightSwitch.RationalTest.perturb` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.perturb {s q t N X : ℝ} (h₀ : s * N + q < X) (h₁ : X * (X - s * N - q) < s * t) :
  ∃ ε, 0 < ε ∧ (s + ε) * N + (q + ε) < X ∧ X * (X - (s - ε) * N - (q - ε)) < (s - ε) * t
```

- `HeightSwitch.RationalTest.rational_bounds` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  {i : ℤ} (hi : 0 ≤ HeightSwitch.Threshold.cutoff i) (h₀ : K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) < (↑h + 2) ^ 2)
  (h₁ : (↑h + 2) ^ 2 * HeightSwitch.residual (K ^ 2) n h < K ^ 2 * HeightSwitch.Threshold.cutoff i) :
  ∃ l u r v a b k,
    HeightSwitch.RationalTest.Test l u r v a b k ∧
      u * ↑n + v < (↑h + 2) ^ 2 ∧ (↑h + 2) ^ 2 * ((↑h + 2) ^ 2 - l * ↑n - r) < l * HeightSwitch.RationalTest.cutQ i
```

- `HeightSwitch.RationalTest.height_min` · line 126 · verified · axioms `propext`

```lean
HeightSwitch.RationalTest.height_min {h : ℕ} (hh : 18 * 10 ^ 2047 < h + 2) : 18 * 10 ^ 99 < h + 2
```

- `HeightSwitch.RationalTest.enough` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.RationalTest.NoCounter) {h : ℕ} (hh : 18 * 10 ^ 2047 < h + 2) : HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.RationalTest.exact_certificate` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.exact_certificate : H3 ↔ HeightSwitch.RationalTest.NoCounter
```

### [`DDual.lean`](lean/DDual.lean)

**verified (not standalone, imports `DChords.lean`).**

- `HeightSwitch.Dual.triples` · line 29 · verified · axioms `propext`

```lean
HeightSwitch.Dual.triples :
  HeightSwitch.Dual.Checked HeightSwitch.Dual.V0 ∧
    HeightSwitch.Dual.Checked HeightSwitch.Dual.V1 ∧
      HeightSwitch.Dual.V1.m * HeightSwitch.Dual.V0.p < HeightSwitch.Dual.V0.m * HeightSwitch.Dual.V1.p ∧
        HeightSwitch.Dual.V0.b * HeightSwitch.Dual.V1.p < HeightSwitch.Dual.V1.b * HeightSwitch.Dual.V0.p
```

- `HeightSwitch.Dual.largeD` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.largeD : 100 ≤ ↑HeightSwitch.Dual.D
```

- `HeightSwitch.Dual.largeH` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.largeH : 100 * ↑HeightSwitch.Dual.D ≤ ↑HeightSwitch.Dual.H
```

- `HeightSwitch.Dual.dpos` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.dpos : 0 < ↑HeightSwitch.Dual.D
```

- `HeightSwitch.Dual.hpos` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.hpos : 0 < ↑HeightSwitch.Dual.H
```

- `HeightSwitch.Dual.use_box` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.use_box {t a b l u e w : ℝ}
  (h : l ≤ t * ↑HeightSwitch.Wide.Bounds.S ∧ t * ↑HeightSwitch.Wide.Bounds.S ≤ u) (ha : 0 ≤ a) (hw : 0 ≤ w)
  (hl : -(e * ↑HeightSwitch.Wide.Bounds.S) ≤ 100 * w * (a * l - b * ↑HeightSwitch.Wide.Bounds.S))
  (hr : 100 * w * (a * u - b * ↑HeightSwitch.Wide.Bounds.S) ≤ e * ↑HeightSwitch.Wide.Bounds.S) :
  w * |a * t - b| ≤ e / 100
```

- `HeightSwitch.Dual.approx` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {t : HeightSwitch.Dual.Triple}
  (h : HeightSwitch.Dual.Checked t) :
  0 ≤ ↑t.m ∧
    ↑t.m ≤ 0.34 * ↑HeightSwitch.Dual.H ∧
      ↑HeightSwitch.Dual.D ^ 3 * |↑t.m * K ^ 2 - ↑t.p| ≤ 0.61 ∧
        ↑HeightSwitch.Dual.D * |4 * ↑t.m * HeightSwitch.shiftQ (K ^ 2) - ↑t.b| ≤ 0.51
```

- `HeightSwitch.Dual.z_bound` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.z_bound {s q d z : ℝ} (hs : 8 / 3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4) (hd : 0 < d)
  (hd' : d ≤ ↑HeightSwitch.Dual.D) (he : 2 * ↑HeightSwitch.Dual.H * |d ^ 3 - 4 * d * q - s * z| ≤ 1) :
  |z| ≤ 0.4 * ↑HeightSwitch.Dual.D ^ 3
```

- `HeightSwitch.Dual.integral` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.integral {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d z : ℤ}
  {t : HeightSwitch.Dual.Triple} (ht : HeightSwitch.Dual.Checked t) (hd : 0 < ↑d) (hd' : ↑d ≤ ↑HeightSwitch.Dual.D)
  (he : 2 * ↑HeightSwitch.Dual.H * |↑d ^ 3 - 4 * ↑d * HeightSwitch.shiftQ (K ^ 2) - K ^ 2 * ↑z| ≤ 1) :
  t.m * d ^ 3 - t.b * d - t.p * z = 0
```

- `HeightSwitch.Dual.exclude` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.exclude {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d z : ℤ} (hd : 0 < ↑d)
  (hd' : ↑d ≤ ↑HeightSwitch.Dual.D)
  (he : 2 * ↑HeightSwitch.Dual.H * |↑d ^ 3 - 4 * ↑d * HeightSwitch.shiftQ (K ^ 2) - K ^ 2 * ↑z| ≤ 1) : False
```

- `HeightSwitch.Dual.two_terms` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.two_terms {L d x y : ℝ} (hl : 1.8 * ↑HeightSwitch.Dual.H ≤ L) (hd : 0 < d)
  (hd' : d ≤ ↑HeightSwitch.Dual.D) (hx : 0 < x ∧ L ^ 2 * x < 1 / 3) (hy : 0 < y ∧ (L + d) ^ 2 * y < 1 / 3) :
  2 * ↑HeightSwitch.Dual.H * |(2 * L + 3 * d) * x - (2 * L - d) * y| ≤ 1
```

- `HeightSwitch.Dual.spacing` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.spacing {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n m L J : ℕ}
  (hn : HeightSwitch.Dual.Close (K ^ 2) n L) (hm' : HeightSwitch.Dual.Close (K ^ 2) m J) (hle : L < J) :
  L + HeightSwitch.Dual.D < J
```

- `HeightSwitch.Dual.close_of_bad` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.close_of_bad {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : HeightSwitch.Gaps.Bad (K ^ 2) n) : HeightSwitch.Dual.Close (K ^ 2) n (modalHeight n + 1)
```

- `HeightSwitch.Dual.distinct_heights` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.distinct_heights {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n m : ℕ}
  (hn : HeightSwitch.Gaps.Bad (K ^ 2) n) (hm' : HeightSwitch.Gaps.Bad (K ^ 2) m) (hnm : n < m) :
  modalHeight n + 10 ^ 511 < modalHeight m
```

### [`DExtent.lean`](lean/DExtent.lean)

**verified (not standalone, imports `DCommon.lean`).**

- `HeightSwitch.Uniform.violated` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.violated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  HeightSwitch.Gaps.Bad (K ^ 2) i ∧ 0 < HeightSwitch.Uniform.up (K ^ 2) j
```

- `HeightSwitch.Uniform.up_eq` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.up_eq (s : ℝ) (j : ℕ) :
  HeightSwitch.Uniform.up s j = ↑(HeightSwitch.Chords.high j) - s * ↑j - HeightSwitch.shiftQ s
```

- `HeightSwitch.Uniform.nonlocal` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.nonlocal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  i + HeightSwitch.RowGap.T < j ∨ j + HeightSwitch.RowGap.T < i
```

- `HeightSwitch.Uniform.directed` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.directed {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  i + HeightSwitch.RowGap.T < j
```

- `HeightSwitch.Uniform.backwards` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.backwards {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hj : 1 ≤ j)
  (he : j ≤ i + 10 ^ 4096) (hi : 1 ≤ i) : HeightSwitch.Uniform.downR (K ^ 2) i < HeightSwitch.Uniform.up (K ^ 2) j
```

### [`DF.lean`](lean/DF.lean)

**verified (not standalone, imports `DBT.lean`, `DS.lean`).**

- `HeightSwitch.Wide.Lattice.grid_prefix` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Wide.Lattice.known_prefix` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 1 ≤ h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Wide.Lattice.long_prefix` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Wide.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Wide.Lattice.certified_1000` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : n ≤ (10 ^ 200) ^ 5) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.Wide.Lattice.certified_4096` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : n ≤ (10 ^ 128) ^ 32) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

### [`DFraction.lean`](lean/DFraction.lean)

**verified (not standalone, imports `DProximity.lean`).**

- `HeightSwitch.Uniform.fraction_bound` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.fraction_bound {a b u v c : ℝ} (ha : ↑HeightSwitch.RowGap.T < a)
  (hb : ↑HeightSwitch.RowGap.T < b - a) (hc : c ≤ 0.105) (hu : a * u - HeightSwitch.Uniform.C / a ≤ c)
  (hv : c ≤ b * v + HeightSwitch.Uniform.C / b) : a * b * (u - v) < 0.106 * (b - a)
```

- `HeightSwitch.Uniform.small_error` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : i < j) (he : ↑(HeightSwitch.Chords.chord i j) ≤ K ^ 2) :
  |K ^ 2 - ↑(HeightSwitch.Chords.chord i j)| < 0.106 / (↑i * ↑j)
```

- `HeightSwitch.Uniform.denominator` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.denominator {i j : ℕ} (hj : i < j) : ↑(HeightSwitch.Chords.chord i j).den ≤ ↑j - ↑i
```

- `HeightSwitch.Uniform.must_converge` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ}
  (hi : 1 ≤ i) (hj : i < j) (hu : 2 * j ≤ 13 * i) (he : ↑(HeightSwitch.Chords.chord i j) ≤ K ^ 2) :
  ∃ t, HeightSwitch.Chords.chord i j = (K ^ 2).convergent t
```

### [`DG.lean`](lean/DG.lean)

**verified (not standalone, imports `DS.lean`).**

- `HeightSwitch.Wide.Lattice.covered` · line 88 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.covered : 18 * (10 ^ 249) ^ 2 * 10 < HeightSwitch.Wide.Lattice.limit
```

- `HeightSwitch.Wide.Lattice.deep` · line 89 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.deep : 18 * (10 ^ 204) ^ 10 * 10 ^ 7 < HeightSwitch.Wide.Lattice.limit
```

- `HeightSwitch.Wide.Lattice.bit_ok` · line 91 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.bit_ok (m mask : ℕ) (hm : 0 < m)
  (h : ∀ (i : Fin m), HeightSwitch.Wide.Lattice.bit m mask (↑i ^ 2) = true) (L : ℕ) :
  HeightSwitch.Wide.Lattice.bit m mask (L ^ 2) = true
```

- `HeightSwitch.Wide.Lattice.square_ok` · line 100 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.square_ok (L : ℕ) : HeightSwitch.Wide.Lattice.passes (L ^ 2) = true
```

- `HeightSwitch.Wide.Lattice.clearRun_spec` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ}
  (ht : HeightSwitch.Wide.Lattice.clearRun A B M v d j = true) (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) :
  HeightSwitch.Wide.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Wide.Lattice.excluded` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L ^ 2) (hr : L ^ 2 ≤ B) (hM : B < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Wide.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Wide.Lattice.band_impossible` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L ^ 2) (hr : L ^ 2 ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Wide.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S)
  (h₂ :
    2 * ↑A * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S) ≤
      2 * ↑A * HeightSwitch.Wide.Lattice.upper p M B + ↑p * HeightSwitch.Wide.Bounds.S) :
  False
```

- `HeightSwitch.Wide.Lattice.mul_interval` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Wide.Lattice.threat_impossible` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_impossible {s q : ℝ}
  (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L ^ 2) (hr : L ^ 2 ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true) (he : HeightSwitch.Wide.Lattice.Threat s q L) : False
```

- `HeightSwitch.Wide.Lattice.scan_safe` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Wide.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L ^ 2)
  (hr : L ^ 2 < HeightSwitch.Wide.Lattice.scan c A fuel) : ¬HeightSwitch.Wide.Lattice.Threat s q L
```

- `HeightSwitch.Wide.Lattice.threat_of_small` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Wide.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Wide.Lattice.block_safe` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.block_safe {i j : ℕ} (h : HeightSwitch.Wide.Lattice.Block i j) (L : ℕ) :
  HeightSwitch.Wide.Lattice.Safe L i j
```

- `HeightSwitch.Wide.Lattice.Safe.join` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.Safe.join {i j k L : ℕ} (h : HeightSwitch.Wide.Lattice.Safe L i j)
  (g : HeightSwitch.Wide.Lattice.Safe L j k) : HeightSwitch.Wide.Lattice.Safe L i k
```

### [`DGT.lean`](lean/DGT.lean)

**verified (not standalone, imports `DP.lean`).**

- `HeightSwitch.Wide.Lattice.covered` · line 88 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.covered : 18 * (10 ^ 249) ^ 2 * 10 < HeightSwitch.Wide.Lattice.limit
```

- `HeightSwitch.Wide.Lattice.deep` · line 89 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.deep : 18 * (10 ^ 204) ^ 10 * 10 ^ 7 < HeightSwitch.Wide.Lattice.limit
```

- `HeightSwitch.Wide.Lattice.bit_ok` · line 91 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.bit_ok (m mask : ℕ) (hm : 0 < m)
  (h : ∀ (i : Fin m), HeightSwitch.Wide.Lattice.bit m mask (↑i ^ 2) = true) (L : ℕ) :
  HeightSwitch.Wide.Lattice.bit m mask (L ^ 2) = true
```

- `HeightSwitch.Wide.Lattice.square_ok` · line 100 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.square_ok (L : ℕ) : HeightSwitch.Wide.Lattice.passes (L ^ 2) = true
```

- `HeightSwitch.Wide.Lattice.clearRun_spec` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ}
  (ht : HeightSwitch.Wide.Lattice.clearRun A B M v d j = true) (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) :
  HeightSwitch.Wide.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Wide.Lattice.excluded` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L ^ 2) (hr : L ^ 2 ≤ B) (hM : B < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Wide.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Wide.Lattice.band_impossible` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L ^ 2) (hr : L ^ 2 ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Wide.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S)
  (h₂ :
    2 * ↑A * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S) ≤
      2 * ↑A * HeightSwitch.Wide.Lattice.upper p M B + ↑p * HeightSwitch.Wide.Bounds.S) :
  False
```

- `HeightSwitch.Wide.Lattice.mul_interval` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Wide.Lattice.threat_impossible` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_impossible {s q : ℝ}
  (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L ^ 2) (hr : L ^ 2 ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true) (he : HeightSwitch.Wide.Lattice.Threat s q L) : False
```

- `HeightSwitch.Wide.Lattice.scan_safe` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Wide.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L ^ 2)
  (hr : L ^ 2 < HeightSwitch.Wide.Lattice.scan c A fuel) : ¬HeightSwitch.Wide.Lattice.Threat s q L
```

- `HeightSwitch.Wide.Lattice.threat_of_small` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Wide.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Wide.Lattice.block_safe` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.block_safe {i j : ℕ} (h : HeightSwitch.Wide.Lattice.Block i j) (L : ℕ) :
  HeightSwitch.Wide.Lattice.Safe L i j
```

- `HeightSwitch.Wide.Lattice.Safe.join` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.Safe.join {i j k L : ℕ} (h : HeightSwitch.Wide.Lattice.Safe L i j)
  (g : HeightSwitch.Wide.Lattice.Safe L j k) : HeightSwitch.Wide.Lattice.Safe L i k
```

### [`DGrade.lean`](lean/DGrade.lean)

**verified (not standalone, imports `DReturn.lean`).**

- `HeightSwitch.Uniform.Grade.base` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.base {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) : 32 ≤ B
```

- `HeightSwitch.Uniform.Grade.pos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.pos {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) : 0 ≤ x
```

- `HeightSwitch.Uniform.Grade.left` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.left {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) :
  2 * |u| ≤ B ^ p
```

- `HeightSwitch.Uniform.Grade.right` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.right {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) :
  2 * |v| ≤ B ^ p
```

- `HeightSwitch.Uniform.Grade.gap` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.gap {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) :
  |u - v| ≤ x * B ^ p
```

- `HeightSwitch.Uniform.Grade.fixed` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.fixed {B x a : ℝ} {p : ℕ} (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2 * |a| ≤ B ^ p) :
  HeightSwitch.Uniform.Grade B x p a a
```

- `HeightSwitch.Uniform.Grade.whole` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.whole {B x : ℝ} (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
  HeightSwitch.Uniform.Grade B x 1 ↑n ↑n
```

- `HeightSwitch.Uniform.Grade.neg` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.neg {B x a b : ℝ} {p : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b) :
  HeightSwitch.Uniform.Grade B x p (-a) (-b)
```

- `HeightSwitch.Uniform.Grade.div` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.div {B x a b : ℝ} {p : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b) (n : ℕ) (hn : 0 < n) :
  HeightSwitch.Uniform.Grade B x p (HeightSwitch.Bounds.fdiv a n) (HeightSwitch.Bounds.fdiv b n)
```

- `HeightSwitch.Uniform.Grade.add` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.add {B x a b c d : ℝ} {p q : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b)
  (g : HeightSwitch.Uniform.Grade B x q c d) : HeightSwitch.Uniform.Grade B x (max p q + 1) (a + c) (b + d)
```

- `HeightSwitch.Uniform.Grade.sub` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.sub {B x a b c d : ℝ} {p q : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b)
  (g : HeightSwitch.Uniform.Grade B x q c d) : HeightSwitch.Uniform.Grade B x (max p q + 1) (a - c) (b - d)
```

- `HeightSwitch.Uniform.Grade.mul` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.mul {B x a b c d : ℝ} {p q : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b)
  (g : HeightSwitch.Uniform.Grade B x q c d) : HeightSwitch.Uniform.Grade B x (p + q) (a * c) (b * d)
```

### [`DInputs.lean`](lean/DInputs.lean)

**verified (not standalone, imports `DJet.lean`).**

- `HeightSwitch.Uniform.base_bound` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ HeightSwitch.Uniform.base a
```

- `HeightSwitch.Uniform.assemble` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.assemble {B x z b b' D T T' e : ℝ} (hz : HeightSwitch.Uniform.Grade B x 1 z z)
  (hb : HeightSwitch.Uniform.Grade B x 1 b b') (hD : HeightSwitch.Uniform.Grade B x 2 D D)
  (hT : HeightSwitch.Uniform.Grade B x 2 T T') (hx : HeightSwitch.Uniform.Grade B x 0 x 0)
  (he : HeightSwitch.Uniform.Grade B x 4 e e) (hu : x * B ^ 21 ≤ 1) :
  HeightSwitch.Uniform.Precise z b D T x e (HeightSwitch.Uniform.center z b' D T') (x * B ^ 114)
```

- `HeightSwitch.Uniform.inputs` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.inputs {a r s w W m e : ℝ} (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3) (hw : |w| ≤ 8)
  (hW : |W| ≤ 8) (hd : |w - W| ≤ m⁻¹) (hm : HeightSwitch.Uniform.base a ^ 21 ≤ m) (he : |e| ≤ (3 * a ^ 2) ^ 4) :
  HeightSwitch.Uniform.Precise (a ^ 2 * s) (HeightSwitch.Uniform.bArg a r w) (4 * (a ^ 2 * s) * r ^ 2)
    (HeightSwitch.Uniform.tArg a r w) m⁻¹ e (HeightSwitch.Uniform.central a r s W)
    (m⁻¹ * HeightSwitch.Uniform.base a ^ 114)
```

### [`DJet.lean`](lean/DJet.lean)

**verified (not standalone, imports `DGrade.lean`).**

- `HeightSwitch.Uniform.eval_grade` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.eval_grade {B x z b b' D T T' e i j k : ℝ} (hz : HeightSwitch.Uniform.Grade B x 1 z z)
  (hb : HeightSwitch.Uniform.Grade B x 1 b b') (hD : HeightSwitch.Uniform.Grade B x 2 D D)
  (hT : HeightSwitch.Uniform.Grade B x 2 T T') (hx : HeightSwitch.Uniform.Grade B x 0 x 0)
  (he : HeightSwitch.Uniform.Grade B x 4 e e) (hi : HeightSwitch.Uniform.Grade B x 1 i i)
  (hj : HeightSwitch.Uniform.Grade B x 1 j j) (hk : HeightSwitch.Uniform.Grade B x 1 k k) :
  have v := HeightSwitch.Uniform.evalJet z b D T x e i j k;
  have w := HeightSwitch.Uniform.evalJet z b' D T' 0 e i j k;
  HeightSwitch.Uniform.Grade B x 10 v.1 w.1 ∧
    HeightSwitch.Uniform.Grade B x 21 v.2.1 w.2.1 ∧ HeightSwitch.Uniform.Grade B x 114 v.2.2 w.2.2
```

- `HeightSwitch.Uniform.origin` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.origin (z b D T e i j k : ℝ) :
  HeightSwitch.Uniform.evalJet z b D T 0 e i j k = (0, 0, HeightSwitch.Uniform.center z b D T)
```

- `HeightSwitch.Uniform.accurate_pair` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.accurate_pair {z b D T x e c y tol : ℝ} (h : HeightSwitch.Uniform.Precise z b D T x e y tol)
  (hc : c ^ 2 = x * (D + x * T)) :
  ∃ R,
    |R - y| ≤ tol ∧
      (HeightSwitch.sample x e (z + b * x + c) + HeightSwitch.sample x e (z + b * x - c)) / 2 =
        HeightSwitch.localX z x b D + rexp (-z) * x ^ 2 * R
```

### [`DP.lean`](lean/DP.lean)

**verified (not standalone, imports `Scale.lean`).**

- `HeightSwitch.Wide.Bounds.S_pos` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.S_pos : 0 < ↑HeightSwitch.Wide.Bounds.S
```

- `HeightSwitch.Wide.Bounds.Fits.whole` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.whole (a : ℕ) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Bounds.whole a) ↑a
```

- `HeightSwitch.Wide.Bounds.Fits.add` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.add {a b : HeightSwitch.Wide.Bounds.Box} {x y : ℝ}
  (ha : HeightSwitch.Wide.Bounds.Fits a x) (hb : HeightSwitch.Wide.Bounds.Fits b y) :
  HeightSwitch.Wide.Bounds.Fits (a + b) (x + y)
```

- `HeightSwitch.Wide.Bounds.Fits.neg` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.neg {a : HeightSwitch.Wide.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Wide.Bounds.Fits a x) :
  HeightSwitch.Wide.Bounds.Fits (-a) (-x)
```

- `HeightSwitch.Wide.Bounds.Fits.sub` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.sub {a b : HeightSwitch.Wide.Bounds.Box} {x y : ℝ}
  (ha : HeightSwitch.Wide.Bounds.Fits a x) (hb : HeightSwitch.Wide.Bounds.Fits b y) :
  HeightSwitch.Wide.Bounds.Fits (a - b) (x - y)
```

- `HeightSwitch.Wide.Bounds.down_le` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.down_le (a b : ℤ) (hb : 0 < ↑b) : ↑(HeightSwitch.Wide.Bounds.down a b) * ↑b ≤ ↑a
```

- `HeightSwitch.Wide.Bounds.le_up` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.le_up (a b : ℤ) (hb : 0 < ↑b) : ↑a ≤ ↑(HeightSwitch.Wide.Bounds.up a b) * ↑b
```

- `HeightSwitch.Wide.Bounds.Fits.div` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.div {a : HeightSwitch.Wide.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Wide.Bounds.Fits a x)
  (n : ℕ) (hn : 0 < n) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Bounds.shrink a n) (x / ↑n)
```

- `HeightSwitch.Wide.Bounds.mul_corners` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.mul_corners {x y p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
  min (min (p * u) (p * v)) (min (q * u) (q * v)) ≤ x * y ∧ x * y ≤ max (max (p * u) (p * v)) (max (q * u) (q * v))
```

- `HeightSwitch.Wide.Bounds.Fits.mul` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.mul {a b : HeightSwitch.Wide.Bounds.Box} {x y : ℝ}
  (ha : HeightSwitch.Wide.Bounds.Fits a x) (hb : HeightSwitch.Wide.Bounds.Fits b y) :
  HeightSwitch.Wide.Bounds.Fits (a * b) (x * y)
```

- `HeightSwitch.Wide.Lattice.powers_ok` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.powers_ok {x : HeightSwitch.Wide.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x v)
  (n : ℕ) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.powers x n) (v ^ n)
```

- `HeightSwitch.Wide.Lattice.series_ok` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.series_ok {x : HeightSwitch.Wide.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x v)
  (n : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.seriesBox x n).1 (∑ k ∈ range n, v ^ k / ↑k.factorial) ∧
    HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.seriesBox x n).2 (v ^ n / ↑n.factorial)
```

- `HeightSwitch.Wide.Lattice.iter_ok` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.iter_ok {b : HeightSwitch.Wide.Bounds.Box} {v : ℝ}
  (hv : HeightSwitch.Wide.Bounds.Fits b (rexp v)) (j : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.squareIter b j) (rexp (2 ^ j * v))
```

- `HeightSwitch.Wide.Lattice.binary_ok` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.binary_ok {x : HeightSwitch.Wide.Bounds.Box} {v : ℝ} (h : HeightSwitch.Wide.Bounds.Fits x v)
  (n j : ℕ) (hj : n ≤ j) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.binary x n j) (v ^ n)
```

- `HeightSwitch.Wide.Lattice.series_accuracy` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.series_accuracy {v : ℝ} (hv : |v| ≤ 1 / 10 ^ 64) :
  HeightSwitch.Wide.Bounds.Fits { lo := -1, hi := 1 } (rexp v - ∑ k ∈ range 136, v ^ k / ↑k.factorial)
```

- `HeightSwitch.Wide.Lattice.ev_ok` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.ev_ok {b : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Wide.Bounds.Fits b s)
  (hs : 2 ≤ s) (hs' : s ≤ 3) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.evBox b) (rexp (-s))
```

- `HeightSwitch.Wide.Lattice.ev_power` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.ev_power {b : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Wide.Bounds.Fits b s)
  (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.rapid (HeightSwitch.Wide.Lattice.evBox b) (a ^ 2))
    (rexp (-(↑a ^ 2 * s)))
```

- `HeightSwitch.Wide.Lattice.baseB_ok` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.baseB_ok {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x s)
  (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.baseB x a) (HeightSwitch.baseTerm s ↑a)
```

- `HeightSwitch.Wide.Lattice.testB_ok` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.testB_ok {x y : HeightSwitch.Wide.Bounds.Box} {s q : ℝ}
  (hx : HeightSwitch.Wide.Bounds.Fits x s) (hy : HeightSwitch.Wide.Bounds.Fits y q) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.testB x y a) (HeightSwitch.correctionTest s q ↑a)
```

- `HeightSwitch.Wide.Lattice.first_ok` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.first_ok {f : ℕ → HeightSwitch.Wide.Bounds.Box} {g : ℝ → ℝ}
  (hf : ∀ (a : ℕ), HeightSwitch.Wide.Bounds.Fits (f a) (g ↑a)) (n : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.firstBoxes f n) (∑ j ∈ range n, g (↑j + 1))
```

### [`DPair.lean`](lean/DPair.lean)

**verified (not standalone, imports `DInputs.lean`).**

- `HeightSwitch.Uniform.State.sharp` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.sharp {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) :
  HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)
```

- `HeightSwitch.Uniform.State.ref` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.ref {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) :
  |HeightSwitch.Uniform.bias0 s| ≤ 8
```

- `HeightSwitch.Uniform.State.close` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.close {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) :
  |HeightSwitch.scaled s n h| ≤ 1
```

- `HeightSwitch.Uniform.State.lo` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.lo {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) : 1 ≤ h
```

- `HeightSwitch.Uniform.State.hi` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.hi {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) : h < n
```

- `HeightSwitch.Uniform.sample_error` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.sample_error {s m L a r e : ℝ} (h : HeightSwitch.Sharp s m L)
  (hw : |HeightSwitch.Uniform.bias0 s| ≤ 8) (hd : |L ^ 2 - s * m - HeightSwitch.Uniform.bias0 s| ≤ m⁻¹) (ha : 1 ≤ a)
  (hr : |r| ≤ a) (hm' : HeightSwitch.Uniform.base a ^ 21 ≤ m) (he : |e| ≤ (3 * a ^ 2) ^ 4) :
  m *
      |HeightSwitch.normalizeAt s m *
            ((HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (a * L + r)) +
                  HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (a * L - r))) /
                2 -
              HeightSwitch.localApprox s m L a r) -
          HeightSwitch.Uniform.centerVal s a r| ≤
    HeightSwitch.Uniform.bound s a
```

- `HeightSwitch.Uniform.pair_error` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.pair_error {n k l : ℕ} {s L a r : ℝ} (h : HeightSwitch.Sharp s (HeightSwitch.width n) L)
  (hw : |HeightSwitch.Uniform.bias0 s| ≤ 8)
  (hd : |L ^ 2 - s * HeightSwitch.width n - HeightSwitch.Uniform.bias0 s| ≤ (HeightSwitch.width n)⁻¹) (ha : 1 ≤ a)
  (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : HeightSwitch.Uniform.base a ^ 21 ≤ HeightSwitch.width n)
  (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  HeightSwitch.width n *
      |HeightSwitch.normalizeAt s (HeightSwitch.width n) *
            ((HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 -
              HeightSwitch.localApprox s (HeightSwitch.width n) L a r) -
          HeightSwitch.Uniform.centerVal s a r| ≤
    HeightSwitch.Uniform.bound s a
```

### [`DPhase.lean`](lean/DPhase.lean)

**verified (not standalone, imports `DTorus.lean`).**

- `HeightSwitch.Repeat.steps` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2 * J * r) (hu : J * r < 1) (u : ℝ) :
  ∃ t, ↑t ≤ 2 * J ∧ |↑t * r - Int.fract u| < r
```

- `HeightSwitch.Repeat.forward` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
  ∃ k, N ≤ k ∧ ∃ p, 1 < 2 * J * (2 * M * (↑k * α - ↑p)) ∧ J * (2 * M * (↑k * α - ↑p)) < 1
```

- `HeightSwitch.Repeat.joint_phase` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ d, N ≤ d ∧ ∃ z w, |↑d * α - ↑z| < ε ∧ |↑d ^ 2 * α - ↑w - β| < ε
```

### [`DPrefix.lean`](lean/DPrefix.lean)

**verified (not standalone, imports `DSqueeze.lean`).**

- `HeightSwitch.Repeat.local_recurrence` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {N : ℕ}
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N + 2 → HeightSwitch.Dilation.x (K ^ 2) L ≤ ↑(HeightSwitch.Dilation.first L)) :
  HeightSwitch.Repeat.RepeatsThrough N
```

- `HeightSwitch.Repeat.prefix_recurs` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.prefix_recurs {N : ℕ} (hN : N + 2 < HeightSwitch.Wide.Lattice.limit) :
  HeightSwitch.Repeat.RepeatsThrough N
```

### [`DProximity.lean`](lean/DProximity.lean)

**verified (not standalone, imports `DExtent.lean`).**

- `HeightSwitch.Uniform.near_height` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.near_height {s : ℝ} {L J i j : ℕ} (hi : HeightSwitch.Dual.Close s i L)
  (hj : 0 < ↑J ^ 2 - s * ↑j - HeightSwitch.shiftQ s)
  (hij : ↑J ^ 2 - s * ↑j - HeightSwitch.shiftQ s ≤ ↑L ^ 2 - s * ↑i - HeightSwitch.shiftQ s) (hu : L < J)
  (hb : J ≤ L + HeightSwitch.Dual.D) (hr : ↑L ^ 2 * (↑L ^ 2 - s * ↑i - HeightSwitch.shiftQ s) ≤ 0.29) :
  HeightSwitch.Dual.Close s j J
```

- `HeightSwitch.Uniform.distant` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.distant {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  modalHeight i + HeightSwitch.Dual.D ≤ modalHeight j
```

- `HeightSwitch.Uniform.onset` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.onset {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  HeightSwitch.RowGap.T < i
```

### [`DRational.lean`](lean/DRational.lean)

**verified (not standalone, imports `DResults.lean`).**

- `HeightSwitch.RationalTest.exp_pair` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.exp_pair {x : ℝ} (hl : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) {k : ℕ} (hk : 4 ≤ k) :
  0 ≤ HeightSwitch.RationalTest.lowerE x k ∧
    HeightSwitch.RationalTest.lowerE x k ≤ rexp (-x) ∧ rexp (-x) ≤ HeightSwitch.RationalTest.upperE x k
```

- `HeightSwitch.RationalTest.lower_lim` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.lower_lim (x : ℝ) : Tendsto (HeightSwitch.RationalTest.lowerE x) atTop (𝓝 (rexp (-x)))
```

- `HeightSwitch.RationalTest.upper_lim` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.upper_lim (x : ℝ) : Tendsto (HeightSwitch.RationalTest.upperE x) atTop (𝓝 (rexp (-x)))
```

- `HeightSwitch.RationalTest.error_lim` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.error_lim : Tendsto (HeightSwitch.RationalTest.errorAt ℝ) atTop (𝓝 0)
```

- `HeightSwitch.RationalTest.bmono` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w') (hz' : z ≤ z') (hw' : w' ≤ w)
  (n : ℕ) : HeightSwitch.RationalTest.B x z w n ≤ HeightSwitch.RationalTest.B x z' w' n
```

- `HeightSwitch.RationalTest.cmono` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v) (hu' : u ≤ u')
  (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w') (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) :
  HeightSwitch.RationalTest.C u l v z w n ≤ HeightSwitch.RationalTest.C u' l' v z' w' n
```

- `HeightSwitch.RationalTest.bcont` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ} (hx : Continuous x) (hz : Continuous z)
  (hw : Continuous w) (n : ℕ) : Continuous fun t => HeightSwitch.RationalTest.B (x t) (z t) (w t) n
```

- `HeightSwitch.RationalTest.ccont` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ} (hu : Continuous u)
  (hl : Continuous l) (hv : Continuous v) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
  Continuous fun t => HeightSwitch.RationalTest.C (u t) (l t) (v t) (z t) (w t) n
```

- `HeightSwitch.RationalTest.bfull` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bfull (x : ℝ) (n : ℕ) :
  HeightSwitch.RationalTest.B x (rexp (-x)) (rexp (-x)) n = ∑ j ∈ range (20 + n), HeightSwitch.baseTerm x (↑j + 1)
```

- `HeightSwitch.RationalTest.cfull` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cfull (x v : ℝ) (n : ℕ) :
  HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n =
    ∑ j ∈ range (20 + n), HeightSwitch.correctionTest x v (↑j + 1)
```

- `HeightSwitch.RationalTest.bsum` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bsum {x : ℝ} (hx : 0 < x) :
  HasSum (fun j => HeightSwitch.baseTerm x (↑j + 1)) (HeightSwitch.RationalTest.base x)
```

- `HeightSwitch.RationalTest.csum` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.csum {x : ℝ} (hl : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (v : ℝ) :
  HasSum (fun j => HeightSwitch.correctionTest x v (↑j + 1)) (HeightSwitch.RationalTest.correction x v)
```

- `HeightSwitch.RationalTest.tail_est` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8 / 3 ≤ x) (hs : HasSum (fun j => f (↑j + 1)) w)
  (hb : ∀ (a : ℝ), 21 ≤ a → |f a| ≤ 1000 * (a ^ 10 * rexp (-(a ^ 2 * x)))) (n : ℕ) :
  |w - ∑ j ∈ range (20 + n), f (↑j + 1)| ≤ HeightSwitch.RationalTest.errorAt ℝ n
```

- `HeightSwitch.RationalTest.best` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.best {x : ℝ} (hx : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (n : ℕ) :
  |HeightSwitch.RationalTest.base x - HeightSwitch.RationalTest.B x (rexp (-x)) (rexp (-x)) n| ≤
    HeightSwitch.RationalTest.errorAt ℝ n
```

- `HeightSwitch.RationalTest.cest` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cest {x v : ℝ} (hx : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
  |HeightSwitch.RationalTest.correction x v - HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n| ≤
    HeightSwitch.RationalTest.errorAt ℝ n
```

- `HeightSwitch.RationalTest.base_sign` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hl : 8 / 3 ≤ x)
  (hu : x ≤ 11 / 4) :
  (HeightSwitch.RationalTest.base x < 0 ↔ x < K ^ 2) ∧ (0 < HeightSwitch.RationalTest.base x ↔ K ^ 2 < x)
```

### [`DResults.lean`](lean/DResults.lean)

**verified (not standalone, imports `DF.lean`, `Small.lean`).**

- `HeightSwitch.Wide.through_1000` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.through_1000 :
  ∃ K q,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧
          ∀ (n : ℕ),
            1 ≤ n →
              n ≤ 10 ^ 1000 →
                ∃ m,
                  1 ≤ m ∧
                    m ≤ n ∧ ↑m = ⌊√(K ^ 2 * ↑n + q) - 1⌋ ∧ HeightSwitch.Local.Left n m ∧ HeightSwitch.Local.Right n m
```

- `HeightSwitch.Wide.through_4096` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.through_4096 :
  ∃ K q,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧
          ∀ (n : ℕ),
            1 ≤ n →
              n ≤ 10 ^ 4096 →
                ∃ m,
                  1 ≤ m ∧
                    m ≤ n ∧ ↑m = ⌊√(K ^ 2 * ↑n + q) - 1⌋ ∧ HeightSwitch.Local.Left n m ∧ HeightSwitch.Local.Right n m
```

- `HeightSwitch.Wide.power_limit` · line 27 · verified · axioms `propext`

```lean
HeightSwitch.Wide.power_limit : 18 * 10 ^ 2047 < HeightSwitch.Wide.Lattice.limit
```

- `HeightSwitch.Wide.integer_test` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔
    ∀ (h : ℕ),
      18 * 10 ^ 2047 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

### [`DReturn.lean`](lean/DReturn.lean)

**verified (not standalone, imports `DWord.lean`).**

- `HeightSwitch.Repeat.affine` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.affine {N d : ℕ} (s : ℝ)
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N → HeightSwitch.Repeat.letter (L + d) = HeightSwitch.Repeat.letter L) :
  ∃ a b, ∀ (L : ℕ), 3 ≤ L → L ≤ N → HeightSwitch.Repeat.diff s (L + d) - HeightSwitch.Repeat.diff s L = ↑L * a + b
```

- `HeightSwitch.Repeat.near_top` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.near_top {E : ℕ → ℝ} (h : ∀ (L : ℕ), 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
  ∃ J, 3 ≤ J ∧ ∀ (L : ℕ), 3 ≤ L → E L < E J + ε
```

- `HeightSwitch.Repeat.flat` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4 * (↑i + ↑j) < (↑N - 3) * ε)
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N → |↑L * a + b| ≤ 2) : |↑i * a + b - (↑j * a + b)| < ε
```

- `HeightSwitch.Repeat.of_recurrent` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.of_recurrent (h : HeightSwitch.Repeat.Recurrent) : H3
```

- `HeightSwitch.Repeat.recurrence_criterion` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.recurrence_criterion : H3 ↔ HeightSwitch.Repeat.Recurrent
```

- `HeightSwitch.Repeat.twice_criterion` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.twice_criterion : H3 ↔ HeightSwitch.Repeat.Twice
```

### [`DRows.lean`](lean/DRows.lean)

**verified (not standalone, imports `DDual.lean`).**

- `HeightSwitch.RowGap.good` · line 12 · verified · axioms `propext`

```lean
HeightSwitch.RowGap.good :
  HeightSwitch.RowGap.T < HeightSwitch.RowGap.M ∧
    HeightSwitch.RowGap.M < 2 * HeightSwitch.RowGap.T ∧
      HeightSwitch.RowGap.M.Coprime HeightSwitch.RowGap.P ∧
        -(32 * HeightSwitch.Wide.Bounds.S) <
            100 * ↑HeightSwitch.RowGap.T *
              (↑HeightSwitch.RowGap.M * HeightSwitch.Wide.Lattice.betweenS.lo -
                ↑HeightSwitch.RowGap.P * HeightSwitch.Wide.Bounds.S) ∧
          100 * ↑HeightSwitch.RowGap.T *
              (↑HeightSwitch.RowGap.M * HeightSwitch.Wide.Lattice.betweenS.hi -
                ↑HeightSwitch.RowGap.P * HeightSwitch.Wide.Bounds.S) <
            32 * HeightSwitch.Wide.Bounds.S
```

- `HeightSwitch.RowGap.bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  100 * ↑HeightSwitch.RowGap.T * |↑HeightSwitch.RowGap.M * K ^ 2 - ↑HeightSwitch.RowGap.P| < 32
```

- `HeightSwitch.RowGap.lower_bound` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.lower_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d : ℕ} (hd : 0 < d)
  (hd' : d ≤ HeightSwitch.RowGap.T) (z : ℤ) : 0.3 < ↑HeightSwitch.RowGap.T * |K ^ 2 * ↑d - ↑z|
```

- `HeightSwitch.RowGap.small` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i : ℕ}
  (hi : HeightSwitch.Gaps.Bad (K ^ 2) i) :
  0 < ↑HeightSwitch.RowGap.T * HeightSwitch.Gaps.R (K ^ 2) i ∧
    ↑HeightSwitch.RowGap.T * HeightSwitch.Gaps.R (K ^ 2) i < 0.105
```

- `HeightSwitch.RowGap.separation` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.separation {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ}
  (hi : HeightSwitch.Gaps.Bad (K ^ 2) i) (hj : HeightSwitch.Gaps.Bad (K ^ 2) j) (hij : i < j) : i + 10 ^ 4096 < j
```

- `HeightSwitch.RowGap.strict_short` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.strict_short {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hij : i < j) (hu : j ≤ i + 10 ^ 4096) : K ^ 2 < ↑(HeightSwitch.Chords.chord i j)
```

### [`DS.lean`](lean/DS.lean)

**verified (not standalone, imports `DP.lean`).**

- `HeightSwitch.Wide.Lattice.sign_cert` · line 9 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.sign_cert :
  (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.baseB HeightSwitch.Wide.Lattice.leftS) 86).hi <
      -10 ^ 15 ∧
    10 ^ 15 <
        (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.baseB HeightSwitch.Wide.Lattice.rightS)
            86).lo ∧
      10 ^ 15 <
          (HeightSwitch.Wide.Lattice.firstBoxes
              (HeightSwitch.Wide.Lattice.testB HeightSwitch.Wide.Lattice.betweenS HeightSwitch.Wide.Lattice.leftQ)
              86).lo ∧
        (HeightSwitch.Wide.Lattice.firstBoxes
              (HeightSwitch.Wide.Lattice.testB HeightSwitch.Wide.Lattice.betweenS HeightSwitch.Wide.Lattice.rightQ)
              86).hi <
          -10 ^ 15
```

- `HeightSwitch.Wide.Lattice.far_terms` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.far_terms {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  1000 * ((↑j + 87) ^ 10 * rexp (-((↑j + 87) ^ 2 * s))) ≤ 1 / ↑HeightSwitch.Wide.Bounds.S * (1 / 2) ^ j
```

- `HeightSwitch.Wide.Lattice.far_fit` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.far_fit {s v : ℝ} (hs : 8 / 3 ≤ s) (f : ℝ → ℝ) (g : ℕ → HeightSwitch.Wide.Bounds.Box)
  (hf : HasSum (fun j => f (↑j + 1)) v) (hb : ∀ (a : ℝ), 87 ≤ a → |f a| ≤ 1000 * (a ^ 10 * rexp (-(a ^ 2 * s))))
  (hg : ∀ (a : ℕ), HeightSwitch.Wide.Bounds.Fits (g a) (f ↑a)) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.firstBoxes g 86 + { lo := -2, hi := 2 }) v
```

- `HeightSwitch.Wide.Lattice.base_eval` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.base_eval {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x s)
  (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  HeightSwitch.Wide.Bounds.Fits
    (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.baseB x) 86 + { lo := -2, hi := 2 })
    (-deriv heightDensity √s)
```

- `HeightSwitch.Wide.Lattice.test_eval` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.test_eval {x y : HeightSwitch.Wide.Bounds.Box} {s q : ℝ}
  (hx : HeightSwitch.Wide.Bounds.Fits x s) (hy : HeightSwitch.Wide.Bounds.Fits y q) (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4)
  (hq : 3 ≤ q) (hq' : q ≤ 4) :
  HeightSwitch.Wide.Bounds.Fits
    (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.testB x y) 86 + { lo := -2, hi := 2 })
    (-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q))
```

- `HeightSwitch.Wide.Lattice.neg_of_cert` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.neg_of_cert {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Wide.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : x.hi < -10 ^ 15) : s < 0
```

- `HeightSwitch.Wide.Lattice.pos_of_cert` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.pos_of_cert {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Wide.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : 10 ^ 15 < x.lo) : 0 < s
```

- `HeightSwitch.Wide.Lattice.val_ok` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.val_ok (b : HeightSwitch.Wide.Bounds.Box) (hb : b.lo = b.hi) :
  HeightSwitch.Wide.Bounds.Fits b (HeightSwitch.Wide.Lattice.val b.lo)
```

- `HeightSwitch.Wide.Lattice.val_s` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.val_s {z : ℤ}
  (h : 8 * HeightSwitch.Wide.Bounds.S ≤ 3 * z ∧ 4 * z ≤ 11 * HeightSwitch.Wide.Bounds.S) :
  8 / 3 ≤ HeightSwitch.Wide.Lattice.val z ∧ HeightSwitch.Wide.Lattice.val z ≤ 11 / 4
```

- `HeightSwitch.Wide.Lattice.val_q` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.val_q {z : ℤ} (h : 3 * HeightSwitch.Wide.Bounds.S ≤ z ∧ z ≤ 4 * HeightSwitch.Wide.Bounds.S) :
  3 ≤ HeightSwitch.Wide.Lattice.val z ∧ HeightSwitch.Wide.Lattice.val z ≤ 4
```

- `HeightSwitch.Wide.Lattice.fine_bounds` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS (K ^ 2) ∧
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi }
      (HeightSwitch.shiftQ (K ^ 2))
```

### [`DScreen.lean`](lean/DScreen.lean)

**verified (not standalone, imports `DTotal2.lean`).**

- `HeightSwitch.Uniform.state_of_small` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.state_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ}
  (hn : 10 ^ 6 ≤ n) (hr : 0 < HeightSwitch.residual (K ^ 2) n h) (hu : HeightSwitch.scaled (K ^ 2) n h ≤ 1) :
  HeightSwitch.Uniform.State (K ^ 2) n h
```

- `HeightSwitch.Uniform.down_scaled` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.down_scaled {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.width n * HeightSwitch.Uniform.downR (K ^ 2) n < 0.105
```

- `HeightSwitch.Uniform.up_scaled` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.up_scaled {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  8e-2 < HeightSwitch.width n * HeightSwitch.Uniform.up (K ^ 2) n
```

### [`DSqueeze.lean`](lean/DSqueeze.lean)

**verified (not standalone, imports `DTight.lean`).**

- `HeightSwitch.Uniform.after_mode` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
  0 ≤ HeightSwitch.signTest n h
```

- `HeightSwitch.Uniform.criterion` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.Uniform.Common (K ^ 2) c) : H3 ↔ HeightSwitch.Uniform.Safe (K ^ 2) c
```

- `HeightSwitch.Uniform.sandwich` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.sandwich :
  ∃ K q c,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧
          HeightSwitch.Threshold.cutoff (-2) ≤ c ∧
            c ≤ HeightSwitch.Threshold.cutoff 3 ∧
              (∀ (n : ℕ),
                  1 ≤ n →
                    ∃ m,
                      1 ≤ m ∧
                        m ≤ n ∧
                          ⌊√(K ^ 2 * ↑n + q + HeightSwitch.Uniform.bot c n) - 1⌋ ≤ ↑m ∧
                            ↑m ≤ ⌊√(K ^ 2 * ↑n + q + HeightSwitch.Uniform.top c n) - 1⌋ ∧
                              HeightSwitch.Local.Left n m ∧ HeightSwitch.Local.Right n m) ∧
                (H3 ↔ HeightSwitch.Uniform.Safe (K ^ 2) c)
```

### [`DTight.lean`](lean/DTight.lean)

**verified (not standalone, imports `DFraction.lean`).**

- `HeightSwitch.Uniform.top_bot` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.top_bot {c : ℝ} (n : ℕ) :
  HeightSwitch.Uniform.top c n - HeightSwitch.Uniform.bot c n ≤ 3 * HeightSwitch.Uniform.C / HeightSwitch.width n ^ 2
```

- `HeightSwitch.Uniform.band` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.band {s c : ℝ} (hc : HeightSwitch.Uniform.Common s c) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.downR s n ≤ HeightSwitch.Uniform.top c n ∧
      HeightSwitch.Uniform.bot c n < HeightSwitch.Uniform.up s n ∨
    HeightSwitch.Uniform.up s n ≤ 0
```

- `HeightSwitch.Uniform.tight` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.tight {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ c,
    HeightSwitch.Threshold.cutoff (-2) ≤ c ∧ c ≤ HeightSwitch.Threshold.cutoff 3 ∧ HeightSwitch.Uniform.Common (K ^ 2) c
```

- `HeightSwitch.Uniform.full_band` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.full_band {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {c : ℝ}
  (hc : HeightSwitch.Uniform.Common (K ^ 2) c) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.downR (K ^ 2) n ≤ HeightSwitch.Uniform.top c n ∧
    HeightSwitch.Uniform.bot c n < HeightSwitch.Uniform.up (K ^ 2) n
```

- `HeightSwitch.Uniform.floors` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.floors {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {c : ℝ}
  (hc : HeightSwitch.Uniform.Common (K ^ 2) c) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.adjust (K ^ 2) (HeightSwitch.Uniform.bot c n) n ≤ ↑(modalHeight n) ∧
    ↑(modalHeight n) ≤ HeightSwitch.Uniform.adjust (K ^ 2) (HeightSwitch.Uniform.top c n) n
```

### [`DTorus.lean`](lean/DTorus.lean)

**verified (not standalone, imports `DRows.lean`).**

- `HeightSwitch.Repeat.joint_return` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.joint_return (x : HeightSwitch.Circle) (N : ℕ) :
  0 ∈ closure {y | ∃ m, N ≤ m ∧ HeightSwitch.Repeat.pt x m = y}
```

- `HeightSwitch.Repeat.joint_tiny` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
  ∃ m, N ≤ m ∧ ∃ z w, |↑m * α - ↑z| < δ ∧ |↑m ^ 2 * α - ↑w| < δ
```

### [`DTotal2.lean`](lean/DTotal2.lean)

**verified (not standalone, imports `DBlocks.lean`).**

- `HeightSwitch.Uniform.cost` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.cost : 2 * 32 ^ 114 * ↑(Nat.factorial 115) * 27 ≤ (10 ^ 185) ^ 2
```

- `HeightSwitch.Uniform.decay` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  2 * (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1) ≤ (10 ^ 185) ^ 2 * (1 / 2) ^ (j + 1)
```

- `HeightSwitch.Uniform.compare` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h N H : ℕ}
  (h₁ : HeightSwitch.Uniform.State (K ^ 2) n h) (h₂ : HeightSwitch.Uniform.State (K ^ 2) N H) (hn : n ≤ N) :
  HeightSwitch.width n * |HeightSwitch.adjustment (K ^ 2) n h - HeightSwitch.adjustment (K ^ 2) N H| ≤ (10 ^ 185) ^ 2
```

### [`DWord.lean`](lean/DWord.lean)

**verified (not standalone, imports `DPhase.lean`).**

- `HeightSwitch.Repeat.translate` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ d,
    M ≤ d ∧
      ∃ a b,
        ∀ L ≤ N,
          have r := 2 * ↑L * (↑d * α - ↑a) + (↑d ^ 2 * α - ↑b);
          -ε < r ∧ r ≤ 0
```

- `HeightSwitch.Repeat.min_error` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.min_error {E : ℕ → ℝ} (h : ∀ (L : ℕ), 3 ≤ L → E L < 1) (N : ℕ) :
  ∃ ε, 0 < ε ∧ ∀ (L : ℕ), 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `HeightSwitch.Repeat.letters` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.letters {N d : ℕ} {a b : ℤ}
  (h :
    ∀ (L : ℕ),
      3 ≤ L → L ≤ N + 2 → ↑(HeightSwitch.Dilation.first (L + d)) - ↑(HeightSwitch.Dilation.first L) = a * ↑L + b)
  (L : ℕ) : 3 ≤ L → L ≤ N → HeightSwitch.Repeat.letter (L + d) = HeightSwitch.Repeat.letter L
```

- `HeightSwitch.Repeat.of_formula` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.of_formula (h : H3) : HeightSwitch.Repeat.Recurrent
```

### [`Divisor.lean`](lean/Divisor.lean)

**verified (not standalone, imports `Integral.lean`).**

- `HeightSwitch.Four.integral_multiple` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
  have a := HeightSwitch.Four.r s (L + d) + 1;
  have b := HeightSwitch.Four.r s (L + 2 * d);
  have c := HeightSwitch.Four.r s (L + 3 * d) + 1;
  ∃ z, ↑g * ↑z = ↑d * (4 * b - 3 * a - c) - 2 * (↑L + ↑d) * (c - 2 * b + a)
```

- `HeightSwitch.Four.multiple_bound` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.multiple_bound {L d g u a b c : ℝ} (hl : HeightSwitch.Four.huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g)
  (hd' : 32 * d ≤ g * L ^ 2) (hu : L ^ 2 * u < 0.105) (hb : L ^ 2 * b < 0.105) (ha : 0 < a) (hc : 0 < c)
  (ht : 3 * a + c ≤ u + 3 * b) : |d * (4 * b - 3 * a - c) - 2 * (L + d) * (c - 2 * b + a)| < g
```

- `HeightSwitch.Four.common_step` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L)
  (hd : 32 * d ≤ g * L ^ 2) : HeightSwitch.Four.third L d ≤ 3
```

- `HeightSwitch.Four.cubic` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32 * t ≤ L ^ 2) : HeightSwitch.Four.third L (t * L) ≤ 3
```

### [`Dual.lean`](lean/Dual.lean)

**verified (not standalone, imports `Chords.lean`).**

- `HeightSwitch.Dual.triples` · line 29 · verified · axioms `propext`

```lean
HeightSwitch.Dual.triples :
  HeightSwitch.Dual.Checked HeightSwitch.Dual.V0 ∧
    HeightSwitch.Dual.Checked HeightSwitch.Dual.V1 ∧
      HeightSwitch.Dual.V1.m * HeightSwitch.Dual.V0.p < HeightSwitch.Dual.V0.m * HeightSwitch.Dual.V1.p ∧
        HeightSwitch.Dual.V0.b * HeightSwitch.Dual.V1.p < HeightSwitch.Dual.V1.b * HeightSwitch.Dual.V0.p
```

- `HeightSwitch.Dual.largeD` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.largeD : 100 ≤ ↑HeightSwitch.Dual.D
```

- `HeightSwitch.Dual.largeH` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.largeH : 100 * ↑HeightSwitch.Dual.D ≤ ↑HeightSwitch.Dual.H
```

- `HeightSwitch.Dual.dpos` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.dpos : 0 < ↑HeightSwitch.Dual.D
```

- `HeightSwitch.Dual.hpos` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.hpos : 0 < ↑HeightSwitch.Dual.H
```

- `HeightSwitch.Dual.use_box` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.use_box {t a b l u e w : ℝ}
  (h : l ≤ t * ↑HeightSwitch.Wide.Bounds.S ∧ t * ↑HeightSwitch.Wide.Bounds.S ≤ u) (ha : 0 ≤ a) (hw : 0 ≤ w)
  (hl : -(e * ↑HeightSwitch.Wide.Bounds.S) ≤ 100 * w * (a * l - b * ↑HeightSwitch.Wide.Bounds.S))
  (hr : 100 * w * (a * u - b * ↑HeightSwitch.Wide.Bounds.S) ≤ e * ↑HeightSwitch.Wide.Bounds.S) :
  w * |a * t - b| ≤ e / 100
```

- `HeightSwitch.Dual.approx` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {t : HeightSwitch.Dual.Triple}
  (h : HeightSwitch.Dual.Checked t) :
  0 ≤ ↑t.m ∧
    ↑t.m ≤ 0.34 * ↑HeightSwitch.Dual.H ∧
      ↑HeightSwitch.Dual.D ^ 3 * |↑t.m * K ^ 2 - ↑t.p| ≤ 0.61 ∧
        ↑HeightSwitch.Dual.D * |4 * ↑t.m * HeightSwitch.shiftQ (K ^ 2) - ↑t.b| ≤ 0.51
```

- `HeightSwitch.Dual.z_bound` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.z_bound {s q d z : ℝ} (hs : 8 / 3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4) (hd : 0 < d)
  (hd' : d ≤ ↑HeightSwitch.Dual.D) (he : 2 * ↑HeightSwitch.Dual.H * |d ^ 3 - 4 * d * q - s * z| ≤ 1) :
  |z| ≤ 0.4 * ↑HeightSwitch.Dual.D ^ 3
```

- `HeightSwitch.Dual.integral` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.integral {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d z : ℤ}
  {t : HeightSwitch.Dual.Triple} (ht : HeightSwitch.Dual.Checked t) (hd : 0 < ↑d) (hd' : ↑d ≤ ↑HeightSwitch.Dual.D)
  (he : 2 * ↑HeightSwitch.Dual.H * |↑d ^ 3 - 4 * ↑d * HeightSwitch.shiftQ (K ^ 2) - K ^ 2 * ↑z| ≤ 1) :
  t.m * d ^ 3 - t.b * d - t.p * z = 0
```

- `HeightSwitch.Dual.exclude` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.exclude {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d z : ℤ} (hd : 0 < ↑d)
  (hd' : ↑d ≤ ↑HeightSwitch.Dual.D)
  (he : 2 * ↑HeightSwitch.Dual.H * |↑d ^ 3 - 4 * ↑d * HeightSwitch.shiftQ (K ^ 2) - K ^ 2 * ↑z| ≤ 1) : False
```

- `HeightSwitch.Dual.two_terms` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.two_terms {L d x y : ℝ} (hl : 1.8 * ↑HeightSwitch.Dual.H ≤ L) (hd : 0 < d)
  (hd' : d ≤ ↑HeightSwitch.Dual.D) (hx : 0 < x ∧ L ^ 2 * x < 1 / 3) (hy : 0 < y ∧ (L + d) ^ 2 * y < 1 / 3) :
  2 * ↑HeightSwitch.Dual.H * |(2 * L + 3 * d) * x - (2 * L - d) * y| ≤ 1
```

- `HeightSwitch.Dual.spacing` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.spacing {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n m L J : ℕ}
  (hn : HeightSwitch.Dual.Close (K ^ 2) n L) (hm' : HeightSwitch.Dual.Close (K ^ 2) m J) (hle : L < J) :
  L + HeightSwitch.Dual.D < J
```

- `HeightSwitch.Dual.close_of_bad` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.close_of_bad {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : HeightSwitch.Gaps.Bad (K ^ 2) n) : HeightSwitch.Dual.Close (K ^ 2) n (modalHeight n + 1)
```

- `HeightSwitch.Dual.distinct_heights` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dual.distinct_heights {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n m : ℕ}
  (hn : HeightSwitch.Gaps.Bad (K ^ 2) n) (hm' : HeightSwitch.Gaps.Bad (K ^ 2) m) (hnm : n < m) :
  modalHeight n + 10 ^ 125 < modalHeight m
```

### [`Extent.lean`](lean/Extent.lean)

**verified (not standalone, imports `Common.lean`).**

- `HeightSwitch.Uniform.violated` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.violated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  HeightSwitch.Gaps.Bad (K ^ 2) i ∧ 0 < HeightSwitch.Uniform.up (K ^ 2) j
```

- `HeightSwitch.Uniform.up_eq` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.up_eq (s : ℝ) (j : ℕ) :
  HeightSwitch.Uniform.up s j = ↑(HeightSwitch.Chords.high j) - s * ↑j - HeightSwitch.shiftQ s
```

- `HeightSwitch.Uniform.nonlocal` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.nonlocal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  i + HeightSwitch.RowGap.T < j ∨ j + HeightSwitch.RowGap.T < i
```

- `HeightSwitch.Uniform.directed` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.directed {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  i + HeightSwitch.RowGap.T < j
```

- `HeightSwitch.Uniform.backwards` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.backwards {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hj : 1 ≤ j)
  (he : j ≤ i + 10 ^ 1000) (hi : 1 ≤ i) : HeightSwitch.Uniform.downR (K ^ 2) i < HeightSwitch.Uniform.up (K ^ 2) j
```

### [`Facts.lean`](lean/unverified/Facts.lean)

**unverified (not standalone, imports `Scale.lean`) — fails.**

First error

> Unknown constant `Nat.lt_of_pow_lt_pow_left`

No named theorems or lemmas found.

### [`Fast.lean`](lean/unverified/Fast.lean)

**unverified (not standalone, imports `Sign.lean`) — fails.**

First error

> 20-minute limit reached

- `clearRun_spec` · line 67 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 77 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 103 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 126 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 134 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 159 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 175 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 197 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 205 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 217 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 250 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `certified_1000` · line 253 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

### [`FinalAudit.lean`](lean/FinalAudit.lean)

**verified (not standalone, imports `salvage.lean`).**

No named theorems or lemmas found.

### [`Finite.lean`](lean/Finite.lean)

**verified (not standalone, imports `Bands.lean`).**

- `HeightSwitch.Wide.Lattice.grid_prefix` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Wide.Lattice.known_prefix` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 1 ≤ h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Wide.Lattice.long_prefix` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Wide.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Wide.Lattice.certified_1000` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : n ≤ (10 ^ 200) ^ 5) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

### [`First.lean`](lean/First.lean)

**verified (not standalone, imports `Bridge.lean`).**

- `HeightSwitch.Dilation.first_spec` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.first_spec {L : ℕ} (h : 3 ≤ L) : HeightSwitch.Dilation.win L (HeightSwitch.Dilation.first L)
```

- `HeightSwitch.Dilation.first_le` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.first_le {L n : ℕ} (h : 3 ≤ L) : HeightSwitch.Dilation.first L ≤ n ↔ HeightSwitch.Dilation.win L n
```

- `HeightSwitch.Dilation.as_ceil` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
  HeightSwitch.boundary s (HeightSwitch.shiftQ s) (L - 2) = ⌈HeightSwitch.Dilation.x s L⌉₊
```

- `HeightSwitch.Dilation.first_bounds` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.first_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (h : 3 ≤ L) :
  HeightSwitch.Dilation.x (K ^ 2) L - 1 ≤ ↑(HeightSwitch.Dilation.first L) ∧
    ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L + 1
```

- `HeightSwitch.Dilation.asymptotic_lower` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.asymptotic_lower {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {ε : ℝ}
  (hε : 0 < ε) : ∀ᶠ (L : ℕ) in atTop, HeightSwitch.Dilation.x (K ^ 2) L - ε ≤ ↑(HeightSwitch.Dilation.first L)
```

- `HeightSwitch.Dilation.h3_first` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.h3_first {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔ ∀ (L : ℕ), 3 ≤ L → HeightSwitch.Dilation.x (K ^ 2) L ≤ ↑(HeightSwitch.Dilation.first L)
```

- `HeightSwitch.Dilation.on_law` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.on_law {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (ht : H3) {L : ℕ}
  (hL : 3 ≤ L) :
  0 ≤ ↑(HeightSwitch.Dilation.first L) - HeightSwitch.Dilation.x (K ^ 2) L ∧
    ↑(HeightSwitch.Dilation.first L) - HeightSwitch.Dilation.x (K ^ 2) L < 1
```

### [`Four.lean`](lean/Four.lean)

**verified (not standalone, imports `Prefix.lean`).**

- `HeightSwitch.Four.joint` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ d, N ≤ d ∧ ∃ a b, |↑d * α - ↑a - v| < ε ∧ |↑d ^ 2 * α - ↑b - w| < ε
```

- `HeightSwitch.Four.hit` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
  ∃ d, N ≤ d ∧ ∃ a b, |2 * ↑L * ↑d * α - ↑a + 21 * δ / 16| < δ / 1024 ∧ |↑d ^ 2 * α - ↑b - 6 * δ / 16| < δ / 1024
```

### [`FourD.lean`](lean/FourD.lean)

**verified (not standalone, imports `BigFinal.lean`).**

- `HeightSwitch.Four.joint` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ d, N ≤ d ∧ ∃ a b, |↑d * α - ↑a - v| < ε ∧ |↑d ^ 2 * α - ↑b - w| < ε
```

- `HeightSwitch.Four.hit` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
  ∃ d, N ≤ d ∧ ∃ a b, |2 * ↑L * ↑d * α - ↑a + 21 * δ / 16| < δ / 1024 ∧ |↑d ^ 2 * α - ↑b - 6 * δ / 16| < δ / 1024
```

### [`Fraction.lean`](lean/Fraction.lean)

**verified (not standalone, imports `Proximity.lean`).**

- `HeightSwitch.Uniform.fraction_bound` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.fraction_bound {a b u v c : ℝ} (ha : ↑HeightSwitch.RowGap.T < a)
  (hb : ↑HeightSwitch.RowGap.T < b - a) (hc : c ≤ 0.105) (hu : a * u - HeightSwitch.Uniform.C / a ≤ c)
  (hv : c ≤ b * v + HeightSwitch.Uniform.C / b) : a * b * (u - v) < 0.106 * (b - a)
```

- `HeightSwitch.Uniform.small_error` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : i < j) (he : ↑(HeightSwitch.Chords.chord i j) ≤ K ^ 2) :
  |K ^ 2 - ↑(HeightSwitch.Chords.chord i j)| < 0.106 / (↑i * ↑j)
```

- `HeightSwitch.Uniform.denominator` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.denominator {i j : ℕ} (hj : i < j) : ↑(HeightSwitch.Chords.chord i j).den ≤ ↑j - ↑i
```

- `HeightSwitch.Uniform.must_converge` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ}
  (hi : 1 ≤ i) (hj : i < j) (hu : 2 * j ≤ 13 * i) (he : ↑(HeightSwitch.Chords.chord i j) ≤ K ^ 2) :
  ∃ t, HeightSwitch.Chords.chord i j = (K ^ 2).convergent t
```

### [`Gaps.lean`](lean/Gaps.lean)

**verified (not standalone, imports `Scale.lean`).**

- `HeightSwitch.Gaps.bad_sharp` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (h : HeightSwitch.Gaps.Bad (K ^ 2) n) :
  0 < HeightSwitch.Gaps.R (K ^ 2) n ∧ ↑n * HeightSwitch.Gaps.R (K ^ 2) n < HeightSwitch.Threshold.cutoff 2
```

- `HeightSwitch.Gaps.bad_residual` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (h : HeightSwitch.Gaps.Bad (K ^ 2) n) : 0 < HeightSwitch.Gaps.R (K ^ 2) n ∧ ↑n * HeightSwitch.Gaps.R (K ^ 2) n < 0.105
```

- `HeightSwitch.Gaps.area` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k) (h1 : j ≤ 3.52 * i)
  (h2 : k ≤ 3.52 * j) (hx : 0 < x ∧ i * x < 0.105) (hy : 0 < y ∧ j * y < 0.105) (hz : 0 < z ∧ k * z < 0.105) :
  |(k - j) * x + (j - i) * z - (k - i) * y| < 1
```

- `HeightSwitch.Gaps.on_line` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j k : ℕ}
  (hi : HeightSwitch.Gaps.Bad (K ^ 2) i) (hj : HeightSwitch.Gaps.Bad (K ^ 2) j) (hu : HeightSwitch.Gaps.Bad (K ^ 2) k)
  (hij : HeightSwitch.Gaps.NearPair i j) (hjk : HeightSwitch.Gaps.NearPair j k) :
  (↑k - ↑j) * HeightSwitch.Gaps.R (K ^ 2) i + (↑j - ↑i) * HeightSwitch.Gaps.R (K ^ 2) k -
      (↑k - ↑i) * HeightSwitch.Gaps.R (K ^ 2) j =
    0
```

- `HeightSwitch.Gaps.line_step` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.line_step {s a b : ℝ} {i j k : ℕ} (hi : HeightSwitch.Gaps.R s i = a * ↑i + b)
  (hj : HeightSwitch.Gaps.R s j = a * ↑j + b) (hij : i < j)
  (h :
    (↑k - ↑j) * HeightSwitch.Gaps.R s i + (↑j - ↑i) * HeightSwitch.Gaps.R s k - (↑k - ↑i) * HeightSwitch.Gaps.R s j =
      0) :
  HeightSwitch.Gaps.R s k = a * ↑k + b
```

- `HeightSwitch.Gaps.unbounded_impossible` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.unbounded_impossible {s a b : ℝ}
  (h :
    ∀ (M : ℕ),
      ∃ m,
        M ≤ m ∧
          HeightSwitch.Gaps.R s m = a * ↑m + b ∧ 0 < HeightSwitch.Gaps.R s m ∧ ↑m * HeightSwitch.Gaps.R s m < 0.105) :
  False
```

- `HeightSwitch.Gaps.long_intervals` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (N : ℕ) :
  ∃ M, N ≤ M ∧ 1 ≤ M ∧ ∀ (n : ℕ), M ≤ n → 2 * n ≤ 7 * M → HeightSwitch.Local.Pass n (HeightSwitch.guess (K ^ 2) n)
```

### [`Grade.lean`](lean/Grade.lean)

**verified (not standalone, imports `Return.lean`).**

- `HeightSwitch.Uniform.Grade.base` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.base {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) : 32 ≤ B
```

- `HeightSwitch.Uniform.Grade.pos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.pos {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) : 0 ≤ x
```

- `HeightSwitch.Uniform.Grade.left` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.left {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) :
  2 * |u| ≤ B ^ p
```

- `HeightSwitch.Uniform.Grade.right` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.right {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) :
  2 * |v| ≤ B ^ p
```

- `HeightSwitch.Uniform.Grade.gap` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.gap {B x : ℝ} {p : ℕ} {u v : ℝ} (self : HeightSwitch.Uniform.Grade B x p u v) :
  |u - v| ≤ x * B ^ p
```

- `HeightSwitch.Uniform.Grade.fixed` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.fixed {B x a : ℝ} {p : ℕ} (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2 * |a| ≤ B ^ p) :
  HeightSwitch.Uniform.Grade B x p a a
```

- `HeightSwitch.Uniform.Grade.whole` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.whole {B x : ℝ} (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
  HeightSwitch.Uniform.Grade B x 1 ↑n ↑n
```

- `HeightSwitch.Uniform.Grade.neg` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.neg {B x a b : ℝ} {p : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b) :
  HeightSwitch.Uniform.Grade B x p (-a) (-b)
```

- `HeightSwitch.Uniform.Grade.div` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.div {B x a b : ℝ} {p : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b) (n : ℕ) (hn : 0 < n) :
  HeightSwitch.Uniform.Grade B x p (HeightSwitch.Bounds.fdiv a n) (HeightSwitch.Bounds.fdiv b n)
```

- `HeightSwitch.Uniform.Grade.add` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.add {B x a b c d : ℝ} {p q : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b)
  (g : HeightSwitch.Uniform.Grade B x q c d) : HeightSwitch.Uniform.Grade B x (max p q + 1) (a + c) (b + d)
```

- `HeightSwitch.Uniform.Grade.sub` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.sub {B x a b c d : ℝ} {p q : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b)
  (g : HeightSwitch.Uniform.Grade B x q c d) : HeightSwitch.Uniform.Grade B x (max p q + 1) (a - c) (b - d)
```

- `HeightSwitch.Uniform.Grade.mul` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.Grade.mul {B x a b c d : ℝ} {p q : ℕ} (h : HeightSwitch.Uniform.Grade B x p a b)
  (g : HeightSwitch.Uniform.Grade B x q c d) : HeightSwitch.Uniform.Grade B x (p + q) (a * c) (b * d)
```

### [`Inputs.lean`](lean/Inputs.lean)

**verified (not standalone, imports `Jet.lean`).**

- `HeightSwitch.Uniform.base_bound` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ HeightSwitch.Uniform.base a
```

- `HeightSwitch.Uniform.assemble` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.assemble {B x z b b' D T T' e : ℝ} (hz : HeightSwitch.Uniform.Grade B x 1 z z)
  (hb : HeightSwitch.Uniform.Grade B x 1 b b') (hD : HeightSwitch.Uniform.Grade B x 2 D D)
  (hT : HeightSwitch.Uniform.Grade B x 2 T T') (hx : HeightSwitch.Uniform.Grade B x 0 x 0)
  (he : HeightSwitch.Uniform.Grade B x 4 e e) (hu : x * B ^ 21 ≤ 1) :
  HeightSwitch.Uniform.Precise z b D T x e (HeightSwitch.Uniform.center z b' D T') (x * B ^ 114)
```

- `HeightSwitch.Uniform.inputs` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.inputs {a r s w W m e : ℝ} (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3) (hw : |w| ≤ 8)
  (hW : |W| ≤ 8) (hd : |w - W| ≤ m⁻¹) (hm : HeightSwitch.Uniform.base a ^ 21 ≤ m) (he : |e| ≤ (3 * a ^ 2) ^ 4) :
  HeightSwitch.Uniform.Precise (a ^ 2 * s) (HeightSwitch.Uniform.bArg a r w) (4 * (a ^ 2 * s) * r ^ 2)
    (HeightSwitch.Uniform.tArg a r w) m⁻¹ e (HeightSwitch.Uniform.central a r s W)
    (m⁻¹ * HeightSwitch.Uniform.base a ^ 114)
```

### [`Inspect.lean`](lean/Inspect.lean)

**verified (not standalone, imports `Rows.lean`).**

No named theorems or lemmas found.

### [`Integral.lean`](lean/Integral.lean)

**verified (not standalone, imports `Both.lean`).**

- `HeightSwitch.Four.width_bound` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.width_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {J : ℕ} (h : 3 ≤ J) :
  |↑(HeightSwitch.Dilation.first J) - 1 / K ^ 2 * ↑J ^ 2| ≤ 3
```

- `HeightSwitch.Four.aligned_iff` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.aligned_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d : ℕ} :
  HeightSwitch.Four.Aligned d ↔ ∃ z, ↑d * (1 / K ^ 2) = ↑z
```

- `HeightSwitch.Four.integer_obstruction` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.integer_obstruction : H3 ↔ HeightSwitch.Four.Avoid
```

### [`Jet.lean`](lean/Jet.lean)

**verified (not standalone, imports `Grade.lean`).**

- `HeightSwitch.Uniform.eval_grade` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.eval_grade {B x z b b' D T T' e i j k : ℝ} (hz : HeightSwitch.Uniform.Grade B x 1 z z)
  (hb : HeightSwitch.Uniform.Grade B x 1 b b') (hD : HeightSwitch.Uniform.Grade B x 2 D D)
  (hT : HeightSwitch.Uniform.Grade B x 2 T T') (hx : HeightSwitch.Uniform.Grade B x 0 x 0)
  (he : HeightSwitch.Uniform.Grade B x 4 e e) (hi : HeightSwitch.Uniform.Grade B x 1 i i)
  (hj : HeightSwitch.Uniform.Grade B x 1 j j) (hk : HeightSwitch.Uniform.Grade B x 1 k k) :
  have v := HeightSwitch.Uniform.evalJet z b D T x e i j k;
  have w := HeightSwitch.Uniform.evalJet z b' D T' 0 e i j k;
  HeightSwitch.Uniform.Grade B x 10 v.1 w.1 ∧
    HeightSwitch.Uniform.Grade B x 21 v.2.1 w.2.1 ∧ HeightSwitch.Uniform.Grade B x 114 v.2.2 w.2.2
```

- `HeightSwitch.Uniform.origin` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.origin (z b D T e i j k : ℝ) :
  HeightSwitch.Uniform.evalJet z b D T 0 e i j k = (0, 0, HeightSwitch.Uniform.center z b D T)
```

- `HeightSwitch.Uniform.accurate_pair` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.accurate_pair {z b D T x e c y tol : ℝ} (h : HeightSwitch.Uniform.Precise z b D T x e y tol)
  (hc : c ^ 2 = x * (D + x * T)) :
  ∃ R,
    |R - y| ≤ tol ∧
      (HeightSwitch.sample x e (z + b * x + c) + HeightSwitch.sample x e (z + b * x - c)) / 2 =
        HeightSwitch.localX z x b D + rexp (-z) * x ^ 2 * R
```

### [`Last.lean`](lean/Last.lean)

**verified (not standalone, imports `DGT.lean`).**

- `HeightSwitch.Wide.Lattice.band7800` · line 9 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band7800 : HeightSwitch.Wide.Lattice.Block 7800 8023
```

- `HeightSwitch.Wide.Lattice.cover_end` · line 12 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.cover_end : (HeightSwitch.Wide.Lattice.limit - 1) ^ 2 < HeightSwitch.Wide.Lattice.start 8023
```

### [`LastAudit.lean`](lean/unverified/LastAudit.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.Four.integral_multiple` has already been declared

- `integral_multiple` · line 9 · unverified · axioms unavailable

```lean
lemma integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
    let a
```

- `multiple_bound` · line 25 · unverified · axioms unavailable

```lean
lemma multiple_bound {L d g u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g) (hd' : 32*d ≤ g*L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < g
```

- `common_step` · line 50 · unverified · axioms unavailable

```lean
theorem common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L) (hd : 32*d ≤ g*L^2) :
    third L d ≤ 3
```

- `cubic` · line 82 · unverified · axioms unavailable

```lean
theorem cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32*t ≤ L^2) : third L (t*L) ≤ 3
```

- `jump_multiple` · line 100 · unverified · axioms unavailable

```lean
lemma jump_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ third L (t*L) = 4
```

- `echo_multiple` · line 140 · unverified · axioms unavailable

```lean
lemma echo_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ (∃ z : ℤ, (↑(t*L:ℕ):ℝ)*(1/K^2) = z) ∧ third L (t*L) = 1
```

- `last_test` · line 175 · unverified · axioms unavailable

```lean
theorem last_test : H3 ↔ Multiples
```

### [`Latest.lean`](lean/Latest.lean)

**verified (not standalone, imports `Results.lean`).**

No named theorems or lemmas found.

### [`Micro.lean`](lean/Micro.lean)

**verified (not standalone, imports `Bands.lean`).**

- `first` · line 19 · verified · axioms `propext`

```lean
first : fastBench 40 = true
```

- `second` · line 20 · verified · axioms `propext`

```lean
second : slowBench 40 = true
```

- `third` · line 21 · verified · axioms `propext`

```lean
third : Block 1440 1460
```

### [`More.lean`](lean/unverified/More.lean)

**unverified (not standalone, imports `Results.lean`) — fails.**

First error

> Unknown identifier `exists_seq_rat_tendsto`

No named theorems or lemmas found.

### [`Multiple.lean`](lean/Multiple.lean)

**verified (not standalone, imports `Divisor.lean`).**

- `HeightSwitch.Four.jump_multiple` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.jump_multiple {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L)
  (hc : ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L) (ha : Irrational (1 / K ^ 2)) (M : ℕ) :
  ∃ t, M < t ∧ HeightSwitch.Four.third L (t * L) = 4
```

- `HeightSwitch.Four.echo_multiple` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.echo_multiple {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L)
  (hc : ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L) (ha : ¬Irrational (1 / K ^ 2)) (M : ℕ) :
  ∃ t, M < t ∧ (∃ z, ↑(t * L) * (1 / K ^ 2) = ↑z) ∧ HeightSwitch.Four.third L (t * L) = 1
```

- `HeightSwitch.Four.last_test` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.last_test : H3 ↔ HeightSwitch.Four.Multiples
```

### [`Old.lean`](lean/Old.lean)

**verified (not standalone, imports `RDefs.lean`).**

- `HeightSwitch.left` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 22 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 102 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 105 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 109 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  #(HeightSwitch.P n h (t + 1) i) = #(HeightSwitch.P n h t (i - 1)) + #(HeightSwitch.P n h t (i + 1))
```

- `HeightSwitch.P_card` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : #(HeightSwitch.P n h t i) = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) : dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 347 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  dyckHeightCount (n + 1) h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  dyckHeightCount m h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) : dyckHeightCount m h < dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  dyckHeightCount m i * dyckHeightCount n j ≤ dyckHeightCount n i * dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ modalHeight n ∧
    modalHeight n ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_strict` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
  dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_mono` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) : modalHeight n ≤ modalHeight m
```

- `HeightSwitch.peak` · line 437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl : ∀ (i : ℕ), 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i + 1))
  (hr : ∀ (i : ℕ), k ≤ i → i < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : modalHeight n = k
```

- `HeightSwitch.win_iff` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.floor_boundary` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s * ↑n + q) :
  HeightSwitch.boundary s q h ≤ n ↔ ↑h < ⌊√(s * ↑n + q) - 1⌋
```

464 more declarations are in [`Old.lean`](lean/Old.lean).

### [`Opt.lean`](lean/Opt.lean)

**verified (not standalone, imports `Sign.lean`).**

- `HeightSwitch.Wide.Faster.test1` · line 93 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Faster.test1 : HeightSwitch.Wide.Faster.Block 1440 1460
```

- `HeightSwitch.Wide.Faster.test2` · line 94 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Faster.test2 : HeightSwitch.Wide.Faster.Block 1440 1600
```

### [`Pair.lean`](lean/Pair.lean)

**verified (not standalone, imports `Inputs.lean`).**

- `HeightSwitch.Uniform.State.sharp` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.sharp {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) :
  HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)
```

- `HeightSwitch.Uniform.State.ref` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.ref {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) :
  |HeightSwitch.Uniform.bias0 s| ≤ 8
```

- `HeightSwitch.Uniform.State.close` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.close {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) :
  |HeightSwitch.scaled s n h| ≤ 1
```

- `HeightSwitch.Uniform.State.lo` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.lo {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) : 1 ≤ h
```

- `HeightSwitch.Uniform.State.hi` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.State.hi {s : ℝ} {n h : ℕ} (self : HeightSwitch.Uniform.State s n h) : h < n
```

- `HeightSwitch.Uniform.sample_error` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.sample_error {s m L a r e : ℝ} (h : HeightSwitch.Sharp s m L)
  (hw : |HeightSwitch.Uniform.bias0 s| ≤ 8) (hd : |L ^ 2 - s * m - HeightSwitch.Uniform.bias0 s| ≤ m⁻¹) (ha : 1 ≤ a)
  (hr : |r| ≤ a) (hm' : HeightSwitch.Uniform.base a ^ 21 ≤ m) (he : |e| ≤ (3 * a ^ 2) ^ 4) :
  m *
      |HeightSwitch.normalizeAt s m *
            ((HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (a * L + r)) +
                  HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (a * L - r))) /
                2 -
              HeightSwitch.localApprox s m L a r) -
          HeightSwitch.Uniform.centerVal s a r| ≤
    HeightSwitch.Uniform.bound s a
```

- `HeightSwitch.Uniform.pair_error` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.pair_error {n k l : ℕ} {s L a r : ℝ} (h : HeightSwitch.Sharp s (HeightSwitch.width n) L)
  (hw : |HeightSwitch.Uniform.bias0 s| ≤ 8)
  (hd : |L ^ 2 - s * HeightSwitch.width n - HeightSwitch.Uniform.bias0 s| ≤ (HeightSwitch.width n)⁻¹) (ha : 1 ≤ a)
  (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : HeightSwitch.Uniform.base a ^ 21 ≤ HeightSwitch.width n)
  (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  HeightSwitch.width n *
      |HeightSwitch.normalizeAt s (HeightSwitch.width n) *
            ((HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 -
              HeightSwitch.localApprox s (HeightSwitch.width n) L a r) -
          HeightSwitch.Uniform.centerVal s a r| ≤
    HeightSwitch.Uniform.bound s a
```

### [`Pending.lean`](lean/unverified/Pending.lean)

**unverified (not standalone, imports `All.lean`) — fails.**

First error

> unsolved goals
> K : ℝ
> hk : 0 < K
> hm : IsMaxOn S_oeis_a259899.heightDensity (Set.Ioi 0) K
> right✝ : 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
> h : ℕ
> hh : 18 * 10 ^ 2047 < h + 2
> ⊢ HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
>     (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)

- `OMA.solution` · line 2 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a259899_R1.H3
```

### [`Phase.lean`](lean/Phase.lean)

**verified (not standalone, imports `Torus.lean`).**

- `HeightSwitch.Repeat.steps` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2 * J * r) (hu : J * r < 1) (u : ℝ) :
  ∃ t, ↑t ≤ 2 * J ∧ |↑t * r - Int.fract u| < r
```

- `HeightSwitch.Repeat.forward` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
  ∃ k, N ≤ k ∧ ∃ p, 1 < 2 * J * (2 * M * (↑k * α - ↑p)) ∧ J * (2 * M * (↑k * α - ↑p)) < 1
```

- `HeightSwitch.Repeat.joint_phase` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ d, N ≤ d ∧ ∃ z w, |↑d * α - ↑z| < ε ∧ |↑d ^ 2 * α - ↑w - β| < ε
```

### [`Prec.lean`](lean/Prec.lean)

**verified (not standalone, imports `Scale.lean`).**

- `HeightSwitch.Wide.Bounds.S_pos` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.S_pos : 0 < ↑HeightSwitch.Wide.Bounds.S
```

- `HeightSwitch.Wide.Bounds.Fits.whole` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.whole (a : ℕ) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Bounds.whole a) ↑a
```

- `HeightSwitch.Wide.Bounds.Fits.add` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.add {a b : HeightSwitch.Wide.Bounds.Box} {x y : ℝ}
  (ha : HeightSwitch.Wide.Bounds.Fits a x) (hb : HeightSwitch.Wide.Bounds.Fits b y) :
  HeightSwitch.Wide.Bounds.Fits (a + b) (x + y)
```

- `HeightSwitch.Wide.Bounds.Fits.neg` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.neg {a : HeightSwitch.Wide.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Wide.Bounds.Fits a x) :
  HeightSwitch.Wide.Bounds.Fits (-a) (-x)
```

- `HeightSwitch.Wide.Bounds.Fits.sub` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.sub {a b : HeightSwitch.Wide.Bounds.Box} {x y : ℝ}
  (ha : HeightSwitch.Wide.Bounds.Fits a x) (hb : HeightSwitch.Wide.Bounds.Fits b y) :
  HeightSwitch.Wide.Bounds.Fits (a - b) (x - y)
```

- `HeightSwitch.Wide.Bounds.down_le` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.down_le (a b : ℤ) (hb : 0 < ↑b) : ↑(HeightSwitch.Wide.Bounds.down a b) * ↑b ≤ ↑a
```

- `HeightSwitch.Wide.Bounds.le_up` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.le_up (a b : ℤ) (hb : 0 < ↑b) : ↑a ≤ ↑(HeightSwitch.Wide.Bounds.up a b) * ↑b
```

- `HeightSwitch.Wide.Bounds.Fits.div` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.div {a : HeightSwitch.Wide.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Wide.Bounds.Fits a x)
  (n : ℕ) (hn : 0 < n) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Bounds.shrink a n) (x / ↑n)
```

- `HeightSwitch.Wide.Bounds.mul_corners` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.mul_corners {x y p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
  min (min (p * u) (p * v)) (min (q * u) (q * v)) ≤ x * y ∧ x * y ≤ max (max (p * u) (p * v)) (max (q * u) (q * v))
```

- `HeightSwitch.Wide.Bounds.Fits.mul` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Bounds.Fits.mul {a b : HeightSwitch.Wide.Bounds.Box} {x y : ℝ}
  (ha : HeightSwitch.Wide.Bounds.Fits a x) (hb : HeightSwitch.Wide.Bounds.Fits b y) :
  HeightSwitch.Wide.Bounds.Fits (a * b) (x * y)
```

- `HeightSwitch.Wide.Lattice.powers_ok` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.powers_ok {x : HeightSwitch.Wide.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x v)
  (n : ℕ) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.powers x n) (v ^ n)
```

- `HeightSwitch.Wide.Lattice.series_ok` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.series_ok {x : HeightSwitch.Wide.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x v)
  (n : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.seriesBox x n).1 (∑ k ∈ range n, v ^ k / ↑k.factorial) ∧
    HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.seriesBox x n).2 (v ^ n / ↑n.factorial)
```

- `HeightSwitch.Wide.Lattice.series_accuracy` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
  HeightSwitch.Wide.Bounds.Fits { lo := -1, hi := 1 } (rexp v - ∑ k ∈ range 900, v ^ k / ↑k.factorial)
```

- `HeightSwitch.Wide.Lattice.ev_ok` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.ev_ok {b : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Wide.Bounds.Fits b s)
  (hs : 2 ≤ s) (hs' : s ≤ 3) : HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.evBox b) (rexp (-s))
```

- `HeightSwitch.Wide.Lattice.ev_power` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.ev_power {b : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Wide.Bounds.Fits b s)
  (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.powers (HeightSwitch.Wide.Lattice.evBox b) (a ^ 2))
    (rexp (-(↑a ^ 2 * s)))
```

- `HeightSwitch.Wide.Lattice.baseB_ok` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.baseB_ok {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x s)
  (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.baseB x a) (HeightSwitch.baseTerm s ↑a)
```

- `HeightSwitch.Wide.Lattice.testB_ok` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.testB_ok {x y : HeightSwitch.Wide.Bounds.Box} {s q : ℝ}
  (hx : HeightSwitch.Wide.Bounds.Fits x s) (hy : HeightSwitch.Wide.Bounds.Fits y q) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.testB x y a) (HeightSwitch.correctionTest s q ↑a)
```

- `HeightSwitch.Wide.Lattice.first_ok` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.first_ok {f : ℕ → HeightSwitch.Wide.Bounds.Box} {g : ℝ → ℝ}
  (hf : ∀ (a : ℕ), HeightSwitch.Wide.Bounds.Fits (f a) (g ↑a)) (n : ℕ) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.firstBoxes f n) (∑ j ∈ range n, g (↑j + 1))
```

### [`Prefix.lean`](lean/Prefix.lean)

**verified (not standalone, imports `Squeeze.lean`).**

- `HeightSwitch.Repeat.local_recurrence` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {N : ℕ}
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N + 2 → HeightSwitch.Dilation.x (K ^ 2) L ≤ ↑(HeightSwitch.Dilation.first L)) :
  HeightSwitch.Repeat.RepeatsThrough N
```

- `HeightSwitch.Repeat.prefix_recurs` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.prefix_recurs {N : ℕ} (hN : N + 2 < HeightSwitch.Wide.Lattice.limit) :
  HeightSwitch.Repeat.RepeatsThrough N
```

### [`Proximity.lean`](lean/Proximity.lean)

**verified (not standalone, imports `Extent.lean`).**

- `HeightSwitch.Uniform.near_height` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.near_height {s : ℝ} {L J i j : ℕ} (hi : HeightSwitch.Dual.Close s i L)
  (hj : 0 < ↑J ^ 2 - s * ↑j - HeightSwitch.shiftQ s)
  (hij : ↑J ^ 2 - s * ↑j - HeightSwitch.shiftQ s ≤ ↑L ^ 2 - s * ↑i - HeightSwitch.shiftQ s) (hu : L < J)
  (hb : J ≤ L + HeightSwitch.Dual.D) (hr : ↑L ^ 2 * (↑L ^ 2 - s * ↑i - HeightSwitch.shiftQ s) ≤ 0.29) :
  HeightSwitch.Dual.Close s j J
```

- `HeightSwitch.Uniform.distant` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.distant {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  modalHeight i + HeightSwitch.Dual.D ≤ modalHeight j
```

- `HeightSwitch.Uniform.onset` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.onset {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hj : 1 ≤ j) (h : HeightSwitch.Uniform.up (K ^ 2) j ≤ HeightSwitch.Uniform.downR (K ^ 2) i) :
  HeightSwitch.RowGap.T < i
```

### [`QCheck.lean`](lean/unverified/QCheck.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> Unknown constant `Nat.ceil_eq_iff_pos`

No named theorems or lemmas found.

### [`Quick.lean`](lean/unverified/Quick.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `OMA.R_oeis_a259899_R1.H1` has already been declared

- `least_peak` · line 37 · unverified · axioms unavailable

```lean
lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `telescope` · line 88 · unverified · axioms unavailable

```lean
lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2)
```

- `cosineSum_value` · line 100 · unverified · axioms unavailable

```lean
lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi)
```

- `cosineSum_skip` · line 124 · unverified · axioms unavailable

```lean
lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2)
```

- `initial` · line 136 · unverified · axioms unavailable

```lean
lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0
```

- `left_boundary` · line 161 · unverified · axioms unavailable

```lean
lemma left_boundary (h t : ℕ) : kernel h t 0 = 0
```

- `right_boundary` · line 163 · unverified · axioms unavailable

```lean
lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0
```

- `propagate` · line 170 · unverified · axioms unavailable

```lean
lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2)
```

- `paths_left` · line 190 · unverified · axioms unavailable

```lean
lemma paths_left (h t : ℕ) : paths h t 0 = 0
```

- `paths_right` · line 191 · unverified · axioms unavailable

```lean
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0
```

- `kernel_eq` · line 194 · unverified · axioms unavailable

```lean
lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ)
```

- `returns` · line 210 · unverified · axioms unavailable

```lean
theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a
```

- `ends_mem` · line 229 · unverified · axioms unavailable

```lean
lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x
```

- `edges_snoc` · line 234 · unverified · axioms unavailable

```lean
lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val)
```

- `ends_succ` · line 241 · unverified · axioms unavailable

```lean
lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card
```

- `ends_bound` · line 277 · unverified · axioms unavailable

```lean
lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1
```

- `word_count` · line 283 · unverified · axioms unavailable

```lean
lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x
```

- `travel` · line 331 · unverified · axioms unavailable

```lean
lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val)
```

- `midpoint_bound` · line 348 · unverified · axioms unavailable

```lean
lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n
```

- `resize_val` · line 365 · unverified · axioms unavailable

```lean
lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val
```

- `move_end` · line 368 · unverified · axioms unavailable

```lean
lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x
```

- `capped_card` · line 373 · unverified · axioms unavailable

```lean
lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card
```

- `layer` · line 398 · unverified · axioms unavailable

```lean
lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card
```

- `height_spectral` · line 422 · unverified · axioms unavailable

```lean
theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1
```

- `spectralH1` · line 432 · unverified · axioms unavailable

```lean
theorem spectralH1 : OMA.R_oeis_a259899_R1.H1
```

### [`RDefs.lean`](lean/RDefs.lean)

**verified.**

- `OMA.R_oeis_a259899_R1.least_peak` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1.least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
  (shape : ∀ (i j : ℕ), 1 ≤ i → i < j → j < n → g (i + 1) ≤ g i → g (j + 1) ≤ g j)
  (left : ∀ (k : ℕ), k + 2 = m → g (k + 1) < g (k + 2)) (right : ∀ (k : ℕ), k + 1 = m → m < n → g (k + 2) ≤ g (k + 1)) :
  sInf {j | 1 ≤ j ∧ j ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

### [`Rational.lean`](lean/Rational.lean)

**verified (not standalone, imports `Results.lean`).**

- `HeightSwitch.RationalTest.exp_pair` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.exp_pair {x : ℝ} (hl : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) {k : ℕ} (hk : 4 ≤ k) :
  0 ≤ HeightSwitch.RationalTest.lowerE x k ∧
    HeightSwitch.RationalTest.lowerE x k ≤ rexp (-x) ∧ rexp (-x) ≤ HeightSwitch.RationalTest.upperE x k
```

- `HeightSwitch.RationalTest.lower_lim` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.lower_lim (x : ℝ) : Tendsto (HeightSwitch.RationalTest.lowerE x) atTop (𝓝 (rexp (-x)))
```

- `HeightSwitch.RationalTest.upper_lim` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.upper_lim (x : ℝ) : Tendsto (HeightSwitch.RationalTest.upperE x) atTop (𝓝 (rexp (-x)))
```

- `HeightSwitch.RationalTest.error_lim` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.error_lim : Tendsto (HeightSwitch.RationalTest.errorAt ℝ) atTop (𝓝 0)
```

- `HeightSwitch.RationalTest.bmono` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w') (hz' : z ≤ z') (hw' : w' ≤ w)
  (n : ℕ) : HeightSwitch.RationalTest.B x z w n ≤ HeightSwitch.RationalTest.B x z' w' n
```

- `HeightSwitch.RationalTest.cmono` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v) (hu' : u ≤ u')
  (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w') (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) :
  HeightSwitch.RationalTest.C u l v z w n ≤ HeightSwitch.RationalTest.C u' l' v z' w' n
```

- `HeightSwitch.RationalTest.bcont` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ} (hx : Continuous x) (hz : Continuous z)
  (hw : Continuous w) (n : ℕ) : Continuous fun t => HeightSwitch.RationalTest.B (x t) (z t) (w t) n
```

- `HeightSwitch.RationalTest.ccont` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ} (hu : Continuous u)
  (hl : Continuous l) (hv : Continuous v) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
  Continuous fun t => HeightSwitch.RationalTest.C (u t) (l t) (v t) (z t) (w t) n
```

- `HeightSwitch.RationalTest.bfull` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bfull (x : ℝ) (n : ℕ) :
  HeightSwitch.RationalTest.B x (rexp (-x)) (rexp (-x)) n = ∑ j ∈ range (20 + n), HeightSwitch.baseTerm x (↑j + 1)
```

- `HeightSwitch.RationalTest.cfull` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cfull (x v : ℝ) (n : ℕ) :
  HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n =
    ∑ j ∈ range (20 + n), HeightSwitch.correctionTest x v (↑j + 1)
```

- `HeightSwitch.RationalTest.bsum` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.bsum {x : ℝ} (hx : 0 < x) :
  HasSum (fun j => HeightSwitch.baseTerm x (↑j + 1)) (HeightSwitch.RationalTest.base x)
```

- `HeightSwitch.RationalTest.csum` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.csum {x : ℝ} (hl : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (v : ℝ) :
  HasSum (fun j => HeightSwitch.correctionTest x v (↑j + 1)) (HeightSwitch.RationalTest.correction x v)
```

- `HeightSwitch.RationalTest.tail_est` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8 / 3 ≤ x) (hs : HasSum (fun j => f (↑j + 1)) w)
  (hb : ∀ (a : ℝ), 21 ≤ a → |f a| ≤ 1000 * (a ^ 10 * rexp (-(a ^ 2 * x)))) (n : ℕ) :
  |w - ∑ j ∈ range (20 + n), f (↑j + 1)| ≤ HeightSwitch.RationalTest.errorAt ℝ n
```

- `HeightSwitch.RationalTest.best` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.best {x : ℝ} (hx : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (n : ℕ) :
  |HeightSwitch.RationalTest.base x - HeightSwitch.RationalTest.B x (rexp (-x)) (rexp (-x)) n| ≤
    HeightSwitch.RationalTest.errorAt ℝ n
```

- `HeightSwitch.RationalTest.cest` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.cest {x v : ℝ} (hx : 8 / 3 ≤ x) (hu : x ≤ 11 / 4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
  |HeightSwitch.RationalTest.correction x v - HeightSwitch.RationalTest.C x x v (rexp (-x)) (rexp (-x)) n| ≤
    HeightSwitch.RationalTest.errorAt ℝ n
```

- `HeightSwitch.RationalTest.base_sign` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RationalTest.base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hl : 8 / 3 ≤ x)
  (hu : x ≤ 11 / 4) :
  (HeightSwitch.RationalTest.base x < 0 ↔ x < K ^ 2) ∧ (0 < HeightSwitch.RationalTest.base x ↔ K ^ 2 < x)
```

### [`ReduceTest.lean`](lean/unverified/ReduceTest.lean)

**unverified (not standalone, imports `RDefs.lean`) — fails.**

First error

> Tactic `rewrite` failed: Did not find an occurrence of the pattern
>   ?m.147 ≤ ?m.146 * s
> in the target expression
>   b ≤ n ↔ (↑h + 2) ^ 2 - ↑n * s ≤ q
> 
> s q : ℝ
> hs : 0 < s
> hq : 0 < q
> b n h : ℕ
> hl : 0 ≤ ↑b - ((↑h + 2) ^ 2 - q) / s
> hu : ↑b - ((↑h + 2) ^ 2 - q) / s < 1
> ⊢ b ≤ n ↔ (↑h + 2) ^ 2 - ↑n * s ≤ q

- `far_copy` · line 43 · unverified · axioms unavailable

```lean
lemma far_copy {D : ℕ → ℤ}
    (ht : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → D (L+d) = D L)
    (N M : ℕ) :
    ∃ d : ℕ, M ≤ d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → D (L+d) = D L
```

- `affine` · line 58 · unverified · axioms unavailable

```lean
lemma affine (B : ℕ → ℕ) (s q : ℝ) {N d : ℕ} :
    let E (L : ℕ)
```

- `near_top` · line 90 · unverified · axioms unavailable

```lean
lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε
```

- `flat` · line 99 · unverified · axioms unavailable

```lean
lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε
```

- `no_advance` · line 121 · unverified · axioms unavailable

```lean
lemma no_advance (B : ℕ → ℕ) (s q : ℝ) :
    let E (L : ℕ)
```

- `switch_floor` · line 153 · unverified · axioms unavailable

```lean
lemma switch_floor {s q : ℝ} (hs : 0 < s) (hq : 0 < q)
    {b n h : ℕ} (hl : 0 ≤ (b:ℝ) - (((h:ℝ)+2)^2-q)/s)
    (hu : (b:ℝ) - (((h:ℝ)+2)^2-q)/s < 1) :
    b ≤ n ↔ (h:ℤ) < ⌊Real.sqrt (s*n+q)-1⌋
```

- `main` · line 170 · unverified · axioms unavailable

```lean
theorem main : H1 → H2 → H3 → OMA.R_oeis_a259899_R1.H3
```

### [`ReductionSteps.lean`](lean/ReductionSteps.lean)

**verified (not standalone, imports `salvage.lean`).**

- `OMA.R_oeis_a259899_R1_H3_R1.far_copy` · line 41 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.far_copy {D : ℕ → ℤ}
  (ht : ∀ (N : ℕ), ∃ d, 0 < d ∧ ∀ (L : ℕ), 3 ≤ L → L ≤ N → D (L + d) = D L) (N M : ℕ) :
  ∃ d, M ≤ d ∧ ∀ (L : ℕ), 3 ≤ L → L ≤ N → D (L + d) = D L
```

- `OMA.R_oeis_a259899_R1_H3_R1.affine` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.affine (B : ℕ → ℕ) (s q : ℝ) {N d : ℕ} :
  have E := fun L => ↑(B L) - (↑L ^ 2 - q) / s;
  have A := fun L => ↑(B (L + 2)) - 2 * ↑(B (L + 1)) + ↑(B L);
  (∀ (L : ℕ), 3 ≤ L → L ≤ N → A (L + d) = A L) → ∃ a b, ∀ (L : ℕ), 3 ≤ L → L ≤ N → E (L + d) - E L = ↑L * a + b
```

- `OMA.R_oeis_a259899_R1_H3_R1.near_top` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.near_top {E : ℕ → ℝ} (h : ∀ (L : ℕ), 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
  ∃ J, 3 ≤ J ∧ ∀ (L : ℕ), 3 ≤ L → E L < E J + ε
```

- `OMA.R_oeis_a259899_R1_H3_R1.flat` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4 * (↑i + ↑j) < (↑N - 3) * ε)
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N → |↑L * a + b| ≤ 2) : |↑i * a + b - (↑j * a + b)| < ε
```

- `OMA.R_oeis_a259899_R1_H3_R1.no_advance` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.no_advance (B : ℕ → ℕ) (s q : ℝ) :
  have E := fun L => ↑(B L) - (↑L ^ 2 - q) / s;
  have A := fun L => ↑(B (L + 2)) - 2 * ↑(B (L + 1)) + ↑(B L);
  (∀ (L : ℕ), 3 ≤ L → -1 ≤ E L ∧ E L < 1) →
    (∀ (ε : ℝ), 0 < ε → ∃ M, ∀ (L : ℕ), M ≤ L → -ε ≤ E L) →
      (∀ (N : ℕ), ∃ d, 0 < d ∧ ∀ (L : ℕ), 3 ≤ L → L ≤ N → A (L + d) = A L) → ∀ (i : ℕ), 3 ≤ i → 0 ≤ E i
```

- `OMA.R_oeis_a259899_R1_H3_R1.switch_floor` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.switch_floor {s q : ℝ} (hs : 0 < s) (hq : 0 < q) {b n h : ℕ}
  (hl : 0 ≤ ↑b - ((↑h + 2) ^ 2 - q) / s) (hu : ↑b - ((↑h + 2) ^ 2 - q) / s < 1) : b ≤ n ↔ ↑h < ⌊√(s * ↑n + q) - 1⌋
```

- `OMA.R_oeis_a259899_R1_H3_R1.main` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.main :
  OMA.R_oeis_a259899_R1_H3_R1.H1 →
    OMA.R_oeis_a259899_R1_H3_R1.H2 → OMA.R_oeis_a259899_R1_H3_R1.H3 → OMA.R_oeis_a259899_R1.H3
```

- `OMA.R_oeis_a259899_R1_H3_R1.spectral_step` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.spectral_step : OMA.R_oeis_a259899_R1_H3_R1.H1
```

- `OMA.R_oeis_a259899_R1_H3_R1.analytic_step` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.analytic_step : OMA.R_oeis_a259899_R1_H3_R1.H2
```

- `OMA.R_oeis_a259899_R1_H3_R1.integer_step` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.integer_step : OMA.R_oeis_a259899_R1_H3_R1.H3 ↔ HeightSwitch.Repeat.Twice
```

- `OMA.R_oeis_a259899_R1_H3_R1.exact_remaining` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.exact_remaining : OMA.R_oeis_a259899_R1_H3_R1.H3 ↔ OMA.R_oeis_a259899_R1.H3
```

- `OMA.R_oeis_a259899_R1_H3_R1.verified_blocks` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1_H3_R1.verified_blocks (N : ℕ) :
  N ≤ 10 ^ 2048 →
    ∃ d, 0 < d ∧ ∀ (L : ℕ), 3 ≤ L → L ≤ N → HeightSwitch.Repeat.letter (L + d) = HeightSwitch.Repeat.letter L
```

### [`Results.lean`](lean/Results.lean)

**verified (not standalone, imports `Finite.lean`, `Small.lean`).**

- `HeightSwitch.Wide.through_1000` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.through_1000 :
  ∃ K q,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧
          ∀ (n : ℕ),
            1 ≤ n →
              n ≤ 10 ^ 1000 →
                ∃ m,
                  1 ≤ m ∧
                    m ≤ n ∧ ↑m = ⌊√(K ^ 2 * ↑n + q) - 1⌋ ∧ HeightSwitch.Local.Left n m ∧ HeightSwitch.Local.Right n m
```

- `HeightSwitch.Wide.integer_test` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔
    ∀ (h : ℕ),
      18 * 10 ^ 499 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

### [`Return.lean`](lean/Return.lean)

**verified (not standalone, imports `Word.lean`).**

- `HeightSwitch.Repeat.affine` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.affine {N d : ℕ} (s : ℝ)
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N → HeightSwitch.Repeat.letter (L + d) = HeightSwitch.Repeat.letter L) :
  ∃ a b, ∀ (L : ℕ), 3 ≤ L → L ≤ N → HeightSwitch.Repeat.diff s (L + d) - HeightSwitch.Repeat.diff s L = ↑L * a + b
```

- `HeightSwitch.Repeat.near_top` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.near_top {E : ℕ → ℝ} (h : ∀ (L : ℕ), 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
  ∃ J, 3 ≤ J ∧ ∀ (L : ℕ), 3 ≤ L → E L < E J + ε
```

- `HeightSwitch.Repeat.flat` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4 * (↑i + ↑j) < (↑N - 3) * ε)
  (h : ∀ (L : ℕ), 3 ≤ L → L ≤ N → |↑L * a + b| ≤ 2) : |↑i * a + b - (↑j * a + b)| < ε
```

- `HeightSwitch.Repeat.of_recurrent` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.of_recurrent (h : HeightSwitch.Repeat.Recurrent) : H3
```

- `HeightSwitch.Repeat.recurrence_criterion` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.recurrence_criterion : H3 ↔ HeightSwitch.Repeat.Recurrent
```

- `HeightSwitch.Repeat.twice_criterion` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.twice_criterion : H3 ↔ HeightSwitch.Repeat.Twice
```

### [`Reverse.lean`](lean/Reverse.lean)

**verified (not standalone, imports `Stride.lean`).**

- `HeightSwitch.Four.area0` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.area0 (s : ℝ) (L d : ℕ) :
  have a := HeightSwitch.Four.r s L + 1;
  have b := HeightSwitch.Four.r s (L + d);
  have c := HeightSwitch.Four.r s (L + 2 * d) + 1;
  ∃ z, ↑z = ↑d * (4 * b - 3 * a - c) - 2 * ↑L * (c - 2 * b + a)
```

- `HeightSwitch.Four.area0_bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.area0_bound {L d a b c : ℝ} (hl : 0 ≤ L) (hd : HeightSwitch.Four.huge ≤ d) (ha : 0 < a) (hb : 0 < b)
  (hc : 0 < c) (hu : (L + d) ^ 2 * (a + 3 * c) < 0.42) (hv : (L + d) ^ 2 * b < 0.105) :
  |d * (4 * b - 3 * a - c) - 2 * L * (c - 2 * b + a)| < 1
```

- `HeightSwitch.Four.first_lower` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.first_lower {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L) :
  8e-2 < (↑L ^ 2 + 10) * (HeightSwitch.Four.r (K ^ 2) L + 1)
```

- `HeightSwitch.Four.curved0` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.curved0 {L d c x y z : ℝ} (hl : HeightSwitch.Four.huge ≤ L) (hd : HeightSwitch.Four.huge ≤ d)
  (hc : 8e-2 ≤ c) (hx : c - HeightSwitch.Four.eps L ≤ L ^ 2 * x) (hy : (L + d) ^ 2 * y ≤ c + HeightSwitch.Four.eps L)
  (hz : c - HeightSwitch.Four.eps L ≤ (L + 2 * d) ^ 2 * z) : d * (4 * y - 3 * x - z) - 2 * L * (z - 2 * y + x) ≠ 0
```

### [`Roots.lean`](lean/Roots.lean)

**verified.**

No named theorems or lemmas found.

### [`Rows.lean`](lean/Rows.lean)

**verified (not standalone, imports `Dual.lean`).**

- `HeightSwitch.RowGap.good` · line 12 · verified · axioms `propext`

```lean
HeightSwitch.RowGap.good :
  HeightSwitch.RowGap.T < HeightSwitch.RowGap.M ∧
    HeightSwitch.RowGap.M < 2 * HeightSwitch.RowGap.T ∧
      HeightSwitch.RowGap.M.Coprime HeightSwitch.RowGap.P ∧
        -HeightSwitch.Wide.Bounds.S <
            100 * ↑HeightSwitch.RowGap.T *
              (↑HeightSwitch.RowGap.M * HeightSwitch.Wide.Lattice.betweenS.lo -
                ↑HeightSwitch.RowGap.P * HeightSwitch.Wide.Bounds.S) ∧
          100 * ↑HeightSwitch.RowGap.T *
              (↑HeightSwitch.RowGap.M * HeightSwitch.Wide.Lattice.betweenS.hi -
                ↑HeightSwitch.RowGap.P * HeightSwitch.Wide.Bounds.S) <
            HeightSwitch.Wide.Bounds.S
```

- `HeightSwitch.RowGap.bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  100 * ↑HeightSwitch.RowGap.T * |↑HeightSwitch.RowGap.M * K ^ 2 - ↑HeightSwitch.RowGap.P| < 1
```

- `HeightSwitch.RowGap.lower_bound` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.lower_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {d : ℕ} (hd : 0 < d)
  (hd' : d ≤ HeightSwitch.RowGap.T) (z : ℤ) : 0.4 < ↑HeightSwitch.RowGap.T * |K ^ 2 * ↑d - ↑z|
```

- `HeightSwitch.RowGap.small` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i : ℕ}
  (hi : HeightSwitch.Gaps.Bad (K ^ 2) i) :
  0 < ↑HeightSwitch.RowGap.T * HeightSwitch.Gaps.R (K ^ 2) i ∧
    ↑HeightSwitch.RowGap.T * HeightSwitch.Gaps.R (K ^ 2) i < 0.105
```

- `HeightSwitch.RowGap.separation` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.separation {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ}
  (hi : HeightSwitch.Gaps.Bad (K ^ 2) i) (hj : HeightSwitch.Gaps.Bad (K ^ 2) j) (hij : i < j) : i + 10 ^ 1000 < j
```

- `HeightSwitch.RowGap.strict_short` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.RowGap.strict_short {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j : ℕ} (hi : 1 ≤ i)
  (hij : i < j) (hu : j ≤ i + 10 ^ 1000) : K ^ 2 < ↑(HeightSwitch.Chords.chord i j)
```

### [`Scale.lean`](lean/Scale.lean)

**verified (not standalone, imports `First.lean`).**

- `HeightSwitch.Dilation.dilate_phase` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
  ∃ D, N ≤ D ∧ ∃ z, 0 ≤ ↑z - (↑D ^ 2 - 1) * α ∧ ↑z - (↑D ^ 2 - 1) * α < δ
```

- `HeightSwitch.Dilation.x_mul` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
  HeightSwitch.Dilation.x s (D * L) = HeightSwitch.Dilation.x s L + (↑z - HeightSwitch.Dilation.delta s D z) * ↑L ^ 2
```

- `HeightSwitch.Dilation.large` · line 40 · verified · axioms none

```lean
HeightSwitch.Dilation.large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D * L
```

- `HeightSwitch.Dilation.match_gain` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.match_gain {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (ht : H3) {L : ℕ}
  (hl : 3 ≤ L) :
  ∃ ε,
    0 < ε ∧
      ∀ (D : ℕ),
        1 ≤ D →
          ∀ (z : ℤ),
            0 ≤ HeightSwitch.Dilation.delta (K ^ 2) D z →
              HeightSwitch.Dilation.delta (K ^ 2) D z < ε → HeightSwitch.Dilation.gain D L = z * ↑L ^ 2
```

- `HeightSwitch.Dilation.pair_repeat` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.pair_repeat {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (ht : H3) (L J N : ℕ)
  (hl : 3 ≤ L) (hj : 3 ≤ J) :
  ∃ D, N ≤ D ∧ 1 ≤ D ∧ ∃ z, HeightSwitch.Dilation.gain D L = z * ↑L ^ 2 ∧ HeightSwitch.Dilation.gain D J = z * ↑J ^ 2
```

- `HeightSwitch.Dilation.from_pairs` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.from_pairs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hp : HeightSwitch.Dilation.Balanced) : H3
```

- `HeightSwitch.Dilation.integer_criterion` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Dilation.integer_criterion : H3 ↔ HeightSwitch.Dilation.Balanced
```

### [`Screen.lean`](lean/Screen.lean)

**verified (not standalone, imports `Total2.lean`).**

- `HeightSwitch.Uniform.state_of_small` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.state_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ}
  (hn : 10 ^ 6 ≤ n) (hr : 0 < HeightSwitch.residual (K ^ 2) n h) (hu : HeightSwitch.scaled (K ^ 2) n h ≤ 1) :
  HeightSwitch.Uniform.State (K ^ 2) n h
```

- `HeightSwitch.Uniform.down_scaled` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.down_scaled {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.width n * HeightSwitch.Uniform.downR (K ^ 2) n < 0.105
```

- `HeightSwitch.Uniform.up_scaled` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.up_scaled {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  8e-2 < HeightSwitch.width n * HeightSwitch.Uniform.up (K ^ 2) n
```

### [`Sieve.lean`](lean/unverified/Sieve.lean)

**unverified (not standalone, imports `Sign.lean`) — fails.**

First error

> 20-minute limit reached

- `clearRun_spec` · line 60 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 70 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 95 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 118 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 126 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 151 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 167 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 189 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 197 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 209 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 242 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `certified_1000` · line 245 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

### [`Sign.lean`](lean/Sign.lean)

**verified (not standalone, imports `Prec.lean`).**

- `HeightSwitch.Wide.Lattice.sign_cert` · line 9 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.sign_cert :
  (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.baseB HeightSwitch.Wide.Lattice.leftS) 43).hi <
      -10 ^ 15 ∧
    10 ^ 15 <
        (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.baseB HeightSwitch.Wide.Lattice.rightS)
            43).lo ∧
      10 ^ 15 <
          (HeightSwitch.Wide.Lattice.firstBoxes
              (HeightSwitch.Wide.Lattice.testB HeightSwitch.Wide.Lattice.betweenS HeightSwitch.Wide.Lattice.leftQ)
              43).lo ∧
        (HeightSwitch.Wide.Lattice.firstBoxes
              (HeightSwitch.Wide.Lattice.testB HeightSwitch.Wide.Lattice.betweenS HeightSwitch.Wide.Lattice.rightQ)
              43).hi <
          -10 ^ 15
```

- `HeightSwitch.Wide.Lattice.far_terms` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.far_terms {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  1000 * ((↑j + 44) ^ 10 * rexp (-((↑j + 44) ^ 2 * s))) ≤ 1 / ↑HeightSwitch.Wide.Bounds.S * (1 / 2) ^ j
```

- `HeightSwitch.Wide.Lattice.far_fit` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.far_fit {s v : ℝ} (hs : 8 / 3 ≤ s) (f : ℝ → ℝ) (g : ℕ → HeightSwitch.Wide.Bounds.Box)
  (hf : HasSum (fun j => f (↑j + 1)) v) (hb : ∀ (a : ℝ), 44 ≤ a → |f a| ≤ 1000 * (a ^ 10 * rexp (-(a ^ 2 * s))))
  (hg : ∀ (a : ℕ), HeightSwitch.Wide.Bounds.Fits (g a) (f ↑a)) :
  HeightSwitch.Wide.Bounds.Fits (HeightSwitch.Wide.Lattice.firstBoxes g 43 + { lo := -2, hi := 2 }) v
```

- `HeightSwitch.Wide.Lattice.base_eval` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.base_eval {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Wide.Bounds.Fits x s)
  (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  HeightSwitch.Wide.Bounds.Fits
    (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.baseB x) 43 + { lo := -2, hi := 2 })
    (-deriv heightDensity √s)
```

- `HeightSwitch.Wide.Lattice.test_eval` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.test_eval {x y : HeightSwitch.Wide.Bounds.Box} {s q : ℝ}
  (hx : HeightSwitch.Wide.Bounds.Fits x s) (hy : HeightSwitch.Wide.Bounds.Fits y q) (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4)
  (hq : 3 ≤ q) (hq' : q ≤ 4) :
  HeightSwitch.Wide.Bounds.Fits
    (HeightSwitch.Wide.Lattice.firstBoxes (HeightSwitch.Wide.Lattice.testB x y) 43 + { lo := -2, hi := 2 })
    (-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q))
```

- `HeightSwitch.Wide.Lattice.neg_of_cert` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.neg_of_cert {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Wide.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : x.hi < -10 ^ 15) : s < 0
```

- `HeightSwitch.Wide.Lattice.pos_of_cert` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.pos_of_cert {x : HeightSwitch.Wide.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Wide.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : 10 ^ 15 < x.lo) : 0 < s
```

- `HeightSwitch.Wide.Lattice.val_ok` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.val_ok (b : HeightSwitch.Wide.Bounds.Box) (hb : b.lo = b.hi) :
  HeightSwitch.Wide.Bounds.Fits b (HeightSwitch.Wide.Lattice.val b.lo)
```

- `HeightSwitch.Wide.Lattice.val_s` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.val_s {z : ℤ}
  (h : 8 * HeightSwitch.Wide.Bounds.S ≤ 3 * z ∧ 4 * z ≤ 11 * HeightSwitch.Wide.Bounds.S) :
  8 / 3 ≤ HeightSwitch.Wide.Lattice.val z ∧ HeightSwitch.Wide.Lattice.val z ≤ 11 / 4
```

- `HeightSwitch.Wide.Lattice.val_q` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.val_q {z : ℤ} (h : 3 * HeightSwitch.Wide.Bounds.S ≤ z ∧ z ≤ 4 * HeightSwitch.Wide.Bounds.S) :
  3 ≤ HeightSwitch.Wide.Lattice.val z ∧ HeightSwitch.Wide.Lattice.val z ≤ 4
```

- `HeightSwitch.Wide.Lattice.fine_bounds` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS (K ^ 2) ∧
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi }
      (HeightSwitch.shiftQ (K ^ 2))
```

### [`Small.lean`](lean/Small.lean)

**verified (not standalone, imports `Sparse.lean`).**

- `HeightSwitch.Envelope.small_check` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.small_check (h : ℕ) : h ∈ Icc 1 100 → HeightSwitch.Envelope.guard h
```

- `HeightSwitch.Envelope.slope_bounds` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.slope_bounds :
  0 < HeightSwitch.Threshold.cutoff (-2) ∧
    HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.Threshold.cutoff 3 ∧
      HeightSwitch.Threshold.cutoff 3 < 0.105 ∧
        HeightSwitch.Threshold.cutoff 3 = HeightSwitch.Threshold.cutoff 2 + 1 / 10 ^ 160 ∧
          HeightSwitch.Threshold.cutoff 3 - HeightSwitch.Threshold.cutoff (-2) = 5 / 10 ^ 160
```

- `HeightSwitch.Envelope.small_residual` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.small_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h n : ℕ}
  (hh : 1 ≤ h) (hu : h ≤ 100) (hn : n = HeightSwitch.previous (K ^ 2) h) :
  0.105 < (↑n + 3) * HeightSwitch.residual (K ^ 2) n h
```

- `HeightSwitch.Envelope.previous_grid` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.previous_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ}
  (hh : 2 ≤ h) (hn : n = HeightSwitch.previous (K ^ 2) h) :
  HeightSwitch.grid (K ^ 2) h ≤ (↑n + 3) * HeightSwitch.residual (K ^ 2) n h ∧
    ↑n * HeightSwitch.residual (K ^ 2) n h ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Envelope.lower_aux` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.lower_aux {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hl : n = HeightSwitch.previous (K ^ 2) h) (hw : h < n → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h) :
  HeightSwitch.Threshold.cutoff (-2) < (↑n + 3) * HeightSwitch.residual (K ^ 2) n h
```

- `HeightSwitch.Envelope.lower_residual` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.lower_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : 1 ≤ n) : HeightSwitch.Threshold.cutoff (-2) < (↑n + 3) * HeightSwitch.residual (K ^ 2) n (modalHeight n)
```

- `HeightSwitch.Envelope.upper_residual` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.upper_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : 1 ≤ n) : (↑n + 3) * HeightSwitch.Gaps.R (K ^ 2) n ≤ HeightSwitch.Threshold.cutoff 3
```

- `HeightSwitch.Envelope.bracket` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.bracket {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Envelope.refined (K ^ 2) (HeightSwitch.Threshold.cutoff (-2)) n ≤ ↑(modalHeight n) ∧
    ↑(modalHeight n) ≤ HeightSwitch.Envelope.refined (K ^ 2) (HeightSwitch.Threshold.cutoff 3) n
```

- `HeightSwitch.Envelope.exact_prediction` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.exact_prediction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔ ∀ (n : ℕ), 1 ≤ n → ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Envelope.prediction_mono` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.prediction_mono {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {c : ℝ}
  (hc : 0 ≤ c) (n : ℕ) : HeightSwitch.guess (K ^ 2) n ≤ HeightSwitch.Envelope.refined (K ^ 2) c n
```

- `HeightSwitch.Envelope.necessary` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.necessary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (ht : H3) (n : ℕ)
  (hn : 1 ≤ n) :
  HeightSwitch.Envelope.refined (K ^ 2) (HeightSwitch.Threshold.cutoff (-2)) n = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Envelope.sufficient` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.sufficient {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (ht :
    ∀ (n : ℕ),
      1 ≤ n →
        HeightSwitch.Envelope.refined (K ^ 2) (HeightSwitch.Threshold.cutoff 3) n = HeightSwitch.guess (K ^ 2) n) :
  H3
```

- `HeightSwitch.Envelope.uniform_envelope` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Envelope.uniform_envelope :
  ∃ K q c,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧
          0.10471295192345 < c ∧
            c < 0.10471295192346 ∧
              ∀ (n : ℕ),
                1 ≤ n →
                  ∃ m,
                    1 ≤ m ∧
                      m ≤ n ∧
                        ⌊√(K ^ 2 * ↑n + q + c / (↑n + 3)) - 1⌋ ≤ ↑m ∧
                          ↑m ≤ ⌊√(K ^ 2 * ↑n + q + (c + 5 / 10 ^ 160) / (↑n + 3)) - 1⌋ ∧
                            HeightSwitch.Local.Left n m ∧ HeightSwitch.Local.Right n m
```

### [`Sparse.lean`](lean/Sparse.lean)

**verified (not standalone, imports `Gaps.lean`).**

- `HeightSwitch.Gaps.choose_scale` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e) (h₁ : 10 * ↑C ^ 2 * (↑N + 1) * e < 1)
  (h₂ : 100 * ↑C ^ 4 * ↑d * e < 1) :
  ∃ M, N ≤ M ∧ 10 * ↑C ^ 2 * ↑d < ↑M ∧ 1 ≤ 10 * ↑C ^ 2 * ↑M * e ∧ 10 * ↑C ^ 2 * ↑M * e < 2
```

- `HeightSwitch.Gaps.integer_separation` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
  (h : |↑d * (HeightSwitch.Gaps.R s u - HeightSwitch.Gaps.R s v)| < 0.2) (h' : |(↑v - ↑u) * (↑d * s - ↑p)| < 0.5) :
  ↑d * (HeightSwitch.Gaps.R s u - HeightSwitch.Gaps.R s v) = (↑v - ↑u) * (↑d * s - ↑p)
```

- `HeightSwitch.Gaps.rational_finite` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.rational_finite {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hi : ¬Irrational (K ^ 2)) : ∀ᶠ (n : ℕ) in atTop, ¬HeightSwitch.Gaps.Bad (K ^ 2) n
```

- `HeightSwitch.Gaps.dense_irrational` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.dense_irrational {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {N C : ℕ}
  (h : HeightSwitch.Gaps.Dense (K ^ 2) N C) : Irrational (K ^ 2)
```

- `HeightSwitch.Gaps.scale_forbidden` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.scale_forbidden {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {C M u v d : ℕ}
  {p : ℤ} (hc : 1 ≤ C) (hu : HeightSwitch.Gaps.Bad (K ^ 2) u) (hv : HeightSwitch.Gaps.Bad (K ^ 2) v) (hu' : M ≤ u)
  (hv' : 2 * u ≤ v) (hv'' : v ≤ 2 * C ^ 2 * M) (ht : 10 * ↑C ^ 2 * ↑d < ↑M)
  (hl : 1 ≤ 10 * ↑C ^ 2 * ↑M * |↑d * K ^ 2 - ↑p|) (hh : 10 * ↑C ^ 2 * ↑M * |↑d * K ^ 2 - ↑p| < 2) : False
```

- `HeightSwitch.Gaps.no_small_approx` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.no_small_approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {N C d : ℕ} {p : ℤ}
  (hc : 1 ≤ C) (h : HeightSwitch.Gaps.Dense (K ^ 2) N C) (hd : 0 < d)
  (h₁ : 10 * ↑C ^ 2 * (↑N + 1) * |↑d * K ^ 2 - ↑p| < 1) (h₂ : 100 * ↑C ^ 4 * ↑d * |↑d * K ^ 2 - ↑p| < 1) : False
```

- `HeightSwitch.Gaps.bounded_type` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.bounded_type {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {N C : ℕ} (hc : 1 ≤ C)
  (h : HeightSwitch.Gaps.Dense (K ^ 2) N C) : HeightSwitch.Gaps.BadlyApproximable (K ^ 2)
```

- `HeightSwitch.Gaps.multiplicative_gap` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.multiplicative_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {N C i j : ℕ}
  (hc : 1 ≤ C) (h : HeightSwitch.Gaps.Dense (K ^ 2) N C) (hi : HeightSwitch.Gaps.Bad (K ^ 2) i)
  (hj : HeightSwitch.Gaps.Bad (K ^ 2) j) (hij : i < j) (hi' : 2 * C ^ 2 * (N + 1) ≤ i) : 9 * i < 100 * C ^ 4 * (j - i)
```

- `HeightSwitch.Gaps.gap_alternative` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Gaps.gap_alternative {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (C : ℕ) (hc : 1 ≤ C) :
  (∀ (N : ℕ),
      ∃ M, N ≤ M ∧ 1 ≤ M ∧ ∀ (n : ℕ), M ≤ n → n ≤ C * M → HeightSwitch.Local.Pass n (HeightSwitch.guess (K ^ 2) n)) ∨
    HeightSwitch.Gaps.BadlyApproximable (K ^ 2) ∧
      ∃ L,
        ∀ (i j : ℕ),
          L ≤ i →
            i < j → HeightSwitch.Gaps.Bad (K ^ 2) i → HeightSwitch.Gaps.Bad (K ^ 2) j → 9 * i < 100 * C ^ 4 * (j - i)
```

### [`Spectrum.lean`](lean/Spectrum.lean)

**verified (not standalone, imports `RDefs.lean`).**

- `DyckSpectrum.telescope` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.telescope (a : ℝ) (d : ℕ) :
  2 * sin (a / 2) * ∑ j ∈ range d, cos ((↑j + 1) * a) = sin ((↑d + 1 / 2) * a) - sin (a / 2)
```

- `DyckSpectrum.cosineSum_value` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2 * (h + 2)) :
  2 * DyckSpectrum.cosineSum h k = -1 - cos (↑k * π)
```

- `DyckSpectrum.cosineSum_skip` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k + 2 < 2 * (h + 2)) :
  DyckSpectrum.cosineSum h k = DyckSpectrum.cosineSum h (k + 2)
```

- `DyckSpectrum.initial` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.initial (h k : ℕ) (hk : k ≤ h) : DyckSpectrum.kernel h 0 (k + 1) = if k = 0 then 1 else 0
```

- `DyckSpectrum.left_boundary` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.left_boundary (h t : ℕ) : DyckSpectrum.kernel h t 0 = 0
```

- `DyckSpectrum.right_boundary` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.right_boundary (h t : ℕ) : DyckSpectrum.kernel h t (h + 2) = 0
```

- `DyckSpectrum.propagate` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.propagate (h t k : ℕ) :
  DyckSpectrum.kernel h (t + 1) (k + 1) = DyckSpectrum.kernel h t k + DyckSpectrum.kernel h t (k + 2)
```

- `DyckSpectrum.paths_left` · line 113 · verified · axioms `propext`

```lean
DyckSpectrum.paths_left (h t : ℕ) : DyckSpectrum.paths h t 0 = 0
```

- `DyckSpectrum.paths_right` · line 114 · verified · axioms `Quot.sound`, `propext`

```lean
DyckSpectrum.paths_right (h t : ℕ) : DyckSpectrum.paths h t (h + 2) = 0
```

- `DyckSpectrum.kernel_eq` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.kernel_eq (h t x : ℕ) (hx : x ≤ h + 2) : DyckSpectrum.kernel h t x = ↑(DyckSpectrum.paths h t x)
```

- `DyckSpectrum.returns` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.returns (h n : ℕ) :
  ↑(DyckSpectrum.paths h (2 * n) 1) =
    2 / (↑h + 2) *
      ∑ j ∈ range (h + 1),
        have a := π * (↑j + 1) / (↑h + 2);
        sin a ^ 2 * (2 * cos a) ^ (2 * n)
```

- `DyckSpectrum.ends_mem` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.ends_mem {h t x : ℕ} (p : Fin (t + 1) → Fin (h + 1)) :
  p ∈ DyckSpectrum.ends h t x ↔ ↑(p 0) = 0 ∧ DyckSpectrum.edges p ∧ ↑(p (Fin.last t)) + 1 = x
```

- `DyckSpectrum.edges_snoc` · line 157 · verified · axioms `Quot.sound`, `propext`

```lean
DyckSpectrum.edges_snoc {h t : ℕ} (p : Fin (t + 1) → Fin (h + 1)) (v : Fin (h + 1)) :
  DyckSpectrum.edges (Fin.snoc p v) ↔ DyckSpectrum.edges p ∧ (↑(p (Fin.last t)) + 1 = ↑v ∨ ↑v + 1 = ↑(p (Fin.last t)))
```

- `DyckSpectrum.ends_succ` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.ends_succ {h t k : ℕ} (hk : k ≤ h) :
  #(DyckSpectrum.ends h (t + 1) (k + 1)) = #(DyckSpectrum.ends h t k) + #(DyckSpectrum.ends h t (k + 2))
```

- `DyckSpectrum.ends_bound` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.ends_bound {h t x : ℕ} (p : Fin (t + 1) → Fin (h + 1)) (hp : p ∈ DyckSpectrum.ends h t x) :
  1 ≤ x ∧ x ≤ h + 1
```

- `DyckSpectrum.word_count` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.word_count (h t x : ℕ) : #(DyckSpectrum.ends h t x) = DyckSpectrum.paths h t x
```

- `DyckSpectrum.travel` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.travel {h t : ℕ} (p : Fin (t + 1) → Fin (h + 1)) (he : DyckSpectrum.edges p) (i j : Fin (t + 1)) :
  i ≤ j → ↑(p j) ≤ ↑(p i) + (↑j - ↑i) ∧ ↑(p i) ≤ ↑(p j) + (↑j - ↑i)
```

- `DyckSpectrum.midpoint_bound` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.midpoint_bound {h n : ℕ} (p : Fin (2 * n + 1) → Fin (h + 1)) (hp : p ∈ DyckSpectrum.ends h (2 * n) 1)
  (i : Fin (2 * n + 1)) : ↑(p i) ≤ n
```

- `DyckSpectrum.resize_val` · line 288 · verified · axioms `Quot.sound`, `propext`

```lean
DyckSpectrum.resize_val {t u h : ℕ} (p : Fin (t + 1) → Fin (u + 1)) (hp : ∀ (i : Fin (t + 1)), ↑(p i) ≤ h)
  (i : Fin (t + 1)) : ↑(DyckSpectrum.resize h p i) = ↑(p i)
```

- `DyckSpectrum.move_end` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.move_end {u h t x : ℕ} {p : Fin (t + 1) → Fin (u + 1)} (hp : p ∈ DyckSpectrum.ends u t x)
  (hb : ∀ (i : Fin (t + 1)), ↑(p i) ≤ h) : DyckSpectrum.resize h p ∈ DyckSpectrum.ends h t x
```

- `DyckSpectrum.capped_card` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.capped_card (n h : ℕ) : #(DyckSpectrum.capped n h) = #(DyckSpectrum.ends h (2 * n) 1)
```

- `DyckSpectrum.layer` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.layer (n k : ℕ) :
  OMA.S_oeis_a259899.dyckHeightCount n (k + 1) + #(DyckSpectrum.capped n k) = #(DyckSpectrum.capped n (k + 1))
```

- `DyckSpectrum.height_spectral` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DyckSpectrum.height_spectral (n k : ℕ) :
  ↑(OMA.S_oeis_a259899.dyckHeightCount n (k + 1)) =
    DyckSpectrum.kernel (k + 1) (2 * n) 1 - DyckSpectrum.kernel k (2 * n) 1
```

- `spectralH1` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
spectralH1 : OMA.R_oeis_a259899_R1.H1
```

### [`Split.lean`](lean/Split.lean)

**verified (not standalone, imports `Sign.lean`).**

- `HeightSwitch.Wide.Lattice.clearRun_spec` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ}
  (ht : HeightSwitch.Wide.Lattice.clearRun A B M v d j = true) (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) :
  HeightSwitch.Wide.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Wide.Lattice.excluded` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B ^ 2 < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Wide.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Wide.Lattice.band_impossible` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
  (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Wide.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S)
  (h₂ :
    2 * ↑A ^ 2 * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Wide.Bounds.S) ≤
      2 * ↑A ^ 2 * HeightSwitch.Wide.Lattice.upper p M B + ↑p * HeightSwitch.Wide.Bounds.S) :
  False
```

- `HeightSwitch.Wide.Lattice.mul_interval` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Wide.Lattice.threat_impossible` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_impossible {s q : ℝ}
  (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B) (ht : HeightSwitch.Wide.Lattice.band A B p M v = true)
  (he : HeightSwitch.Wide.Lattice.Threat s q L) : False
```

- `HeightSwitch.Wide.Lattice.scan_safe` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Wide.Bounds.Fits HeightSwitch.Wide.Lattice.betweenS s)
  (hq :
    HeightSwitch.Wide.Bounds.Fits
      { lo := HeightSwitch.Wide.Lattice.leftQ.lo, hi := HeightSwitch.Wide.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Wide.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L)
  (hr : L < HeightSwitch.Wide.Lattice.scan c A fuel) : ¬HeightSwitch.Wide.Lattice.Threat s q L
```

- `HeightSwitch.Wide.Lattice.threat_of_small` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Wide.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Wide.Lattice.block_safe` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.block_safe {i j : ℕ} (h : HeightSwitch.Wide.Lattice.Block i j) (L : ℕ) :
  HeightSwitch.Wide.Lattice.Safe L i j
```

- `HeightSwitch.Wide.Lattice.Safe.join` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.Safe.join {i j k L : ℕ} (h : HeightSwitch.Wide.Lattice.Safe L i j)
  (g : HeightSwitch.Wide.Lattice.Safe L j k) : HeightSwitch.Wide.Lattice.Safe L i k
```

- `HeightSwitch.Wide.Lattice.band0` · line 225 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band0 : HeightSwitch.Wide.Lattice.Block 0 160
```

- `HeightSwitch.Wide.Lattice.band160` · line 228 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band160 : HeightSwitch.Wide.Lattice.Block 160 320
```

- `HeightSwitch.Wide.Lattice.band320` · line 231 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band320 : HeightSwitch.Wide.Lattice.Block 320 480
```

- `HeightSwitch.Wide.Lattice.band480` · line 234 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band480 : HeightSwitch.Wide.Lattice.Block 480 640
```

- `HeightSwitch.Wide.Lattice.band640` · line 237 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band640 : HeightSwitch.Wide.Lattice.Block 640 800
```

- `HeightSwitch.Wide.Lattice.band800` · line 240 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band800 : HeightSwitch.Wide.Lattice.Block 800 960
```

- `HeightSwitch.Wide.Lattice.band960` · line 243 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band960 : HeightSwitch.Wide.Lattice.Block 960 1120
```

- `HeightSwitch.Wide.Lattice.band1120` · line 246 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1120 : HeightSwitch.Wide.Lattice.Block 1120 1280
```

- `HeightSwitch.Wide.Lattice.band1280` · line 249 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1280 : HeightSwitch.Wide.Lattice.Block 1280 1440
```

- `HeightSwitch.Wide.Lattice.band1440` · line 252 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1440 : HeightSwitch.Wide.Lattice.Block 1440 1600
```

- `HeightSwitch.Wide.Lattice.band1600` · line 255 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1600 : HeightSwitch.Wide.Lattice.Block 1600 1760
```

- `HeightSwitch.Wide.Lattice.band1760` · line 258 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.band1760 : HeightSwitch.Wide.Lattice.Block 1760 1921
```

- `HeightSwitch.Wide.Lattice.grid_prefix` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Wide.Lattice.known_prefix` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 1 ≤ h) (hu : h + 2 < HeightSwitch.Wide.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Wide.Lattice.long_prefix` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Wide.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Wide.Lattice.covered` · line 313 · verified · axioms `propext`

```lean
HeightSwitch.Wide.Lattice.covered : 18 * (10 ^ 249) ^ 2 * 10 < HeightSwitch.Wide.Lattice.limit
```

- `HeightSwitch.Wide.Lattice.certified_1000` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Wide.Lattice.certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ)
  (hn : 1 ≤ n) (hu : n ≤ (10 ^ 200) ^ 5) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

### [`Squeeze.lean`](lean/Squeeze.lean)

**verified (not standalone, imports `Tight.lean`).**

- `HeightSwitch.Uniform.after_mode` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
  0 ≤ HeightSwitch.signTest n h
```

- `HeightSwitch.Uniform.criterion` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.Uniform.Common (K ^ 2) c) : H3 ↔ HeightSwitch.Uniform.Safe (K ^ 2) c
```

- `HeightSwitch.Uniform.sandwich` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.sandwich :
  ∃ K q c,
    0 < K ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        0 < q ∧
          HeightSwitch.Threshold.cutoff (-2) ≤ c ∧
            c ≤ HeightSwitch.Threshold.cutoff 3 ∧
              (∀ (n : ℕ),
                  1 ≤ n →
                    ∃ m,
                      1 ≤ m ∧
                        m ≤ n ∧
                          ⌊√(K ^ 2 * ↑n + q + HeightSwitch.Uniform.bot c n) - 1⌋ ≤ ↑m ∧
                            ↑m ≤ ⌊√(K ^ 2 * ↑n + q + HeightSwitch.Uniform.top c n) - 1⌋ ∧
                              HeightSwitch.Local.Left n m ∧ HeightSwitch.Local.Right n m) ∧
                (H3 ↔ HeightSwitch.Uniform.Safe (K ^ 2) c)
```

### [`Stride.lean`](lean/Stride.lean)

**verified (not standalone, imports `Area.lean`).**

- `HeightSwitch.Four.ordered` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.ordered {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L d : ℕ} (hl : 3 ≤ L)
  (h : 4 ≤ HeightSwitch.Four.third L d) :
  HeightSwitch.Four.r (K ^ 2) (L + 3 * d) + 1 < HeightSwitch.Four.r (K ^ 2) L ∧
    3 * (HeightSwitch.Four.r (K ^ 2) (L + d) + 1) + (HeightSwitch.Four.r (K ^ 2) (L + 3 * d) + 1) ≤
      HeightSwitch.Four.r (K ^ 2) L + 3 * HeightSwitch.Four.r (K ^ 2) (L + 2 * d)
```

- `HeightSwitch.Four.moderate` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.moderate (L d : ℕ) (hl : 3 ≤ L) (hd : 32 * d ≤ L ^ 2) : HeightSwitch.Four.third L d ≤ 3
```

- `HeightSwitch.Four.far_criterion` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.far_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (ha : Irrational (K ^ 2)) : H3 ↔ ∀ (L d : ℕ), 10 ^ 2048 ≤ L → L ^ 2 < 32 * d → HeightSwitch.Four.third L d ≤ 3
```

### [`SwitchErr.lean`](lean/SwitchErr.lean)

**verified (not standalone, imports `Cross.lean`).**

- `HeightSwitch.Four.lengths` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.lengths {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {J : ℕ} (h : 3 ≤ J) :
  ↑J ^ 2 ≤ HeightSwitch.width (HeightSwitch.Dilation.first J) * K ^ 2 ∧
    HeightSwitch.width (HeightSwitch.Dilation.first J) * K ^ 2 ≤ ↑J ^ 2 + 10
```

- `HeightSwitch.Four.right_positive` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.right_positive {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {J : ℕ} (h : 3 ≤ J) :
  0 < HeightSwitch.Four.r (K ^ 2) J + 1
```

- `HeightSwitch.Four.left_small` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.left_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {J : ℕ} (h : 3 ≤ J) :
  ↑J ^ 2 * HeightSwitch.Four.r (K ^ 2) J < 0.105
```

- `HeightSwitch.Four.transport` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.transport {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {J L : ℕ} (h : 3 ≤ L)
  (hj : L ≤ J) {c : ℝ} (hc : HeightSwitch.Uniform.Common (K ^ 2) c) :
  ↑J ^ 2 * HeightSwitch.Four.r (K ^ 2) J ≤ c + HeightSwitch.Four.eps ↑L ∧
    c - HeightSwitch.Four.eps ↑L ≤ ↑J ^ 2 * (HeightSwitch.Four.r (K ^ 2) J + 1)
```

### [`T.lean`](lean/T.lean)

**verified (not standalone, imports `First.lean`).**

No named theorems or lemmas found.

### [`Third.lean`](lean/Third.lean)

**verified (not standalone, imports `Trip.lean`).**

- `HeightSwitch.Four.limit_four` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.limit_four {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L d : ℕ} (hl : 3 ≤ L)
  (h : ∀ (j : ℕ), L ≤ j → j ≤ L + 3 * d → HeightSwitch.Dilation.x (K ^ 2) j ≤ ↑(HeightSwitch.Dilation.first j)) :
  HeightSwitch.Four.third L d ≤ 3 ∧ ((∃ z, ↑d * (1 / K ^ 2) = ↑z) → HeightSwitch.Four.third L d = 0)
```

- `HeightSwitch.Four.progression_criterion` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.progression_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔ HeightSwitch.Four.Regular (K ^ 2)
```

- `HeightSwitch.Four.irrational_criterion` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.irrational_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (ha : Irrational (K ^ 2)) : H3 ↔ ∀ (L d : ℕ), 3 ≤ L → 1 ≤ d → HeightSwitch.Four.third L d ≤ 3
```

### [`ThirdD.lean`](lean/ThirdD.lean)

**verified (not standalone, imports `TripD.lean`).**

- `HeightSwitch.Four.limit_four` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.limit_four {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L d : ℕ} (hl : 3 ≤ L)
  (h : ∀ (j : ℕ), L ≤ j → j ≤ L + 3 * d → HeightSwitch.Dilation.x (K ^ 2) j ≤ ↑(HeightSwitch.Dilation.first j)) :
  HeightSwitch.Four.third L d ≤ 3 ∧ ((∃ z, ↑d * (1 / K ^ 2) = ↑z) → HeightSwitch.Four.third L d = 0)
```

- `HeightSwitch.Four.progression_criterion` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.progression_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  H3 ↔ HeightSwitch.Four.Regular (K ^ 2)
```

- `HeightSwitch.Four.irrational_criterion` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.irrational_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (ha : Irrational (K ^ 2)) : H3 ↔ ∀ (L d : ℕ), 3 ≤ L → 1 ≤ d → HeightSwitch.Four.third L d ≤ 3
```

### [`Tight.lean`](lean/Tight.lean)

**verified (not standalone, imports `Fraction.lean`).**

- `HeightSwitch.Uniform.top_bot` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.top_bot {c : ℝ} (n : ℕ) :
  HeightSwitch.Uniform.top c n - HeightSwitch.Uniform.bot c n ≤ 3 * HeightSwitch.Uniform.C / HeightSwitch.width n ^ 2
```

- `HeightSwitch.Uniform.band` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.band {s c : ℝ} (hc : HeightSwitch.Uniform.Common s c) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.downR s n ≤ HeightSwitch.Uniform.top c n ∧
      HeightSwitch.Uniform.bot c n < HeightSwitch.Uniform.up s n ∨
    HeightSwitch.Uniform.up s n ≤ 0
```

- `HeightSwitch.Uniform.tight` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.tight {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ c,
    HeightSwitch.Threshold.cutoff (-2) ≤ c ∧ c ≤ HeightSwitch.Threshold.cutoff 3 ∧ HeightSwitch.Uniform.Common (K ^ 2) c
```

- `HeightSwitch.Uniform.full_band` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.full_band {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {c : ℝ}
  (hc : HeightSwitch.Uniform.Common (K ^ 2) c) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.downR (K ^ 2) n ≤ HeightSwitch.Uniform.top c n ∧
    HeightSwitch.Uniform.bot c n < HeightSwitch.Uniform.up (K ^ 2) n
```

- `HeightSwitch.Uniform.floors` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.floors {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {c : ℝ}
  (hc : HeightSwitch.Uniform.Common (K ^ 2) c) {n : ℕ} (hn : 1 ≤ n) :
  HeightSwitch.Uniform.adjust (K ^ 2) (HeightSwitch.Uniform.bot c n) n ≤ ↑(modalHeight n) ∧
    ↑(modalHeight n) ≤ HeightSwitch.Uniform.adjust (K ^ 2) (HeightSwitch.Uniform.top c n) n
```

### [`Torus.lean`](lean/Torus.lean)

**verified (not standalone, imports `Rows.lean`).**

- `HeightSwitch.Repeat.joint_return` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.joint_return (x : HeightSwitch.Circle) (N : ℕ) :
  0 ∈ closure {y | ∃ m, N ≤ m ∧ HeightSwitch.Repeat.pt x m = y}
```

- `HeightSwitch.Repeat.joint_tiny` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
  ∃ m, N ≤ m ∧ ∃ z w, |↑m * α - ↑z| < δ ∧ |↑m ^ 2 * α - ↑w| < δ
```

### [`Total.lean`](lean/Total.lean)

**verified (not standalone, imports `Blocks.lean`).**

- `HeightSwitch.Uniform.cost` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.cost : 2 * 32 ^ 114 * ↑(Nat.factorial 115) * 27 ≤ (10 ^ 185) ^ 2
```

- `HeightSwitch.Uniform.decay` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  2 * (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1) ≤ (10 ^ 185) ^ 2 * (1 / 2) ^ (j + 1)
```

- `HeightSwitch.Uniform.compare` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h N H : ℕ}
  (h₁ : HeightSwitch.Uniform.State (K ^ 2) n h) (h₂ : HeightSwitch.Uniform.State (K ^ 2) N H) (hn : n ≤ N) :
  HeightSwitch.width n * |HeightSwitch.adjustment (K ^ 2) n h - HeightSwitch.adjustment (K ^ 2) N H| ≤ (10 ^ 185) ^ 2
```

### [`Total2.lean`](lean/Total2.lean)

**verified (not standalone, imports `Blocks.lean`).**

- `HeightSwitch.Uniform.cost` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.cost : 2 * 32 ^ 114 * ↑(Nat.factorial 115) * 27 ≤ (10 ^ 185) ^ 2
```

- `HeightSwitch.Uniform.decay` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  2 * (↑j + 1) ^ 2 * HeightSwitch.Uniform.bound s (↑j + 1) ≤ (10 ^ 185) ^ 2 * (1 / 2) ^ (j + 1)
```

- `HeightSwitch.Uniform.compare` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Uniform.compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h N H : ℕ}
  (h₁ : HeightSwitch.Uniform.State (K ^ 2) n h) (h₂ : HeightSwitch.Uniform.State (K ^ 2) N H) (hn : n ≤ N) :
  HeightSwitch.width n * |HeightSwitch.adjustment (K ^ 2) n h - HeightSwitch.adjustment (K ^ 2) N H| ≤ (10 ^ 185) ^ 2
```

### [`Trip.lean`](lean/Trip.lean)

**verified (not standalone, imports `Four.lean`).**

- `HeightSwitch.Four.trip` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.trip {L d : ℕ} {a b i j k : ℤ}
  (hi : ↑(HeightSwitch.Dilation.first (L + 1 * d)) = HeightSwitch.Four.offset L a b 1 + i)
  (hj : ↑(HeightSwitch.Dilation.first (L + 2 * d)) = HeightSwitch.Four.offset L a b 2 + j)
  (hk : ↑(HeightSwitch.Dilation.first (L + 3 * d)) = HeightSwitch.Four.offset L a b 3 + k) :
  HeightSwitch.Four.third L d = k - 3 * j + 3 * i
```

- `HeightSwitch.Four.rem_eq` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
  HeightSwitch.Dilation.x s (L + k * d) - ↑(HeightSwitch.Four.offset L a b k) =
    HeightSwitch.Dilation.x s L - ↑(HeightSwitch.Dilation.first L) + ↑k * (2 * ↑L * ↑d * (1 / s) - ↑a) +
      ↑k ^ 2 * (↑d ^ 2 * (1 / s) - ↑b)
```

- `HeightSwitch.Four.ceil_correct` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
  (hl : HeightSwitch.Dilation.x s (L + k * d) - ε ≤ ↑(HeightSwitch.Dilation.first (L + k * d)))
  (hu : ↑(HeightSwitch.Dilation.first (L + k * d)) < HeightSwitch.Dilation.x s (L + k * d) + 1)
  (he :
    ↑z - 1 + ε < HeightSwitch.Dilation.x s (L + k * d) - ↑(HeightSwitch.Four.offset L a b k) ∧
      HeightSwitch.Dilation.x s (L + k * d) - ↑(HeightSwitch.Four.offset L a b k) ≤ ↑z) :
  ↑(HeightSwitch.Dilation.first (L + k * d)) = HeightSwitch.Four.offset L a b k + z
```

- `HeightSwitch.Four.jump` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.jump {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L)
  (hc : ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L) (ha : Irrational (1 / K ^ 2)) (M : ℕ) :
  ∃ d, M < d ∧ HeightSwitch.Four.third L d = 4
```

- `HeightSwitch.Four.echo` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.echo {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L)
  (hc : ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L) (ha : ¬Irrational (1 / K ^ 2)) (M : ℕ) :
  ∃ d, M < d ∧ (∃ z, ↑d * (1 / K ^ 2) = ↑z) ∧ HeightSwitch.Four.third L d = 1
```

### [`TripD.lean`](lean/TripD.lean)

**verified (not standalone, imports `FourD.lean`).**

- `HeightSwitch.Four.trip` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.trip {L d : ℕ} {a b i j k : ℤ}
  (hi : ↑(HeightSwitch.Dilation.first (L + 1 * d)) = HeightSwitch.Four.offset L a b 1 + i)
  (hj : ↑(HeightSwitch.Dilation.first (L + 2 * d)) = HeightSwitch.Four.offset L a b 2 + j)
  (hk : ↑(HeightSwitch.Dilation.first (L + 3 * d)) = HeightSwitch.Four.offset L a b 3 + k) :
  HeightSwitch.Four.third L d = k - 3 * j + 3 * i
```

- `HeightSwitch.Four.rem_eq` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
  HeightSwitch.Dilation.x s (L + k * d) - ↑(HeightSwitch.Four.offset L a b k) =
    HeightSwitch.Dilation.x s L - ↑(HeightSwitch.Dilation.first L) + ↑k * (2 * ↑L * ↑d * (1 / s) - ↑a) +
      ↑k ^ 2 * (↑d ^ 2 * (1 / s) - ↑b)
```

- `HeightSwitch.Four.ceil_correct` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
  (hl : HeightSwitch.Dilation.x s (L + k * d) - ε ≤ ↑(HeightSwitch.Dilation.first (L + k * d)))
  (hu : ↑(HeightSwitch.Dilation.first (L + k * d)) < HeightSwitch.Dilation.x s (L + k * d) + 1)
  (he :
    ↑z - 1 + ε < HeightSwitch.Dilation.x s (L + k * d) - ↑(HeightSwitch.Four.offset L a b k) ∧
      HeightSwitch.Dilation.x s (L + k * d) - ↑(HeightSwitch.Four.offset L a b k) ≤ ↑z) :
  ↑(HeightSwitch.Dilation.first (L + k * d)) = HeightSwitch.Four.offset L a b k + z
```

- `HeightSwitch.Four.jump` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.jump {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L)
  (hc : ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L) (ha : Irrational (1 / K ^ 2)) (M : ℕ) :
  ∃ d, M < d ∧ HeightSwitch.Four.third L d = 4
```

- `HeightSwitch.Four.echo` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Four.echo {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {L : ℕ} (hl : 3 ≤ L)
  (hc : ↑(HeightSwitch.Dilation.first L) < HeightSwitch.Dilation.x (K ^ 2) L) (ha : ¬Irrational (1 / K ^ 2)) (M : ℕ) :
  ∃ d, M < d ∧ (∃ z, ↑d * (1 / K ^ 2) = ↑z) ∧ HeightSwitch.Four.third L d = 1
```

### [`Variation.lean`](lean/unverified/Variation.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.Variation.continuous_shift` has already been declared

- `continuous_shift` · line 6 · unverified · axioms unavailable

```lean
lemma continuous_shift {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    ContinuousAt shiftQ u
```

- `hit` · line 19 · unverified · axioms unavailable

```lean
lemma hit {u y : ℝ} {h n : ℕ} (hy : 0 < y) (hy' : y < 1)
    (he : (((h:ℝ)+2)^2-shiftQ u)/u = n+y/((h:ℝ)+2)^2) : grid u h = y
```

### [`Vary.lean`](lean/unverified/Vary.lean)

**unverified (not standalone, imports `Variation.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Variation'

- `interval` · line 6 · unverified · axioms unavailable

```lean
theorem interval {a b y : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ 3)
    (hy : 0 < y) (hy' : y < 1) :
    ∀ᶠ h : ℕ in atTop, ∃ u ∈ Set.Icc a b, grid u h = y
```

- `nearby` · line 46 · unverified · axioms unavailable

```lean
theorem nearby {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∃ u : ℝ, K^2 < u ∧ u < K^2+ε ∧ grid u h < Threshold.cutoff (-2)
```

### [`Word.lean`](lean/Word.lean)

**verified (not standalone, imports `Phase.lean`).**

- `HeightSwitch.Repeat.translate` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ d,
    M ≤ d ∧
      ∃ a b,
        ∀ L ≤ N,
          have r := 2 * ↑L * (↑d * α - ↑a) + (↑d ^ 2 * α - ↑b);
          -ε < r ∧ r ≤ 0
```

- `HeightSwitch.Repeat.min_error` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.min_error {E : ℕ → ℝ} (h : ∀ (L : ℕ), 3 ≤ L → E L < 1) (N : ℕ) :
  ∃ ε, 0 < ε ∧ ∀ (L : ℕ), 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `HeightSwitch.Repeat.letters` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.letters {N d : ℕ} {a b : ℤ}
  (h :
    ∀ (L : ℕ),
      3 ≤ L → L ≤ N + 2 → ↑(HeightSwitch.Dilation.first (L + d)) - ↑(HeightSwitch.Dilation.first L) = a * ↑L + b)
  (L : ℕ) : 3 ≤ L → L ≤ N → HeightSwitch.Repeat.letter (L + d) = HeightSwitch.Repeat.letter L
```

- `HeightSwitch.Repeat.of_formula` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Repeat.of_formula (h : H3) : HeightSwitch.Repeat.Recurrent
```

### [`attempt.lean`](lean/unverified/attempt.lean)

**unverified — fails.**

First error

> unsolved goals
> K : ℝ
> hk : 0 < K
> hm : IsMaxOn S_oeis_a259899.heightDensity (Set.Ioi 0) K
> right✝ : 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
> h : ℕ
> hh : 18 * 10 ^ 2047 < h + 2
> ⊢ HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
>     (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)

- `left` · line 18 · unverified · axioms unavailable

```lean
@[simp] lemma left (a b t : ℕ) : J a b t 0 = 0
```

- `right` · line 21 · unverified · axioms unavailable

```lean
lemma right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0
```

- `step` · line 24 · unverified · axioms unavailable

```lean
lemma step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
    J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
```

- `terminal` · line 30 · unverified · axioms unavailable

```lean
lemma terminal (a b t : ℕ) :
    E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t
```

- `diagonal` · line 37 · unverified · axioms unavailable

```lean
lemma diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1)
```

- `terminal_pos` · line 44 · unverified · axioms unavailable

```lean
lemma terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k)
```

- `cross` · line 51 · unverified · axioms unavailable

```lean
lemma cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
    (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
    (x + if A then 0 else p) * (v + if B then 0 else s) ≤
    (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `compare_space` · line 59 · unverified · axioms unavailable

```lean
lemma compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
    (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
    J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
    J (a+1) b (y+t) (i+1) * J a b (x+t) j
```

- `compare_time` · line 92 · unverified · axioms unavailable

```lean
lemma compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
    E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t)
```

- `W_zero` · line 102 · unverified · axioms unavailable

```lean
@[simp] lemma W_zero (a t : ℕ) : W a t 0 = 0
```

- `W_out` · line 104 · unverified · axioms unavailable

```lean
lemma W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0
```

- `W_init` · line 107 · unverified · axioms unavailable

```lean
@[simp] lemma W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0
```

- `W_step` · line 111 · unverified · axioms unavailable

```lean
lemma W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
    W a (t+1) i = W a t (i-1) + W a t (i+1)
```

- `J_first` · line 117 · unverified · axioms unavailable

```lean
lemma J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i
```

- `C_zero` · line 130 · unverified · axioms unavailable

```lean
@[simp] lemma C_zero (a b t : ℕ) : C a b t 0 = 0
```

- `C_step` · line 132 · unverified · axioms unavailable

```lean
lemma C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
    C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
      if i = 1 then W a t (a+1) else 0
```

- `J_second` · line 143 · unverified · axioms unavailable

```lean
lemma J_second (a b t i : ℕ) (hi : 0 < i) :
    J a b t (a+1+i) = C a b t i
```

- `E_swap` · line 160 · unverified · axioms unavailable

```lean
lemma E_swap (a b t : ℕ) : E a b t = E b a t
```

- `unfold_walk` · line 171 · unverified · axioms unavailable

```lean
lemma unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
    W (h+1) t i = W h t i + C h (h+1) t (h+3-i)
```

- `W_return` · line 191 · unverified · axioms unavailable

```lean
lemma W_return (h t : ℕ) :
    W (h+1) t 1 = W h t 1 + E h (h+1) t
```

- `mem_P` · line 203 · unverified · axioms unavailable

```lean
lemma mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
    p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)
```

- `trim` · line 209 · unverified · axioms unavailable

```lean
lemma trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
    (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
    (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
    q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1)
```

- `P_step` · line 241 · unverified · axioms unavailable

```lean
lemma P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
    #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1))
```

- `P_card` · line 273 · unverified · axioms unavailable

```lean
lemma P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i
```

- `count_E` · line 311 · unverified · axioms unavailable

```lean
lemma count_E (n h : ℕ) (hn : h+1 ≤ n) :
    dyckHeightCount n (h+1) = E h (h+1) (2*n)
```

- `count_pos` · line 339 · unverified · axioms unavailable

```lean
lemma count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `middle_pos` · line 345 · unverified · axioms unavailable

```lean
lemma middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1)
```

- `chain_ratio` · line 349 · unverified · axioms unavailable

```lean
lemma chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
    (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p
```

- `compare_next` · line 357 · unverified · axioms unavailable

```lean
lemma compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
    dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount (n+1) (h+1)
```

- `compare_rows` · line 374 · unverified · axioms unavailable

```lean
theorem compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
    dyckHeightCount m h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount m (h+1)
```

- `higher_later` · line 387 · unverified · axioms unavailable

```lean
theorem higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    dyckHeightCount m h < dyckHeightCount m (h+1)
```

- `compare_columns` · line 397 · unverified · axioms unavailable

```lean
theorem compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
    dyckHeightCount m i * dyckHeightCount n j ≤
    dyckHeightCount n i * dyckHeightCount m j
```

- `mode_spec` · line 406 · unverified · axioms unavailable

```lean
lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `mode_strict` · line 416 · unverified · axioms unavailable

```lean
lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `mode_mono` · line 425 · unverified · axioms unavailable

```lean
theorem mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    modalHeight n ≤ modalHeight m
```

- `peak` · line 439 · unverified · axioms unavailable

```lean
lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k
```

- `win_iff` · line 461 · unverified · axioms unavailable

```lean
lemma win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ f h ≤ n
```

- `mode_of_switches` · line 470 · unverified · axioms unavailable

```lean
lemma mode_of_switches {f : ℕ → ℕ} (hs : Switches f)
    (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hf : ∀ i : ℕ, 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) :
    modalHeight n = k
```

- `boundary_le` · line 484 · unverified · axioms unavailable

```lean
lemma boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) :
    boundary s q h ≤ n ↔ ((h : ℝ)+2)^2 ≤ s*n+q
```

- `floor_boundary` · line 489 · unverified · axioms unavailable

```lean
lemma floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s*n+q) :
    boundary s q h ≤ n ↔ (h : ℤ) < ⌊Real.sqrt (s*n+q)-1⌋
```

566 more declarations are in [`attempt.lean`](lean/unverified/attempt.lean).

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.R_oeis_a259899_R1.least_peak` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R1.least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
  (shape : ∀ (i j : ℕ), 1 ≤ i → i < j → j < n → g (i + 1) ≤ g i → g (j + 1) ≤ g j)
  (left : ∀ (k : ℕ), k + 2 = m → g (k + 1) < g (k + 2)) (right : ∀ (k : ℕ), k + 1 = m → m < n → g (k + 2) ≤ g (k + 1)) :
  sInf {j | 1 ≤ j ∧ j ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `HeightSwitch.left` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 133 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 136 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 163 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 216 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 219 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  (HeightSwitch.P n h (t + 1) i).card = (HeightSwitch.P n h t (i - 1)).card + (HeightSwitch.P n h t (i + 1)).card
```

- `HeightSwitch.P_card` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : (HeightSwitch.P n h t i).card = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) :
  OMA.S_oeis_a259899.dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < OMA.S_oeis_a259899.dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 461 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  OMA.S_oeis_a259899.dyckHeightCount (n + 1) h * OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤
    OMA.S_oeis_a259899.dyckHeightCount n h * OMA.S_oeis_a259899.dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.dyckHeightCount m h * OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤
    OMA.S_oeis_a259899.dyckHeightCount n h * OMA.S_oeis_a259899.dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1)) :
  OMA.S_oeis_a259899.dyckHeightCount m h < OMA.S_oeis_a259899.dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.dyckHeightCount m i * OMA.S_oeis_a259899.dyckHeightCount n j ≤
    OMA.S_oeis_a259899.dyckHeightCount n i * OMA.S_oeis_a259899.dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ OMA.S_oeis_a259899.modalHeight n ∧
    OMA.S_oeis_a259899.modalHeight n ≤ n ∧
      ∀ (k : ℕ),
        1 ≤ k →
          k ≤ n →
            OMA.S_oeis_a259899.dyckHeightCount n k ≤
              OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `HeightSwitch.mode_strict` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < OMA.S_oeis_a259899.modalHeight n) :
  OMA.S_oeis_a259899.dyckHeightCount n k < OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `HeightSwitch.mode_mono` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
  OMA.S_oeis_a259899.modalHeight n ≤ OMA.S_oeis_a259899.modalHeight m
```

- `HeightSwitch.peak` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl :
    ∀ (i : ℕ), 1 ≤ i → i < k → OMA.S_oeis_a259899.dyckHeightCount n i < OMA.S_oeis_a259899.dyckHeightCount n (i + 1))
  (hr :
    ∀ (i : ℕ), k ≤ i → i < n → OMA.S_oeis_a259899.dyckHeightCount n (i + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n i) :
  OMA.S_oeis_a259899.modalHeight n = k
```

- `HeightSwitch.win_iff` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : OMA.S_oeis_a259899.modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

822 more declarations are in [`Salvage.lean`](lean/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a259899.R1.H3.lean`](unfiled/oeis-a259899.R1.H3.lean) · unfiled · Proof attempt for oeis-a259899.R1.H3 · `OMA.R_oeis_a259899_R1.H3` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
- [`oeis-a259899.R1.H3.R1.lean`](unfiled/oeis-a259899.R1.H3.R1.lean) · unfiled · Reduces oeis-a259899.R1.H3 via `H1 → H2 → H3 → OMA.R_oeis_a259899_R1.H3` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
