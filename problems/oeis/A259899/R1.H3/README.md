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

**Lean files.** [`All.lean`](lean/unverified/All.lean), [`Area.lean`](lean/unverified/Area.lean), [`Ax2.lean`](lean/unverified/Ax2.lean), [`AxRec.lean`](lean/unverified/AxRec.lean), [`Bands.lean`](lean/unverified/Bands.lean), [`Bench.lean`](lean/unverified/Bench.lean), [`BigFinal.lean`](lean/unverified/BigFinal.lean), [`Blocks.lean`](lean/unverified/Blocks.lean), [`Both.lean`](lean/unverified/Both.lean), [`Boxes.lean`](lean/unverified/Boxes.lean), [`Bridge.lean`](lean/unverified/Bridge.lean), [`CheckRat.lean`](lean/unverified/CheckRat.lean), [`CheckSplit.lean`](lean/unverified/CheckSplit.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`Chk.lean`](lean/unverified/Chk.lean), [`Chords.lean`](lean/unverified/Chords.lean), [`Combined.lean`](lean/unverified/Combined.lean), [`Common.lean`](lean/unverified/Common.lean), [`Counter.lean`](lean/unverified/Counter.lean), [`Cross.lean`](lean/unverified/Cross.lean), [`Curved.lean`](lean/unverified/Curved.lean), [`DB.lean`](lean/unverified/DB.lean), [`DBT.lean`](lean/unverified/DBT.lean), [`DBlocks.lean`](lean/unverified/DBlocks.lean), [`DBoxes.lean`](lean/unverified/DBoxes.lean), [`DChords.lean`](lean/unverified/DChords.lean), [`DCommon.lean`](lean/unverified/DCommon.lean), [`DCounter.lean`](lean/unverified/DCounter.lean), [`DDual.lean`](lean/unverified/DDual.lean), [`DExtent.lean`](lean/unverified/DExtent.lean), [`DF.lean`](lean/unverified/DF.lean), [`DFraction.lean`](lean/unverified/DFraction.lean), [`DG.lean`](lean/unverified/DG.lean), [`DGT.lean`](lean/unverified/DGT.lean), [`DGrade.lean`](lean/unverified/DGrade.lean), [`DInputs.lean`](lean/unverified/DInputs.lean), [`DJet.lean`](lean/unverified/DJet.lean), [`DP.lean`](lean/unverified/DP.lean), [`DPair.lean`](lean/unverified/DPair.lean), [`DPhase.lean`](lean/unverified/DPhase.lean), [`DPrefix.lean`](lean/unverified/DPrefix.lean), [`DProximity.lean`](lean/unverified/DProximity.lean), [`DRational.lean`](lean/unverified/DRational.lean), [`DResults.lean`](lean/unverified/DResults.lean), [`DReturn.lean`](lean/unverified/DReturn.lean), [`DRows.lean`](lean/unverified/DRows.lean), [`DS.lean`](lean/unverified/DS.lean), [`DScreen.lean`](lean/unverified/DScreen.lean), [`DSqueeze.lean`](lean/unverified/DSqueeze.lean), [`DTight.lean`](lean/unverified/DTight.lean), [`DTorus.lean`](lean/unverified/DTorus.lean), [`DTotal2.lean`](lean/unverified/DTotal2.lean), [`DWord.lean`](lean/unverified/DWord.lean), [`Divisor.lean`](lean/unverified/Divisor.lean), [`Dual.lean`](lean/unverified/Dual.lean), [`Extent.lean`](lean/unverified/Extent.lean), [`Facts.lean`](lean/unverified/Facts.lean), [`Fast.lean`](lean/unverified/Fast.lean), [`FinalAudit.lean`](lean/unverified/FinalAudit.lean), [`Finite.lean`](lean/unverified/Finite.lean), [`First.lean`](lean/unverified/First.lean), [`Four.lean`](lean/unverified/Four.lean), [`FourD.lean`](lean/unverified/FourD.lean), [`Fraction.lean`](lean/unverified/Fraction.lean), [`Gaps.lean`](lean/unverified/Gaps.lean), [`Grade.lean`](lean/unverified/Grade.lean), [`Inputs.lean`](lean/unverified/Inputs.lean), [`Inspect.lean`](lean/unverified/Inspect.lean), [`Integral.lean`](lean/unverified/Integral.lean), [`Jet.lean`](lean/unverified/Jet.lean), [`Last.lean`](lean/unverified/Last.lean), [`LastAudit.lean`](lean/unverified/LastAudit.lean), [`Latest.lean`](lean/unverified/Latest.lean), [`Micro.lean`](lean/unverified/Micro.lean), [`More.lean`](lean/unverified/More.lean), [`Multiple.lean`](lean/unverified/Multiple.lean), [`Old.lean`](lean/unverified/Old.lean), [`Opt.lean`](lean/unverified/Opt.lean), [`Pair.lean`](lean/unverified/Pair.lean), [`Pending.lean`](lean/unverified/Pending.lean), [`Phase.lean`](lean/unverified/Phase.lean), [`Prec.lean`](lean/unverified/Prec.lean), [`Prefix.lean`](lean/unverified/Prefix.lean), [`Proximity.lean`](lean/unverified/Proximity.lean), [`QCheck.lean`](lean/unverified/QCheck.lean), [`Quick.lean`](lean/unverified/Quick.lean), [`RDefs.lean`](lean/unverified/RDefs.lean), [`Rational.lean`](lean/unverified/Rational.lean), [`ReduceTest.lean`](lean/unverified/ReduceTest.lean), [`ReductionSteps.lean`](lean/unverified/ReductionSteps.lean), [`Results.lean`](lean/unverified/Results.lean), [`Return.lean`](lean/unverified/Return.lean), [`Reverse.lean`](lean/unverified/Reverse.lean), [`Roots.lean`](lean/unverified/Roots.lean), [`Rows.lean`](lean/unverified/Rows.lean), [`Scale.lean`](lean/unverified/Scale.lean), [`Screen.lean`](lean/unverified/Screen.lean), [`Sieve.lean`](lean/unverified/Sieve.lean), [`Sign.lean`](lean/unverified/Sign.lean), [`Small.lean`](lean/unverified/Small.lean), [`Sparse.lean`](lean/unverified/Sparse.lean), [`Spectrum.lean`](lean/unverified/Spectrum.lean), [`Split.lean`](lean/unverified/Split.lean), [`Squeeze.lean`](lean/unverified/Squeeze.lean), [`Stride.lean`](lean/unverified/Stride.lean), [`SwitchErr.lean`](lean/unverified/SwitchErr.lean), [`T.lean`](lean/unverified/T.lean), [`Third.lean`](lean/unverified/Third.lean), [`ThirdD.lean`](lean/unverified/ThirdD.lean), [`Tight.lean`](lean/unverified/Tight.lean), [`Torus.lean`](lean/unverified/Torus.lean), [`Total.lean`](lean/unverified/Total.lean), [`Total2.lean`](lean/unverified/Total2.lean), [`Trip.lean`](lean/unverified/Trip.lean), [`TripD.lean`](lean/unverified/TripD.lean), [`Variation.lean`](lean/unverified/Variation.lean), [`Vary.lean`](lean/unverified/Vary.lean), [`Word.lean`](lean/unverified/Word.lean), [`attempt.lean`](lean/unverified/attempt.lean), [`Salvage.lean`](lean/unverified/Salvage.lean)

## Lemma index

### [`All.lean`](lean/unverified/All.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `least_peak` · line 72 · unverified · axioms unavailable

```lean
lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `left` · line 130 · unverified · axioms unavailable

```lean
@[simp] lemma left (a b t : ℕ) : J a b t 0 = 0
```

- `right` · line 133 · unverified · axioms unavailable

```lean
lemma right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0
```

- `step` · line 136 · unverified · axioms unavailable

```lean
lemma step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
    J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
```

- `terminal` · line 142 · unverified · axioms unavailable

```lean
lemma terminal (a b t : ℕ) :
    E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t
```

- `diagonal` · line 149 · unverified · axioms unavailable

```lean
lemma diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1)
```

- `terminal_pos` · line 156 · unverified · axioms unavailable

```lean
lemma terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k)
```

- `cross` · line 163 · unverified · axioms unavailable

```lean
lemma cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
    (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
    (x + if A then 0 else p) * (v + if B then 0 else s) ≤
    (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `compare_space` · line 171 · unverified · axioms unavailable

```lean
lemma compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
    (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
    J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
    J (a+1) b (y+t) (i+1) * J a b (x+t) j
```

- `compare_time` · line 204 · unverified · axioms unavailable

```lean
lemma compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
    E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t)
```

- `W_zero` · line 214 · unverified · axioms unavailable

```lean
@[simp] lemma W_zero (a t : ℕ) : W a t 0 = 0
```

- `W_out` · line 216 · unverified · axioms unavailable

```lean
lemma W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0
```

- `W_init` · line 219 · unverified · axioms unavailable

```lean
@[simp] lemma W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0
```

- `W_step` · line 223 · unverified · axioms unavailable

```lean
lemma W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
    W a (t+1) i = W a t (i-1) + W a t (i+1)
```

- `J_first` · line 229 · unverified · axioms unavailable

```lean
lemma J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i
```

- `C_zero` · line 242 · unverified · axioms unavailable

```lean
@[simp] lemma C_zero (a b t : ℕ) : C a b t 0 = 0
```

- `C_step` · line 244 · unverified · axioms unavailable

```lean
lemma C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
    C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
      if i = 1 then W a t (a+1) else 0
```

- `J_second` · line 255 · unverified · axioms unavailable

```lean
lemma J_second (a b t i : ℕ) (hi : 0 < i) :
    J a b t (a+1+i) = C a b t i
```

- `E_swap` · line 272 · unverified · axioms unavailable

```lean
lemma E_swap (a b t : ℕ) : E a b t = E b a t
```

- `unfold_walk` · line 283 · unverified · axioms unavailable

```lean
lemma unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
    W (h+1) t i = W h t i + C h (h+1) t (h+3-i)
```

- `W_return` · line 303 · unverified · axioms unavailable

```lean
lemma W_return (h t : ℕ) :
    W (h+1) t 1 = W h t 1 + E h (h+1) t
```

- `mem_P` · line 315 · unverified · axioms unavailable

```lean
lemma mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
    p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)
```

- `trim` · line 321 · unverified · axioms unavailable

```lean
lemma trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
    (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
    (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
    q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1)
```

- `P_step` · line 353 · unverified · axioms unavailable

```lean
lemma P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
    #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1))
```

- `P_card` · line 385 · unverified · axioms unavailable

```lean
lemma P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i
```

- `count_E` · line 423 · unverified · axioms unavailable

```lean
lemma count_E (n h : ℕ) (hn : h+1 ≤ n) :
    dyckHeightCount n (h+1) = E h (h+1) (2*n)
```

- `count_pos` · line 451 · unverified · axioms unavailable

```lean
lemma count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `middle_pos` · line 457 · unverified · axioms unavailable

```lean
lemma middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1)
```

- `chain_ratio` · line 461 · unverified · axioms unavailable

```lean
lemma chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
    (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p
```

- `compare_next` · line 469 · unverified · axioms unavailable

```lean
lemma compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
    dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount (n+1) (h+1)
```

- `compare_rows` · line 486 · unverified · axioms unavailable

```lean
theorem compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
    dyckHeightCount m h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount m (h+1)
```

- `higher_later` · line 499 · unverified · axioms unavailable

```lean
theorem higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    dyckHeightCount m h < dyckHeightCount m (h+1)
```

- `compare_columns` · line 509 · unverified · axioms unavailable

```lean
theorem compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
    dyckHeightCount m i * dyckHeightCount n j ≤
    dyckHeightCount n i * dyckHeightCount m j
```

- `mode_spec` · line 518 · unverified · axioms unavailable

```lean
lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `mode_strict` · line 528 · unverified · axioms unavailable

```lean
lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `mode_mono` · line 537 · unverified · axioms unavailable

```lean
theorem mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    modalHeight n ≤ modalHeight m
```

- `peak` · line 551 · unverified · axioms unavailable

```lean
lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k
```

- `win_iff` · line 573 · unverified · axioms unavailable

```lean
lemma win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ f h ≤ n
```

- `mode_of_switches` · line 582 · unverified · axioms unavailable

```lean
lemma mode_of_switches {f : ℕ → ℕ} (hs : Switches f)
    (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hf : ∀ i : ℕ, 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) :
    modalHeight n = k
```

- `boundary_le` · line 596 · unverified · axioms unavailable

```lean
lemma boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) :
    boundary s q h ≤ n ↔ ((h : ℝ)+2)^2 ≤ s*n+q
```

- `floor_boundary` · line 601 · unverified · axioms unavailable

```lean
lemma floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s*n+q) :
    boundary s q h ≤ n ↔ (h : ℤ) < ⌊Real.sqrt (s*n+q)-1⌋
```

- `boundary_above` · line 607 · unverified · axioms unavailable

```lean
lemma boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h
```

- `boundary_incr` · line 613 · unverified · axioms unavailable

```lean
lemma boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
    boundary s q h < boundary s q (h+1)
```

- `formula_of_switches` · line 625 · unverified · axioms unavailable

```lean
lemma formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋
```

- `switches_of_formula` · line 647 · unverified · axioms unavailable

```lean
lemma switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) :
    Switches (boundary s q)
```

- `floor_criterion` · line 671 · unverified · axioms unavailable

```lean
theorem floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) ↔ Switches (boundary s q)
```

- `sufficient` · line 676 · unverified · axioms unavailable

```lean
theorem sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hs : 2 ≤ K^2) (hs' : K^2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary (K^2) q)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `term_sum` · line 696 · unverified · axioms unavailable

```lean
lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u)
```

- `term_deriv` · line 708 · unverified · axioms unavailable

```lean
lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u
```

- `G_deriv` · line 717 · unverified · axioms unavailable

```lean
lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u
```

- `theta_int` · line 733 · unverified · axioms unavailable

```lean
lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u
```

- `inversion` · line 747 · unverified · axioms unavailable

```lean
lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2))
```

- `density_eq` · line 757 · unverified · axioms unavailable

```lean
lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2)
```

- `G_sq` · line 769 · unverified · axioms unavailable

```lean
lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x
```

- `G_inv` · line 775 · unverified · axioms unavailable

```lean
lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x
```

- `inversion_one` · line 784 · unverified · axioms unavailable

```lean
lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2)
```

- `density_dual` · line 795 · unverified · axioms unavailable

```lean
lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x))
```

- `G_positive` · line 808 · unverified · axioms unavailable

```lean
lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u
```

- `G_grows` · line 813 · unverified · axioms unavailable

```lean
lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u
```

- `density_deriv` · line 820 · unverified · axioms unavailable

```lean
lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x
```

- `weighted_deriv` · line 831 · unverified · axioms unavailable

```lean
lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x
```

- `tail_negative` · line 838 · unverified · axioms unavailable

```lean
lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0
```

- `right_tail` · line 846 · unverified · axioms unavailable

```lean
lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3))
```

- `dual_tail` · line 856 · unverified · axioms unavailable

```lean
lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2))
```

- `left_tail` · line 870 · unverified · axioms unavailable

```lean
lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2)
```

- `scale_exists` · line 878 · unverified · axioms unavailable

```lean
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `major_start` · line 898 · unverified · axioms unavailable

```lean
lemma major_start {u : ℝ} (hu : 2 ≤ u) : major 2 u ≤ 6 * exp (-u)
```

- `major_step` · line 919 · unverified · axioms unavailable

```lean
lemma major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
    major (a+1) u ≤ major a u * (1/8)
```

- `major_bound` · line 946 · unverified · axioms unavailable

```lean
lemma major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    major ((n : ℝ)+2) u ≤ 6 * exp (-u) * (1/8)^n
```

- `summand_major` · line 958 · unverified · axioms unavailable

```lean
lemma summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    summand u (n+1) ≤ major ((n : ℝ)+2) u
```

- `curvature_neg` · line 969 · unverified · axioms unavailable

```lean
lemma curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : curvature u < 0
```

- `density_second` · line 986 · unverified · axioms unavailable

```lean
lemma density_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv heightDensity) (2*x*curvature (x^2)) x
```

- `slope_strict` · line 997 · unverified · axioms unavailable

```lean
lemma slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc (√2) (√3))
```

- `scale_range` · line 1009 · unverified · axioms unavailable

```lean
lemma scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    K ∈ Set.Icc (√2) (√3)
```

- `scale_unique` · line 1018 · unverified · axioms unavailable

```lean
theorem scale_unique : ∃! K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `bin_vanish` · line 1028 · unverified · axioms unavailable

```lean
lemma bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0
```

- `bin_reflect` · line 1035 · unverified · axioms unavailable

```lean
lemma bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z
```

- `bin_pascal` · line 1041 · unverified · axioms unavailable

```lean
lemma bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z
```

- `per_sum` · line 1051 · unverified · axioms unavailable

```lean
lemma per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    Summable (fun j : ℤ => bin t (z+j*L))
```

- `per_step` · line 1063 · unverified · axioms unavailable

```lean
lemma per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    per (t+1) L z = per t L (z-1) + per t L z
```

- `per_symm` · line 1071 · unverified · axioms unavailable

```lean
lemma per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z
```

- `per_shift` · line 1079 · unverified · axioms unavailable

```lean
lemma per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z
```

- `per_init` · line 1087 · unverified · axioms unavailable

```lean
lemma per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
    per 0 L z = if z = 0 then 1 else 0
```

- `images` · line 1103 · unverified · axioms unavailable

```lean
lemma images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
    (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1)
```

- `B_symm` · line 1129 · unverified · axioms unavailable

```lean
lemma B_symm (n : ℕ) (k : ℤ) : B n (-k) = B n k
```

- `paired` · line 1133 · unverified · axioms unavailable

```lean
lemma paired {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ => f (↑j+1) + f (-(↑j+1))) ((∑' k, f k) - f 0)
```

- `reflection` · line 1143 · unverified · axioms unavailable

```lean
lemma reflection (a n : ℕ) :
    HasSum (fun j : ℕ => diff (B n) ((j+1 : ℤ)*(a+2)))
      (B n 0 - B n 1 - (W a (2*n) 1 : ℝ))
```

- `telescope_down` · line 1163 · unverified · axioms unavailable

```lean
lemma telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ v ∈ range m, diff f (k-v) = (f (k+1) - f k) - (f (k-m+1) - f (k-m))
```

- `telescope_up` · line 1172 · unverified · axioms unavailable

```lean
lemma telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, (f (k+u+1) - f (k+u)) = f (k+m) - f k
```

- `triangle` · line 1180 · unverified · axioms unavailable

```lean
lemma triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, ∑ v ∈ range m, diff f (k+u-v) =
      f (k+m) - 2*f k + f (k-m)
```

- `compare_sum` · line 1193 · unverified · axioms unavailable

```lean
lemma compare_sum (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (triangleTerm n (h+1))
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2))
```

- `bin_raise` · line 1207 · unverified · axioms unavailable

```lean
lemma bin_raise (t : ℕ) (z : ℤ) :
    bin t z * ((t:ℝ)+1) = bin (t+1) z * (t+1-(z:ℝ))
```

- `bin_raise'` · line 1217 · unverified · axioms unavailable

```lean
lemma bin_raise' (t : ℕ) (z : ℤ) :
    bin t (z-1) * ((t:ℝ)+1) = bin (t+1) z * (z:ℝ)
```

- `delta_step` · line 1229 · unverified · axioms unavailable

```lean
lemma delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ∀ z : ℤ, delta t k z = bin (t+k) z * p (t+k) (2*z-(t+k) : ℝ)) (z : ℤ) :
    delta t (k+1) z = bin (t+k+1) z *
      (((t+k:ℝ)+1-z) * p (t+k) (2*z-(t+k)) - z * p (t+k) (2*(z-1)-(t+k)))
```

- `delta_one` · line 1238 · unverified · axioms unavailable

```lean
lemma delta_one (t : ℕ) (z : ℤ) :
    delta t 1 z = bin (t+1) z * (-(2*(z:ℝ)-(t+1)))
```

- `delta_two` · line 1243 · unverified · axioms unavailable

```lean
lemma delta_two (t : ℕ) (z : ℤ) :
    delta t 2 z = bin (t+2) z * ((2*(z:ℝ)-(t+2))^2-(t+2))
```

- `delta_three` · line 1249 · unverified · axioms unavailable

```lean
lemma delta_three (t : ℕ) (z : ℤ) :
    delta t 3 z = bin (t+3) z *
      (-(2*(z:ℝ)-(t+3))^3+(3*(t+3)-2)*(2*z-(t+3)))
```

- `delta_four` · line 1256 · unverified · axioms unavailable

```lean
lemma delta_four (t : ℕ) (z : ℤ) :
    delta t 4 z = bin (t+4) z * ((2*(z:ℝ)-(t+4))^4 -
      (6*(t+4)-8)*(2*z-(t+4))^2 + 3*(t+4)*(t+2))
```

- `delta_diff` · line 1268 · unverified · axioms unavailable

```lean
lemma delta_diff (n : ℕ) (k : ℤ) :
    delta (2*n) 4 (n+k+2) = normFactor n * diff (diff (B n)) k
```

- `fourth` · line 1274 · unverified · axioms unavailable

```lean
lemma fourth (n : ℕ) (k : ℤ) :
    normFactor n * diff (diff (B n)) k = B (n+2) k * quartic n k
```

- `compare_weighted` · line 1286 · unverified · axioms unavailable

```lean
lemma compare_weighted (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (weighted n (h+1))
      (normFactor n * ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)))
```

- `width_pos` · line 1301 · unverified · axioms unavailable

```lean
lemma width_pos (n : ℕ) : 0 < width n
```

- `B_nonneg` · line 1303 · unverified · axioms unavailable

```lean
lemma B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ B n k
```

- `B_pos` · line 1307 · unverified · axioms unavailable

```lean
lemma B_pos (n : ℕ) : 0 < B n 0
```

- `ratio_nonneg` · line 1311 · unverified · axioms unavailable

```lean
lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k
```

- `ratio_zero` · line 1314 · unverified · axioms unavailable

```lean
@[simp] lemma ratio_zero (n : ℕ) : ratio n 0 = 1
```

- `B_next` · line 1317 · unverified · axioms unavailable

```lean
lemma B_next (n k : ℕ) :
    B n (k+1) * (n+1+(k:ℝ)) = B n k * (n-(k:ℝ))
```

- `ratio_step` · line 1327 · unverified · axioms unavailable

```lean
lemma ratio_step (n k : ℕ) :
    ratio n (k+1) = ratio n k * ((1 - gap (width n) k)/(1 + gap (width n) k))
```

- `loss_step` · line 1336 · unverified · axioms unavailable

```lean
lemma loss_step (m k : ℝ) (hm : 0 < m) :
    loss m (k+1) = loss m k + (2 * gap m k + 2 * (gap m k)^3/3)
```

- `ratio_exp` · line 1342 · unverified · axioms unavailable

```lean
lemma ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) = exp (-log ((1+v)/(1-v)))
```

- `step_upper` · line 1346 · unverified · axioms unavailable

```lean
lemma step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3))
```

- `step_lower` · line 1353 · unverified · axioms unavailable

```lean
lemma step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3)-3*v^5) ≤ (1-v)/(1+v)
```

- `ratio_upper` · line 1364 · unverified · axioms unavailable

```lean
lemma ratio_upper (n k : ℕ) : ratio n k ≤ exp (-loss (width n) k)
```

- `fifth` · line 1377 · unverified · axioms unavailable

```lean
lemma fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^6/m^5 + 3*(gap m k)^5 ≤ 3*(k+1)^6/m^5
```

- `ratio_lower` · line 1386 · unverified · axioms unavailable

```lean
lemma ratio_lower (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss (width n) k - 3*(k:ℝ)^6/(width n)^5) ≤ ratio n k
```

- `exp_upper` · line 1402 · unverified · axioms unavailable

```lean
lemma exp_upper {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2
```

- `loss_bounds` · line 1409 · unverified · axioms unavailable

```lean
lemma loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
    0 ≤ loss m k - qarg m k ∧ loss m k - qarg m k ≤ (qarg m k)^2/(6*m)
```

- `bin_error_hi` · line 1425 · unverified · axioms unavailable

```lean
lemma bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) * (1-p^2/(6*m) + errorPoly p/m^2)
```

- `bin_error_lo` · line 1441 · unverified · axioms unavailable

```lean
lemma bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    exp (-p) * (1-p^2/(6*m) - errorPoly p/m^2) ≤ ratio n k
```

- `bin_error` · line 1463 · unverified · axioms unavailable

```lean
lemma bin_error (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    |ratio n k - exp (-p)*(1-p^2/(6*m))| ≤ exp (-p) * (errorPoly p/m^2)
```

- `kernel_eq` · line 1474 · unverified · axioms unavailable

```lean
lemma kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    kernel n k = ratio n k * (pol p + lin p/m + 9/(4*m^2))
```

- `pol_bound` · line 1483 · unverified · axioms unavailable

```lean
lemma pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
    |pol p| ≤ 20*A^2 ∧ |lin p| ≤ 20*A ∧ errorPoly p ≤ 20*A^4
```

- `ratio_le` · line 1494 · unverified · axioms unavailable

```lean
lemma ratio_le (n k : ℕ) {m p : ℝ} (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p)
```

- `ratio_scaled` · line 1500 · unverified · axioms unavailable

```lean
lemma ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) :
    |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) ∧
    |m * (ratio n k - exp (-p))| ≤ exp (-p) * (21*A^4)
```

- `kernel_bound` · line 1523 · unverified · axioms unavailable

```lean
lemma kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hM : exp (-p) ≤ M) :
    |kernel n k - (leading p + corr p/m)| ≤ 1000*A^6*M/m^2
```

- `quad_der` · line 1560 · unverified · axioms unavailable

```lean
lemma quad_der (a b c p : ℝ) :
    HasDerivAt (fun x => exp (-x) * (a*x^2+b*x+c))
      (exp (-p) * (-a*p^2+(2*a-b)*p+(b-c))) p
```

- `lead_der1` · line 1569 · unverified · axioms unavailable

```lean
lemma lead_der1 (p : ℝ) : HasDerivAt leading (lead1 p) p
```

- `lead_der2` · line 1574 · unverified · axioms unavailable

```lean
lemma lead_der2 (p : ℝ) : HasDerivAt lead1 (lead2 p) p
```

- `lead_der3` · line 1578 · unverified · axioms unavailable

```lean
lemma lead_der3 (p : ℝ) : HasDerivAt lead2 (lead3 p) p
```

- `lead_der4` · line 1583 · unverified · axioms unavailable

```lean
lemma lead_der4 (p : ℝ) : HasDerivAt lead3 (lead4 p) p
```

- `corr_der1` · line 1587 · unverified · axioms unavailable

```lean
lemma corr_der1 (p : ℝ) : HasDerivAt corr (corr1 p) p
```

- `corr_der2` · line 1595 · unverified · axioms unavailable

```lean
lemma corr_der2 (p : ℝ) : HasDerivAt corr1 (corr2 p) p
```

- `lead_bounds` · line 1603 · unverified · axioms unavailable

```lean
lemma lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |lead2 p| ≤ 200*A^2*M ∧ |lead3 p| ≤ 200*A^2*M ∧ |lead4 p| ≤ 200*A^2*M
```

- `corr_bounds` · line 1616 · unverified · axioms unavailable

```lean
lemma corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |corr1 p| ≤ 100*A^4*M ∧ |corr2 p| ≤ 100*A^4*M
```

- `center_bound` · line 1630 · unverified · axioms unavailable

```lean
lemma center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p-x| ≤ |p-z|
```

- `cubic_der` · line 1641 · unverified · axioms unavailable

```lean
lemma cubic_der (p t : ℝ) :
    HasDerivAt (fun x => cubic x (p-x)) (lead4 t*(p-t)^3/6) t
```

- `taylor_lead` · line 1651 · unverified · axioms unavailable

```lean
lemma taylor_lead {p z F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ x ∈ Set.uIcc z p, |lead4 x| ≤ F) :
    |leading p - cubic z (p-z)| ≤ F*(p-z)^4
```

- `linear_der` · line 1666 · unverified · axioms unavailable

```lean
lemma linear_der (p t : ℝ) :
    HasDerivAt (fun x => corr x + corr1 x*(p-x)) (corr2 t*(p-t)) t
```

- `taylor_corr` · line 1671 · unverified · axioms unavailable

```lean
lemma taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |corr2 x| ≤ F) :
    |corr p - (corr z + corr1 z*(p-z))| ≤ F*(p-z)^2
```

- `kernel_taylor` · line 1682 · unverified · axioms unavailable

```lean
lemma kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A)
    (hM : exp (-p) ≤ M) (hzM : exp (-z) ≤ M) (hd : (p-z)^2 ≤ 4*A^2/m) :
    |kernel n k - (cubic z (p-z) + (corr z + corr1 z*(p-z))/m)| ≤ 5000*A^6*M/m^2
```

- `avg_eq` · line 1719 · unverified · axioms unavailable

```lean
lemma avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m^2*c^2 = m*r + t) :
    (approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r =
    (lead2 z * (b^2+t)/2 + lead3 z * b * (b^2/m + 3*m*c^2)/6 + corr1 z*b)/m^2
```

- `avg_bound` · line 1726 · unverified · axioms unavailable

```lean
lemma avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m^2*c^2 = m*r+t)
    (ha : 1 ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : exp (-z) ≤ M)
    (hb : |b| ≤ A) (hc : m*c^2 ≤ A^2) (ht : |t| ≤ A^2) :
    |(approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r| ≤
      1000*A^6*M/m^2
```

- `Window.square` · line 1769 · unverified · axioms unavailable

```lean
lemma Window.square (h : Window s m L) :
    2*m-8 ≤ L^2 ∧ L^2 ≤ 4*m ∧ 1 ≤ L
```

- `radius_ge` · line 1775 · unverified · axioms unavailable

```lean
lemma radius_ge (ha : 1 ≤ a) : 1 ≤ radius a
```

- `center_range` · line 1777 · unverified · axioms unavailable

```lean
lemma center_range (h : Window s m L) (_ha : 1 ≤ a) :
    0 ≤ a^2*s ∧ a^2*s ≤ radius a ∧ exp (-(a^2*s)) ≤ weight a
```

- `arg_range` · line 1785 · unverified · axioms unavailable

```lean
lemma arg_range (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ radius a
```

- `geom_bounds` · line 1803 · unverified · axioms unavailable

```lean
lemma geom_bounds (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    |drift s m L a r| ≤ radius a ∧ m*(tilt m L a r)^2 ≤ (radius a)^2 ∧
    |4*a^2*(L^2-s*m)*r^2| ≤ (radius a)^2
```

- `deviation` · line 1823 · unverified · axioms unavailable

```lean
lemma deviation (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    (drift s m L a r/m + tilt m L a r)^2 ≤ 4*(radius a)^2/m
```

- `kernel_window` · line 1836 · unverified · axioms unavailable

```lean
lemma kernel_window {n k : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*weight a/m^2
```

- `pair_estimate` · line 1853 · unverified · axioms unavailable

```lean
lemma pair_estimate {n k l : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*weight a/m^2
```

- `offset_ge` · line 1876 · unverified · axioms unavailable

```lean
lemma offset_ge (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    v ≤ (j+1)*(h+2)+u
```

- `offset_cast` · line 1882 · unverified · axioms unavailable

```lean
lemma offset_cast (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    (offset h j u v : ℝ) = ((j:ℝ)+1)*(h+2)+((u:ℝ)-v)
```

- `block_sum` · line 1895 · unverified · axioms unavailable

```lean
lemma block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    HasSum (block n h) (comparison n h)
```

- `block_avg` · line 1912 · unverified · axioms unavailable

```lean
lemma block_avg (n h j : ℕ) :
    block n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
      (kernel n (offset h j u v) + kernel n (offset h j v u))/2
```

- `sum_first` · line 1921 · unverified · axioms unavailable

```lean
lemma sum_first (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n*(n-1 : ℝ)/2
```

- `sum_square` · line 1926 · unverified · axioms unavailable

```lean
lemma sum_square (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n*(n-1 : ℝ)*(2*n-1)/6
```

- `moment` · line 1932 · unverified · axioms unavailable

```lean
lemma moment (n : ℕ) :
    ∑ u ∈ range n, ∑ v ∈ range n, ((u:ℝ)-v)^2 = (n:ℝ)^2*((n:ℝ)^2-1)/6
```

- `sum_local` · line 1945 · unverified · axioms unavailable

```lean
lemma sum_local (s m L : ℝ) (j : ℕ) :
    ∑ u ∈ range j, ∑ v ∈ range j, localApprox s m L j ((u:ℝ)-v) =
      model s m L j
```

- `block_estimate` · line 1960 · unverified · axioms unavailable

```lean
lemma block_estimate {n h j : ℕ} (hw : Window s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ cost (j+1)/(width n)^2
```

- `error_pos` · line 1996 · unverified · axioms unavailable

```lean
lemma error_pos : 0 < errorConstant
```

- `cost_sum` · line 2001 · unverified · axioms unavailable

```lean
lemma cost_sum :
    HasSum (fun j : ℕ => cost ((j:ℝ)+1)) errorConstant
```

- `bias_sum` · line 2008 · unverified · axioms unavailable

```lean
lemma bias_sum (hs : 0 < s) : HasSum (fun j : ℕ => constantTerm s ((j:ℝ)+1)) (bias s)
```

- `slope_sum` · line 2018 · unverified · axioms unavailable

```lean
lemma slope_sum (hs : 0 < s) :
    HasSum (fun j : ℕ => slopeTerm s ((j:ℝ)+1)) (-curvature s)
```

- `base_sum` · line 2027 · unverified · axioms unavailable

```lean
lemma base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    HasSum (fun j : ℕ => baseTerm (K^2) ((j:ℝ)+1)) 0
```

- `model_sum` · line 2041 · unverified · axioms unavailable

```lean
lemma model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
    HasSum (fun j : ℕ => model (K^2) m L ((j:ℝ)+1))
      ((-curvature (K^2)*(L^2-K^2*m) + bias (K^2))/m)
```

- `scale_bounds` · line 2051 · unverified · axioms unavailable

```lean
lemma scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `scale_curv` · line 2056 · unverified · axioms unavailable

```lean
lemma scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    curvature (K^2) < 0
```

- `shift_formula` · line 2060 · unverified · axioms unavailable

```lean
lemma shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    -curvature (K^2) * residual (K^2) n h =
    -curvature (K^2) * (((h:ℝ)+2)^2 - K^2*width n) + bias (K^2)
```

- `comparison_expansion` · line 2069 · unverified · axioms unavailable

```lean
theorem comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2)) :
    |comparison n h - (-curvature (K^2) * residual (K^2) n h)/width n| ≤
      errorConstant/(width n)^2
```

- `comparison_sign` · line 2083 · unverified · axioms unavailable

```lean
lemma comparison_sign (n h : ℕ) : comparison n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `outside_error` · line 2093 · unverified · axioms unavailable

```lean
theorem outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (hsep : errorConstant < -curvature (K^2) * |residual (K^2) n h| * width n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `exp_eight` · line 2110 · unverified · axioms unavailable

```lean
lemma exp_eight : 2900 ≤ exp 8
```

- `exp_large` · line 2116 · unverified · axioms unavailable

```lean
lemma exp_large : 1200000000 ≤ exp 21
```

- `two_bound` · line 2122 · unverified · axioms unavailable

```lean
lemma two_bound {s : ℝ} (hs : 8/3 ≤ s) :
    exp (-(2^2*s)) ≤ exp (-s)/2900
```

- `tail_power` · line 2128 · unverified · axioms unavailable

```lean
lemma tail_power {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    ((j:ℝ)+3)^10 * exp (-(((j:ℝ)+3)^2*s)) ≤ exp (-s)/20000 * (1/2)^j
```

- `three_tail` · line 2156 · unverified · axioms unavailable

```lean
lemma three_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 3 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2)| ≤ c * exp (-s)/10000
```

- `base_general` · line 2180 · unverified · axioms unavailable

```lean
lemma base_general {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm (x^2) ((j:ℝ)+1)) (-deriv heightDensity x)
```

- `base_small` · line 2191 · unverified · axioms unavailable

```lean
lemma base_small : 0 < deriv heightDensity (√(8/3))
```

- `scale_refined` · line 2209 · unverified · axioms unavailable

```lean
theorem scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    8/3 ≤ K^2 ∧ K^2 ≤ 11/4
```

- `test_eq` · line 2238 · unverified · axioms unavailable

```lean
lemma test_eq (s q a : ℝ) :
    correctionTest s q a = polyTest s q a * exp (-(a^2*s))
```

- `poly_bound` · line 2243 · unverified · axioms unavailable

```lean
lemma poly_bound {s q a : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
    |polyTest s q a| ≤ 1000*a^10
```

- `test_bounds` · line 2279 · unverified · axioms unavailable

```lean
lemma test_bounds {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    4 ≤ polyTest s 3 1 ∧ 0 ≤ polyTest s 3 2 ∧
    polyTest s 4 1 ≤ -4 ∧ polyTest s 4 2 ≤ 7000
```

- `test_tail` · line 2293 · unverified · axioms unavailable

```lean
lemma test_tail {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)))| ≤
      1000 * exp (-s)/10000
```

- `shift_range` · line 2309 · unverified · axioms unavailable

```lean
theorem shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    3 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 4
```

- `boundary_window` · line 2336 · unverified · axioms unavailable

```lean
lemma boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h)
    (hn : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h)
    (hn' : 25 ≤ width n) : Window (K^2) (width n) (h+2)
```

- `near_iff` · line 2352 · unverified · axioms unavailable

```lean
lemma near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `reduction` · line 2373 · unverified · axioms unavailable

```lean
theorem reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔
    ∀ n : ℕ, 1 ≤ n → 0 ≤ K^2*n + shiftQ (K^2) ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n + shiftQ (K^2)) - 1⌋
```

- `from_close` · line 2381 · unverified · axioms unavailable

```lean
theorem from_close (ht : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    CloseChecks (K^2)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `wave_positive` · line 2394 · unverified · axioms unavailable

```lean
lemma wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h+1) : 0 < wave h i
```

- `wave_zero` · line 2400 · unverified · axioms unavailable

```lean
@[simp] lemma wave_zero (h : ℕ) : wave h 0 = 0
```

- `wave_end` · line 2402 · unverified · axioms unavailable

```lean
@[simp] lemma wave_end (h : ℕ) : wave h (h+2) = 0
```

- `rate_pos` · line 2408 · unverified · axioms unavailable

```lean
lemma rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < rate h
```

- `rate_lt` · line 2416 · unverified · axioms unavailable

```lean
lemma rate_lt (h : ℕ) : rate h < rate (h+1)
```

- `wave_step` · line 2424 · unverified · axioms unavailable

```lean
lemma wave_step (h i : ℕ) (hi : 0 < i) :
    wave h (i-1) + wave h (i+1) = rate h * wave h i
```

- `W_reach` · line 2432 · unverified · axioms unavailable

```lean
lemma W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h+1)
    (ht : i ≤ t+1) (hp : i%2 = (t+1)%2) : 0 < W h t i
```

- `W_upper` · line 2442 · unverified · axioms unavailable

```lean
lemma W_upper (h t i : ℕ) (hi : i ≤ h+2) :
    (W h t i : ℝ)*wave h 1 ≤ rate h ^ t * wave h i
```

- `W_lower` · line 2462 · unverified · axioms unavailable

```lean
lemma W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h+2) (hp : i%2 = (t+1)%2) :
    rate h ^ t * wave h i ≤ (W h (2*h+t) i : ℝ)
```

- `W_return_upper` · line 2478 · unverified · axioms unavailable

```lean
lemma W_return_upper (h t : ℕ) : (W h t 1 : ℝ) ≤ rate h ^ t
```

- `W_growth` · line 2481 · unverified · axioms unavailable

```lean
lemma W_growth (h : ℕ) (hh : 1 ≤ h) : ∃ n : ℕ, h < n ∧ W h (2*n) 1 * 2 < W (h+1) (2*n) 1
```

- `eventually_win` · line 2497 · unverified · axioms unavailable

```lean
lemma eventually_win (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `mode_unbounded` · line 2508 · unverified · axioms unavailable

```lean
lemma mode_unbounded : Tendsto modalHeight atTop atTop
```

- `stable_sign` · line 2520 · unverified · axioms unavailable

```lean
lemma stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      ε ≤ |residual (K^2) n h| → |residual (K^2) n h| ≤ 3 →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ residual (K^2) n h ≤ 0)
```

- `wide_boundary` · line 2550 · unverified · axioms unavailable

```lean
lemma wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5)
    {h : ℕ} (hh : 2 ≤ h) : h+1 < boundary s q h
```

- `straddle` · line 2556 · unverified · axioms unavailable

```lean
lemma straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ boundary s q h) :
    s*((boundary s q h : ℝ)-1)+q < ((h:ℝ)+2)^2 ∧
      ((h:ℝ)+2)^2 ≤ s*boundary s q h+q
```

- `stable_comparisons` · line 2563 · unverified · axioms unavailable

```lean
theorem stable_comparisons {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      (residual (K^2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (ε < residual (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `mode_straddles` · line 2613 · unverified · axioms unavailable

```lean
theorem mode_straddles {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((modalHeight n : ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2)+ε ∧
      K^2*n+shiftQ (K^2)-ε < ((modalHeight n : ℝ)+2)^2
```

- `eventual_floor_bounds` · line 2642 · unverified · axioms unavailable

```lean
theorem eventual_floor_bounds {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌊√(K^2*n+shiftQ (K^2)-ε)-1⌋ ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ ⌊√(K^2*n+shiftQ (K^2)+ε)-1⌋
```

- `formula_cross` · line 2663 · unverified · axioms unavailable

```lean
lemma formula_cross {s q r : ℝ} (hf : Formula s q r) {n h : ℕ} (hn : 1 ≤ n)
    (hh : r ≤ (h:ℝ)+1) :
    h < modalHeight n ↔ ((h:ℝ)+1-r)^2 ≤ s*n+q
```

- `mode_cross` · line 2671 · unverified · axioms unavailable

```lean
lemma mode_cross {s q : ℝ} {n h : ℕ}
    (h₁ : ((modalHeight n : ℝ)+1)^2 ≤ s*n+q+1)
    (h₂ : s*n+q-1 < ((modalHeight n : ℝ)+2)^2) :
    (((h:ℝ)+2)^2 ≤ s*n+q-1 → h < modalHeight n) ∧
    (h < modalHeight n → ((h:ℝ)+2)^2 ≤ s*n+q+1)
```

- `formula_dist` · line 2686 · unverified · axioms unavailable

```lean
lemma formula_dist {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) :
    ∀ᶠ h : ℕ in atTop, |(((h:ℝ)+1-r)^2-((h:ℝ)+2)^2) - (q-shiftQ (K^2))| ≤ 4
```

- `forced_r` · line 2719 · unverified · axioms unavailable

```lean
theorem forced_r {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) : r = -1
```

- `circle_return` · line 2737 · unverified · axioms unavailable

```lean
lemma circle_return (x : Circle) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (fun i => f i • x) atTop (𝓝 0)
```

- `square_return` · line 2760 · unverified · axioms unavailable

```lean
lemma square_return (x : Circle) (N : ℕ) :
    (0 : Circle) ∈ closure {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y}
```

- `tiny_square` · line 2791 · unverified · axioms unavailable

```lean
lemma tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : ℤ, |(m:ℝ)^2*α-z| < δ
```

- `square_grid` · line 2800 · unverified · axioms unavailable

```lean
lemma square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1)
    (hs' : d < δ^2/8) (ht : 1 ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ |(k:ℝ)^2*d-t| < δ
```

- `signed_grid` · line 2828 · unverified · axioms unavailable

```lean
lemma signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0)
    (hs : |d| < 1) (hs' : |d| < δ^2/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*d - j - β| < δ
```

- `irrational_squares` · line 2849 · unverified · axioms unavailable

```lean
lemma irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ n : ℤ, |(L:ℝ)^2*α - n - β| < δ
```

- `gap_hits` · line 2865 · unverified · axioms unavailable

```lean
theorem gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s)
    (huv : u < v) (N : ℕ) :
    ∃ n h : ℕ, N ≤ n ∧ u < ((h:ℝ)+2)^2-s*n ∧ ((h:ℝ)+2)^2-s*n < v
```

- `forced_q` · line 2885 · unverified · axioms unavailable

```lean
theorem forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) (hf : Formula (K^2) q r) : q = shiftQ (K^2)
```

- `exact_criterion` · line 2911 · unverified · axioms unavailable

```lean
theorem exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) :
    (∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) ↔ CloseChecks (K^2)
```

- `loss2_step` · line 2932 · unverified · axioms unavailable

```lean
lemma loss2_step (m k : ℝ) (hm : 0 < m) :
    loss2 m (k+1) = loss2 m k +
      (2*gap m k + 2*(gap m k)^3/3 + 2*(gap m k)^5/5)
```

- `log_step2` · line 2940 · unverified · axioms unavailable

```lean
lemma log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-3*v^7) ≤ (1-v)/(1+v) ∧
      (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3+2*v^5/5))
```

- `seventh` · line 2953 · unverified · axioms unavailable

```lean
lemma seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^8/m^7 + 3*(gap m k)^7 ≤ 3*(k+1)^8/m^7
```

- `ratio_sandwich` · line 2962 · unverified · axioms unavailable

```lean
lemma ratio_sandwich (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - 3*(k:ℝ)^8/(width n)^7) ≤ ratio n k ∧
      ratio n k ≤ exp (-loss2 (width n) k)
```

- `loss2_cast` · line 2984 · unverified · axioms unavailable

```lean
lemma loss2_cast (m k c : ℝ) (hm : 0 < m) :
    -loss2 m k - c*k^8/m^7 =
      -qarg m k + (-(qarg m k)^2/6 / m + logFix (qarg m k) m⁻¹ c / m^2)
```

- `exp_small_limit` · line 2995 · unverified · axioms unavailable

```lean
lemma exp_small_limit (hm : Tendsto m l atTop) (hu : Tendsto u l (𝓝 U))
    (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => m i ^ 2 * (exp (u i/m i+v i/m i^2) - (1+u i/m i))) l
      (𝓝 (V + U^2/2))
```

- `exp_ratio_limit` · line 3032 · unverified · axioms unavailable

```lean
lemma exp_ratio_limit (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 z)) (c : ℝ) :
    Tendsto (fun i => m i ^ 2 * (exp (-p i+(-(p i)^2/6/m i + logFix (p i) (m i)⁻¹ c/m i^2)) -
      exp (-p i)*(1-(p i)^2/(6*m i)))) l (𝓝 (exp (-z)*bSecond z))
```

- `bin_second` · line 3053 · unverified · axioms unavailable

```lean
lemma bin_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (ratio (n i) (k i) - exp (-t)*(1-t^2/(6*w)))) l (𝓝 (exp (-z)*bSecond z))
```

- `kernel_second` · line 3077 · unverified · axioms unavailable

```lean
lemma kernel_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (kernel (n i) (k i) - (leading t + corr t/w))) l (𝓝 (kernel2 z))
```

- `remainder_point` · line 3116 · unverified · axioms unavailable

```lean
lemma remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ)
    (hf : ∀ x, HasDerivAt f (ψ x * G x) x)
    (hg : ∀ x, HasDerivAt g (G x) x)
    (hn : ∀ x, p ≠ x → G x ≠ 0) :
    ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `fourth_remainder` · line 3139 · unverified · axioms unavailable

```lean
lemma fourth_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, leading p - cubic z (p-z) = lead4 c * ((p-z)^4/24)
```

- `second_remainder` · line 3155 · unverified · axioms unavailable

```lean
lemma second_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, corr p - (corr z + corr1 z*(p-z)) = corr2 c * ((p-z)^2/2)
```

- `tendsto_mid` · line 3164 · unverified · axioms unavailable

```lean
lemma tendsto_mid {c : ι → ℝ} (hp : Tendsto p l (𝓝 z))
    (hc : ∀ i, c i ∈ Set.uIcc z (p i)) : Tendsto c l (𝓝 z)
```

- `point_limit` · line 3174 · unverified · axioms unavailable

```lean
lemma point_limit {D : ℝ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z))
    (hd : Tendsto (fun i => width (n i) * (qarg (width (n i)) (k i) - z)^2) l (𝓝 D)) :
    Tendsto (fun i => (width (n i))^2 * (kernel (n i) (k i) -
      approx z (width (n i)) (qarg (width (n i)) (k i)-z))) l (𝓝 (pointCorrection z D))
```

- `tilt_square_limit` · line 3196 · unverified · axioms unavailable

```lean
lemma tilt_square_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => m i * (tilt (m i) (L i) a r)^2) l (𝓝 (4*(a^2*s)*r^2))
```

- `tendsto_zero_sq` · line 3207 · unverified · axioms unavailable

```lean
lemma tendsto_zero_sq {u : ι → ℝ} (hu : Tendsto (fun i => u i ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0)
```

- `tilt_limit` · line 3214 · unverified · axioms unavailable

```lean
lemma tilt_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => tilt (m i) (L i) a r) l (𝓝 0)
```

- `drift_limit` · line 3222 · unverified · axioms unavailable

```lean
lemma drift_limit (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => drift s (m i) (L i) a r) l (𝓝 (a^2*w+r^2))
```

- `offset_limit` · line 3226 · unverified · axioms unavailable

```lean
lemma offset_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) :
    Tendsto (fun i => width (n i)^2 * (kernel (n i) (k i) -
      approx (a^2*s) (width (n i)) (drift s (width (n i)) (L i) a r/width (n i) +
        tilt (width (n i)) (L i) a r))) l (𝓝 (pointCorrection (a^2*s) (4*(a^2*s)*r^2)))
```

- `extra_limit` · line 3269 · unverified · axioms unavailable

```lean
lemma extra_limit (hpos : ∀ i, 0 < m i) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => L i ^ 2-s*m i) l (𝓝 w))
    (a r : ℝ) :
    Tendsto (fun i =>
      let b := drift s (m i) (L i) a r
      let c := tilt (m i) (L i) a r
      (m i)^2 * ((approx (a^2*s) (m i) (b/m i+c) + approx (a^2*s) (m i) (b/m i-c))/2 -
        localApprox s (m i) (L i) a r)) l
      (𝓝 (extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2)))
```

- `pair_limit` · line 3300 · unverified · axioms unavailable

```lean
lemma pair_limit {k' : ι → ℕ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) (hk' : ∀ i, (k' i : ℝ) = a*L i-r) :
    Tendsto (fun i => width (n i)^2 *
      ((kernel (n i) (k i)+kernel (n i) (k' i))/2-localApprox s (width (n i)) (L i) a r))
      l (𝓝 (coefficient s w a r))
```

- `block_limit` · line 3328 · unverified · axioms unavailable

```lean
lemma block_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-s*width (n i)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => width (n i)^2 * (block (n i) (h i) j -
      model s (width (n i)) (h i+2) (j+1))) l (𝓝 (blockCorrection s w j))
```

- `second_expansion` · line 3346 · unverified · axioms unavailable

```lean
lemma second_expansion {K : ℝ} (hk : 0 < K) (hK : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-K^2*width (n i)) l (𝓝 w))
    (hh : ∀ᶠ i in l, 1 ≤ h i ∧ h i < n i ∧ Window (K^2) (width (n i)) (h i+2)) :
    Tendsto (fun i => width (n i)^2 * (comparison (n i) (h i) -
      (-curvature (K^2)*residual (K^2) (n i) (h i))/width (n i))) l
        (𝓝 (nextCoeff (K^2) w))
```

- `exp_eight_up` · line 3369 · unverified · axioms unavailable

```lean
lemma exp_eight_up : exp (8+7/100) ≤ 3400
```

- `two_lower` · line 3378 · unverified · axioms unavailable

```lean
lemma two_lower {s : ℝ} (hs : s ≤ 269/100) :
    exp (-s)/3400 ≤ exp (-(2^2*s))
```

- `base_tail` · line 3384 · unverified · axioms unavailable

```lean
lemma base_tail {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)))| ≤ 100*exp (-s)/10000
```

- `sharp_scale` · line 3409 · unverified · axioms unavailable

```lean
lemma sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100
```

- `sharp_tests` · line 3432 · unverified · axioms unavailable

```lean
lemma sharp_tests {s : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100) :
    -102/100 ≤ polyTest s (354/100) 1 ∧ 3900 ≤ polyTest s (354/100) 2 ∧
    polyTest s (365/100) 1 ≤ -174/100 ∧ polyTest s (365/100) 2 ≤ 4600
```

- `sharp_shift` · line 3446 · unverified · axioms unavailable

```lean
lemma sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    354/100 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 365/100
```

- `coeff_plain` · line 3477 · unverified · axioms unavailable

```lean
lemma coeff_plain (s w a r : ℝ) :
    coefficient s w a r = plain s w a r * exp (-(a^2*s))
```

- `abs_monomial` · line 3482 · unverified · axioms unavailable

```lean
lemma abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) (i j k l : ℕ) (hk : k+l ≤ 12) :
    -(3^i*4^j*a^12) ≤ s^i*w^j*a^k*r^l ∧ s^i*w^j*a^k*r^l ≤ 3^i*4^j*a^12
```

- `plain_bound` · line 3494 · unverified · axioms unavailable

```lean
lemma plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) : |plain s w a r| ≤ 20000*a^12
```

- `block_plain` · line 3533 · unverified · axioms unavailable

```lean
lemma block_plain (s q : ℝ) (j : ℕ) :
    blockCorrection s (q-5*s/2) j = plainBlock s q j * exp (-(((j:ℝ)+1)^2*s))
```

- `shifted_bound` · line 3537 · unverified · axioms unavailable

```lean
lemma shifted_bound {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) (i j : ℕ) :
    -((1/100)^i*(6/100)^j) ≤ (s-268/100)^i * (q-36/10)^j ∧
      (s-268/100)^i * (q-36/10)^j ≤ (1/100)^i*(6/100)^j
```

- `eval_block_0` · line 3546 · unverified · axioms unavailable

```lean
lemma eval_block_0 (s q : ℝ) :
    plainBlock s q 0 = (2)*s^2*q^2 +
    (-44/3)*s^3*q +
    (3001/120)*s^4 +
    (-14)*s*q^2 +
    (153/2)*s^2*q +
    (-2119/20)*s^3 +
    (35/2)*q^2 +
    (-205/2)*s*q +
    (1175/8)*s^2 +
    (2/3)*s^4*q +
    (-21/10)*s^5 +
    (20)*q +
    (-199/4)*s +
    (9/4) +
    (1/18)*s^6
```

- `bound_block_0` · line 3566 · unverified · axioms unavailable

```lean
lemma bound_block_0 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 0 ≤ 51/100
```

- `eval_block_1` · line 3573 · unverified · axioms unavailable

```lean
lemma eval_block_1 (s q : ℝ) :
    plainBlock s q 1 = (2048)*s^2*q^2 +
    (-57344/3)*s^3*q +
    (30336)*s^2*q +
    (675968/15)*s^4 +
    (-323136/5)*s^3 +
    (32680)*s^2 +
    (-3584)*s*q^2 +
    (-13280)*s*q +
    (-4696)*s +
    (1120)*q^2 +
    (1160)*q +
    (84) +
    (8192/3)*s^4*q +
    (-169984/15)*s^5 +
    (8192/9)*s^6
```

- `bound_block_1` · line 3593 · unverified · axioms unavailable

```lean
lemma bound_block_1 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 1 ≤ -2600
```

- `eval_block_2` · line 3600 · unverified · axioms unavailable

```lean
lemma eval_block_2 (s q : ℝ) :
    plainBlock s q 2 = (118098)*s^2*q^2 +
    (-1495908)*s^3*q +
    (2473497/2)*s^2*q +
    (195537483/40)*s^4 +
    (-78229719/20)*s^3 +
    (8690895/8)*s^2 +
    (-91854)*s*q^2 +
    (-557685/2)*s*q +
    (-347679/4)*s +
    (25515/2)*q^2 +
    (12960)*q +
    (3561/4) +
    (354294)*s^4*q +
    (-20608101/10)*s^5 +
    (531441/2)*s^6
```

- `bound_block_2` · line 3620 · unverified · axioms unavailable

```lean
lemma bound_block_2 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 2 ≤ 0
```

- `correction_tail` · line 3627 · unverified · axioms unavailable

```lean
lemma correction_tail {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    20000*((j:ℝ)+4)^14 * exp (-(((j:ℝ)+4)^2*s)) ≤ exp (-s)/1000 * (1/2)^j
```

- `tail_actual` · line 3656 · unverified · axioms unavailable

```lean
lemma tail_actual {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (j : ℕ) : |blockCorrection s (q-5*s/2) (j+3)| ≤ exp (-s)/1000*(1/2)^j
```

- `correction_neg` · line 3684 · unverified · axioms unavailable

```lean
theorem correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    nextCoeff (K^2) (shiftQ (K^2)-5*K^2/2) < 0
```

- `tau_pos` · line 3722 · unverified · axioms unavailable

```lean
lemma tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    0 < tau (K^2)
```

- `focus_rows` · line 3734 · unverified · axioms unavailable

```lean
lemma focus_rows (s : ℝ) : Tendsto Prod.fst (focus s) (atTop : Filter ℕ)
```

- `width_top` · line 3737 · unverified · axioms unavailable

```lean
lemma width_top : Tendsto width atTop atTop
```

- `focus_mem` · line 3743 · unverified · axioms unavailable

```lean
lemma focus_mem (s : ℝ) : ∀ᶠ p in focus s, p ∈ closeSet s
```

- `focus_zero` · line 3747 · unverified · axioms unavailable

```lean
lemma focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => residual (K^2) p.1 p.2) (focus (K^2)) (𝓝 0)
```

- `focus_limit` · line 3761 · unverified · axioms unavailable

```lean
lemma focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => normalized (K^2) p.1 p.2 - scaled (K^2) p.1 p.2)
      (focus (K^2)) (𝓝 (-tau (K^2)))
```

- `normalized_sign` · line 3782 · unverified · axioms unavailable

```lean
lemma normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    normalized (K^2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `close_estimate` · line 3788 · unverified · axioms unavailable

```lean
lemma close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n,h) ∈ closeSet (K^2) →
      (scaled (K^2) n h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `near_close` · line 3804 · unverified · axioms unavailable

```lean
lemma near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (he : Near (K^2) n h) : (n,h) ∈ closeSet (K^2)
```

- `timely` · line 3815 · unverified · axioms unavailable

```lean
lemma timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `grid_facts` · line 3841 · unverified · axioms unavailable

```lean
lemma grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) :
    h < previous (K^2) h ∧ 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 ∧
    residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h ∧
    grid (K^2) h ≤ scaled (K^2) (previous (K^2) h) h ∧
    scaled (K^2) (previous (K^2) h) h ≤ grid (K^2) h + 8 * remainder (K^2) h
```

- `previous_estimate` · line 3868 · unverified · axioms unavailable

```lean
lemma previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `rational_spacing` · line 3911 · unverified · axioms unavailable

```lean
lemma rational_spacing {s : ℝ} (hr : ¬ Irrational s) :
    ∃ d : ℝ, 0 < d ∧ ∀ n h : ℕ, 0 < residual s n h → d ≤ residual s n h
```

- `rational_grid` · line 3932 · unverified · axioms unavailable

```lean
lemma rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ¬ Irrational (K^2)) :
    Tendsto (grid (K^2)) atTop atTop
```

- `required_grid_gap` · line 3951 · unverified · axioms unavailable

```lean
theorem required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : ∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, tau (K^2)-ε ≤ grid (K^2) h
```

- `eventual_switches` · line 3965 · unverified · axioms unavailable

```lean
theorem eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) (hg : ∀ᶠ h : ℕ in atTop, tau (K^2)+ε < grid (K^2) h) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `all_large_columns` · line 3974 · unverified · axioms unavailable

```lean
lemma all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h < n →
      (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `eventually_unimodal` · line 3999 · unverified · axioms unavailable

```lean
theorem eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j < n →
      dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
      dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `between_rows` · line 4013 · unverified · axioms unavailable

```lean
theorem between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, guess (K^2) n ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `guess_step` · line 4037 · unverified · axioms unavailable

```lean
lemma guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) : guess (K^2) (n+1) ≤ guess (K^2) n + 1
```

- `guess_mono` · line 4056 · unverified · axioms unavailable

```lean
lemma guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (guess s)
```

- `exceptions` · line 4063 · unverified · axioms unavailable

```lean
theorem exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∃ H : ℕ, ∀ N : ℕ, (misses (K^2) N : ℝ) ≤ H + √(K^2*N+shiftQ (K^2))
```

- `density_one` · line 4093 · unverified · axioms unavailable

```lean
theorem density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N : ℝ)/N) atTop (𝓝 0)
```

- `fastB_cast` · line 4127 · unverified · axioms unavailable

```lean
lemma fastB_cast (n k : ℕ) : (fastB n k : ℝ) = B n k
```

- `double_diff` · line 4133 · unverified · axioms unavailable

```lean
lemma double_diff (n : ℕ) (k : ℤ) :
    (2*n+1:ℝ)*(2*n+2)*diff (B n) k =
      (4*(k:ℝ)^2-(2*n+2))*B (n+1) k
```

- `unit_cast` · line 4144 · unverified · axioms unavailable

```lean
lemma unit_cast (n a j : ℕ) :
    (unitTerm n (a+2) (j+1) : ℝ) = ((2*n+1:ℝ)*(2*n+2))*diff (B n) ((j+1:ℤ)*(a+2))
```

- `fastSum_eq` · line 4152 · unverified · axioms unavailable

```lean
lemma fastSum_eq (n L u : ℕ) :
    (fastSum n L u : ℝ) = ∑ j ∈ range u, (unitTerm n L (j+1) : ℝ)
```

- `strip_eq` · line 4158 · unverified · axioms unavailable

```lean
lemma strip_eq (n a : ℕ) :
    (strip n a : ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      (B n 0-B n 1-(W a (2*n) 1 : ℝ))
```

- `sign_exact` · line 4169 · unverified · axioms unavailable

```lean
lemma sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `exp_interval` · line 4181 · unverified · axioms unavailable

```lean
lemma exp_interval {x : ℝ} (hx : |x| ≤ 1) :
    let S
```

- `exp_close_bounds` · line 4195 · unverified · axioms unavailable

```lean
lemma exp_close_bounds {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    (31023325/10000 ≤ exp (3*s) ∧ exp (3*s) ≤ 31023328/10000) ∧
    (2047000000 ≤ exp (8*s) ∧ exp (8*s) ≤ 2048000000)
```

- `four_tail` · line 4228 · unverified · axioms unavailable

```lean
lemma four_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 4 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2 + f 3)| ≤ c * exp (-s)/2500000000
```

- `rel_exp` · line 4259 · unverified · axioms unavailable

```lean
lemma rel_exp {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    exp (-s)/3102.3328 ≤ exp (-(2^2*s)) ∧ exp (-(2^2*s)) ≤ exp (-s)/3102.3325 ∧
    exp (-s)/2048000000 ≤ exp (-(3^2*s)) ∧ exp (-(3^2*s)) ≤ exp (-s)/2047000000
```

- `base_tail3` · line 4267 · unverified · axioms unavailable

```lean
lemma base_tail3 {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)) + 9 * pol (3^2*s) * exp (-(3^2*s)))| ≤ 100*exp (-s)/2500000000
```

- `precise_scale` · line 4292 · unverified · axioms unavailable

```lean
lemma precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    sLo ≤ K^2 ∧ K^2 ≤ sHi
```

- `tight_tests` · line 4324 · unverified · axioms unavailable

```lean
lemma tight_tests {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    -1.37235 ≤ polyTest s qLo 1 ∧ 4257.33 ≤ polyTest s qLo 2 ∧ 355700 ≤ polyTest s qLo 3 ∧
    polyTest s qHi 1 ≤ -1.37264 ∧ polyTest s qHi 2 ≤ 4257.46 ∧ polyTest s qHi 3 ≤ 355800
```

- `test_tail3` · line 4340 · unverified · axioms unavailable

```lean
lemma test_tail3 {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)) + polyTest s q 3 * exp (-(3^2*s)))| ≤
      1000 * exp (-s)/2500000000
```

- `precise_shift` · line 4356 · unverified · axioms unavailable

```lean
theorem precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    qLo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ qHi
```

- `segment_spec` · line 4394 · unverified · axioms unavailable

```lean
lemma segment_spec (a j : ℕ) (hs : segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a+j) :
    verify h = true
```

- `checked_row` · line 4404 · unverified · axioms unavailable

```lean
lemma checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hv : verify h = true) :
    boundary (K^2) (shiftQ (K^2)) h = firstRow h ∧
    h+1 < firstRow h ∧
    dyckHeightCount (firstRow h) h < dyckHeightCount (firstRow h) (h+1) ∧
    dyckHeightCount (firstRow h-1) (h+1) ≤ dyckHeightCount (firstRow h-1) h
```

- `quartic_pos` · line 4436 · unverified · axioms unavailable

```lean
lemma quartic_pos {n : ℕ} {k : ℤ} (hk : 11*((n:ℝ)+2) ≤ 4*(k:ℝ)^2) :
    0 < quartic n k
```

- `descending_tail` · line 4447 · unverified · axioms unavailable

```lean
theorem descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n)
    (ht : 11*(n+2) ≤ 4*(h+2)^2) : dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `win_of_check` · line 4473 · unverified · axioms unavailable

```lean
lemma win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hv : verify h = true) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `tail_agrees` · line 4484 · unverified · axioms unavailable

```lean
lemma tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11*(n+2) ≤ 4*(h+2)^2) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `first_segment` · line 4494 · unverified · axioms unavailable

```lean
lemma first_segment : segment 1 64 = true
```

- `second_segment` · line 4496 · unverified · axioms unavailable

```lean
lemma second_segment : segment 65 36 = true
```

- `verified_prefix` · line 4498 · unverified · axioms unavailable

```lean
theorem verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : verify h = true
```

- `prefix_comparison` · line 4503 · unverified · axioms unavailable

```lean
theorem prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hu : n ≤ 3855) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `prefix_formula` · line 4512 · unverified · axioms unavailable

```lean
theorem prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3855) :
    0 ≤ K^2*n+shiftQ (K^2) ∧ (modalHeight n : ℤ) = guess (K^2) n
```

- `S_pos` · line 4548 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 4559 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 4580 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 4585 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 4590 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 4592 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 4596 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 4603 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 4612 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 4627 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `compute_fits` · line 4673 · unverified · axioms unavailable

```lean
lemma compute_fits {z b D T x e i j k : ℝ}
    {z' b' D' T' x' e' i' j' k' : Box}
    (hz : Fits z' z)
    (hb : Fits b' b)
    (hD : Fits D' D)
    (hT : Fits T' T)
    (hx : Fits x' x)
    (he : Fits e' e)
    (hi : Fits i' i)
    (hj : Fits j' j)
    (hk : Fits k' k)
    :
    let c
```

- `valid_three` · line 4761 · unverified · axioms unavailable

```lean
lemma valid_three : valid 10 ∧ valid 1000 ∧ valid 27000
```

- `bounds_three` · line 4764 · unverified · axioms unavailable

```lean
lemma bounds_three :
    (-14)*S ≤ 10*(headBox 10).lo ∧ 10*(headBox 10).hi ≤ -4*S ∧
    (-12)*S ≤ (headBox 1000).lo ∧ (headBox 1000).hi ≤ 12*S ∧
    (-400)*S ≤ (headBox 27000).lo ∧ (headBox 27000).hi ≤ 400*S
```

- `scale_fits` · line 4769 · unverified · axioms unavailable

```lean
lemma scale_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) : Fits scaleBox s
```

- `x_fits` · line 4773 · unverified · axioms unavailable

```lean
lemma x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3800) : Fits xBox x
```

- `w_fits` · line 4777 · unverified · axioms unavailable

```lean
lemma w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h t : ℕ) (ht : |residual (K^2) n h| ≤ t/10000) :
    Fits (wBox t) (((h:ℝ)+2)^2-K^2*width n)
```

- `rem_fits` · line 4790 · unverified · axioms unavailable

```lean
lemma rem_fits {y : ℝ} (hy : |y| ≤ 3) : Fits remBox y
```

- `err_fits` · line 4795 · unverified · axioms unavailable

```lean
lemma err_fits (a : ℕ) {e : ℝ} (he : -(3*(a:ℝ)^2)^4/20-1 ≤ e) (he' : e ≤ (3*(a:ℝ)^2)^2) :
    Fits (errBox a) e
```

- `mult_fits` · line 4800 · unverified · axioms unavailable

```lean
lemma mult_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    Fits (multBox a) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `valid.safe_at` · line 4819 · unverified · axioms unavailable

```lean
lemma valid.safe_at {t : ℕ} (hv : valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
    safe t a r
```

- `box_approx` · line 4839 · unverified · axioms unavailable

```lean
lemma box_approx {a r : ℕ} {sb wb xb : Box} (hsa : passes (boxes sb wb xb a r)) {s w x e : ℝ}
    (hs : Fits sb s) (hw : Fits wb w) (hx : Fits xb x)
    (he : Fits (errBox a) e) :
    ApproxBox (boxes sb wb xb a r).2.2 ((a:ℝ)^2*s) ((a:ℝ)^2*w+(r:ℝ)^2)
      (4*((a:ℝ)^2*s)*(r:ℝ)^2) (4*((a:ℝ)^2*w)*(r:ℝ)^2) x e
```

- `jet_bound` · line 4868 · unverified · axioms unavailable

```lean
lemma jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) :
    |exp c| ≤ 3
```

- `exp_jet` · line 4879 · unverified · axioms unavailable

```lean
lemma exp_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ exp p = 1 + p + p^2/2 + p^3*u/6
```

- `cosh_jet` · line 4902 · unverified · axioms unavailable

```lean
lemma cosh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ cosh p = 1 + p^2/2 + p^4/24 + p^6*u/720
```

- `sinh_jet` · line 4936 · unverified · axioms unavailable

```lean
lemma sinh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ sinh p = p + p^3/6 + p^5*u/120
```

- `expo_split` · line 4973 · unverified · axioms unavailable

```lean
lemma expo_split (x e z b d c : ℝ) (hc : c^2 = x*d) :
    let v
```

- `quart_split` · line 4983 · unverified · axioms unavailable

```lean
lemma quart_split (x z b D T c : ℝ) (hc : c^2 = x*(D+x*T)) :
    let P
```

- `mean_exp` · line 4992 · unverified · axioms unavailable

```lean
lemma mean_exp (z y u V W : ℝ) :
    (exp (-z+y+u)*(V+W)+exp (-z+y+(-u))*(V+(-W)))/2 =
    exp (-z)*exp y*(V*cosh u+W*sinh u)
```

- `cosh_expand` · line 4998 · unverified · axioms unavailable

```lean
lemma cosh_expand (x d D T B B1 i c : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (hi : cosh (c*B) = 1+(c*B)^2/2+(c*B)^4/24+(c*B)^6*i/720) :
    cosh (c*B) = 1+x*D/2+x^2*((T+d*B1*(B-1))/2+
      (d*d)*((B*B)*(B*B))/24*(1+x*d*(B*B)*i/30))
```

- `sinh_expand` · line 5007 · unverified · axioms unavailable

```lean
lemma sinh_expand (x d B j c : ℝ) (hc : c^2 = x*d)
    (hj : sinh (c*B) = c*B+(c*B)^3/6+(c*B)^5*j/120) :
    sinh (c*B) = c*B*(1+x*(d*(B*B)/6*(1+x*d*(B*B)*j/20)))
```

- `exp_expand` · line 5014 · unverified · axioms unavailable

```lean
lemma exp_expand (x A A0 A1 k : ℝ) (ha : A = A0+x*A1)
    (hk : exp (x*A) = 1+x*A+(x*A)^2/2+(x*A)^3*k/6) :
    exp (x*A) = 1+x*A0+x^2*(A1+(A*A)/2*(1+x*A*k/3))
```

- `inside_expand` · line 5020 · unverified · axioms unavailable

```lean
lemma inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (he : E = E0+x*E1) (ho : O = O0+x*O1) :
    let M
```

- `outer_expand` · line 5029 · unverified · axioms unavailable

```lean
lemma outer_expand (x A0 H P M N : ℝ) :
    (1+x*A0+x^2*H)*(P+x*(M+x*N)) =
    P+x*(M+A0*P)+x^2*(N+A0*(M+x*N)+H*(P+x*(M+x*N)))
```

- `localX_eq` · line 5035 · unverified · axioms unavailable

```lean
lemma localX_eq (z x b D : ℝ) :
    let P
```

- `sample_pair` · line 5046 · unverified · axioms unavailable

```lean
lemma sample_pair {bnd : Box} {z b D T x e c : ℝ}
    (h : ApproxBox bnd z b D T x e) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, Fits bnd R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `small_log` · line 5100 · unverified · axioms unavailable

```lean
lemma small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/6) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-2*v^7/5) ≤ (1-v)/(1+v)
```

- `seventh_tight` · line 5111 · unverified · axioms unavailable

```lean
lemma seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    k^8/20/m^7 + 2*(gap m k)^7/5 ≤ (k+1)^8/20/m^7
```

- `ratio_refined` · line 5119 · unverified · axioms unavailable

```lean
lemma ratio_refined (n k : ℕ) (hk : 6*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - (k:ℝ)^8/20/(width n)^7) ≤ ratio n k
```

- `ratio_pair` · line 5134 · unverified · axioms unavailable

```lean
lemma ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    exp (expo x (-U^4/20-1) p) ≤ ratio n k ∧ ratio n k ≤ exp (expo x (U^2) p)
```

- `Sharp.arg` · line 5174 · unverified · axioms unavailable

```lean
lemma Sharp.arg {s m L a r : ℝ} (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    5/2*a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ 3*a^2
```

- `quart_nonneg` · line 5198 · unverified · axioms unavailable

```lean
lemma quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ quart x p
```

- `ratio_weight` · line 5202 · unverified · axioms unavailable

```lean
lemma ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    (0 ≤ quart x p →
      sample x (-U^4/20-1) p ≤ kernel n k ∧ kernel n k ≤ sample x (U^2) p) ∧
    (quart x p ≤ 0 →
      sample x (U^2) p ≤ kernel n k ∧ kernel n k ≤ sample x (-U^4/20-1) p)
```

- `real_pair_sandwich` · line 5217 · unverified · axioms unavailable

```lean
lemma real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ}
    (h : Sharp s (width n) L) (hx : x = (width n)⁻¹)
    (ha : 1 ≤ a) (ha' : 36*(3*a^2) ≤ width n) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    let U
```

- `fit_sandwich` · line 5252 · unverified · axioms unavailable

```lean
lemma fit_sandwich {b : Box} {u v y : ℝ} (hu : Fits b u) (hv : Fits b v)
    (h : u ≤ y ∧ y ≤ v) : Fits b y
```

- `scaled_sample` · line 5259 · unverified · axioms unavailable

```lean
lemma scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : Box}
    (h : Sharp s m L) (hs : Fits sb s) (hw : Fits wb (L^2-s*m)) (hx : Fits xb m⁻¹)
    (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s))) (hsa : passes (boxes sb wb xb a r))
    {e : ℝ} (he : Fits (errBox a) e) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r))
```

- `paired_box` · line 5296 · unverified · axioms unavailable

```lean
lemma paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : Box}
    (h : Sharp s (width n) L) (hsc : Fits sb s) (hw : Fits wb (L^2-s*width n))
    (hx : Fits xb (width n)⁻¹) (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s)))
    (hsa : passes (boxes sb wb xb a r)) (ha : 36*(3*(a:ℝ)^2) ≤ width n) (hr : r < a)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r))
```

- `piece_fits` · line 5328 · unverified · axioms unavailable

```lean
lemma piece_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t)
    (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
    Fits (unitBox t (j+1) r) (piece s n h j r)
```

- `measured_eq` · line 5346 · unverified · axioms unavailable

```lean
lemma measured_eq (s : ℝ) (n h j : ℕ) :
    measured s n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), piece s n h j (u-v+(v-u))
```

- `head_fits` · line 5375 · unverified · axioms unavailable

```lean
lemma head_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t) :
    Fits (headBox t) (∑ j ∈ range 4, measured s n h j)
```

- `Sharp.weight` · line 5406 · unverified · axioms unavailable

```lean
lemma Sharp.weight {s m L a : ℝ} (h : Sharp s m L) : exp (-(a^2*s)) ≤ sharpWeight a
```

- `sharp_kernel_window` · line 5415 · unverified · axioms unavailable

```lean
lemma sharp_kernel_window {n k : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_pair_estimate` · line 5429 · unverified · axioms unavailable

```lean
lemma sharp_pair_estimate {n k l : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_block_estimate` · line 5450 · unverified · axioms unavailable

```lean
lemma sharp_block_estimate {n h j : ℕ} (hw : Sharp s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ sharpCost (j+1)/(width n)^2
```

- `sharpCost_eq` · line 5478 · unverified · axioms unavailable

```lean
lemma sharpCost_eq (a : ℝ) : sharpCost a = 6000000000*a^14*exp (-(5/2*a^2))
```

- `sharp_tail` · line 5482 · unverified · axioms unavailable

```lean
lemma sharp_tail (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+5) ≤ exp (-s)/1000 * (1/2)^j
```

- `measured_tail` · line 5513 · unverified · axioms unavailable

```lean
lemma measured_tail {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+4)| ≤ 1/1000*(1/2)^j
```

- `measured_sum` · line 5530 · unverified · axioms unavailable

```lean
lemma measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    HasSum (measured (K^2) n h) (adjustment (K^2) n h)
```

- `effective_tail` · line 5542 · unverified · axioms unavailable

```lean
lemma effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j| ≤ 1/500
```

- `slope_term_bound` · line 5557 · unverified · axioms unavailable

```lean
lemma slope_term_bound (hs : 8/3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
    |slopeTerm s a| ≤ 200*(a^10 * exp (-(a^2*s)))
```

- `slope_scale_bound` · line 5575 · unverified · axioms unavailable

```lean
lemma slope_scale_bound (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    8 ≤ slopeScale s ∧ slopeScale s ≤ 9
```

- `fit_bounds` · line 5597 · unverified · axioms unavailable

```lean
lemma fit_bounds {b : Box} {v : ℝ} {l u p : ℤ} (h : Fits b v) (hp : 0 < p)
    (hl : l*S ≤ p*b.lo) (hu : p*b.hi ≤ u*S) :
    l ≤ (p:ℝ)*v ∧ (p:ℝ)*v ≤ u
```

- `adjustment_bounds` · line 5611 · unverified · axioms unavailable

```lean
lemma adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    (|residual (K^2) n h| ≤ 0.001 →
      -1.41 ≤ adjustment (K^2) n h ∧ adjustment (K^2) n h ≤ -0.39) ∧
    (|residual (K^2) n h| ≤ 0.1 → |adjustment (K^2) n h| ≤ 13) ∧
    (|residual (K^2) n h| ≤ 2.7 → |adjustment (K^2) n h| ≤ 401)
```

- `switch_estimates` · line 5640 · unverified · axioms unavailable

```lean
lemma switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hb : SwitchRow (K^2) n h) :
    Sharp (K^2) (width n) (h+2) ∧ |residual (K^2) n h| ≤ 2.7
```

- `sign_arithmetic` · line 5661 · unverified · axioms unavailable

```lean
lemma sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
    (h₁ : |R| ≤ 0.001 → -1.41 ≤ V - C*(m*R) ∧ V - C*(m*R) ≤ -0.39)
    (h₂ : |R| ≤ 0.1 → |V - C*(m*R)| ≤ 13) (h₃ : |V - C*(m*R)| ≤ 401) :
    (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V)
```

- `observed_sign` · line 5691 · unverified · axioms unavailable

```lean
lemma observed_sign (s : ℝ) (n h : ℕ) : observed s n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `switch_signs` · line 5696 · unverified · axioms unavailable

```lean
theorem switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : SwitchRow (K^2) n h) :
    (scaled (K^2) n h ≤ 0.04 → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (0.18 ≤ scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `all_timely` · line 5707 · unverified · axioms unavailable

```lean
theorem all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 1 ≤ h) :
    let n
```

- `extra_certificate` · line 5723 · unverified · axioms unavailable

```lean
lemma extra_certificate : valid 54000 ∧ (-1100)*S ≤ (headBox 54000).lo ∧
    (headBox 54000).hi ≤ 1100*S
```

- `two_before` · line 5726 · unverified · axioms unavailable

```lean
lemma two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `column_bounds` · line 5763 · unverified · axioms unavailable

```lean
theorem column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `unimodal` · line 5779 · unverified · axioms unavailable

```lean
theorem unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
    (h₄ : dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `all_rows` · line 5789 · unverified · axioms unavailable

```lean
theorem all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hp : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n : ℤ) ∧ (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `rational_repeat` · line 5818 · unverified · axioms unavailable

```lean
lemma rational_repeat (hp : 0 < s) (hi : ¬ Irrational s) (n h N : ℕ) :
    ∃ i j : ℕ, N < i ∧ ((j:ℝ)+2)^2-s*i = ((h:ℝ)+2)^2-s*n
```

- `exact_residual` · line 5841 · unverified · axioms unavailable

```lean
lemma exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
    residual (K^2) n h ≤ 0
```

- `forced_prediction` · line 5865 · unverified · axioms unavailable

```lean
theorem forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n : ℕ) (hn : 1 ≤ n) : (modalHeight n:ℤ) = guess (K^2) n
```

- `law_iff_switches` · line 5882 · unverified · axioms unavailable

```lean
theorem law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `before_boundary` · line 5895 · unverified · axioms unavailable

```lean
lemma before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    h < previous (K^2) h ∧ previous (K^2) h + 1 = boundary (K^2) (shiftQ (K^2)) h
```

- `late_iff` · line 5904 · unverified · axioms unavailable

```lean
lemma late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    lateTest (K^2) h ↔ dyckHeightCount (previous (K^2) h) (h+1) ≤
      dyckHeightCount (previous (K^2) h) h
```

- `late_bounds` · line 5910 · unverified · axioms unavailable

```lean
theorem late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    (lateTest (K^2) h → 0.039 ≤ grid (K^2) h) ∧
    (0.18 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `law_iff_late` · line 5926 · unverified · axioms unavailable

```lean
theorem law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → lateTest (K^2) h
```

- `effective_reduction` · line 5945 · unverified · axioms unavailable

```lean
theorem effective_reduction {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `of_grid_bound` · line 5957 · unverified · axioms unavailable

```lean
theorem of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 100 < h → 0.18 ≤ grid (K^2) h) : Law
```

- `powers_ok` · line 5971 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 5982 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 5999 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 280, v^k/k.factorial)
```

- `ev_ok` · line 6014 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 6039 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 6044 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 6054 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 6078 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 6094 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 20).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 20).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 20).lo ∧
    (firstBoxes (testB betweenS rightQ) 20).hi < -(10^15)
```

- `far_terms` · line 6100 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+21)^10*exp (-(((j:ℝ)+21)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 6131 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 20 + ⟨-2,2⟩) v
```

- `base_eval` · line 6163 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 20 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 6185 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 20 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 6199 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 6206 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 6215 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 6219 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 6226 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 6231 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `clearRun_spec` · line 6328 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 6338 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 6363 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 6386 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 6394 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 6419 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 6435 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 6457 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 6465 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 6477 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 6510 · unverified · axioms unavailable

```lean
lemma covered : 18*10^99 < limit
```

- `certified_200` · line 6512 · unverified · axioms unavailable

```lean
theorem certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^200) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `unbounded_test` · line 6528 · unverified · axioms unavailable

```lean
theorem unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `tail13` · line 6581 · unverified · axioms unavailable

```lean
lemma tail13 (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+14) ≤ exp (-s)/(2*10^180) * (1/2)^j
```

- `measured13` · line 6612 · unverified · axioms unavailable

```lean
lemma measured13 {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+13)| ≤ 1/(2*10^180)*(1/2)^j
```

- `effective13` · line 6625 · unverified · axioms unavailable

```lean
lemma effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j| ≤ 1/10^180
```

- `audit_ok` · line 6640 · unverified · axioms unavailable

```lean
lemma audit_ok (a b : ℕ) (h : audit a b = true) (r : ℕ) (hr : r < b) :
    passes (boxes betweenS narrowW tinyX a r)
```

- `tested_ok` · line 6650 · unverified · axioms unavailable

```lean
lemma tested_ok (n : ℕ) (h : tested n = true) (j r : ℕ) (hj : j < n) (hr : r ≤ j) :
    passes (boxes betweenS narrowW tinyX (j+1) r)
```

- `sumB_ok` · line 6660 · unverified · axioms unavailable

```lean
lemma sumB_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j, j < n → Fits (f j) (g j)) : Fits (sumB f n) (∑ j ∈ range n, g j)
```

- `fine_power` · line 6668 · unverified · axioms unavailable

```lean
lemma fine_power (hs : Fits betweenS s) (hl : 2 ≤ s) (hu : s ≤ 3)
    {a : ℕ} (ha : 1 ≤ a) :
    Fits (powers (evBox betweenS) (a^2-1)) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `precise_piece` · line 6676 · unverified · axioms unavailable

```lean
lemma precise_piece {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true)
    (j r : ℕ) (hj : j < 13) (hr : r ≤ j) :
    Fits (fineUnit (j+1) r) (piece s n h j r)
```

- `double_eq` · line 6694 · unverified · axioms unavailable

```lean
lemma double_eq (f : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, f (u-v+(v-u))) =
    ∑ u ∈ range n, (f 0 + 2*∑ v ∈ range u, f (v+1))
```

- `total_fit` · line 6711 · unverified · axioms unavailable

```lean
lemma total_fit {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true) :
    Fits total (∑ j ∈ range 13, measured s n h j)
```

- `slope_fit` · line 6727 · unverified · axioms unavailable

```lean
lemma slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits slopeBox (-curvature (K^2))
```

- `close_input` · line 6737 · unverified · axioms unavailable

```lean
lemma close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) :
    let n
```

- `cutoff_fit` · line 6785 · unverified · axioms unavailable

```lean
lemma cutoff_fit (i : ℤ) : Fits (edge i) (cutoff i)
```

- `threshold_fit` · line 6789 · unverified · axioms unavailable

```lean
lemma threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18)
    (hv : tested 13 = true) (i : ℤ) :
    let n
```

- `sign_cut` · line 6813 · unverified · axioms unavailable

```lean
lemma sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) (hc : Certificate) :
    let n
```

- `edge_bounds` · line 6841 · unverified · axioms unavailable

```lean
lemma edge_bounds :
    cutoff 2 < 0.18 ∧ cutoff (-2) + 1/10^190 ≤ cutoff (-1) ∧
    0.10471295192345 < cutoff (-2) ∧ cutoff 2 < 0.10471295192346
```

- `sharp_late` · line 6846 · unverified · axioms unavailable

```lean
lemma sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hc : Certificate) :
    (lateTest (K^2) h → cutoff (-2) < grid (K^2) h) ∧
    (cutoff 2 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `with_cutoff` · line 6862 · unverified · axioms unavailable

```lean
lemma with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Certificate) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `width_cutoff` · line 6879 · unverified · axioms unavailable

```lean
lemma width_cutoff : cutoff 2 - cutoff (-2) = 4/10^160
```

- `tight_cert` · line 6885 · unverified · axioms unavailable

```lean
lemma tight_cert :
    tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo
```

- `exact_test` · line 6888 · unverified · axioms unavailable

```lean
theorem exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `sufficient_gap` · line 6893 · unverified · axioms unavailable

```lean
theorem sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 18*10^99 < h+2 → cutoff 2 ≤ grid (K^2) h) : Law
```

- `residual_small` · line 6910 · unverified · axioms unavailable

```lean
lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2
```

- `triangle` · line 6933 · unverified · axioms unavailable

```lean
lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2)
```

- `rational_cert` · line 6977 · unverified · axioms unavailable

```lean
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S
```

- `rational_est` · line 6981 · unverified · axioms unavailable

```lean
lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149
```

- `separated` · line 6995 · unverified · axioms unavailable

```lean
lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150)
```

- `isolated` · line 7027 · unverified · axioms unavailable

```lean
theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49)
```

- `irr_sep` · line 7038 · unverified · axioms unavailable

```lean
lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ
```

- `sparse_all` · line 7064 · unverified · axioms unavailable

```lean
theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D
```

- `miss_position` · line 7082 · unverified · axioms unavailable

```lean
lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h
```

- `sort_three` · line 7121 · unverified · axioms unavailable

```lean
lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `sparse_card` · line 7136 · unverified · axioms unavailable

```lean
lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1)
```

- `sparse_misses` · line 7155 · unverified · axioms unavailable

```lean
lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1)
```

- `sparse_estimate` · line 7192 · unverified · axioms unavailable

```lean
lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ)
```

- `uniform_exceptions` · line 7218 · unverified · axioms unavailable

```lean
theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49
```

- `negligible` · line 7224 · unverified · axioms unavailable

```lean
theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0)
```

- `record_exists` · line 7257 · unverified · axioms unavailable

```lean
lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1)
```

- `class_forced` · line 7279 · unverified · axioms unavailable

```lean
lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋
```

- `record_coprime` · line 7302 · unverified · axioms unavailable

```lean
lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs
```

- `unique_class` · line 7320 · unverified · axioms unavailable

```lean
lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)]
```

- `check_star` · line 7331 · unverified · axioms unavailable

```lean
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S
```

- `star_est` · line 7335 · unverified · axioms unavailable

```lean
lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200
```

- `record_large` · line 7349 · unverified · axioms unavailable

```lean
lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m
```

- `candidate_exists` · line 7379 · unverified · axioms unavailable

```lean
lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2)
```

- `record_criterion` · line 7413 · unverified · axioms unavailable

```lean
theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `record_opposite` · line 7431 · unverified · axioms unavailable

```lean
lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0
```

- `records_double` · line 7458 · unverified · axioms unavailable

```lean
theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k
```

- `determinant_ne` · line 7468 · unverified · axioms unavailable

```lean
lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0
```

- `candidate_span` · line 7486 · unverified · axioms unavailable

```lean
lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n
```

- `candidate_unique` · line 7507 · unverified · axioms unavailable

```lean
lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y
```

- `later_record` · line 7523 · unverified · axioms unavailable

```lean
lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n
```

- `finite_step` · line 7542 · unverified · axioms unavailable

```lean
theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite
```

- `sparse_criterion` · line 7557 · unverified · axioms unavailable

```lean
theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `rootClass_spec` · line 7574 · unverified · axioms unavailable

```lean
lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]
```

- `candidate_mod` · line 7599 · unverified · axioms unavailable

```lean
lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m
```

- `candidate_index` · line 7610 · unverified · axioms unavailable

```lean
lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n
```

- `final_criterion` · line 7631 · unverified · axioms unavailable

```lean
theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j
```

- `by_records` · line 7646 · unverified · axioms unavailable

```lean
theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `first_best` · line 7662 · unverified · axioms unavailable

```lean
lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n
```

- `best_step` · line 7677 · unverified · axioms unavailable

```lean
lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ)
```

- `best_convergent` · line 7743 · unverified · axioms unavailable

```lean
lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n
```

- `record_convergent` · line 7760 · unverified · axioms unavailable

```lean
theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m
```

- `convergent_criterion` · line 7773 · unverified · axioms unavailable

```lean
theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m
```

- `sufficient_nonsquare` · line 7784 · unverified · axioms unavailable

```lean
theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law
```

- `empirical_shift_fails` · line 7805 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

- `empirical_example` · line 7831 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

- `law_through_200` · line 7859 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 7867 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `telescope` · line 7891 · unverified · axioms unavailable

```lean
lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2)
```

- `cosineSum_value` · line 7903 · unverified · axioms unavailable

```lean
lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi)
```

- `cosineSum_skip` · line 7927 · unverified · axioms unavailable

```lean
lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2)
```

- `initial` · line 7939 · unverified · axioms unavailable

```lean
lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0
```

- `left_boundary` · line 7964 · unverified · axioms unavailable

```lean
lemma left_boundary (h t : ℕ) : kernel h t 0 = 0
```

- `right_boundary` · line 7966 · unverified · axioms unavailable

```lean
lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0
```

- `propagate` · line 7973 · unverified · axioms unavailable

```lean
lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2)
```

- `paths_left` · line 7993 · unverified · axioms unavailable

```lean
lemma paths_left (h t : ℕ) : paths h t 0 = 0
```

- `paths_right` · line 7994 · unverified · axioms unavailable

```lean
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0
```

- `kernel_eq` · line 7997 · unverified · axioms unavailable

```lean
lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ)
```

- `returns` · line 8013 · unverified · axioms unavailable

```lean
theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a
```

- `ends_mem` · line 8032 · unverified · axioms unavailable

```lean
lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x
```

- `edges_snoc` · line 8037 · unverified · axioms unavailable

```lean
lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val)
```

- `ends_succ` · line 8044 · unverified · axioms unavailable

```lean
lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card
```

- `ends_bound` · line 8080 · unverified · axioms unavailable

```lean
lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1
```

- `word_count` · line 8086 · unverified · axioms unavailable

```lean
lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x
```

- `travel` · line 8134 · unverified · axioms unavailable

```lean
lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val)
```

- `midpoint_bound` · line 8151 · unverified · axioms unavailable

```lean
lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n
```

- `resize_val` · line 8168 · unverified · axioms unavailable

```lean
lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val
```

- `move_end` · line 8171 · unverified · axioms unavailable

```lean
lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x
```

- `capped_card` · line 8176 · unverified · axioms unavailable

```lean
lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card
```

- `layer` · line 8201 · unverified · axioms unavailable

```lean
lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card
```

- `height_spectral` · line 8225 · unverified · axioms unavailable

```lean
theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1
```

- `spectralH1` · line 8235 · unverified · axioms unavailable

```lean
theorem spectralH1 : OMA.R_oeis_a259899_R1.H1
```

- `comparison` · line 8265 · unverified · axioms unavailable

```lean
lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2)
```

- `pass_iff` · line 8273 · unverified · axioms unavailable

```lean
lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v
```

- `h3_iff_law` · line 8293 · unverified · axioms unavailable

```lean
lemma h3_iff_law : H3 ↔ Law
```

- `exact_gap` · line 8304 · unverified · axioms unavailable

```lean
theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `prefix200` · line 8310 · unverified · axioms unavailable

```lean
theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋
```

- `left_always` · line 8318 · unverified · axioms unavailable

```lean
lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m
```

- `first_spec` · line 8356 · unverified · axioms unavailable

```lean
lemma first_spec {L : ℕ} (h : 3 ≤ L) : win L (first L)
```

- `first_le` · line 8363 · unverified · axioms unavailable

```lean
lemma first_le {L n : ℕ} (h : 3 ≤ L) : first L ≤ n ↔ win L n
```

- `as_ceil` · line 8370 · unverified · axioms unavailable

```lean
lemma as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
    boundary s (shiftQ s) (L-2) = ⌈x s L⌉₊
```

- `first_bounds` · line 8377 · unverified · axioms unavailable

```lean
lemma first_bounds {L : ℕ} (h : 3 ≤ L) :
    x (K^2) L - 1 ≤ first L ∧ (first L : ℝ) < x (K^2) L + 1
```

- `asymptotic_lower` · line 8392 · unverified · axioms unavailable

```lean
lemma asymptotic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, x (K^2) L - ε ≤ first L
```

- `h3_first` · line 8405 · unverified · axioms unavailable

```lean
theorem h3_first : H3 ↔ ∀ L : ℕ, 3 ≤ L → x (K^2) L ≤ first L
```

- `on_law` · line 8424 · unverified · axioms unavailable

```lean
lemma on_law (ht : H3) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ (first L:ℝ)-x (K^2) L ∧ (first L:ℝ)-x (K^2) L < 1
```

- `dilate_phase` · line 8438 · unverified · axioms unavailable

```lean
lemma dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ ∃ z : ℤ, 0 ≤ z-((D:ℝ)^2-1)*α ∧ z-((D:ℝ)^2-1)*α < δ
```

- `x_mul` · line 8460 · unverified · axioms unavailable

```lean
lemma x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
    x s (D*L) = x s L + ((z:ℝ) - delta s D z)*L^2
```

- `large` · line 8472 · unverified · axioms unavailable

```lean
lemma large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D*L
```

- `match_gain` · line 8478 · unverified · axioms unavailable

```lean
lemma match_gain (ht : H3) {L : ℕ} (hl : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, 1 ≤ D → ∀ z : ℤ,
      0 ≤ delta (K^2) D z → delta (K^2) D z < ε → gain D L = z*L^2
```

- `pair_repeat` · line 8497 · unverified · axioms unavailable

```lean
theorem pair_repeat (ht : H3) (L J N : ℕ) (hl : 3 ≤ L) (hj : 3 ≤ J) :
    ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧ ∃ z : ℤ, gain D L = z*L^2 ∧ gain D J = z*J^2
```

- `from_pairs` · line 8505 · unverified · axioms unavailable

```lean
theorem from_pairs (hp : Balanced) : H3
```

- `integer_criterion` · line 8536 · unverified · axioms unavailable

```lean
theorem integer_criterion : H3 ↔ Balanced
```

- `bad_sharp` · line 8558 · unverified · axioms unavailable

```lean
lemma bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < cutoff 2
```

- `bad_residual` · line 8592 · unverified · axioms unavailable

```lean
lemma bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < 0.105
```

- `area` · line 8597 · unverified · axioms unavailable

```lean
lemma area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h1 : j ≤ 3.52*i) (h2 : k ≤ 3.52*j)
    (hx : 0 < x ∧ i*x < 0.105) (hy : 0 < y ∧ j*y < 0.105)
    (hz : 0 < z ∧ k*z < 0.105) :
    |(k-j)*x + (j-i)*z - (k-i)*y| < 1
```

- `on_line` · line 8615 · unverified · axioms unavailable

```lean
lemma on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k : ℕ} (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hu : Bad (K^2) k)
    (hij : NearPair i j) (hjk : NearPair j k) :
    ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = 0
```

- `line_step` · line 8635 · unverified · axioms unavailable

```lean
lemma line_step {s a b : ℝ} {i j k : ℕ}
    (hi : R s i = a*i+b) (hj : R s j = a*j+b) (hij : i < j)
    (h : ((k:ℝ)-j)*R s i + (j-i:ℝ)*R s k - (k-i:ℝ)*R s j = 0) :
    R s k = a*k+b
```

- `unbounded_impossible` · line 8643 · unverified · axioms unavailable

```lean
lemma unbounded_impossible {s a b : ℝ}
    (h : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ R s m = a*m+b ∧ 0 < R s m ∧ (m:ℝ)*R s m < 0.105) :
    False
```

- `long_intervals` · line 8661 · unverified · axioms unavailable

```lean
theorem long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → 2*n ≤ 7*M → Local.Pass n (guess (K^2) n)
```

- `choose_scale` · line 8705 · unverified · axioms unavailable

```lean
lemma choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*e < 1) (h₂ : 100*(C:ℝ)^4*d*e < 1) :
    ∃ M : ℕ, N ≤ M ∧ 10*(C:ℝ)^2*d < (M:ℝ) ∧
      1 ≤ 10*(C:ℝ)^2*M*e ∧ 10*(C:ℝ)^2*M*e < 2
```

- `integer_separation` · line 8731 · unverified · axioms unavailable

```lean
lemma integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
    (h : |(d:ℝ)*(R s u - R s v)| < 0.2)
    (h' : |((v:ℝ)-u)*(d*s-p)| < 0.5) :
    (d:ℝ)*(R s u - R s v) = ((v:ℝ)-u)*(d*s-p)
```

- `rational_finite` · line 8752 · unverified · axioms unavailable

```lean
lemma rational_finite (hi : ¬ Irrational (K^2)) :
    ∀ᶠ n : ℕ in atTop, ¬ Bad (K^2) n
```

- `dense_irrational` · line 8761 · unverified · axioms unavailable

```lean
lemma dense_irrational {N C : ℕ} (h : Dense (K^2) N C) : Irrational (K^2)
```

- `scale_forbidden` · line 8767 · unverified · axioms unavailable

```lean
lemma scale_forbidden {C M u v d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (hu : Bad (K^2) u) (hv : Bad (K^2) v)
    (hu' : M ≤ u) (hv' : 2*u ≤ v) (hv'' : v ≤ 2*C^2*M)
    (ht : 10*(C:ℝ)^2*d < (M:ℝ))
    (hl : 1 ≤ 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p|)
    (hh : 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p| < 2) : False
```

- `no_small_approx` · line 8807 · unverified · axioms unavailable

```lean
lemma no_small_approx {N C d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (h : Dense (K^2) N C) (hd : 0 < d)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*|(d:ℝ)*K^2-p| < 1)
    (h₂ : 100*(C:ℝ)^4*d*|(d:ℝ)*K^2-p| < 1) : False
```

- `bounded_type` · line 8823 · unverified · axioms unavailable

```lean
theorem bounded_type {N C : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C) :
    BadlyApproximable (K^2)
```

- `multiplicative_gap` · line 8847 · unverified · axioms unavailable

```lean
theorem multiplicative_gap {N C i j : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C)
    (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hij : i < j)
    (hi' : 2*C^2*(N+1) ≤ i) : 9*i < 100*C^4*(j-i)
```

- `gap_alternative` · line 8873 · unverified · axioms unavailable

```lean
theorem gap_alternative (C : ℕ) (hc : 1 ≤ C) :
    (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → n ≤ C*M → Local.Pass n (guess (K^2) n)) ∨
    (BadlyApproximable (K^2) ∧ ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j →
      Bad (K^2) i → Bad (K^2) j → 9*i < 100*C^4*(j-i))
```

- `small_check` · line 8906 · unverified · axioms unavailable

```lean
lemma small_check : ∀ h ∈ Icc 1 100, guard h
```

- `slope_bounds` · line 8908 · unverified · axioms unavailable

```lean
lemma slope_bounds :
    0 < cutoff (-2) ∧ cutoff (-2) < cutoff 3 ∧ cutoff 3 < 0.105 ∧
      cutoff 3 = cutoff 2 + 1/10^160 ∧ cutoff 3 - cutoff (-2) = 5/10^160
```

- `small_residual` · line 8916 · unverified · axioms unavailable

```lean
lemma small_residual {h n : ℕ} (hh : 1 ≤ h) (hu : h ≤ 100)
    (hn : n = previous (K^2) h) : 0.105 < ((n:ℝ)+3)*residual (K^2) n h
```

- `previous_grid` · line 8934 · unverified · axioms unavailable

```lean
lemma previous_grid {n h : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) :
    grid (K^2) h ≤ ((n:ℝ)+3)*residual (K^2) n h ∧
    (n:ℝ)*residual (K^2) n h ≤ grid (K^2) h
```

- `lower_aux` · line 8949 · unverified · axioms unavailable

```lean
lemma lower_aux {n h : ℕ} (hh : 1 ≤ h)
    (hl : n = previous (K^2) h)
    (hw : h < n → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n h
```

- `lower_residual` · line 8966 · unverified · axioms unavailable

```lean
lemma lower_residual {n : ℕ} (hn : 1 ≤ n) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n (modalHeight n)
```

- `upper_residual` · line 8986 · unverified · axioms unavailable

```lean
lemma upper_residual {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+3)*Gaps.R (K^2) n ≤ cutoff 3
```

- `bracket` · line 9016 · unverified · axioms unavailable

```lean
theorem bracket {n : ℕ} (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ refined (K^2) (cutoff 3) n
```

- `exact_prediction` · line 9038 · unverified · axioms unavailable

```lean
theorem exact_prediction :
    H3 ↔ ∀ n : ℕ, 1 ≤ n → (modalHeight n:ℤ) = guess (K^2) n
```

- `prediction_mono` · line 9053 · unverified · axioms unavailable

```lean
lemma prediction_mono {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    guess (K^2) n ≤ refined (K^2) c n
```

- `necessary` · line 9060 · unverified · axioms unavailable

```lean
theorem necessary (ht : H3) (n : ℕ) (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n = guess (K^2) n
```

- `sufficient` · line 9065 · unverified · axioms unavailable

```lean
theorem sufficient (ht : ∀ n : ℕ, 1 ≤ n → refined (K^2) (cutoff 3) n = guess (K^2) n) : H3
```

- `uniform_envelope` · line 9071 · unverified · axioms unavailable

```lean
theorem uniform_envelope :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      0 < q ∧ 0.10471295192345 < c ∧ c < 0.10471295192346 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+c/((n:ℝ)+3))-1⌋ ≤ (m:ℤ) ∧
        (m:ℤ) ≤ ⌊√(K^2*n+q+(c+5/10^160)/((n:ℝ)+3))-1⌋ ∧
        Local.Left n m ∧ Local.Right n m
```

- `S_pos` · line 9100 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 9111 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 9132 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 9137 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 9142 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 9144 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 9148 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 9155 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 9164 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 9179 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `powers_ok` · line 9204 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 9215 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `iter_ok` · line 9234 · unverified · axioms unavailable

```lean
lemma iter_ok {b : Box} {v : ℝ} (hv : Fits b (exp v)) (j : ℕ) :
    Fits (squareIter b j) (exp (2^j*v))
```

- `binary_ok` · line 9249 · unverified · axioms unavailable

```lean
lemma binary_ok {x : Box} {v : ℝ} (h : Fits x v) (n j : ℕ) (hj : n ≤ j) :
    Fits (binary x n j) (v^n)
```

- `series_accuracy` · line 9271 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1/10^64) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 136, v^k/k.factorial)
```

- `ev_ok` · line 9289 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 9315 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (rapid (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 9320 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 9330 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 9354 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 9382 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 86).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 86).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 86).lo ∧
    (firstBoxes (testB betweenS rightQ) 86).hi < -(10^15)
```

- `far_terms` · line 9389 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+87)^10*exp (-(((j:ℝ)+87)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 9420 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 87 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 86 + ⟨-2,2⟩) v
```

- `base_eval` · line 9452 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 86 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 9474 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 86 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 9488 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 9495 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 9504 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 9508 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 9515 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 9520 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `covered` · line 9653 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `deep` · line 9654 · unverified · axioms unavailable

```lean
lemma deep : 18*(10^204)^10*10^7 < limit
```

- `bit_ok` · line 9656 · unverified · axioms unavailable

```lean
lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true
```

- `square_ok` · line 9665 · unverified · axioms unavailable

```lean
lemma square_ok (L : ℕ) : passes (L^2) = true
```

- `clearRun_spec` · line 9678 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 9688 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 9714 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False
```

- `mul_interval` · line 9737 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 9745 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 9770 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 9786 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 9815 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 9820 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `band0` · line 9841 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 300
```

- `band300` · line 9844 · unverified · axioms unavailable

```lean
lemma band300 : Block 300 600
```

- `band600` · line 9847 · unverified · axioms unavailable

```lean
lemma band600 : Block 600 900
```

- `band900` · line 9850 · unverified · axioms unavailable

```lean
lemma band900 : Block 900 1200
```

- `band1200` · line 9853 · unverified · axioms unavailable

```lean
lemma band1200 : Block 1200 1500
```

- `band1500` · line 9856 · unverified · axioms unavailable

```lean
lemma band1500 : Block 1500 1800
```

- `band1800` · line 9859 · unverified · axioms unavailable

```lean
lemma band1800 : Block 1800 2100
```

- `band2100` · line 9862 · unverified · axioms unavailable

```lean
lemma band2100 : Block 2100 2400
```

- `band2400` · line 9865 · unverified · axioms unavailable

```lean
lemma band2400 : Block 2400 2700
```

- `band2700` · line 9868 · unverified · axioms unavailable

```lean
lemma band2700 : Block 2700 3000
```

- `band3000` · line 9871 · unverified · axioms unavailable

```lean
lemma band3000 : Block 3000 3300
```

- `band3300` · line 9874 · unverified · axioms unavailable

```lean
lemma band3300 : Block 3300 3600
```

- `band3600` · line 9877 · unverified · axioms unavailable

```lean
lemma band3600 : Block 3600 3900
```

- `band3900` · line 9880 · unverified · axioms unavailable

```lean
lemma band3900 : Block 3900 4200
```

- `band4200` · line 9883 · unverified · axioms unavailable

```lean
lemma band4200 : Block 4200 4500
```

- `band4500` · line 9886 · unverified · axioms unavailable

```lean
lemma band4500 : Block 4500 4800
```

- `band4800` · line 9889 · unverified · axioms unavailable

```lean
lemma band4800 : Block 4800 5100
```

- `band5100` · line 9892 · unverified · axioms unavailable

```lean
lemma band5100 : Block 5100 5400
```

- `band5400` · line 9895 · unverified · axioms unavailable

```lean
lemma band5400 : Block 5400 5700
```

- `band5700` · line 9898 · unverified · axioms unavailable

```lean
lemma band5700 : Block 5700 6000
```

- `band6000` · line 9901 · unverified · axioms unavailable

```lean
lemma band6000 : Block 6000 6300
```

- `band6300` · line 9904 · unverified · axioms unavailable

```lean
lemma band6300 : Block 6300 6600
```

- `band6600` · line 9907 · unverified · axioms unavailable

```lean
lemma band6600 : Block 6600 6900
```

- `band6900` · line 9910 · unverified · axioms unavailable

```lean
lemma band6900 : Block 6900 7200
```

- `band7200` · line 9913 · unverified · axioms unavailable

```lean
lemma band7200 : Block 7200 7500
```

- `band7500` · line 9916 · unverified · axioms unavailable

```lean
lemma band7500 : Block 7500 7800
```

- `band7800` · line 9919 · unverified · axioms unavailable

```lean
lemma band7800 : Block 7800 8023
```

- `cover_end` · line 9922 · unverified · axioms unavailable

```lean
lemma cover_end : (limit-1)^2 < start 8023
```

- `grid_prefix` · line 9936 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 9946 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 9958 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 9990 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `certified_4096` · line 10007 · unverified · axioms unavailable

```lean
theorem certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^128)^32) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `through_1000` · line 10034 · unverified · axioms unavailable

```lean
theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `through_4096` · line 10044 · unverified · axioms unavailable

```lean
theorem through_4096 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^4096 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊√(K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `power_limit` · line 10054 · unverified · axioms unavailable

```lean
lemma power_limit : 18*10^2047 < Lattice.limit
```

- `integer_test` · line 10059 · unverified · axioms unavailable

```lean
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^2047 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `exp_pair` · line 10104 · unverified · axioms unavailable

```lean
lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k
```

- `lower_lim` · line 10121 · unverified · axioms unavailable

```lean
lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x)))
```

- `upper_lim` · line 10124 · unverified · axioms unavailable

```lean
lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x)))
```

- `error_lim` · line 10128 · unverified · axioms unavailable

```lean
lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0)
```

- `bmono` · line 10133 · unverified · axioms unavailable

```lean
lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n
```

- `cmono` · line 10141 · unverified · axioms unavailable

```lean
lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n
```

- `bcont` · line 10151 · unverified · axioms unavailable

```lean
lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n)
```

- `ccont` · line 10157 · unverified · axioms unavailable

```lean
lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n)
```

- `bfull` · line 10164 · unverified · axioms unavailable

```lean
lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1)
```

- `cfull` · line 10175 · unverified · axioms unavailable

```lean
lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1)
```

- `bsum` · line 10189 · unverified · axioms unavailable

```lean
lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x)
```

- `csum` · line 10195 · unverified · axioms unavailable

```lean
lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v)
```

- `tail_est` · line 10204 · unverified · axioms unavailable

```lean
lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n
```

- `best` · line 10225 · unverified · axioms unavailable

```lean
lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `cest` · line 10245 · unverified · axioms unavailable

```lean
lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `base_sign` · line 10253 · unverified · axioms unavailable

```lean
lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x)
```

- `cast_test` · line 10291 · unverified · axioms unavailable

```lean
lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k
```

- `Test.correct` · line 10309 · unverified · axioms unavailable

```lean
lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v
```

- `b_limit` · line 10341 · unverified · axioms unavailable

```lean
lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m))
```

- `c_limit` · line 10349 · unverified · axioms unavailable

```lean
lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m))
```

- `exp_stage` · line 10357 · unverified · axioms unavailable

```lean
lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k
```

- `base_stage` · line 10374 · unverified · axioms unavailable

```lean
lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m
```

- `nearby_rat` · line 10384 · unverified · axioms unavailable

```lean
lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u)
```

- `open_shift` · line 10397 · unverified · axioms unavailable

```lean
lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0
```

- `shift_stage` · line 10410 · unverified · axioms unavailable

```lean
lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0
```

- `arbitrary_precision` · line 10424 · unverified · axioms unavailable

```lean
theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε
```

- `cutQ_real` · line 10480 · unverified · axioms unavailable

```lean
lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i
```

- `from_residual` · line 10485 · unverified · axioms unavailable

```lean
lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h
```

- `grid_cross` · line 10504 · unverified · axioms unavailable

```lean
lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c
```

- `transfer_upper` · line 10509 · unverified · axioms unavailable

```lean
lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t
```

- `excludes` · line 10519 · unverified · axioms unavailable

```lean
lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3
```

- `perturb` · line 10546 · unverified · axioms unavailable

```lean
lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t
```

- `rational_bounds` · line 10560 · unverified · axioms unavailable

```lean
lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i
```

- `height_min` · line 10584 · unverified · axioms unavailable

```lean
lemma height_min {h : ℕ} (hh : 18*10^2047 < h+2) : 18*10^99 < h+2
```

- `enough` · line 10587 · unverified · axioms unavailable

```lean
lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^2047 < h+2) : lateTest (K^2) h
```

- `exact_certificate` · line 10612 · unverified · axioms unavailable

```lean
theorem exact_certificate : H3 ↔ NoCounter
```

- `low_cast` · line 10637 · unverified · axioms unavailable

```lean
lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2
```

- `high_cast` · line 10638 · unverified · axioms unavailable

```lean
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2
```

- `chord_cast` · line 10639 · unverified · axioms unavailable

```lean
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ)
```

- `square_between` · line 10644 · unverified · axioms unavailable

```lean
lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2
```

- `low_eq` · line 10654 · unverified · axioms unavailable

```lean
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n
```

- `high_gt` · line 10659 · unverified · axioms unavailable

```lean
lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ)
```

- `low_test` · line 10667 · unverified · axioms unavailable

```lean
lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2)
```

- `low_error` · line 10676 · unverified · axioms unavailable

```lean
lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105
```

- `replicate` · line 10684 · unverified · axioms unavailable

```lean
lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2
```

- `strict_chords` · line 10718 · unverified · axioms unavailable

```lean
theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ)
```

- `high_near` · line 10731 · unverified · axioms unavailable

```lean
lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10
```

- `anchored_gt` · line 10753 · unverified · axioms unavailable

```lean
lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ)
```

- `anchored_lt` · line 10758 · unverified · axioms unavailable

```lean
lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x
```

- `anchor_criterion` · line 10776 · unverified · axioms unavailable

```lean
theorem anchor_criterion : H3 ↔ Anchor
```

- `bounded_pairs` · line 10784 · unverified · axioms unavailable

```lean
lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N
```

- `no_minimum` · line 10814 · unverified · axioms unavailable

```lean
theorem no_minimum : H3 ↔ Improve
```

- `triples` · line 10872 · unverified · axioms unavailable

```lean
theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p
```

- `largeD` · line 10877 · unverified · axioms unavailable

```lean
lemma largeD : (100:ℝ) ≤ D
```

- `largeH` · line 10878 · unverified · axioms unavailable

```lean
lemma largeH : (100:ℝ)*D ≤ H
```

- `dpos` · line 10879 · unverified · axioms unavailable

```lean
lemma dpos : (0:ℝ) < D
```

- `hpos` · line 10880 · unverified · axioms unavailable

```lean
lemma hpos : (0:ℝ) < H
```

- `use_box` · line 10882 · unverified · axioms unavailable

```lean
lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100
```

- `approx` · line 10893 · unverified · axioms unavailable

```lean
lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51
```

- `z_bound` · line 10910 · unverified · axioms unavailable

```lean
lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3
```

- `integral` · line 10931 · unverified · axioms unavailable

```lean
lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0
```

- `exclude` · line 10960 · unverified · axioms unavailable

```lean
lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False
```

- `two_terms` · line 10972 · unverified · axioms unavailable

```lean
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1
```

- `spacing` · line 10996 · unverified · axioms unavailable

```lean
lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J
```

- `close_of_bad` · line 11016 · unverified · axioms unavailable

```lean
lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1)
```

- `distinct_heights` · line 11050 · unverified · axioms unavailable

```lean
theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^511 < modalHeight m
```

- `good` · line 11081 · unverified · axioms unavailable

```lean
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(32*(S:ℤ)) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < 32*S
```

- `bound` · line 11089 · unverified · axioms unavailable

```lean
lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 32
```

- `lower_bound` · line 11101 · unverified · axioms unavailable

```lean
lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.3 < (T:ℝ)*|K^2*d-z|
```

- `small` · line 11121 · unverified · axioms unavailable

```lean
lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105
```

- `separation` · line 11130 · unverified · axioms unavailable

```lean
theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^4096 < j
```

- `strict_short` · line 11141 · unverified · axioms unavailable

```lean
theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^4096) :
    K^2 < (chord i j : ℝ)
```

- `joint_return` · line 11170 · unverified · axioms unavailable

```lean
lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
```

- `joint_tiny` · line 11202 · unverified · axioms unavailable

```lean
lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ
```

- `steps` · line 11221 · unverified · axioms unavailable

```lean
lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r
```

- `forward` · line 11234 · unverified · axioms unavailable

```lean
lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1
```

- `joint_phase` · line 11248 · unverified · axioms unavailable

```lean
lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε
```

- `translate` · line 11301 · unverified · axioms unavailable

```lean
lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r
```

- `min_error` · line 11336 · unverified · axioms unavailable

```lean
lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `letters` · line 11350 · unverified · axioms unavailable

```lean
lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L
```

- `local_recurrence` · line 11365 · unverified · axioms unavailable

```lean
lemma local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → x (K^2) L ≤ first L) :
    RepeatsThrough N
```

- `prefix_recurs` · line 11395 · unverified · axioms unavailable

```lean
theorem prefix_recurs {N : ℕ} (hN : N+2 < Wide.Lattice.limit) : RepeatsThrough N
```

- `of_formula` · line 11403 · unverified · axioms unavailable

```lean
theorem of_formula (h : H3) : Recurrent
```

- `affine` · line 11420 · unverified · axioms unavailable

```lean
lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b
```

- `near_top` · line 11449 · unverified · axioms unavailable

```lean
lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε
```

- `flat` · line 11458 · unverified · axioms unavailable

```lean
lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε
```

- `of_recurrent` · line 11477 · unverified · axioms unavailable

```lean
theorem of_recurrent (h : Recurrent) : H3
```

- `recurrence_criterion` · line 11511 · unverified · axioms unavailable

```lean
theorem recurrence_criterion : H3 ↔ Recurrent
```

- `twice_criterion` · line 11516 · unverified · axioms unavailable

```lean
theorem twice_criterion : H3 ↔ Twice
```

- `fixed` · line 11549 · unverified · axioms unavailable

```lean
lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a
```

- `whole` · line 11553 · unverified · axioms unavailable

```lean
lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n
```

- `neg` · line 11559 · unverified · axioms unavailable

```lean
lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b)
```

- `div` · line 11564 · unverified · axioms unavailable

```lean
lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n)
```

- `add` · line 11573 · unverified · axioms unavailable

```lean
lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d)
```

- `sub` · line 11585 · unverified · axioms unavailable

```lean
lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d)
```

- `mul` · line 11588 · unverified · axioms unavailable

```lean
lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d)
```

- `eval_grade` · line 11621 · unverified · axioms unavailable

```lean
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v
```

- `origin` · line 11661 · unverified · axioms unavailable

```lean
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T)
```

- `accurate_pair` · line 11671 · unverified · axioms unavailable

```lean
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `base_bound` · line 11742 · unverified · axioms unavailable

```lean
lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a
```

- `assemble` · line 11744 · unverified · axioms unavailable

```lean
lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114)
```

- `inputs` · line 11766 · unverified · axioms unavailable

```lean
lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114)
```

- `sample_error` · line 11846 · unverified · axioms unavailable

```lean
lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a
```

- `pair_error` · line 11891 · unverified · axioms unavailable

```lean
lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a
```

- `State.near` · line 11933 · unverified · axioms unavailable

```lean
lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹
```

- `State.piece_bound` · line 11939 · unverified · axioms unavailable

```lean
lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1)
```

- `small_block` · line 11954 · unverified · axioms unavailable

```lean
lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1)
```

- `compare_block` · line 11981 · unverified · axioms unavailable

```lean
lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1)
```

- `cost` · line 12025 · unverified · axioms unavailable

```lean
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2
```

- `decay` · line 12028 · unverified · axioms unavailable

```lean
lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1)
```

- `compare` · line 12060 · unverified · axioms unavailable

```lean
lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2
```

- `state_of_small` · line 12092 · unverified · axioms unavailable

```lean
lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h
```

- `down_scaled` · line 12125 · unverified · axioms unavailable

```lean
lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105
```

- `up_scaled` · line 12134 · unverified · axioms unavailable

```lean
lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n
```

- `big` · line 12154 · unverified · axioms unavailable

```lean
lemma big : 10^7 < C
```

- `cpos` · line 12155 · unverified · axioms unavailable

```lean
lemma cpos : 0 < C
```

- `frac_pos` · line 12156 · unverified · axioms unavailable

```lean
lemma frac_pos (n : ℕ) : 0 < C/width n
```

- `small_frac` · line 12161 · unverified · axioms unavailable

```lean
lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n
```

- `down_eq` · line 12167 · unverified · axioms unavailable

```lean
lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1)
```

- `spread` · line 12177 · unverified · axioms unavailable

```lean
lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j
```

- `overlap` · line 12188 · unverified · axioms unavailable

```lean
lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j
```

- `common` · line 12219 · unverified · axioms unavailable

```lean
theorem common : ∃ c : ℝ, Common (K^2) c
```

- `violated` · line 12249 · unverified · axioms unavailable

```lean
lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j
```

- `up_eq` · line 12259 · unverified · axioms unavailable

```lean
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s
```

- `nonlocal` · line 12262 · unverified · axioms unavailable

```lean
lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i
```

- `directed` · line 12285 · unverified · axioms unavailable

```lean
lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j
```

- `backwards` · line 12308 · unverified · axioms unavailable

```lean
theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^4096) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j
```

- `near_height` · line 12325 · unverified · axioms unavailable

```lean
lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J
```

- `distant` · line 12340 · unverified · axioms unavailable

```lean
lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j
```

- `onset` · line 12366 · unverified · axioms unavailable

```lean
lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i
```

- `fraction_bound` · line 12383 · unverified · axioms unavailable

```lean
lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a)
```

- `small_error` · line 12399 · unverified · axioms unavailable

```lean
lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j)
```

- `denominator` · line 12425 · unverified · axioms unavailable

```lean
lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i
```

- `must_converge` · line 12433 · unverified · axioms unavailable

```lean
theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t
```

- `top_bot` · line 12462 · unverified · axioms unavailable

```lean
lemma top_bot {c : ℝ} (n : ℕ) : top c n - bot c n ≤ 3*C/(width n)^2
```

- `band` · line 12469 · unverified · axioms unavailable

```lean
lemma band {s c : ℝ} (hc : Common s c) {n : ℕ} (hn : 1 ≤ n) :
    downR s n ≤ top c n ∧ bot c n < up s n ∨ up s n ≤ 0
```

- `tight` · line 12481 · unverified · axioms unavailable

```lean
lemma tight : ∃ c : ℝ, cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧ Common (K^2) c
```

- `full_band` · line 12508 · unverified · axioms unavailable

```lean
lemma full_band {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    downR (K^2) n ≤ top c n ∧ bot c n < up (K^2) n
```

- `floors` · line 12516 · unverified · axioms unavailable

```lean
theorem floors {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    adjust (K^2) (bot c n) n ≤ modalHeight n ∧
    (modalHeight n:ℤ) ≤ adjust (K^2) (top c n) n
```

- `after_mode` · line 12550 · unverified · axioms unavailable

```lean
lemma after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
    0 ≤ signTest n h
```

- `criterion` · line 12559 · unverified · axioms unavailable

```lean
lemma criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Common (K^2) c) : H3 ↔ Safe (K^2) c
```

- `sandwich` · line 12600 · unverified · axioms unavailable

```lean
theorem sandwich :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+bot c n)-1⌋ ≤ (m:ℤ) ∧ (m:ℤ) ≤ ⌊√(K^2*n+q+top c n)-1⌋ ∧
        Local.Left n m ∧ Local.Right n m) ∧ (H3 ↔ Safe (K^2) c)
```

- `prefix_4096` · line 12627 · unverified · axioms unavailable

```lean
theorem prefix_4096 : Repeat.RepeatsThrough (10^2048)
```

- `joint` · line 12650 · unverified · axioms unavailable

```lean
lemma joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ, |d*α-a-v| < ε ∧ |(d:ℝ)^2*α-b-w| < ε
```

- `hit` · line 12675 · unverified · axioms unavailable

```lean
lemma hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ,
      |2*L*d*α-a+21*δ/16| < δ/1024 ∧ |(d:ℝ)^2*α-b-6*δ/16| < δ/1024
```

- `trip` · line 12702 · unverified · axioms unavailable

```lean
lemma trip {L d : ℕ} {a b i j k : ℤ}
    (hi : (first (L+1*d):ℤ) = offset L a b 1+i)
    (hj : (first (L+2*d):ℤ) = offset L a b 2+j)
    (hk : (first (L+3*d):ℤ) = offset L a b 3+k) :
    third L d = k-3*j+3*i
```

- `rem_eq` · line 12711 · unverified · axioms unavailable

```lean
lemma rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
    x s (L+k*d) - offset L a b k =
      (x s L-first L) + k*(2*L*d*(1/s)-a) + (k:ℝ)^2*((d:ℝ)^2*(1/s)-b)
```

- `ceil_correct` · line 12718 · unverified · axioms unavailable

```lean
lemma ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
    (hl : x s (L+k*d) - ε ≤ first (L+k*d)) (hu : (first (L+k*d):ℝ) < x s (L+k*d) + 1)
    (he : (z:ℝ)-1+ε < x s (L+k*d)-offset L a b k ∧
      x s (L+k*d)-offset L a b k ≤ z) :
    (first (L+k*d):ℤ) = offset L a b k + z
```

- `jump` · line 12732 · unverified · axioms unavailable

```lean
lemma jump {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ third L d = 4
```

- `echo` · line 12755 · unverified · axioms unavailable

```lean
lemma echo {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ (∃ z : ℤ, (d:ℝ)*(1/K^2) = z) ∧ third L d = 1
```

- `limit_four` · line 12797 · unverified · axioms unavailable

```lean
lemma limit_four {L d : ℕ} (hl : 3 ≤ L)
    (h : ∀ j : ℕ, L ≤ j → j ≤ L+3*d → x (K^2) j ≤ first j) :
    third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/K^2) = z) → third L d = 0)
```

- `progression_criterion` · line 12826 · unverified · axioms unavailable

```lean
theorem progression_criterion : H3 ↔ Regular (K^2)
```

- `irrational_criterion` · line 12839 · unverified · axioms unavailable

```lean
theorem irrational_criterion (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → third L d ≤ 3
```

### [`Area.lean`](lean/unverified/Area.lean)

**unverified (not standalone, imports `Curved.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Curved'

- `integer_area` · line 6 · unverified · axioms unavailable

```lean
lemma integer_area (s : ℝ) (L d : ℕ) :
    let a
```

- `identity` · line 19 · unverified · axioms unavailable

```lean
lemma identity (s : ℝ) (L d : ℕ) :
    (third L d : ℝ) = r s L - 3*r s (L+d)+3*r s (L+2*d)-r s (L+3*d)
```

- `small_area` · line 25 · unverified · axioms unavailable

```lean
lemma small_area {L d u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hd' : 32*d ≤ L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < 1
```

- `size` · line 48 · unverified · axioms unavailable

```lean
lemma size {L d : ℕ} (h : 10^2048 ≤ L) (ht : L+Dual.D < L+3*d) :
    huge ≤ (L:ℝ) ∧ huge ≤ (d:ℝ)
```

### [`Ax2.lean`](lean/unverified/Ax2.lean)

**unverified (not standalone, imports `Squeeze.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Squeeze'

No named theorems or lemmas found.

### [`AxRec.lean`](lean/unverified/AxRec.lean)

**unverified (not standalone, imports `Return.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Return'

No named theorems or lemmas found.

### [`Bands.lean`](lean/unverified/Bands.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

- `clearRun_spec` · line 75 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 85 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 111 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 134 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 142 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 167 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 183 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 212 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 217 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `band0` · line 225 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 160
```

- `band160` · line 228 · unverified · axioms unavailable

```lean
lemma band160 : Block 160 320
```

- `band320` · line 231 · unverified · axioms unavailable

```lean
lemma band320 : Block 320 480
```

- `band480` · line 234 · unverified · axioms unavailable

```lean
lemma band480 : Block 480 640
```

- `band640` · line 237 · unverified · axioms unavailable

```lean
lemma band640 : Block 640 800
```

- `band800` · line 240 · unverified · axioms unavailable

```lean
lemma band800 : Block 800 960
```

- `band960` · line 243 · unverified · axioms unavailable

```lean
lemma band960 : Block 960 1120
```

- `band1120` · line 246 · unverified · axioms unavailable

```lean
lemma band1120 : Block 1120 1280
```

- `band1280` · line 249 · unverified · axioms unavailable

```lean
lemma band1280 : Block 1280 1440
```

- `band1440` · line 252 · unverified · axioms unavailable

```lean
lemma band1440 : Block 1440 1600
```

- `band1600` · line 255 · unverified · axioms unavailable

```lean
lemma band1600 : Block 1600 1760
```

- `band1760` · line 258 · unverified · axioms unavailable

```lean
lemma band1760 : Block 1760 1921
```

- `covered` · line 262 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

### [`Bench.lean`](lean/unverified/Bench.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

No named theorems or lemmas found.

### [`BigFinal.lean`](lean/unverified/BigFinal.lean)

**unverified (not standalone, imports `DPrefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DPrefix'

- `prefix_4096` · line 8 · unverified · axioms unavailable

```lean
theorem prefix_4096 : Repeat.RepeatsThrough (10^2048)
```

### [`Blocks.lean`](lean/unverified/Blocks.lean)

**unverified (not standalone, imports `Pair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pair'

- `State.near` · line 8 · unverified · axioms unavailable

```lean
lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹
```

- `State.piece_bound` · line 14 · unverified · axioms unavailable

```lean
lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1)
```

- `small_block` · line 29 · unverified · axioms unavailable

```lean
lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1)
```

- `compare_block` · line 56 · unverified · axioms unavailable

```lean
lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1)
```

### [`Both.lean`](lean/unverified/Both.lean)

**unverified (not standalone, imports `Reverse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Reverse'

- `large_first` · line 6 · unverified · axioms unavailable

```lean
lemma large_first {L d a : ℝ} (h : (10^128)^16 ≤ L+d) (hl : 0 ≤ L) (_ha : 0 < a)
    (h₁ : 0.08 < (L^2+10)*a) (h₂ : (L+d)^2*a < 0.42) : huge ≤ L
```

- `lower` · line 16 · unverified · axioms unavailable

```lean
theorem lower (L d : ℕ) (hl : 3 ≤ L) : -3 ≤ third L d
```

- `upper` · line 70 · unverified · axioms unavailable

```lean
theorem upper (L d : ℕ) (hl : 3 ≤ L) : third L d ≤ 4
```

### [`Boxes.lean`](lean/unverified/Boxes.lean)

**unverified (not standalone, imports `Rational.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rational'

- `cast_test` · line 20 · unverified · axioms unavailable

```lean
lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k
```

- `Test.correct` · line 38 · unverified · axioms unavailable

```lean
lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v
```

- `b_limit` · line 70 · unverified · axioms unavailable

```lean
lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m))
```

- `c_limit` · line 78 · unverified · axioms unavailable

```lean
lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m))
```

- `exp_stage` · line 86 · unverified · axioms unavailable

```lean
lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k
```

- `base_stage` · line 103 · unverified · axioms unavailable

```lean
lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m
```

- `nearby_rat` · line 113 · unverified · axioms unavailable

```lean
lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u)
```

- `open_shift` · line 126 · unverified · axioms unavailable

```lean
lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0
```

- `shift_stage` · line 139 · unverified · axioms unavailable

```lean
lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0
```

- `arbitrary_precision` · line 153 · unverified · axioms unavailable

```lean
theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε
```

### [`Bridge.lean`](lean/unverified/Bridge.lean)

**unverified (not standalone, imports `Old.lean`, `Spectrum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Old'

- `comparison` · line 22 · unverified · axioms unavailable

```lean
lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2)
```

- `pass_iff` · line 30 · unverified · axioms unavailable

```lean
lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v
```

- `h3_iff_law` · line 50 · unverified · axioms unavailable

```lean
lemma h3_iff_law : H3 ↔ Law
```

- `exact_gap` · line 61 · unverified · axioms unavailable

```lean
theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `prefix200` · line 67 · unverified · axioms unavailable

```lean
theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋
```

- `left_always` · line 75 · unverified · axioms unavailable

```lean
lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m
```

### [`CheckRat.lean`](lean/unverified/CheckRat.lean)

**unverified (not standalone, imports `Counter.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Counter'

No named theorems or lemmas found.

### [`CheckSplit.lean`](lean/unverified/CheckSplit.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

- `clearRun_spec` · line 75 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 85 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 111 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 134 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 142 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 167 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 183 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 212 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 217 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `grid_prefix` · line 248 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 256 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 268 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 303 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified (not standalone, imports `Gaps.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Gaps'

No named theorems or lemmas found.

### [`Chk.lean`](lean/unverified/Chk.lean)

**unverified (not standalone, imports `Extent.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Extent'

No named theorems or lemmas found.

### [`Chords.lean`](lean/unverified/Chords.lean)

**unverified (not standalone, imports `Counter.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Counter'

- `low_cast` · line 10 · unverified · axioms unavailable

```lean
lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2
```

- `high_cast` · line 11 · unverified · axioms unavailable

```lean
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2
```

- `chord_cast` · line 12 · unverified · axioms unavailable

```lean
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ)
```

- `square_between` · line 17 · unverified · axioms unavailable

```lean
lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2
```

- `low_eq` · line 27 · unverified · axioms unavailable

```lean
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n
```

- `high_gt` · line 32 · unverified · axioms unavailable

```lean
lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ)
```

- `low_test` · line 40 · unverified · axioms unavailable

```lean
lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2)
```

- `low_error` · line 49 · unverified · axioms unavailable

```lean
lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105
```

- `replicate` · line 57 · unverified · axioms unavailable

```lean
lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2
```

- `strict_chords` · line 91 · unverified · axioms unavailable

```lean
theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ)
```

- `high_near` · line 104 · unverified · axioms unavailable

```lean
lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10
```

- `anchored_gt` · line 126 · unverified · axioms unavailable

```lean
lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ)
```

- `anchored_lt` · line 131 · unverified · axioms unavailable

```lean
lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x
```

- `anchor_criterion` · line 149 · unverified · axioms unavailable

```lean
theorem anchor_criterion : H3 ↔ Anchor
```

- `bounded_pairs` · line 157 · unverified · axioms unavailable

```lean
lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N
```

- `no_minimum` · line 187 · unverified · axioms unavailable

```lean
theorem no_minimum : H3 ↔ Improve
```

### [`Combined.lean`](lean/unverified/Combined.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `least_peak` · line 72 · unverified · axioms unavailable

```lean
lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `left` · line 130 · unverified · axioms unavailable

```lean
@[simp] lemma left (a b t : ℕ) : J a b t 0 = 0
```

- `right` · line 133 · unverified · axioms unavailable

```lean
lemma right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0
```

- `step` · line 136 · unverified · axioms unavailable

```lean
lemma step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
    J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
```

- `terminal` · line 142 · unverified · axioms unavailable

```lean
lemma terminal (a b t : ℕ) :
    E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t
```

- `diagonal` · line 149 · unverified · axioms unavailable

```lean
lemma diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1)
```

- `terminal_pos` · line 156 · unverified · axioms unavailable

```lean
lemma terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k)
```

- `cross` · line 163 · unverified · axioms unavailable

```lean
lemma cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
    (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
    (x + if A then 0 else p) * (v + if B then 0 else s) ≤
    (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `compare_space` · line 171 · unverified · axioms unavailable

```lean
lemma compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
    (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
    J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
    J (a+1) b (y+t) (i+1) * J a b (x+t) j
```

- `compare_time` · line 204 · unverified · axioms unavailable

```lean
lemma compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
    E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t)
```

- `W_zero` · line 214 · unverified · axioms unavailable

```lean
@[simp] lemma W_zero (a t : ℕ) : W a t 0 = 0
```

- `W_out` · line 216 · unverified · axioms unavailable

```lean
lemma W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0
```

- `W_init` · line 219 · unverified · axioms unavailable

```lean
@[simp] lemma W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0
```

- `W_step` · line 223 · unverified · axioms unavailable

```lean
lemma W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
    W a (t+1) i = W a t (i-1) + W a t (i+1)
```

- `J_first` · line 229 · unverified · axioms unavailable

```lean
lemma J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i
```

- `C_zero` · line 242 · unverified · axioms unavailable

```lean
@[simp] lemma C_zero (a b t : ℕ) : C a b t 0 = 0
```

- `C_step` · line 244 · unverified · axioms unavailable

```lean
lemma C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
    C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
      if i = 1 then W a t (a+1) else 0
```

- `J_second` · line 255 · unverified · axioms unavailable

```lean
lemma J_second (a b t i : ℕ) (hi : 0 < i) :
    J a b t (a+1+i) = C a b t i
```

- `E_swap` · line 272 · unverified · axioms unavailable

```lean
lemma E_swap (a b t : ℕ) : E a b t = E b a t
```

- `unfold_walk` · line 283 · unverified · axioms unavailable

```lean
lemma unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
    W (h+1) t i = W h t i + C h (h+1) t (h+3-i)
```

- `W_return` · line 303 · unverified · axioms unavailable

```lean
lemma W_return (h t : ℕ) :
    W (h+1) t 1 = W h t 1 + E h (h+1) t
```

- `mem_P` · line 315 · unverified · axioms unavailable

```lean
lemma mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
    p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)
```

- `trim` · line 321 · unverified · axioms unavailable

```lean
lemma trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
    (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
    (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
    q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1)
```

- `P_step` · line 353 · unverified · axioms unavailable

```lean
lemma P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
    #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1))
```

- `P_card` · line 385 · unverified · axioms unavailable

```lean
lemma P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i
```

- `count_E` · line 423 · unverified · axioms unavailable

```lean
lemma count_E (n h : ℕ) (hn : h+1 ≤ n) :
    dyckHeightCount n (h+1) = E h (h+1) (2*n)
```

- `count_pos` · line 451 · unverified · axioms unavailable

```lean
lemma count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `middle_pos` · line 457 · unverified · axioms unavailable

```lean
lemma middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1)
```

- `chain_ratio` · line 461 · unverified · axioms unavailable

```lean
lemma chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
    (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p
```

- `compare_next` · line 469 · unverified · axioms unavailable

```lean
lemma compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
    dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount (n+1) (h+1)
```

- `compare_rows` · line 486 · unverified · axioms unavailable

```lean
theorem compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
    dyckHeightCount m h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount m (h+1)
```

- `higher_later` · line 499 · unverified · axioms unavailable

```lean
theorem higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    dyckHeightCount m h < dyckHeightCount m (h+1)
```

- `compare_columns` · line 509 · unverified · axioms unavailable

```lean
theorem compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
    dyckHeightCount m i * dyckHeightCount n j ≤
    dyckHeightCount n i * dyckHeightCount m j
```

- `mode_spec` · line 518 · unverified · axioms unavailable

```lean
lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `mode_strict` · line 528 · unverified · axioms unavailable

```lean
lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `mode_mono` · line 537 · unverified · axioms unavailable

```lean
theorem mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    modalHeight n ≤ modalHeight m
```

- `peak` · line 551 · unverified · axioms unavailable

```lean
lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k
```

- `win_iff` · line 573 · unverified · axioms unavailable

```lean
lemma win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ f h ≤ n
```

- `mode_of_switches` · line 582 · unverified · axioms unavailable

```lean
lemma mode_of_switches {f : ℕ → ℕ} (hs : Switches f)
    (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hf : ∀ i : ℕ, 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) :
    modalHeight n = k
```

- `boundary_le` · line 596 · unverified · axioms unavailable

```lean
lemma boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) :
    boundary s q h ≤ n ↔ ((h : ℝ)+2)^2 ≤ s*n+q
```

- `floor_boundary` · line 601 · unverified · axioms unavailable

```lean
lemma floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s*n+q) :
    boundary s q h ≤ n ↔ (h : ℤ) < ⌊Real.sqrt (s*n+q)-1⌋
```

- `boundary_above` · line 607 · unverified · axioms unavailable

```lean
lemma boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h
```

- `boundary_incr` · line 613 · unverified · axioms unavailable

```lean
lemma boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
    boundary s q h < boundary s q (h+1)
```

- `formula_of_switches` · line 625 · unverified · axioms unavailable

```lean
lemma formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋
```

- `switches_of_formula` · line 647 · unverified · axioms unavailable

```lean
lemma switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) :
    Switches (boundary s q)
```

- `floor_criterion` · line 671 · unverified · axioms unavailable

```lean
theorem floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) ↔ Switches (boundary s q)
```

- `sufficient` · line 676 · unverified · axioms unavailable

```lean
theorem sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hs : 2 ≤ K^2) (hs' : K^2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary (K^2) q)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `term_sum` · line 696 · unverified · axioms unavailable

```lean
lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u)
```

- `term_deriv` · line 708 · unverified · axioms unavailable

```lean
lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u
```

- `G_deriv` · line 717 · unverified · axioms unavailable

```lean
lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u
```

- `theta_int` · line 733 · unverified · axioms unavailable

```lean
lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u
```

- `inversion` · line 747 · unverified · axioms unavailable

```lean
lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2))
```

- `density_eq` · line 757 · unverified · axioms unavailable

```lean
lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2)
```

- `G_sq` · line 769 · unverified · axioms unavailable

```lean
lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x
```

- `G_inv` · line 775 · unverified · axioms unavailable

```lean
lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x
```

- `inversion_one` · line 784 · unverified · axioms unavailable

```lean
lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2)
```

- `density_dual` · line 795 · unverified · axioms unavailable

```lean
lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x))
```

- `G_positive` · line 808 · unverified · axioms unavailable

```lean
lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u
```

- `G_grows` · line 813 · unverified · axioms unavailable

```lean
lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u
```

- `density_deriv` · line 820 · unverified · axioms unavailable

```lean
lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x
```

- `weighted_deriv` · line 831 · unverified · axioms unavailable

```lean
lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x
```

- `tail_negative` · line 838 · unverified · axioms unavailable

```lean
lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0
```

- `right_tail` · line 846 · unverified · axioms unavailable

```lean
lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3))
```

- `dual_tail` · line 856 · unverified · axioms unavailable

```lean
lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2))
```

- `left_tail` · line 870 · unverified · axioms unavailable

```lean
lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2)
```

- `scale_exists` · line 878 · unverified · axioms unavailable

```lean
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `major_start` · line 898 · unverified · axioms unavailable

```lean
lemma major_start {u : ℝ} (hu : 2 ≤ u) : major 2 u ≤ 6 * exp (-u)
```

- `major_step` · line 919 · unverified · axioms unavailable

```lean
lemma major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
    major (a+1) u ≤ major a u * (1/8)
```

- `major_bound` · line 946 · unverified · axioms unavailable

```lean
lemma major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    major ((n : ℝ)+2) u ≤ 6 * exp (-u) * (1/8)^n
```

- `summand_major` · line 958 · unverified · axioms unavailable

```lean
lemma summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    summand u (n+1) ≤ major ((n : ℝ)+2) u
```

- `curvature_neg` · line 969 · unverified · axioms unavailable

```lean
lemma curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : curvature u < 0
```

- `density_second` · line 986 · unverified · axioms unavailable

```lean
lemma density_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv heightDensity) (2*x*curvature (x^2)) x
```

- `slope_strict` · line 997 · unverified · axioms unavailable

```lean
lemma slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc (√2) (√3))
```

- `scale_range` · line 1009 · unverified · axioms unavailable

```lean
lemma scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    K ∈ Set.Icc (√2) (√3)
```

- `scale_unique` · line 1018 · unverified · axioms unavailable

```lean
theorem scale_unique : ∃! K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `bin_vanish` · line 1028 · unverified · axioms unavailable

```lean
lemma bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0
```

- `bin_reflect` · line 1035 · unverified · axioms unavailable

```lean
lemma bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z
```

- `bin_pascal` · line 1041 · unverified · axioms unavailable

```lean
lemma bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z
```

- `per_sum` · line 1051 · unverified · axioms unavailable

```lean
lemma per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    Summable (fun j : ℤ => bin t (z+j*L))
```

- `per_step` · line 1063 · unverified · axioms unavailable

```lean
lemma per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    per (t+1) L z = per t L (z-1) + per t L z
```

- `per_symm` · line 1071 · unverified · axioms unavailable

```lean
lemma per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z
```

- `per_shift` · line 1079 · unverified · axioms unavailable

```lean
lemma per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z
```

- `per_init` · line 1087 · unverified · axioms unavailable

```lean
lemma per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
    per 0 L z = if z = 0 then 1 else 0
```

- `images` · line 1103 · unverified · axioms unavailable

```lean
lemma images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
    (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1)
```

- `B_symm` · line 1129 · unverified · axioms unavailable

```lean
lemma B_symm (n : ℕ) (k : ℤ) : B n (-k) = B n k
```

- `paired` · line 1133 · unverified · axioms unavailable

```lean
lemma paired {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ => f (↑j+1) + f (-(↑j+1))) ((∑' k, f k) - f 0)
```

- `reflection` · line 1143 · unverified · axioms unavailable

```lean
lemma reflection (a n : ℕ) :
    HasSum (fun j : ℕ => diff (B n) ((j+1 : ℤ)*(a+2)))
      (B n 0 - B n 1 - (W a (2*n) 1 : ℝ))
```

- `telescope_down` · line 1163 · unverified · axioms unavailable

```lean
lemma telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ v ∈ range m, diff f (k-v) = (f (k+1) - f k) - (f (k-m+1) - f (k-m))
```

- `telescope_up` · line 1172 · unverified · axioms unavailable

```lean
lemma telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, (f (k+u+1) - f (k+u)) = f (k+m) - f k
```

- `triangle` · line 1180 · unverified · axioms unavailable

```lean
lemma triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, ∑ v ∈ range m, diff f (k+u-v) =
      f (k+m) - 2*f k + f (k-m)
```

- `compare_sum` · line 1193 · unverified · axioms unavailable

```lean
lemma compare_sum (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (triangleTerm n (h+1))
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2))
```

- `bin_raise` · line 1207 · unverified · axioms unavailable

```lean
lemma bin_raise (t : ℕ) (z : ℤ) :
    bin t z * ((t:ℝ)+1) = bin (t+1) z * (t+1-(z:ℝ))
```

- `bin_raise'` · line 1217 · unverified · axioms unavailable

```lean
lemma bin_raise' (t : ℕ) (z : ℤ) :
    bin t (z-1) * ((t:ℝ)+1) = bin (t+1) z * (z:ℝ)
```

- `delta_step` · line 1229 · unverified · axioms unavailable

```lean
lemma delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ∀ z : ℤ, delta t k z = bin (t+k) z * p (t+k) (2*z-(t+k) : ℝ)) (z : ℤ) :
    delta t (k+1) z = bin (t+k+1) z *
      (((t+k:ℝ)+1-z) * p (t+k) (2*z-(t+k)) - z * p (t+k) (2*(z-1)-(t+k)))
```

- `delta_one` · line 1238 · unverified · axioms unavailable

```lean
lemma delta_one (t : ℕ) (z : ℤ) :
    delta t 1 z = bin (t+1) z * (-(2*(z:ℝ)-(t+1)))
```

- `delta_two` · line 1243 · unverified · axioms unavailable

```lean
lemma delta_two (t : ℕ) (z : ℤ) :
    delta t 2 z = bin (t+2) z * ((2*(z:ℝ)-(t+2))^2-(t+2))
```

- `delta_three` · line 1249 · unverified · axioms unavailable

```lean
lemma delta_three (t : ℕ) (z : ℤ) :
    delta t 3 z = bin (t+3) z *
      (-(2*(z:ℝ)-(t+3))^3+(3*(t+3)-2)*(2*z-(t+3)))
```

- `delta_four` · line 1256 · unverified · axioms unavailable

```lean
lemma delta_four (t : ℕ) (z : ℤ) :
    delta t 4 z = bin (t+4) z * ((2*(z:ℝ)-(t+4))^4 -
      (6*(t+4)-8)*(2*z-(t+4))^2 + 3*(t+4)*(t+2))
```

- `delta_diff` · line 1268 · unverified · axioms unavailable

```lean
lemma delta_diff (n : ℕ) (k : ℤ) :
    delta (2*n) 4 (n+k+2) = normFactor n * diff (diff (B n)) k
```

- `fourth` · line 1274 · unverified · axioms unavailable

```lean
lemma fourth (n : ℕ) (k : ℤ) :
    normFactor n * diff (diff (B n)) k = B (n+2) k * quartic n k
```

- `compare_weighted` · line 1286 · unverified · axioms unavailable

```lean
lemma compare_weighted (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (weighted n (h+1))
      (normFactor n * ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)))
```

- `width_pos` · line 1301 · unverified · axioms unavailable

```lean
lemma width_pos (n : ℕ) : 0 < width n
```

- `B_nonneg` · line 1303 · unverified · axioms unavailable

```lean
lemma B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ B n k
```

- `B_pos` · line 1307 · unverified · axioms unavailable

```lean
lemma B_pos (n : ℕ) : 0 < B n 0
```

- `ratio_nonneg` · line 1311 · unverified · axioms unavailable

```lean
lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k
```

- `ratio_zero` · line 1314 · unverified · axioms unavailable

```lean
@[simp] lemma ratio_zero (n : ℕ) : ratio n 0 = 1
```

- `B_next` · line 1317 · unverified · axioms unavailable

```lean
lemma B_next (n k : ℕ) :
    B n (k+1) * (n+1+(k:ℝ)) = B n k * (n-(k:ℝ))
```

- `ratio_step` · line 1327 · unverified · axioms unavailable

```lean
lemma ratio_step (n k : ℕ) :
    ratio n (k+1) = ratio n k * ((1 - gap (width n) k)/(1 + gap (width n) k))
```

- `loss_step` · line 1336 · unverified · axioms unavailable

```lean
lemma loss_step (m k : ℝ) (hm : 0 < m) :
    loss m (k+1) = loss m k + (2 * gap m k + 2 * (gap m k)^3/3)
```

- `ratio_exp` · line 1342 · unverified · axioms unavailable

```lean
lemma ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) = exp (-log ((1+v)/(1-v)))
```

- `step_upper` · line 1346 · unverified · axioms unavailable

```lean
lemma step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3))
```

- `step_lower` · line 1353 · unverified · axioms unavailable

```lean
lemma step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3)-3*v^5) ≤ (1-v)/(1+v)
```

- `ratio_upper` · line 1364 · unverified · axioms unavailable

```lean
lemma ratio_upper (n k : ℕ) : ratio n k ≤ exp (-loss (width n) k)
```

- `fifth` · line 1377 · unverified · axioms unavailable

```lean
lemma fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^6/m^5 + 3*(gap m k)^5 ≤ 3*(k+1)^6/m^5
```

- `ratio_lower` · line 1386 · unverified · axioms unavailable

```lean
lemma ratio_lower (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss (width n) k - 3*(k:ℝ)^6/(width n)^5) ≤ ratio n k
```

- `exp_upper` · line 1402 · unverified · axioms unavailable

```lean
lemma exp_upper {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2
```

- `loss_bounds` · line 1409 · unverified · axioms unavailable

```lean
lemma loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
    0 ≤ loss m k - qarg m k ∧ loss m k - qarg m k ≤ (qarg m k)^2/(6*m)
```

- `bin_error_hi` · line 1425 · unverified · axioms unavailable

```lean
lemma bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) * (1-p^2/(6*m) + errorPoly p/m^2)
```

- `bin_error_lo` · line 1441 · unverified · axioms unavailable

```lean
lemma bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    exp (-p) * (1-p^2/(6*m) - errorPoly p/m^2) ≤ ratio n k
```

- `bin_error` · line 1463 · unverified · axioms unavailable

```lean
lemma bin_error (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    |ratio n k - exp (-p)*(1-p^2/(6*m))| ≤ exp (-p) * (errorPoly p/m^2)
```

- `kernel_eq` · line 1474 · unverified · axioms unavailable

```lean
lemma kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    kernel n k = ratio n k * (pol p + lin p/m + 9/(4*m^2))
```

- `pol_bound` · line 1483 · unverified · axioms unavailable

```lean
lemma pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
    |pol p| ≤ 20*A^2 ∧ |lin p| ≤ 20*A ∧ errorPoly p ≤ 20*A^4
```

- `ratio_le` · line 1494 · unverified · axioms unavailable

```lean
lemma ratio_le (n k : ℕ) {m p : ℝ} (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p)
```

- `ratio_scaled` · line 1500 · unverified · axioms unavailable

```lean
lemma ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) :
    |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) ∧
    |m * (ratio n k - exp (-p))| ≤ exp (-p) * (21*A^4)
```

- `kernel_bound` · line 1523 · unverified · axioms unavailable

```lean
lemma kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hM : exp (-p) ≤ M) :
    |kernel n k - (leading p + corr p/m)| ≤ 1000*A^6*M/m^2
```

- `quad_der` · line 1560 · unverified · axioms unavailable

```lean
lemma quad_der (a b c p : ℝ) :
    HasDerivAt (fun x => exp (-x) * (a*x^2+b*x+c))
      (exp (-p) * (-a*p^2+(2*a-b)*p+(b-c))) p
```

- `lead_der1` · line 1569 · unverified · axioms unavailable

```lean
lemma lead_der1 (p : ℝ) : HasDerivAt leading (lead1 p) p
```

- `lead_der2` · line 1574 · unverified · axioms unavailable

```lean
lemma lead_der2 (p : ℝ) : HasDerivAt lead1 (lead2 p) p
```

- `lead_der3` · line 1578 · unverified · axioms unavailable

```lean
lemma lead_der3 (p : ℝ) : HasDerivAt lead2 (lead3 p) p
```

- `lead_der4` · line 1583 · unverified · axioms unavailable

```lean
lemma lead_der4 (p : ℝ) : HasDerivAt lead3 (lead4 p) p
```

- `corr_der1` · line 1587 · unverified · axioms unavailable

```lean
lemma corr_der1 (p : ℝ) : HasDerivAt corr (corr1 p) p
```

- `corr_der2` · line 1595 · unverified · axioms unavailable

```lean
lemma corr_der2 (p : ℝ) : HasDerivAt corr1 (corr2 p) p
```

- `lead_bounds` · line 1603 · unverified · axioms unavailable

```lean
lemma lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |lead2 p| ≤ 200*A^2*M ∧ |lead3 p| ≤ 200*A^2*M ∧ |lead4 p| ≤ 200*A^2*M
```

- `corr_bounds` · line 1616 · unverified · axioms unavailable

```lean
lemma corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |corr1 p| ≤ 100*A^4*M ∧ |corr2 p| ≤ 100*A^4*M
```

- `center_bound` · line 1630 · unverified · axioms unavailable

```lean
lemma center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p-x| ≤ |p-z|
```

- `cubic_der` · line 1641 · unverified · axioms unavailable

```lean
lemma cubic_der (p t : ℝ) :
    HasDerivAt (fun x => cubic x (p-x)) (lead4 t*(p-t)^3/6) t
```

- `taylor_lead` · line 1651 · unverified · axioms unavailable

```lean
lemma taylor_lead {p z F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ x ∈ Set.uIcc z p, |lead4 x| ≤ F) :
    |leading p - cubic z (p-z)| ≤ F*(p-z)^4
```

- `linear_der` · line 1666 · unverified · axioms unavailable

```lean
lemma linear_der (p t : ℝ) :
    HasDerivAt (fun x => corr x + corr1 x*(p-x)) (corr2 t*(p-t)) t
```

- `taylor_corr` · line 1671 · unverified · axioms unavailable

```lean
lemma taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |corr2 x| ≤ F) :
    |corr p - (corr z + corr1 z*(p-z))| ≤ F*(p-z)^2
```

- `kernel_taylor` · line 1682 · unverified · axioms unavailable

```lean
lemma kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A)
    (hM : exp (-p) ≤ M) (hzM : exp (-z) ≤ M) (hd : (p-z)^2 ≤ 4*A^2/m) :
    |kernel n k - (cubic z (p-z) + (corr z + corr1 z*(p-z))/m)| ≤ 5000*A^6*M/m^2
```

- `avg_eq` · line 1719 · unverified · axioms unavailable

```lean
lemma avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m^2*c^2 = m*r + t) :
    (approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r =
    (lead2 z * (b^2+t)/2 + lead3 z * b * (b^2/m + 3*m*c^2)/6 + corr1 z*b)/m^2
```

- `avg_bound` · line 1726 · unverified · axioms unavailable

```lean
lemma avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m^2*c^2 = m*r+t)
    (ha : 1 ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : exp (-z) ≤ M)
    (hb : |b| ≤ A) (hc : m*c^2 ≤ A^2) (ht : |t| ≤ A^2) :
    |(approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r| ≤
      1000*A^6*M/m^2
```

- `Window.square` · line 1769 · unverified · axioms unavailable

```lean
lemma Window.square (h : Window s m L) :
    2*m-8 ≤ L^2 ∧ L^2 ≤ 4*m ∧ 1 ≤ L
```

- `radius_ge` · line 1775 · unverified · axioms unavailable

```lean
lemma radius_ge (ha : 1 ≤ a) : 1 ≤ radius a
```

- `center_range` · line 1777 · unverified · axioms unavailable

```lean
lemma center_range (h : Window s m L) (_ha : 1 ≤ a) :
    0 ≤ a^2*s ∧ a^2*s ≤ radius a ∧ exp (-(a^2*s)) ≤ weight a
```

- `arg_range` · line 1785 · unverified · axioms unavailable

```lean
lemma arg_range (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ radius a
```

- `geom_bounds` · line 1803 · unverified · axioms unavailable

```lean
lemma geom_bounds (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    |drift s m L a r| ≤ radius a ∧ m*(tilt m L a r)^2 ≤ (radius a)^2 ∧
    |4*a^2*(L^2-s*m)*r^2| ≤ (radius a)^2
```

- `deviation` · line 1823 · unverified · axioms unavailable

```lean
lemma deviation (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    (drift s m L a r/m + tilt m L a r)^2 ≤ 4*(radius a)^2/m
```

- `kernel_window` · line 1836 · unverified · axioms unavailable

```lean
lemma kernel_window {n k : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*weight a/m^2
```

- `pair_estimate` · line 1853 · unverified · axioms unavailable

```lean
lemma pair_estimate {n k l : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*weight a/m^2
```

- `offset_ge` · line 1876 · unverified · axioms unavailable

```lean
lemma offset_ge (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    v ≤ (j+1)*(h+2)+u
```

- `offset_cast` · line 1882 · unverified · axioms unavailable

```lean
lemma offset_cast (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    (offset h j u v : ℝ) = ((j:ℝ)+1)*(h+2)+((u:ℝ)-v)
```

- `block_sum` · line 1895 · unverified · axioms unavailable

```lean
lemma block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    HasSum (block n h) (comparison n h)
```

- `block_avg` · line 1912 · unverified · axioms unavailable

```lean
lemma block_avg (n h j : ℕ) :
    block n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
      (kernel n (offset h j u v) + kernel n (offset h j v u))/2
```

- `sum_first` · line 1921 · unverified · axioms unavailable

```lean
lemma sum_first (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n*(n-1 : ℝ)/2
```

- `sum_square` · line 1926 · unverified · axioms unavailable

```lean
lemma sum_square (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n*(n-1 : ℝ)*(2*n-1)/6
```

- `moment` · line 1932 · unverified · axioms unavailable

```lean
lemma moment (n : ℕ) :
    ∑ u ∈ range n, ∑ v ∈ range n, ((u:ℝ)-v)^2 = (n:ℝ)^2*((n:ℝ)^2-1)/6
```

- `sum_local` · line 1945 · unverified · axioms unavailable

```lean
lemma sum_local (s m L : ℝ) (j : ℕ) :
    ∑ u ∈ range j, ∑ v ∈ range j, localApprox s m L j ((u:ℝ)-v) =
      model s m L j
```

- `block_estimate` · line 1960 · unverified · axioms unavailable

```lean
lemma block_estimate {n h j : ℕ} (hw : Window s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ cost (j+1)/(width n)^2
```

- `error_pos` · line 1996 · unverified · axioms unavailable

```lean
lemma error_pos : 0 < errorConstant
```

- `cost_sum` · line 2001 · unverified · axioms unavailable

```lean
lemma cost_sum :
    HasSum (fun j : ℕ => cost ((j:ℝ)+1)) errorConstant
```

- `bias_sum` · line 2008 · unverified · axioms unavailable

```lean
lemma bias_sum (hs : 0 < s) : HasSum (fun j : ℕ => constantTerm s ((j:ℝ)+1)) (bias s)
```

- `slope_sum` · line 2018 · unverified · axioms unavailable

```lean
lemma slope_sum (hs : 0 < s) :
    HasSum (fun j : ℕ => slopeTerm s ((j:ℝ)+1)) (-curvature s)
```

- `base_sum` · line 2027 · unverified · axioms unavailable

```lean
lemma base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    HasSum (fun j : ℕ => baseTerm (K^2) ((j:ℝ)+1)) 0
```

- `model_sum` · line 2041 · unverified · axioms unavailable

```lean
lemma model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
    HasSum (fun j : ℕ => model (K^2) m L ((j:ℝ)+1))
      ((-curvature (K^2)*(L^2-K^2*m) + bias (K^2))/m)
```

- `scale_bounds` · line 2051 · unverified · axioms unavailable

```lean
lemma scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `scale_curv` · line 2056 · unverified · axioms unavailable

```lean
lemma scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    curvature (K^2) < 0
```

- `shift_formula` · line 2060 · unverified · axioms unavailable

```lean
lemma shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    -curvature (K^2) * residual (K^2) n h =
    -curvature (K^2) * (((h:ℝ)+2)^2 - K^2*width n) + bias (K^2)
```

- `comparison_expansion` · line 2069 · unverified · axioms unavailable

```lean
theorem comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2)) :
    |comparison n h - (-curvature (K^2) * residual (K^2) n h)/width n| ≤
      errorConstant/(width n)^2
```

- `comparison_sign` · line 2083 · unverified · axioms unavailable

```lean
lemma comparison_sign (n h : ℕ) : comparison n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `outside_error` · line 2093 · unverified · axioms unavailable

```lean
theorem outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (hsep : errorConstant < -curvature (K^2) * |residual (K^2) n h| * width n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `exp_eight` · line 2110 · unverified · axioms unavailable

```lean
lemma exp_eight : 2900 ≤ exp 8
```

- `exp_large` · line 2116 · unverified · axioms unavailable

```lean
lemma exp_large : 1200000000 ≤ exp 21
```

- `two_bound` · line 2122 · unverified · axioms unavailable

```lean
lemma two_bound {s : ℝ} (hs : 8/3 ≤ s) :
    exp (-(2^2*s)) ≤ exp (-s)/2900
```

- `tail_power` · line 2128 · unverified · axioms unavailable

```lean
lemma tail_power {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    ((j:ℝ)+3)^10 * exp (-(((j:ℝ)+3)^2*s)) ≤ exp (-s)/20000 * (1/2)^j
```

- `three_tail` · line 2156 · unverified · axioms unavailable

```lean
lemma three_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 3 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2)| ≤ c * exp (-s)/10000
```

- `base_general` · line 2180 · unverified · axioms unavailable

```lean
lemma base_general {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm (x^2) ((j:ℝ)+1)) (-deriv heightDensity x)
```

- `base_small` · line 2191 · unverified · axioms unavailable

```lean
lemma base_small : 0 < deriv heightDensity (√(8/3))
```

- `scale_refined` · line 2209 · unverified · axioms unavailable

```lean
theorem scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    8/3 ≤ K^2 ∧ K^2 ≤ 11/4
```

- `test_eq` · line 2238 · unverified · axioms unavailable

```lean
lemma test_eq (s q a : ℝ) :
    correctionTest s q a = polyTest s q a * exp (-(a^2*s))
```

- `poly_bound` · line 2243 · unverified · axioms unavailable

```lean
lemma poly_bound {s q a : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
    |polyTest s q a| ≤ 1000*a^10
```

- `test_bounds` · line 2279 · unverified · axioms unavailable

```lean
lemma test_bounds {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    4 ≤ polyTest s 3 1 ∧ 0 ≤ polyTest s 3 2 ∧
    polyTest s 4 1 ≤ -4 ∧ polyTest s 4 2 ≤ 7000
```

- `test_tail` · line 2293 · unverified · axioms unavailable

```lean
lemma test_tail {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)))| ≤
      1000 * exp (-s)/10000
```

- `shift_range` · line 2309 · unverified · axioms unavailable

```lean
theorem shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    3 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 4
```

- `boundary_window` · line 2336 · unverified · axioms unavailable

```lean
lemma boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h)
    (hn : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h)
    (hn' : 25 ≤ width n) : Window (K^2) (width n) (h+2)
```

- `near_iff` · line 2352 · unverified · axioms unavailable

```lean
lemma near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `reduction` · line 2373 · unverified · axioms unavailable

```lean
theorem reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔
    ∀ n : ℕ, 1 ≤ n → 0 ≤ K^2*n + shiftQ (K^2) ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n + shiftQ (K^2)) - 1⌋
```

- `from_close` · line 2381 · unverified · axioms unavailable

```lean
theorem from_close (ht : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    CloseChecks (K^2)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `wave_positive` · line 2394 · unverified · axioms unavailable

```lean
lemma wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h+1) : 0 < wave h i
```

- `wave_zero` · line 2400 · unverified · axioms unavailable

```lean
@[simp] lemma wave_zero (h : ℕ) : wave h 0 = 0
```

- `wave_end` · line 2402 · unverified · axioms unavailable

```lean
@[simp] lemma wave_end (h : ℕ) : wave h (h+2) = 0
```

- `rate_pos` · line 2408 · unverified · axioms unavailable

```lean
lemma rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < rate h
```

- `rate_lt` · line 2416 · unverified · axioms unavailable

```lean
lemma rate_lt (h : ℕ) : rate h < rate (h+1)
```

- `wave_step` · line 2424 · unverified · axioms unavailable

```lean
lemma wave_step (h i : ℕ) (hi : 0 < i) :
    wave h (i-1) + wave h (i+1) = rate h * wave h i
```

- `W_reach` · line 2432 · unverified · axioms unavailable

```lean
lemma W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h+1)
    (ht : i ≤ t+1) (hp : i%2 = (t+1)%2) : 0 < W h t i
```

- `W_upper` · line 2442 · unverified · axioms unavailable

```lean
lemma W_upper (h t i : ℕ) (hi : i ≤ h+2) :
    (W h t i : ℝ)*wave h 1 ≤ rate h ^ t * wave h i
```

- `W_lower` · line 2462 · unverified · axioms unavailable

```lean
lemma W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h+2) (hp : i%2 = (t+1)%2) :
    rate h ^ t * wave h i ≤ (W h (2*h+t) i : ℝ)
```

- `W_return_upper` · line 2478 · unverified · axioms unavailable

```lean
lemma W_return_upper (h t : ℕ) : (W h t 1 : ℝ) ≤ rate h ^ t
```

- `W_growth` · line 2481 · unverified · axioms unavailable

```lean
lemma W_growth (h : ℕ) (hh : 1 ≤ h) : ∃ n : ℕ, h < n ∧ W h (2*n) 1 * 2 < W (h+1) (2*n) 1
```

- `eventually_win` · line 2497 · unverified · axioms unavailable

```lean
lemma eventually_win (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `mode_unbounded` · line 2508 · unverified · axioms unavailable

```lean
lemma mode_unbounded : Tendsto modalHeight atTop atTop
```

- `stable_sign` · line 2520 · unverified · axioms unavailable

```lean
lemma stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      ε ≤ |residual (K^2) n h| → |residual (K^2) n h| ≤ 3 →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ residual (K^2) n h ≤ 0)
```

- `wide_boundary` · line 2550 · unverified · axioms unavailable

```lean
lemma wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5)
    {h : ℕ} (hh : 2 ≤ h) : h+1 < boundary s q h
```

- `straddle` · line 2556 · unverified · axioms unavailable

```lean
lemma straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ boundary s q h) :
    s*((boundary s q h : ℝ)-1)+q < ((h:ℝ)+2)^2 ∧
      ((h:ℝ)+2)^2 ≤ s*boundary s q h+q
```

- `stable_comparisons` · line 2563 · unverified · axioms unavailable

```lean
theorem stable_comparisons {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      (residual (K^2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (ε < residual (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `mode_straddles` · line 2613 · unverified · axioms unavailable

```lean
theorem mode_straddles {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((modalHeight n : ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2)+ε ∧
      K^2*n+shiftQ (K^2)-ε < ((modalHeight n : ℝ)+2)^2
```

- `eventual_floor_bounds` · line 2642 · unverified · axioms unavailable

```lean
theorem eventual_floor_bounds {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌊√(K^2*n+shiftQ (K^2)-ε)-1⌋ ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ ⌊√(K^2*n+shiftQ (K^2)+ε)-1⌋
```

- `formula_cross` · line 2663 · unverified · axioms unavailable

```lean
lemma formula_cross {s q r : ℝ} (hf : Formula s q r) {n h : ℕ} (hn : 1 ≤ n)
    (hh : r ≤ (h:ℝ)+1) :
    h < modalHeight n ↔ ((h:ℝ)+1-r)^2 ≤ s*n+q
```

- `mode_cross` · line 2671 · unverified · axioms unavailable

```lean
lemma mode_cross {s q : ℝ} {n h : ℕ}
    (h₁ : ((modalHeight n : ℝ)+1)^2 ≤ s*n+q+1)
    (h₂ : s*n+q-1 < ((modalHeight n : ℝ)+2)^2) :
    (((h:ℝ)+2)^2 ≤ s*n+q-1 → h < modalHeight n) ∧
    (h < modalHeight n → ((h:ℝ)+2)^2 ≤ s*n+q+1)
```

- `formula_dist` · line 2686 · unverified · axioms unavailable

```lean
lemma formula_dist {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) :
    ∀ᶠ h : ℕ in atTop, |(((h:ℝ)+1-r)^2-((h:ℝ)+2)^2) - (q-shiftQ (K^2))| ≤ 4
```

- `forced_r` · line 2719 · unverified · axioms unavailable

```lean
theorem forced_r {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) : r = -1
```

- `circle_return` · line 2737 · unverified · axioms unavailable

```lean
lemma circle_return (x : Circle) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (fun i => f i • x) atTop (𝓝 0)
```

- `square_return` · line 2760 · unverified · axioms unavailable

```lean
lemma square_return (x : Circle) (N : ℕ) :
    (0 : Circle) ∈ closure {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y}
```

- `tiny_square` · line 2791 · unverified · axioms unavailable

```lean
lemma tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : ℤ, |(m:ℝ)^2*α-z| < δ
```

- `square_grid` · line 2800 · unverified · axioms unavailable

```lean
lemma square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1)
    (hs' : d < δ^2/8) (ht : 1 ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ |(k:ℝ)^2*d-t| < δ
```

- `signed_grid` · line 2828 · unverified · axioms unavailable

```lean
lemma signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0)
    (hs : |d| < 1) (hs' : |d| < δ^2/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*d - j - β| < δ
```

- `irrational_squares` · line 2849 · unverified · axioms unavailable

```lean
lemma irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ n : ℤ, |(L:ℝ)^2*α - n - β| < δ
```

- `gap_hits` · line 2865 · unverified · axioms unavailable

```lean
theorem gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s)
    (huv : u < v) (N : ℕ) :
    ∃ n h : ℕ, N ≤ n ∧ u < ((h:ℝ)+2)^2-s*n ∧ ((h:ℝ)+2)^2-s*n < v
```

- `forced_q` · line 2885 · unverified · axioms unavailable

```lean
theorem forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) (hf : Formula (K^2) q r) : q = shiftQ (K^2)
```

- `exact_criterion` · line 2911 · unverified · axioms unavailable

```lean
theorem exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) :
    (∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) ↔ CloseChecks (K^2)
```

- `loss2_step` · line 2932 · unverified · axioms unavailable

```lean
lemma loss2_step (m k : ℝ) (hm : 0 < m) :
    loss2 m (k+1) = loss2 m k +
      (2*gap m k + 2*(gap m k)^3/3 + 2*(gap m k)^5/5)
```

- `log_step2` · line 2940 · unverified · axioms unavailable

```lean
lemma log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-3*v^7) ≤ (1-v)/(1+v) ∧
      (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3+2*v^5/5))
```

- `seventh` · line 2953 · unverified · axioms unavailable

```lean
lemma seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^8/m^7 + 3*(gap m k)^7 ≤ 3*(k+1)^8/m^7
```

- `ratio_sandwich` · line 2962 · unverified · axioms unavailable

```lean
lemma ratio_sandwich (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - 3*(k:ℝ)^8/(width n)^7) ≤ ratio n k ∧
      ratio n k ≤ exp (-loss2 (width n) k)
```

- `loss2_cast` · line 2984 · unverified · axioms unavailable

```lean
lemma loss2_cast (m k c : ℝ) (hm : 0 < m) :
    -loss2 m k - c*k^8/m^7 =
      -qarg m k + (-(qarg m k)^2/6 / m + logFix (qarg m k) m⁻¹ c / m^2)
```

- `exp_small_limit` · line 2995 · unverified · axioms unavailable

```lean
lemma exp_small_limit (hm : Tendsto m l atTop) (hu : Tendsto u l (𝓝 U))
    (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => m i ^ 2 * (exp (u i/m i+v i/m i^2) - (1+u i/m i))) l
      (𝓝 (V + U^2/2))
```

- `exp_ratio_limit` · line 3032 · unverified · axioms unavailable

```lean
lemma exp_ratio_limit (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 z)) (c : ℝ) :
    Tendsto (fun i => m i ^ 2 * (exp (-p i+(-(p i)^2/6/m i + logFix (p i) (m i)⁻¹ c/m i^2)) -
      exp (-p i)*(1-(p i)^2/(6*m i)))) l (𝓝 (exp (-z)*bSecond z))
```

- `bin_second` · line 3053 · unverified · axioms unavailable

```lean
lemma bin_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (ratio (n i) (k i) - exp (-t)*(1-t^2/(6*w)))) l (𝓝 (exp (-z)*bSecond z))
```

- `kernel_second` · line 3077 · unverified · axioms unavailable

```lean
lemma kernel_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (kernel (n i) (k i) - (leading t + corr t/w))) l (𝓝 (kernel2 z))
```

- `remainder_point` · line 3116 · unverified · axioms unavailable

```lean
lemma remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ)
    (hf : ∀ x, HasDerivAt f (ψ x * G x) x)
    (hg : ∀ x, HasDerivAt g (G x) x)
    (hn : ∀ x, p ≠ x → G x ≠ 0) :
    ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `fourth_remainder` · line 3139 · unverified · axioms unavailable

```lean
lemma fourth_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, leading p - cubic z (p-z) = lead4 c * ((p-z)^4/24)
```

- `second_remainder` · line 3155 · unverified · axioms unavailable

```lean
lemma second_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, corr p - (corr z + corr1 z*(p-z)) = corr2 c * ((p-z)^2/2)
```

- `tendsto_mid` · line 3164 · unverified · axioms unavailable

```lean
lemma tendsto_mid {c : ι → ℝ} (hp : Tendsto p l (𝓝 z))
    (hc : ∀ i, c i ∈ Set.uIcc z (p i)) : Tendsto c l (𝓝 z)
```

- `point_limit` · line 3174 · unverified · axioms unavailable

```lean
lemma point_limit {D : ℝ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z))
    (hd : Tendsto (fun i => width (n i) * (qarg (width (n i)) (k i) - z)^2) l (𝓝 D)) :
    Tendsto (fun i => (width (n i))^2 * (kernel (n i) (k i) -
      approx z (width (n i)) (qarg (width (n i)) (k i)-z))) l (𝓝 (pointCorrection z D))
```

- `tilt_square_limit` · line 3196 · unverified · axioms unavailable

```lean
lemma tilt_square_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => m i * (tilt (m i) (L i) a r)^2) l (𝓝 (4*(a^2*s)*r^2))
```

- `tendsto_zero_sq` · line 3207 · unverified · axioms unavailable

```lean
lemma tendsto_zero_sq {u : ι → ℝ} (hu : Tendsto (fun i => u i ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0)
```

- `tilt_limit` · line 3214 · unverified · axioms unavailable

```lean
lemma tilt_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => tilt (m i) (L i) a r) l (𝓝 0)
```

- `drift_limit` · line 3222 · unverified · axioms unavailable

```lean
lemma drift_limit (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => drift s (m i) (L i) a r) l (𝓝 (a^2*w+r^2))
```

- `offset_limit` · line 3226 · unverified · axioms unavailable

```lean
lemma offset_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) :
    Tendsto (fun i => width (n i)^2 * (kernel (n i) (k i) -
      approx (a^2*s) (width (n i)) (drift s (width (n i)) (L i) a r/width (n i) +
        tilt (width (n i)) (L i) a r))) l (𝓝 (pointCorrection (a^2*s) (4*(a^2*s)*r^2)))
```

- `extra_limit` · line 3269 · unverified · axioms unavailable

```lean
lemma extra_limit (hpos : ∀ i, 0 < m i) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => L i ^ 2-s*m i) l (𝓝 w))
    (a r : ℝ) :
    Tendsto (fun i =>
      let b := drift s (m i) (L i) a r
      let c := tilt (m i) (L i) a r
      (m i)^2 * ((approx (a^2*s) (m i) (b/m i+c) + approx (a^2*s) (m i) (b/m i-c))/2 -
        localApprox s (m i) (L i) a r)) l
      (𝓝 (extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2)))
```

- `pair_limit` · line 3300 · unverified · axioms unavailable

```lean
lemma pair_limit {k' : ι → ℕ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) (hk' : ∀ i, (k' i : ℝ) = a*L i-r) :
    Tendsto (fun i => width (n i)^2 *
      ((kernel (n i) (k i)+kernel (n i) (k' i))/2-localApprox s (width (n i)) (L i) a r))
      l (𝓝 (coefficient s w a r))
```

- `block_limit` · line 3328 · unverified · axioms unavailable

```lean
lemma block_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-s*width (n i)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => width (n i)^2 * (block (n i) (h i) j -
      model s (width (n i)) (h i+2) (j+1))) l (𝓝 (blockCorrection s w j))
```

- `second_expansion` · line 3346 · unverified · axioms unavailable

```lean
lemma second_expansion {K : ℝ} (hk : 0 < K) (hK : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-K^2*width (n i)) l (𝓝 w))
    (hh : ∀ᶠ i in l, 1 ≤ h i ∧ h i < n i ∧ Window (K^2) (width (n i)) (h i+2)) :
    Tendsto (fun i => width (n i)^2 * (comparison (n i) (h i) -
      (-curvature (K^2)*residual (K^2) (n i) (h i))/width (n i))) l
        (𝓝 (nextCoeff (K^2) w))
```

- `exp_eight_up` · line 3369 · unverified · axioms unavailable

```lean
lemma exp_eight_up : exp (8+7/100) ≤ 3400
```

- `two_lower` · line 3378 · unverified · axioms unavailable

```lean
lemma two_lower {s : ℝ} (hs : s ≤ 269/100) :
    exp (-s)/3400 ≤ exp (-(2^2*s))
```

- `base_tail` · line 3384 · unverified · axioms unavailable

```lean
lemma base_tail {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)))| ≤ 100*exp (-s)/10000
```

- `sharp_scale` · line 3409 · unverified · axioms unavailable

```lean
lemma sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100
```

- `sharp_tests` · line 3432 · unverified · axioms unavailable

```lean
lemma sharp_tests {s : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100) :
    -102/100 ≤ polyTest s (354/100) 1 ∧ 3900 ≤ polyTest s (354/100) 2 ∧
    polyTest s (365/100) 1 ≤ -174/100 ∧ polyTest s (365/100) 2 ≤ 4600
```

- `sharp_shift` · line 3446 · unverified · axioms unavailable

```lean
lemma sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    354/100 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 365/100
```

- `coeff_plain` · line 3477 · unverified · axioms unavailable

```lean
lemma coeff_plain (s w a r : ℝ) :
    coefficient s w a r = plain s w a r * exp (-(a^2*s))
```

- `abs_monomial` · line 3482 · unverified · axioms unavailable

```lean
lemma abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) (i j k l : ℕ) (hk : k+l ≤ 12) :
    -(3^i*4^j*a^12) ≤ s^i*w^j*a^k*r^l ∧ s^i*w^j*a^k*r^l ≤ 3^i*4^j*a^12
```

- `plain_bound` · line 3494 · unverified · axioms unavailable

```lean
lemma plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) : |plain s w a r| ≤ 20000*a^12
```

- `block_plain` · line 3533 · unverified · axioms unavailable

```lean
lemma block_plain (s q : ℝ) (j : ℕ) :
    blockCorrection s (q-5*s/2) j = plainBlock s q j * exp (-(((j:ℝ)+1)^2*s))
```

- `shifted_bound` · line 3537 · unverified · axioms unavailable

```lean
lemma shifted_bound {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) (i j : ℕ) :
    -((1/100)^i*(6/100)^j) ≤ (s-268/100)^i * (q-36/10)^j ∧
      (s-268/100)^i * (q-36/10)^j ≤ (1/100)^i*(6/100)^j
```

- `eval_block_0` · line 3546 · unverified · axioms unavailable

```lean
lemma eval_block_0 (s q : ℝ) :
    plainBlock s q 0 = (2)*s^2*q^2 +
    (-44/3)*s^3*q +
    (3001/120)*s^4 +
    (-14)*s*q^2 +
    (153/2)*s^2*q +
    (-2119/20)*s^3 +
    (35/2)*q^2 +
    (-205/2)*s*q +
    (1175/8)*s^2 +
    (2/3)*s^4*q +
    (-21/10)*s^5 +
    (20)*q +
    (-199/4)*s +
    (9/4) +
    (1/18)*s^6
```

- `bound_block_0` · line 3566 · unverified · axioms unavailable

```lean
lemma bound_block_0 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 0 ≤ 51/100
```

- `eval_block_1` · line 3573 · unverified · axioms unavailable

```lean
lemma eval_block_1 (s q : ℝ) :
    plainBlock s q 1 = (2048)*s^2*q^2 +
    (-57344/3)*s^3*q +
    (30336)*s^2*q +
    (675968/15)*s^4 +
    (-323136/5)*s^3 +
    (32680)*s^2 +
    (-3584)*s*q^2 +
    (-13280)*s*q +
    (-4696)*s +
    (1120)*q^2 +
    (1160)*q +
    (84) +
    (8192/3)*s^4*q +
    (-169984/15)*s^5 +
    (8192/9)*s^6
```

- `bound_block_1` · line 3593 · unverified · axioms unavailable

```lean
lemma bound_block_1 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 1 ≤ -2600
```

- `eval_block_2` · line 3600 · unverified · axioms unavailable

```lean
lemma eval_block_2 (s q : ℝ) :
    plainBlock s q 2 = (118098)*s^2*q^2 +
    (-1495908)*s^3*q +
    (2473497/2)*s^2*q +
    (195537483/40)*s^4 +
    (-78229719/20)*s^3 +
    (8690895/8)*s^2 +
    (-91854)*s*q^2 +
    (-557685/2)*s*q +
    (-347679/4)*s +
    (25515/2)*q^2 +
    (12960)*q +
    (3561/4) +
    (354294)*s^4*q +
    (-20608101/10)*s^5 +
    (531441/2)*s^6
```

- `bound_block_2` · line 3620 · unverified · axioms unavailable

```lean
lemma bound_block_2 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 2 ≤ 0
```

- `correction_tail` · line 3627 · unverified · axioms unavailable

```lean
lemma correction_tail {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    20000*((j:ℝ)+4)^14 * exp (-(((j:ℝ)+4)^2*s)) ≤ exp (-s)/1000 * (1/2)^j
```

- `tail_actual` · line 3656 · unverified · axioms unavailable

```lean
lemma tail_actual {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (j : ℕ) : |blockCorrection s (q-5*s/2) (j+3)| ≤ exp (-s)/1000*(1/2)^j
```

- `correction_neg` · line 3684 · unverified · axioms unavailable

```lean
theorem correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    nextCoeff (K^2) (shiftQ (K^2)-5*K^2/2) < 0
```

- `tau_pos` · line 3722 · unverified · axioms unavailable

```lean
lemma tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    0 < tau (K^2)
```

- `focus_rows` · line 3734 · unverified · axioms unavailable

```lean
lemma focus_rows (s : ℝ) : Tendsto Prod.fst (focus s) (atTop : Filter ℕ)
```

- `width_top` · line 3737 · unverified · axioms unavailable

```lean
lemma width_top : Tendsto width atTop atTop
```

- `focus_mem` · line 3743 · unverified · axioms unavailable

```lean
lemma focus_mem (s : ℝ) : ∀ᶠ p in focus s, p ∈ closeSet s
```

- `focus_zero` · line 3747 · unverified · axioms unavailable

```lean
lemma focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => residual (K^2) p.1 p.2) (focus (K^2)) (𝓝 0)
```

- `focus_limit` · line 3761 · unverified · axioms unavailable

```lean
lemma focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => normalized (K^2) p.1 p.2 - scaled (K^2) p.1 p.2)
      (focus (K^2)) (𝓝 (-tau (K^2)))
```

- `normalized_sign` · line 3782 · unverified · axioms unavailable

```lean
lemma normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    normalized (K^2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `close_estimate` · line 3788 · unverified · axioms unavailable

```lean
lemma close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n,h) ∈ closeSet (K^2) →
      (scaled (K^2) n h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `near_close` · line 3804 · unverified · axioms unavailable

```lean
lemma near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (he : Near (K^2) n h) : (n,h) ∈ closeSet (K^2)
```

- `timely` · line 3815 · unverified · axioms unavailable

```lean
lemma timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `grid_facts` · line 3841 · unverified · axioms unavailable

```lean
lemma grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) :
    h < previous (K^2) h ∧ 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 ∧
    residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h ∧
    grid (K^2) h ≤ scaled (K^2) (previous (K^2) h) h ∧
    scaled (K^2) (previous (K^2) h) h ≤ grid (K^2) h + 8 * remainder (K^2) h
```

- `previous_estimate` · line 3868 · unverified · axioms unavailable

```lean
lemma previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `rational_spacing` · line 3911 · unverified · axioms unavailable

```lean
lemma rational_spacing {s : ℝ} (hr : ¬ Irrational s) :
    ∃ d : ℝ, 0 < d ∧ ∀ n h : ℕ, 0 < residual s n h → d ≤ residual s n h
```

- `rational_grid` · line 3932 · unverified · axioms unavailable

```lean
lemma rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ¬ Irrational (K^2)) :
    Tendsto (grid (K^2)) atTop atTop
```

- `required_grid_gap` · line 3951 · unverified · axioms unavailable

```lean
theorem required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : ∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, tau (K^2)-ε ≤ grid (K^2) h
```

- `eventual_switches` · line 3965 · unverified · axioms unavailable

```lean
theorem eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) (hg : ∀ᶠ h : ℕ in atTop, tau (K^2)+ε < grid (K^2) h) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `all_large_columns` · line 3974 · unverified · axioms unavailable

```lean
lemma all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h < n →
      (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `eventually_unimodal` · line 3999 · unverified · axioms unavailable

```lean
theorem eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j < n →
      dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
      dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `between_rows` · line 4013 · unverified · axioms unavailable

```lean
theorem between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, guess (K^2) n ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `guess_step` · line 4037 · unverified · axioms unavailable

```lean
lemma guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) : guess (K^2) (n+1) ≤ guess (K^2) n + 1
```

- `guess_mono` · line 4056 · unverified · axioms unavailable

```lean
lemma guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (guess s)
```

- `exceptions` · line 4063 · unverified · axioms unavailable

```lean
theorem exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∃ H : ℕ, ∀ N : ℕ, (misses (K^2) N : ℝ) ≤ H + √(K^2*N+shiftQ (K^2))
```

- `density_one` · line 4093 · unverified · axioms unavailable

```lean
theorem density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N : ℝ)/N) atTop (𝓝 0)
```

- `fastB_cast` · line 4127 · unverified · axioms unavailable

```lean
lemma fastB_cast (n k : ℕ) : (fastB n k : ℝ) = B n k
```

- `double_diff` · line 4133 · unverified · axioms unavailable

```lean
lemma double_diff (n : ℕ) (k : ℤ) :
    (2*n+1:ℝ)*(2*n+2)*diff (B n) k =
      (4*(k:ℝ)^2-(2*n+2))*B (n+1) k
```

- `unit_cast` · line 4144 · unverified · axioms unavailable

```lean
lemma unit_cast (n a j : ℕ) :
    (unitTerm n (a+2) (j+1) : ℝ) = ((2*n+1:ℝ)*(2*n+2))*diff (B n) ((j+1:ℤ)*(a+2))
```

- `fastSum_eq` · line 4152 · unverified · axioms unavailable

```lean
lemma fastSum_eq (n L u : ℕ) :
    (fastSum n L u : ℝ) = ∑ j ∈ range u, (unitTerm n L (j+1) : ℝ)
```

- `strip_eq` · line 4158 · unverified · axioms unavailable

```lean
lemma strip_eq (n a : ℕ) :
    (strip n a : ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      (B n 0-B n 1-(W a (2*n) 1 : ℝ))
```

- `sign_exact` · line 4169 · unverified · axioms unavailable

```lean
lemma sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `exp_interval` · line 4181 · unverified · axioms unavailable

```lean
lemma exp_interval {x : ℝ} (hx : |x| ≤ 1) :
    let S
```

- `exp_close_bounds` · line 4195 · unverified · axioms unavailable

```lean
lemma exp_close_bounds {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    (31023325/10000 ≤ exp (3*s) ∧ exp (3*s) ≤ 31023328/10000) ∧
    (2047000000 ≤ exp (8*s) ∧ exp (8*s) ≤ 2048000000)
```

- `four_tail` · line 4228 · unverified · axioms unavailable

```lean
lemma four_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 4 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2 + f 3)| ≤ c * exp (-s)/2500000000
```

- `rel_exp` · line 4259 · unverified · axioms unavailable

```lean
lemma rel_exp {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    exp (-s)/3102.3328 ≤ exp (-(2^2*s)) ∧ exp (-(2^2*s)) ≤ exp (-s)/3102.3325 ∧
    exp (-s)/2048000000 ≤ exp (-(3^2*s)) ∧ exp (-(3^2*s)) ≤ exp (-s)/2047000000
```

- `base_tail3` · line 4267 · unverified · axioms unavailable

```lean
lemma base_tail3 {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)) + 9 * pol (3^2*s) * exp (-(3^2*s)))| ≤ 100*exp (-s)/2500000000
```

- `precise_scale` · line 4292 · unverified · axioms unavailable

```lean
lemma precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    sLo ≤ K^2 ∧ K^2 ≤ sHi
```

- `tight_tests` · line 4324 · unverified · axioms unavailable

```lean
lemma tight_tests {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    -1.37235 ≤ polyTest s qLo 1 ∧ 4257.33 ≤ polyTest s qLo 2 ∧ 355700 ≤ polyTest s qLo 3 ∧
    polyTest s qHi 1 ≤ -1.37264 ∧ polyTest s qHi 2 ≤ 4257.46 ∧ polyTest s qHi 3 ≤ 355800
```

- `test_tail3` · line 4340 · unverified · axioms unavailable

```lean
lemma test_tail3 {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)) + polyTest s q 3 * exp (-(3^2*s)))| ≤
      1000 * exp (-s)/2500000000
```

- `precise_shift` · line 4356 · unverified · axioms unavailable

```lean
theorem precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    qLo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ qHi
```

- `segment_spec` · line 4394 · unverified · axioms unavailable

```lean
lemma segment_spec (a j : ℕ) (hs : segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a+j) :
    verify h = true
```

- `checked_row` · line 4404 · unverified · axioms unavailable

```lean
lemma checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hv : verify h = true) :
    boundary (K^2) (shiftQ (K^2)) h = firstRow h ∧
    h+1 < firstRow h ∧
    dyckHeightCount (firstRow h) h < dyckHeightCount (firstRow h) (h+1) ∧
    dyckHeightCount (firstRow h-1) (h+1) ≤ dyckHeightCount (firstRow h-1) h
```

- `quartic_pos` · line 4436 · unverified · axioms unavailable

```lean
lemma quartic_pos {n : ℕ} {k : ℤ} (hk : 11*((n:ℝ)+2) ≤ 4*(k:ℝ)^2) :
    0 < quartic n k
```

- `descending_tail` · line 4447 · unverified · axioms unavailable

```lean
theorem descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n)
    (ht : 11*(n+2) ≤ 4*(h+2)^2) : dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `win_of_check` · line 4473 · unverified · axioms unavailable

```lean
lemma win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hv : verify h = true) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `tail_agrees` · line 4484 · unverified · axioms unavailable

```lean
lemma tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11*(n+2) ≤ 4*(h+2)^2) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `first_segment` · line 4494 · unverified · axioms unavailable

```lean
lemma first_segment : segment 1 64 = true
```

- `second_segment` · line 4496 · unverified · axioms unavailable

```lean
lemma second_segment : segment 65 36 = true
```

- `verified_prefix` · line 4498 · unverified · axioms unavailable

```lean
theorem verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : verify h = true
```

- `prefix_comparison` · line 4503 · unverified · axioms unavailable

```lean
theorem prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hu : n ≤ 3855) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `prefix_formula` · line 4512 · unverified · axioms unavailable

```lean
theorem prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3855) :
    0 ≤ K^2*n+shiftQ (K^2) ∧ (modalHeight n : ℤ) = guess (K^2) n
```

- `S_pos` · line 4548 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 4559 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 4580 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 4585 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 4590 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 4592 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 4596 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 4603 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 4612 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 4627 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `compute_fits` · line 4673 · unverified · axioms unavailable

```lean
lemma compute_fits {z b D T x e i j k : ℝ}
    {z' b' D' T' x' e' i' j' k' : Box}
    (hz : Fits z' z)
    (hb : Fits b' b)
    (hD : Fits D' D)
    (hT : Fits T' T)
    (hx : Fits x' x)
    (he : Fits e' e)
    (hi : Fits i' i)
    (hj : Fits j' j)
    (hk : Fits k' k)
    :
    let c
```

- `valid_three` · line 4761 · unverified · axioms unavailable

```lean
lemma valid_three : valid 10 ∧ valid 1000 ∧ valid 27000
```

- `bounds_three` · line 4764 · unverified · axioms unavailable

```lean
lemma bounds_three :
    (-14)*S ≤ 10*(headBox 10).lo ∧ 10*(headBox 10).hi ≤ -4*S ∧
    (-12)*S ≤ (headBox 1000).lo ∧ (headBox 1000).hi ≤ 12*S ∧
    (-400)*S ≤ (headBox 27000).lo ∧ (headBox 27000).hi ≤ 400*S
```

- `scale_fits` · line 4769 · unverified · axioms unavailable

```lean
lemma scale_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) : Fits scaleBox s
```

- `x_fits` · line 4773 · unverified · axioms unavailable

```lean
lemma x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3800) : Fits xBox x
```

- `w_fits` · line 4777 · unverified · axioms unavailable

```lean
lemma w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h t : ℕ) (ht : |residual (K^2) n h| ≤ t/10000) :
    Fits (wBox t) (((h:ℝ)+2)^2-K^2*width n)
```

- `rem_fits` · line 4790 · unverified · axioms unavailable

```lean
lemma rem_fits {y : ℝ} (hy : |y| ≤ 3) : Fits remBox y
```

- `err_fits` · line 4795 · unverified · axioms unavailable

```lean
lemma err_fits (a : ℕ) {e : ℝ} (he : -(3*(a:ℝ)^2)^4/20-1 ≤ e) (he' : e ≤ (3*(a:ℝ)^2)^2) :
    Fits (errBox a) e
```

- `mult_fits` · line 4800 · unverified · axioms unavailable

```lean
lemma mult_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    Fits (multBox a) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `valid.safe_at` · line 4819 · unverified · axioms unavailable

```lean
lemma valid.safe_at {t : ℕ} (hv : valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
    safe t a r
```

- `box_approx` · line 4839 · unverified · axioms unavailable

```lean
lemma box_approx {a r : ℕ} {sb wb xb : Box} (hsa : passes (boxes sb wb xb a r)) {s w x e : ℝ}
    (hs : Fits sb s) (hw : Fits wb w) (hx : Fits xb x)
    (he : Fits (errBox a) e) :
    ApproxBox (boxes sb wb xb a r).2.2 ((a:ℝ)^2*s) ((a:ℝ)^2*w+(r:ℝ)^2)
      (4*((a:ℝ)^2*s)*(r:ℝ)^2) (4*((a:ℝ)^2*w)*(r:ℝ)^2) x e
```

- `jet_bound` · line 4868 · unverified · axioms unavailable

```lean
lemma jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) :
    |exp c| ≤ 3
```

- `exp_jet` · line 4879 · unverified · axioms unavailable

```lean
lemma exp_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ exp p = 1 + p + p^2/2 + p^3*u/6
```

- `cosh_jet` · line 4902 · unverified · axioms unavailable

```lean
lemma cosh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ cosh p = 1 + p^2/2 + p^4/24 + p^6*u/720
```

- `sinh_jet` · line 4936 · unverified · axioms unavailable

```lean
lemma sinh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ sinh p = p + p^3/6 + p^5*u/120
```

- `expo_split` · line 4973 · unverified · axioms unavailable

```lean
lemma expo_split (x e z b d c : ℝ) (hc : c^2 = x*d) :
    let v
```

- `quart_split` · line 4983 · unverified · axioms unavailable

```lean
lemma quart_split (x z b D T c : ℝ) (hc : c^2 = x*(D+x*T)) :
    let P
```

- `mean_exp` · line 4992 · unverified · axioms unavailable

```lean
lemma mean_exp (z y u V W : ℝ) :
    (exp (-z+y+u)*(V+W)+exp (-z+y+(-u))*(V+(-W)))/2 =
    exp (-z)*exp y*(V*cosh u+W*sinh u)
```

- `cosh_expand` · line 4998 · unverified · axioms unavailable

```lean
lemma cosh_expand (x d D T B B1 i c : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (hi : cosh (c*B) = 1+(c*B)^2/2+(c*B)^4/24+(c*B)^6*i/720) :
    cosh (c*B) = 1+x*D/2+x^2*((T+d*B1*(B-1))/2+
      (d*d)*((B*B)*(B*B))/24*(1+x*d*(B*B)*i/30))
```

- `sinh_expand` · line 5007 · unverified · axioms unavailable

```lean
lemma sinh_expand (x d B j c : ℝ) (hc : c^2 = x*d)
    (hj : sinh (c*B) = c*B+(c*B)^3/6+(c*B)^5*j/120) :
    sinh (c*B) = c*B*(1+x*(d*(B*B)/6*(1+x*d*(B*B)*j/20)))
```

- `exp_expand` · line 5014 · unverified · axioms unavailable

```lean
lemma exp_expand (x A A0 A1 k : ℝ) (ha : A = A0+x*A1)
    (hk : exp (x*A) = 1+x*A+(x*A)^2/2+(x*A)^3*k/6) :
    exp (x*A) = 1+x*A0+x^2*(A1+(A*A)/2*(1+x*A*k/3))
```

- `inside_expand` · line 5020 · unverified · axioms unavailable

```lean
lemma inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (he : E = E0+x*E1) (ho : O = O0+x*O1) :
    let M
```

- `outer_expand` · line 5029 · unverified · axioms unavailable

```lean
lemma outer_expand (x A0 H P M N : ℝ) :
    (1+x*A0+x^2*H)*(P+x*(M+x*N)) =
    P+x*(M+A0*P)+x^2*(N+A0*(M+x*N)+H*(P+x*(M+x*N)))
```

- `localX_eq` · line 5035 · unverified · axioms unavailable

```lean
lemma localX_eq (z x b D : ℝ) :
    let P
```

- `sample_pair` · line 5046 · unverified · axioms unavailable

```lean
lemma sample_pair {bnd : Box} {z b D T x e c : ℝ}
    (h : ApproxBox bnd z b D T x e) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, Fits bnd R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `small_log` · line 5100 · unverified · axioms unavailable

```lean
lemma small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/6) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-2*v^7/5) ≤ (1-v)/(1+v)
```

- `seventh_tight` · line 5111 · unverified · axioms unavailable

```lean
lemma seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    k^8/20/m^7 + 2*(gap m k)^7/5 ≤ (k+1)^8/20/m^7
```

- `ratio_refined` · line 5119 · unverified · axioms unavailable

```lean
lemma ratio_refined (n k : ℕ) (hk : 6*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - (k:ℝ)^8/20/(width n)^7) ≤ ratio n k
```

- `ratio_pair` · line 5134 · unverified · axioms unavailable

```lean
lemma ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    exp (expo x (-U^4/20-1) p) ≤ ratio n k ∧ ratio n k ≤ exp (expo x (U^2) p)
```

- `Sharp.arg` · line 5174 · unverified · axioms unavailable

```lean
lemma Sharp.arg {s m L a r : ℝ} (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    5/2*a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ 3*a^2
```

- `quart_nonneg` · line 5198 · unverified · axioms unavailable

```lean
lemma quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ quart x p
```

- `ratio_weight` · line 5202 · unverified · axioms unavailable

```lean
lemma ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    (0 ≤ quart x p →
      sample x (-U^4/20-1) p ≤ kernel n k ∧ kernel n k ≤ sample x (U^2) p) ∧
    (quart x p ≤ 0 →
      sample x (U^2) p ≤ kernel n k ∧ kernel n k ≤ sample x (-U^4/20-1) p)
```

- `real_pair_sandwich` · line 5217 · unverified · axioms unavailable

```lean
lemma real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ}
    (h : Sharp s (width n) L) (hx : x = (width n)⁻¹)
    (ha : 1 ≤ a) (ha' : 36*(3*a^2) ≤ width n) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    let U
```

- `fit_sandwich` · line 5252 · unverified · axioms unavailable

```lean
lemma fit_sandwich {b : Box} {u v y : ℝ} (hu : Fits b u) (hv : Fits b v)
    (h : u ≤ y ∧ y ≤ v) : Fits b y
```

- `scaled_sample` · line 5259 · unverified · axioms unavailable

```lean
lemma scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : Box}
    (h : Sharp s m L) (hs : Fits sb s) (hw : Fits wb (L^2-s*m)) (hx : Fits xb m⁻¹)
    (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s))) (hsa : passes (boxes sb wb xb a r))
    {e : ℝ} (he : Fits (errBox a) e) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r))
```

- `paired_box` · line 5296 · unverified · axioms unavailable

```lean
lemma paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : Box}
    (h : Sharp s (width n) L) (hsc : Fits sb s) (hw : Fits wb (L^2-s*width n))
    (hx : Fits xb (width n)⁻¹) (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s)))
    (hsa : passes (boxes sb wb xb a r)) (ha : 36*(3*(a:ℝ)^2) ≤ width n) (hr : r < a)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r))
```

- `piece_fits` · line 5328 · unverified · axioms unavailable

```lean
lemma piece_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t)
    (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
    Fits (unitBox t (j+1) r) (piece s n h j r)
```

- `measured_eq` · line 5346 · unverified · axioms unavailable

```lean
lemma measured_eq (s : ℝ) (n h j : ℕ) :
    measured s n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), piece s n h j (u-v+(v-u))
```

- `head_fits` · line 5375 · unverified · axioms unavailable

```lean
lemma head_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t) :
    Fits (headBox t) (∑ j ∈ range 4, measured s n h j)
```

- `Sharp.weight` · line 5406 · unverified · axioms unavailable

```lean
lemma Sharp.weight {s m L a : ℝ} (h : Sharp s m L) : exp (-(a^2*s)) ≤ sharpWeight a
```

- `sharp_kernel_window` · line 5415 · unverified · axioms unavailable

```lean
lemma sharp_kernel_window {n k : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_pair_estimate` · line 5429 · unverified · axioms unavailable

```lean
lemma sharp_pair_estimate {n k l : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_block_estimate` · line 5450 · unverified · axioms unavailable

```lean
lemma sharp_block_estimate {n h j : ℕ} (hw : Sharp s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ sharpCost (j+1)/(width n)^2
```

- `sharpCost_eq` · line 5478 · unverified · axioms unavailable

```lean
lemma sharpCost_eq (a : ℝ) : sharpCost a = 6000000000*a^14*exp (-(5/2*a^2))
```

- `sharp_tail` · line 5482 · unverified · axioms unavailable

```lean
lemma sharp_tail (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+5) ≤ exp (-s)/1000 * (1/2)^j
```

- `measured_tail` · line 5513 · unverified · axioms unavailable

```lean
lemma measured_tail {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+4)| ≤ 1/1000*(1/2)^j
```

- `measured_sum` · line 5530 · unverified · axioms unavailable

```lean
lemma measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    HasSum (measured (K^2) n h) (adjustment (K^2) n h)
```

- `effective_tail` · line 5542 · unverified · axioms unavailable

```lean
lemma effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j| ≤ 1/500
```

- `slope_term_bound` · line 5557 · unverified · axioms unavailable

```lean
lemma slope_term_bound (hs : 8/3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
    |slopeTerm s a| ≤ 200*(a^10 * exp (-(a^2*s)))
```

- `slope_scale_bound` · line 5575 · unverified · axioms unavailable

```lean
lemma slope_scale_bound (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    8 ≤ slopeScale s ∧ slopeScale s ≤ 9
```

- `fit_bounds` · line 5597 · unverified · axioms unavailable

```lean
lemma fit_bounds {b : Box} {v : ℝ} {l u p : ℤ} (h : Fits b v) (hp : 0 < p)
    (hl : l*S ≤ p*b.lo) (hu : p*b.hi ≤ u*S) :
    l ≤ (p:ℝ)*v ∧ (p:ℝ)*v ≤ u
```

- `adjustment_bounds` · line 5611 · unverified · axioms unavailable

```lean
lemma adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    (|residual (K^2) n h| ≤ 0.001 →
      -1.41 ≤ adjustment (K^2) n h ∧ adjustment (K^2) n h ≤ -0.39) ∧
    (|residual (K^2) n h| ≤ 0.1 → |adjustment (K^2) n h| ≤ 13) ∧
    (|residual (K^2) n h| ≤ 2.7 → |adjustment (K^2) n h| ≤ 401)
```

- `switch_estimates` · line 5640 · unverified · axioms unavailable

```lean
lemma switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hb : SwitchRow (K^2) n h) :
    Sharp (K^2) (width n) (h+2) ∧ |residual (K^2) n h| ≤ 2.7
```

- `sign_arithmetic` · line 5661 · unverified · axioms unavailable

```lean
lemma sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
    (h₁ : |R| ≤ 0.001 → -1.41 ≤ V - C*(m*R) ∧ V - C*(m*R) ≤ -0.39)
    (h₂ : |R| ≤ 0.1 → |V - C*(m*R)| ≤ 13) (h₃ : |V - C*(m*R)| ≤ 401) :
    (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V)
```

- `observed_sign` · line 5691 · unverified · axioms unavailable

```lean
lemma observed_sign (s : ℝ) (n h : ℕ) : observed s n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `switch_signs` · line 5696 · unverified · axioms unavailable

```lean
theorem switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : SwitchRow (K^2) n h) :
    (scaled (K^2) n h ≤ 0.04 → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (0.18 ≤ scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `all_timely` · line 5707 · unverified · axioms unavailable

```lean
theorem all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 1 ≤ h) :
    let n
```

- `extra_certificate` · line 5723 · unverified · axioms unavailable

```lean
lemma extra_certificate : valid 54000 ∧ (-1100)*S ≤ (headBox 54000).lo ∧
    (headBox 54000).hi ≤ 1100*S
```

- `two_before` · line 5726 · unverified · axioms unavailable

```lean
lemma two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `column_bounds` · line 5763 · unverified · axioms unavailable

```lean
theorem column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `unimodal` · line 5779 · unverified · axioms unavailable

```lean
theorem unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
    (h₄ : dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `all_rows` · line 5789 · unverified · axioms unavailable

```lean
theorem all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hp : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n : ℤ) ∧ (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `rational_repeat` · line 5818 · unverified · axioms unavailable

```lean
lemma rational_repeat (hp : 0 < s) (hi : ¬ Irrational s) (n h N : ℕ) :
    ∃ i j : ℕ, N < i ∧ ((j:ℝ)+2)^2-s*i = ((h:ℝ)+2)^2-s*n
```

- `exact_residual` · line 5841 · unverified · axioms unavailable

```lean
lemma exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
    residual (K^2) n h ≤ 0
```

- `forced_prediction` · line 5865 · unverified · axioms unavailable

```lean
theorem forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n : ℕ) (hn : 1 ≤ n) : (modalHeight n:ℤ) = guess (K^2) n
```

- `law_iff_switches` · line 5882 · unverified · axioms unavailable

```lean
theorem law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `before_boundary` · line 5895 · unverified · axioms unavailable

```lean
lemma before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    h < previous (K^2) h ∧ previous (K^2) h + 1 = boundary (K^2) (shiftQ (K^2)) h
```

- `late_iff` · line 5904 · unverified · axioms unavailable

```lean
lemma late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    lateTest (K^2) h ↔ dyckHeightCount (previous (K^2) h) (h+1) ≤
      dyckHeightCount (previous (K^2) h) h
```

- `late_bounds` · line 5910 · unverified · axioms unavailable

```lean
theorem late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    (lateTest (K^2) h → 0.039 ≤ grid (K^2) h) ∧
    (0.18 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `law_iff_late` · line 5926 · unverified · axioms unavailable

```lean
theorem law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → lateTest (K^2) h
```

- `effective_reduction` · line 5945 · unverified · axioms unavailable

```lean
theorem effective_reduction {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `of_grid_bound` · line 5957 · unverified · axioms unavailable

```lean
theorem of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 100 < h → 0.18 ≤ grid (K^2) h) : Law
```

- `powers_ok` · line 5971 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 5982 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 5999 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 280, v^k/k.factorial)
```

- `ev_ok` · line 6014 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 6039 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 6044 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 6054 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 6078 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 6094 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 20).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 20).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 20).lo ∧
    (firstBoxes (testB betweenS rightQ) 20).hi < -(10^15)
```

- `far_terms` · line 6100 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+21)^10*exp (-(((j:ℝ)+21)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 6131 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 20 + ⟨-2,2⟩) v
```

- `base_eval` · line 6163 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 20 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 6185 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 20 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 6199 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 6206 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 6215 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 6219 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 6226 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 6231 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `clearRun_spec` · line 6328 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 6338 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 6363 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 6386 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 6394 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 6419 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 6435 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 6457 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 6465 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 6477 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 6510 · unverified · axioms unavailable

```lean
lemma covered : 18*10^99 < limit
```

- `certified_200` · line 6512 · unverified · axioms unavailable

```lean
theorem certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^200) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `unbounded_test` · line 6528 · unverified · axioms unavailable

```lean
theorem unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `tail13` · line 6581 · unverified · axioms unavailable

```lean
lemma tail13 (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+14) ≤ exp (-s)/(2*10^180) * (1/2)^j
```

- `measured13` · line 6612 · unverified · axioms unavailable

```lean
lemma measured13 {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+13)| ≤ 1/(2*10^180)*(1/2)^j
```

- `effective13` · line 6625 · unverified · axioms unavailable

```lean
lemma effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j| ≤ 1/10^180
```

- `audit_ok` · line 6640 · unverified · axioms unavailable

```lean
lemma audit_ok (a b : ℕ) (h : audit a b = true) (r : ℕ) (hr : r < b) :
    passes (boxes betweenS narrowW tinyX a r)
```

- `tested_ok` · line 6650 · unverified · axioms unavailable

```lean
lemma tested_ok (n : ℕ) (h : tested n = true) (j r : ℕ) (hj : j < n) (hr : r ≤ j) :
    passes (boxes betweenS narrowW tinyX (j+1) r)
```

- `sumB_ok` · line 6660 · unverified · axioms unavailable

```lean
lemma sumB_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j, j < n → Fits (f j) (g j)) : Fits (sumB f n) (∑ j ∈ range n, g j)
```

- `fine_power` · line 6668 · unverified · axioms unavailable

```lean
lemma fine_power (hs : Fits betweenS s) (hl : 2 ≤ s) (hu : s ≤ 3)
    {a : ℕ} (ha : 1 ≤ a) :
    Fits (powers (evBox betweenS) (a^2-1)) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `precise_piece` · line 6676 · unverified · axioms unavailable

```lean
lemma precise_piece {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true)
    (j r : ℕ) (hj : j < 13) (hr : r ≤ j) :
    Fits (fineUnit (j+1) r) (piece s n h j r)
```

- `double_eq` · line 6694 · unverified · axioms unavailable

```lean
lemma double_eq (f : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, f (u-v+(v-u))) =
    ∑ u ∈ range n, (f 0 + 2*∑ v ∈ range u, f (v+1))
```

- `total_fit` · line 6711 · unverified · axioms unavailable

```lean
lemma total_fit {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true) :
    Fits total (∑ j ∈ range 13, measured s n h j)
```

- `slope_fit` · line 6727 · unverified · axioms unavailable

```lean
lemma slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits slopeBox (-curvature (K^2))
```

- `close_input` · line 6737 · unverified · axioms unavailable

```lean
lemma close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) :
    let n
```

- `cutoff_fit` · line 6785 · unverified · axioms unavailable

```lean
lemma cutoff_fit (i : ℤ) : Fits (edge i) (cutoff i)
```

- `threshold_fit` · line 6789 · unverified · axioms unavailable

```lean
lemma threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18)
    (hv : tested 13 = true) (i : ℤ) :
    let n
```

- `sign_cut` · line 6813 · unverified · axioms unavailable

```lean
lemma sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) (hc : Certificate) :
    let n
```

- `edge_bounds` · line 6841 · unverified · axioms unavailable

```lean
lemma edge_bounds :
    cutoff 2 < 0.18 ∧ cutoff (-2) + 1/10^190 ≤ cutoff (-1) ∧
    0.10471295192345 < cutoff (-2) ∧ cutoff 2 < 0.10471295192346
```

- `sharp_late` · line 6846 · unverified · axioms unavailable

```lean
lemma sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hc : Certificate) :
    (lateTest (K^2) h → cutoff (-2) < grid (K^2) h) ∧
    (cutoff 2 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `with_cutoff` · line 6862 · unverified · axioms unavailable

```lean
lemma with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Certificate) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `width_cutoff` · line 6879 · unverified · axioms unavailable

```lean
lemma width_cutoff : cutoff 2 - cutoff (-2) = 4/10^160
```

- `tight_cert` · line 6885 · unverified · axioms unavailable

```lean
lemma tight_cert :
    tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo
```

- `exact_test` · line 6888 · unverified · axioms unavailable

```lean
theorem exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `sufficient_gap` · line 6893 · unverified · axioms unavailable

```lean
theorem sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 18*10^99 < h+2 → cutoff 2 ≤ grid (K^2) h) : Law
```

- `residual_small` · line 6910 · unverified · axioms unavailable

```lean
lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2
```

- `triangle` · line 6933 · unverified · axioms unavailable

```lean
lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2)
```

- `rational_cert` · line 6977 · unverified · axioms unavailable

```lean
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S
```

- `rational_est` · line 6981 · unverified · axioms unavailable

```lean
lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149
```

- `separated` · line 6995 · unverified · axioms unavailable

```lean
lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150)
```

- `isolated` · line 7027 · unverified · axioms unavailable

```lean
theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49)
```

- `irr_sep` · line 7038 · unverified · axioms unavailable

```lean
lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ
```

- `sparse_all` · line 7064 · unverified · axioms unavailable

```lean
theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D
```

- `miss_position` · line 7082 · unverified · axioms unavailable

```lean
lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h
```

- `sort_three` · line 7121 · unverified · axioms unavailable

```lean
lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `sparse_card` · line 7136 · unverified · axioms unavailable

```lean
lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1)
```

- `sparse_misses` · line 7155 · unverified · axioms unavailable

```lean
lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1)
```

- `sparse_estimate` · line 7192 · unverified · axioms unavailable

```lean
lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ)
```

- `uniform_exceptions` · line 7218 · unverified · axioms unavailable

```lean
theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49
```

- `negligible` · line 7224 · unverified · axioms unavailable

```lean
theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0)
```

- `record_exists` · line 7257 · unverified · axioms unavailable

```lean
lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1)
```

- `class_forced` · line 7279 · unverified · axioms unavailable

```lean
lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋
```

- `record_coprime` · line 7302 · unverified · axioms unavailable

```lean
lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs
```

- `unique_class` · line 7320 · unverified · axioms unavailable

```lean
lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)]
```

- `check_star` · line 7331 · unverified · axioms unavailable

```lean
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S
```

- `star_est` · line 7335 · unverified · axioms unavailable

```lean
lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200
```

- `record_large` · line 7349 · unverified · axioms unavailable

```lean
lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m
```

- `candidate_exists` · line 7379 · unverified · axioms unavailable

```lean
lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2)
```

- `record_criterion` · line 7413 · unverified · axioms unavailable

```lean
theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `record_opposite` · line 7431 · unverified · axioms unavailable

```lean
lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0
```

- `records_double` · line 7458 · unverified · axioms unavailable

```lean
theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k
```

- `determinant_ne` · line 7468 · unverified · axioms unavailable

```lean
lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0
```

- `candidate_span` · line 7486 · unverified · axioms unavailable

```lean
lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n
```

- `candidate_unique` · line 7507 · unverified · axioms unavailable

```lean
lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y
```

- `later_record` · line 7523 · unverified · axioms unavailable

```lean
lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n
```

- `finite_step` · line 7542 · unverified · axioms unavailable

```lean
theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite
```

- `sparse_criterion` · line 7557 · unverified · axioms unavailable

```lean
theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `rootClass_spec` · line 7574 · unverified · axioms unavailable

```lean
lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]
```

- `candidate_mod` · line 7599 · unverified · axioms unavailable

```lean
lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m
```

- `candidate_index` · line 7610 · unverified · axioms unavailable

```lean
lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n
```

- `final_criterion` · line 7631 · unverified · axioms unavailable

```lean
theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j
```

- `by_records` · line 7646 · unverified · axioms unavailable

```lean
theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `first_best` · line 7662 · unverified · axioms unavailable

```lean
lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n
```

- `best_step` · line 7677 · unverified · axioms unavailable

```lean
lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ)
```

- `best_convergent` · line 7743 · unverified · axioms unavailable

```lean
lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n
```

- `record_convergent` · line 7760 · unverified · axioms unavailable

```lean
theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m
```

- `convergent_criterion` · line 7773 · unverified · axioms unavailable

```lean
theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m
```

- `sufficient_nonsquare` · line 7784 · unverified · axioms unavailable

```lean
theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law
```

- `empirical_shift_fails` · line 7805 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

- `empirical_example` · line 7831 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

- `law_through_200` · line 7859 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 7867 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `telescope` · line 7891 · unverified · axioms unavailable

```lean
lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2)
```

- `cosineSum_value` · line 7903 · unverified · axioms unavailable

```lean
lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi)
```

- `cosineSum_skip` · line 7927 · unverified · axioms unavailable

```lean
lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2)
```

- `initial` · line 7939 · unverified · axioms unavailable

```lean
lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0
```

- `left_boundary` · line 7964 · unverified · axioms unavailable

```lean
lemma left_boundary (h t : ℕ) : kernel h t 0 = 0
```

- `right_boundary` · line 7966 · unverified · axioms unavailable

```lean
lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0
```

- `propagate` · line 7973 · unverified · axioms unavailable

```lean
lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2)
```

- `paths_left` · line 7993 · unverified · axioms unavailable

```lean
lemma paths_left (h t : ℕ) : paths h t 0 = 0
```

- `paths_right` · line 7994 · unverified · axioms unavailable

```lean
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0
```

- `kernel_eq` · line 7997 · unverified · axioms unavailable

```lean
lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ)
```

- `returns` · line 8013 · unverified · axioms unavailable

```lean
theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a
```

- `ends_mem` · line 8032 · unverified · axioms unavailable

```lean
lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x
```

- `edges_snoc` · line 8037 · unverified · axioms unavailable

```lean
lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val)
```

- `ends_succ` · line 8044 · unverified · axioms unavailable

```lean
lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card
```

- `ends_bound` · line 8080 · unverified · axioms unavailable

```lean
lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1
```

- `word_count` · line 8086 · unverified · axioms unavailable

```lean
lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x
```

- `travel` · line 8134 · unverified · axioms unavailable

```lean
lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val)
```

- `midpoint_bound` · line 8151 · unverified · axioms unavailable

```lean
lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n
```

- `resize_val` · line 8168 · unverified · axioms unavailable

```lean
lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val
```

- `move_end` · line 8171 · unverified · axioms unavailable

```lean
lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x
```

- `capped_card` · line 8176 · unverified · axioms unavailable

```lean
lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card
```

- `layer` · line 8201 · unverified · axioms unavailable

```lean
lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card
```

- `height_spectral` · line 8225 · unverified · axioms unavailable

```lean
theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1
```

- `spectralH1` · line 8235 · unverified · axioms unavailable

```lean
theorem spectralH1 : OMA.R_oeis_a259899_R1.H1
```

- `comparison` · line 8265 · unverified · axioms unavailable

```lean
lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2)
```

- `pass_iff` · line 8273 · unverified · axioms unavailable

```lean
lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v
```

- `h3_iff_law` · line 8293 · unverified · axioms unavailable

```lean
lemma h3_iff_law : H3 ↔ Law
```

- `exact_gap` · line 8304 · unverified · axioms unavailable

```lean
theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `prefix200` · line 8310 · unverified · axioms unavailable

```lean
theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋
```

- `left_always` · line 8318 · unverified · axioms unavailable

```lean
lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m
```

- `first_spec` · line 8356 · unverified · axioms unavailable

```lean
lemma first_spec {L : ℕ} (h : 3 ≤ L) : win L (first L)
```

- `first_le` · line 8363 · unverified · axioms unavailable

```lean
lemma first_le {L n : ℕ} (h : 3 ≤ L) : first L ≤ n ↔ win L n
```

- `as_ceil` · line 8370 · unverified · axioms unavailable

```lean
lemma as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
    boundary s (shiftQ s) (L-2) = ⌈x s L⌉₊
```

- `first_bounds` · line 8377 · unverified · axioms unavailable

```lean
lemma first_bounds {L : ℕ} (h : 3 ≤ L) :
    x (K^2) L - 1 ≤ first L ∧ (first L : ℝ) < x (K^2) L + 1
```

- `asymptotic_lower` · line 8392 · unverified · axioms unavailable

```lean
lemma asymptotic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, x (K^2) L - ε ≤ first L
```

- `h3_first` · line 8405 · unverified · axioms unavailable

```lean
theorem h3_first : H3 ↔ ∀ L : ℕ, 3 ≤ L → x (K^2) L ≤ first L
```

- `on_law` · line 8424 · unverified · axioms unavailable

```lean
lemma on_law (ht : H3) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ (first L:ℝ)-x (K^2) L ∧ (first L:ℝ)-x (K^2) L < 1
```

- `dilate_phase` · line 8438 · unverified · axioms unavailable

```lean
lemma dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ ∃ z : ℤ, 0 ≤ z-((D:ℝ)^2-1)*α ∧ z-((D:ℝ)^2-1)*α < δ
```

- `x_mul` · line 8460 · unverified · axioms unavailable

```lean
lemma x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
    x s (D*L) = x s L + ((z:ℝ) - delta s D z)*L^2
```

- `large` · line 8472 · unverified · axioms unavailable

```lean
lemma large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D*L
```

- `match_gain` · line 8478 · unverified · axioms unavailable

```lean
lemma match_gain (ht : H3) {L : ℕ} (hl : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, 1 ≤ D → ∀ z : ℤ,
      0 ≤ delta (K^2) D z → delta (K^2) D z < ε → gain D L = z*L^2
```

- `pair_repeat` · line 8497 · unverified · axioms unavailable

```lean
theorem pair_repeat (ht : H3) (L J N : ℕ) (hl : 3 ≤ L) (hj : 3 ≤ J) :
    ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧ ∃ z : ℤ, gain D L = z*L^2 ∧ gain D J = z*J^2
```

- `from_pairs` · line 8505 · unverified · axioms unavailable

```lean
theorem from_pairs (hp : Balanced) : H3
```

- `integer_criterion` · line 8536 · unverified · axioms unavailable

```lean
theorem integer_criterion : H3 ↔ Balanced
```

- `bad_sharp` · line 8558 · unverified · axioms unavailable

```lean
lemma bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < cutoff 2
```

- `bad_residual` · line 8592 · unverified · axioms unavailable

```lean
lemma bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < 0.105
```

- `area` · line 8597 · unverified · axioms unavailable

```lean
lemma area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h1 : j ≤ 3.52*i) (h2 : k ≤ 3.52*j)
    (hx : 0 < x ∧ i*x < 0.105) (hy : 0 < y ∧ j*y < 0.105)
    (hz : 0 < z ∧ k*z < 0.105) :
    |(k-j)*x + (j-i)*z - (k-i)*y| < 1
```

- `on_line` · line 8615 · unverified · axioms unavailable

```lean
lemma on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k : ℕ} (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hu : Bad (K^2) k)
    (hij : NearPair i j) (hjk : NearPair j k) :
    ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = 0
```

- `line_step` · line 8635 · unverified · axioms unavailable

```lean
lemma line_step {s a b : ℝ} {i j k : ℕ}
    (hi : R s i = a*i+b) (hj : R s j = a*j+b) (hij : i < j)
    (h : ((k:ℝ)-j)*R s i + (j-i:ℝ)*R s k - (k-i:ℝ)*R s j = 0) :
    R s k = a*k+b
```

- `unbounded_impossible` · line 8643 · unverified · axioms unavailable

```lean
lemma unbounded_impossible {s a b : ℝ}
    (h : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ R s m = a*m+b ∧ 0 < R s m ∧ (m:ℝ)*R s m < 0.105) :
    False
```

- `long_intervals` · line 8661 · unverified · axioms unavailable

```lean
theorem long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → 2*n ≤ 7*M → Local.Pass n (guess (K^2) n)
```

- `choose_scale` · line 8705 · unverified · axioms unavailable

```lean
lemma choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*e < 1) (h₂ : 100*(C:ℝ)^4*d*e < 1) :
    ∃ M : ℕ, N ≤ M ∧ 10*(C:ℝ)^2*d < (M:ℝ) ∧
      1 ≤ 10*(C:ℝ)^2*M*e ∧ 10*(C:ℝ)^2*M*e < 2
```

- `integer_separation` · line 8731 · unverified · axioms unavailable

```lean
lemma integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
    (h : |(d:ℝ)*(R s u - R s v)| < 0.2)
    (h' : |((v:ℝ)-u)*(d*s-p)| < 0.5) :
    (d:ℝ)*(R s u - R s v) = ((v:ℝ)-u)*(d*s-p)
```

- `rational_finite` · line 8752 · unverified · axioms unavailable

```lean
lemma rational_finite (hi : ¬ Irrational (K^2)) :
    ∀ᶠ n : ℕ in atTop, ¬ Bad (K^2) n
```

- `dense_irrational` · line 8761 · unverified · axioms unavailable

```lean
lemma dense_irrational {N C : ℕ} (h : Dense (K^2) N C) : Irrational (K^2)
```

- `scale_forbidden` · line 8767 · unverified · axioms unavailable

```lean
lemma scale_forbidden {C M u v d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (hu : Bad (K^2) u) (hv : Bad (K^2) v)
    (hu' : M ≤ u) (hv' : 2*u ≤ v) (hv'' : v ≤ 2*C^2*M)
    (ht : 10*(C:ℝ)^2*d < (M:ℝ))
    (hl : 1 ≤ 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p|)
    (hh : 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p| < 2) : False
```

- `no_small_approx` · line 8807 · unverified · axioms unavailable

```lean
lemma no_small_approx {N C d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (h : Dense (K^2) N C) (hd : 0 < d)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*|(d:ℝ)*K^2-p| < 1)
    (h₂ : 100*(C:ℝ)^4*d*|(d:ℝ)*K^2-p| < 1) : False
```

- `bounded_type` · line 8823 · unverified · axioms unavailable

```lean
theorem bounded_type {N C : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C) :
    BadlyApproximable (K^2)
```

- `multiplicative_gap` · line 8847 · unverified · axioms unavailable

```lean
theorem multiplicative_gap {N C i j : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C)
    (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hij : i < j)
    (hi' : 2*C^2*(N+1) ≤ i) : 9*i < 100*C^4*(j-i)
```

- `gap_alternative` · line 8873 · unverified · axioms unavailable

```lean
theorem gap_alternative (C : ℕ) (hc : 1 ≤ C) :
    (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → n ≤ C*M → Local.Pass n (guess (K^2) n)) ∨
    (BadlyApproximable (K^2) ∧ ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j →
      Bad (K^2) i → Bad (K^2) j → 9*i < 100*C^4*(j-i))
```

- `small_check` · line 8906 · unverified · axioms unavailable

```lean
lemma small_check : ∀ h ∈ Icc 1 100, guard h
```

- `slope_bounds` · line 8908 · unverified · axioms unavailable

```lean
lemma slope_bounds :
    0 < cutoff (-2) ∧ cutoff (-2) < cutoff 3 ∧ cutoff 3 < 0.105 ∧
      cutoff 3 = cutoff 2 + 1/10^160 ∧ cutoff 3 - cutoff (-2) = 5/10^160
```

- `small_residual` · line 8916 · unverified · axioms unavailable

```lean
lemma small_residual {h n : ℕ} (hh : 1 ≤ h) (hu : h ≤ 100)
    (hn : n = previous (K^2) h) : 0.105 < ((n:ℝ)+3)*residual (K^2) n h
```

- `previous_grid` · line 8934 · unverified · axioms unavailable

```lean
lemma previous_grid {n h : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) :
    grid (K^2) h ≤ ((n:ℝ)+3)*residual (K^2) n h ∧
    (n:ℝ)*residual (K^2) n h ≤ grid (K^2) h
```

- `lower_aux` · line 8949 · unverified · axioms unavailable

```lean
lemma lower_aux {n h : ℕ} (hh : 1 ≤ h)
    (hl : n = previous (K^2) h)
    (hw : h < n → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n h
```

- `lower_residual` · line 8966 · unverified · axioms unavailable

```lean
lemma lower_residual {n : ℕ} (hn : 1 ≤ n) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n (modalHeight n)
```

- `upper_residual` · line 8986 · unverified · axioms unavailable

```lean
lemma upper_residual {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+3)*Gaps.R (K^2) n ≤ cutoff 3
```

- `bracket` · line 9016 · unverified · axioms unavailable

```lean
theorem bracket {n : ℕ} (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ refined (K^2) (cutoff 3) n
```

- `exact_prediction` · line 9038 · unverified · axioms unavailable

```lean
theorem exact_prediction :
    H3 ↔ ∀ n : ℕ, 1 ≤ n → (modalHeight n:ℤ) = guess (K^2) n
```

- `prediction_mono` · line 9053 · unverified · axioms unavailable

```lean
lemma prediction_mono {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    guess (K^2) n ≤ refined (K^2) c n
```

- `necessary` · line 9060 · unverified · axioms unavailable

```lean
theorem necessary (ht : H3) (n : ℕ) (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n = guess (K^2) n
```

- `sufficient` · line 9065 · unverified · axioms unavailable

```lean
theorem sufficient (ht : ∀ n : ℕ, 1 ≤ n → refined (K^2) (cutoff 3) n = guess (K^2) n) : H3
```

- `uniform_envelope` · line 9071 · unverified · axioms unavailable

```lean
theorem uniform_envelope :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      0 < q ∧ 0.10471295192345 < c ∧ c < 0.10471295192346 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+c/((n:ℝ)+3))-1⌋ ≤ (m:ℤ) ∧
        (m:ℤ) ≤ ⌊√(K^2*n+q+(c+5/10^160)/((n:ℝ)+3))-1⌋ ∧
        Local.Left n m ∧ Local.Right n m
```

- `S_pos` · line 9100 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 9111 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 9132 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 9137 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 9142 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 9144 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 9148 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 9155 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 9164 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 9179 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `powers_ok` · line 9204 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 9215 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 9233 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 900, v^k/k.factorial)
```

- `ev_ok` · line 9248 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 9272 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 9277 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 9287 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 9311 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 9339 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 43).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 43).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 43).lo ∧
    (firstBoxes (testB betweenS rightQ) 43).hi < -(10^15)
```

- `far_terms` · line 9346 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+44)^10*exp (-(((j:ℝ)+44)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 9377 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 44 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 43 + ⟨-2,2⟩) v
```

- `base_eval` · line 9409 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 43 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 9431 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 43 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 9445 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 9452 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 9461 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 9465 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 9472 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 9477 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `clearRun_spec` · line 9597 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 9607 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 9633 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 9656 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 9664 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 9689 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 9705 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 9734 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 9739 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `band0` · line 9747 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 160
```

- `band160` · line 9750 · unverified · axioms unavailable

```lean
lemma band160 : Block 160 320
```

- `band320` · line 9753 · unverified · axioms unavailable

```lean
lemma band320 : Block 320 480
```

- `band480` · line 9756 · unverified · axioms unavailable

```lean
lemma band480 : Block 480 640
```

- `band640` · line 9759 · unverified · axioms unavailable

```lean
lemma band640 : Block 640 800
```

- `band800` · line 9762 · unverified · axioms unavailable

```lean
lemma band800 : Block 800 960
```

- `band960` · line 9765 · unverified · axioms unavailable

```lean
lemma band960 : Block 960 1120
```

- `band1120` · line 9768 · unverified · axioms unavailable

```lean
lemma band1120 : Block 1120 1280
```

- `band1280` · line 9771 · unverified · axioms unavailable

```lean
lemma band1280 : Block 1280 1440
```

- `band1440` · line 9774 · unverified · axioms unavailable

```lean
lemma band1440 : Block 1440 1600
```

- `band1600` · line 9777 · unverified · axioms unavailable

```lean
lemma band1600 : Block 1600 1760
```

- `band1760` · line 9780 · unverified · axioms unavailable

```lean
lemma band1760 : Block 1760 1921
```

- `covered` · line 9784 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `grid_prefix` · line 9799 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 9807 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 9819 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 9851 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `through_1000` · line 9878 · unverified · axioms unavailable

```lean
theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `integer_test` · line 9889 · unverified · axioms unavailable

```lean
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^499 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `exp_pair` · line 9936 · unverified · axioms unavailable

```lean
lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k
```

- `lower_lim` · line 9953 · unverified · axioms unavailable

```lean
lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x)))
```

- `upper_lim` · line 9956 · unverified · axioms unavailable

```lean
lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x)))
```

- `error_lim` · line 9960 · unverified · axioms unavailable

```lean
lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0)
```

- `bmono` · line 9965 · unverified · axioms unavailable

```lean
lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n
```

- `cmono` · line 9973 · unverified · axioms unavailable

```lean
lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n
```

- `bcont` · line 9983 · unverified · axioms unavailable

```lean
lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n)
```

- `ccont` · line 9989 · unverified · axioms unavailable

```lean
lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n)
```

- `bfull` · line 9996 · unverified · axioms unavailable

```lean
lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1)
```

- `cfull` · line 10007 · unverified · axioms unavailable

```lean
lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1)
```

- `bsum` · line 10021 · unverified · axioms unavailable

```lean
lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x)
```

- `csum` · line 10027 · unverified · axioms unavailable

```lean
lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v)
```

- `tail_est` · line 10036 · unverified · axioms unavailable

```lean
lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n
```

- `best` · line 10057 · unverified · axioms unavailable

```lean
lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `cest` · line 10077 · unverified · axioms unavailable

```lean
lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `base_sign` · line 10085 · unverified · axioms unavailable

```lean
lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x)
```

- `cast_test` · line 10123 · unverified · axioms unavailable

```lean
lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k
```

- `Test.correct` · line 10141 · unverified · axioms unavailable

```lean
lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v
```

- `b_limit` · line 10173 · unverified · axioms unavailable

```lean
lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m))
```

- `c_limit` · line 10181 · unverified · axioms unavailable

```lean
lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m))
```

- `exp_stage` · line 10189 · unverified · axioms unavailable

```lean
lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k
```

- `base_stage` · line 10206 · unverified · axioms unavailable

```lean
lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m
```

- `nearby_rat` · line 10216 · unverified · axioms unavailable

```lean
lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u)
```

- `open_shift` · line 10229 · unverified · axioms unavailable

```lean
lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0
```

- `shift_stage` · line 10242 · unverified · axioms unavailable

```lean
lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0
```

- `arbitrary_precision` · line 10256 · unverified · axioms unavailable

```lean
theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε
```

- `cutQ_real` · line 10312 · unverified · axioms unavailable

```lean
lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i
```

- `from_residual` · line 10317 · unverified · axioms unavailable

```lean
lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h
```

- `grid_cross` · line 10336 · unverified · axioms unavailable

```lean
lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c
```

- `transfer_upper` · line 10341 · unverified · axioms unavailable

```lean
lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t
```

- `excludes` · line 10351 · unverified · axioms unavailable

```lean
lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3
```

- `perturb` · line 10378 · unverified · axioms unavailable

```lean
lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t
```

- `rational_bounds` · line 10392 · unverified · axioms unavailable

```lean
lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i
```

- `height_min` · line 10416 · unverified · axioms unavailable

```lean
lemma height_min {h : ℕ} (hh : 18*10^499 < h+2) : 18*10^99 < h+2
```

- `enough` · line 10419 · unverified · axioms unavailable

```lean
lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^499 < h+2) : lateTest (K^2) h
```

- `exact_certificate` · line 10444 · unverified · axioms unavailable

```lean
theorem exact_certificate : H3 ↔ NoCounter
```

- `low_cast` · line 10469 · unverified · axioms unavailable

```lean
lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2
```

- `high_cast` · line 10470 · unverified · axioms unavailable

```lean
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2
```

- `chord_cast` · line 10471 · unverified · axioms unavailable

```lean
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ)
```

- `square_between` · line 10476 · unverified · axioms unavailable

```lean
lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2
```

- `low_eq` · line 10486 · unverified · axioms unavailable

```lean
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n
```

- `high_gt` · line 10491 · unverified · axioms unavailable

```lean
lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ)
```

- `low_test` · line 10499 · unverified · axioms unavailable

```lean
lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2)
```

- `low_error` · line 10508 · unverified · axioms unavailable

```lean
lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105
```

- `replicate` · line 10516 · unverified · axioms unavailable

```lean
lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2
```

- `strict_chords` · line 10550 · unverified · axioms unavailable

```lean
theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ)
```

- `high_near` · line 10563 · unverified · axioms unavailable

```lean
lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10
```

- `anchored_gt` · line 10585 · unverified · axioms unavailable

```lean
lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ)
```

- `anchored_lt` · line 10590 · unverified · axioms unavailable

```lean
lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x
```

- `anchor_criterion` · line 10608 · unverified · axioms unavailable

```lean
theorem anchor_criterion : H3 ↔ Anchor
```

- `bounded_pairs` · line 10616 · unverified · axioms unavailable

```lean
lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N
```

- `no_minimum` · line 10646 · unverified · axioms unavailable

```lean
theorem no_minimum : H3 ↔ Improve
```

- `triples` · line 10704 · unverified · axioms unavailable

```lean
theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p
```

- `largeD` · line 10709 · unverified · axioms unavailable

```lean
lemma largeD : (100:ℝ) ≤ D
```

- `largeH` · line 10710 · unverified · axioms unavailable

```lean
lemma largeH : (100:ℝ)*D ≤ H
```

- `dpos` · line 10711 · unverified · axioms unavailable

```lean
lemma dpos : (0:ℝ) < D
```

- `hpos` · line 10712 · unverified · axioms unavailable

```lean
lemma hpos : (0:ℝ) < H
```

- `use_box` · line 10714 · unverified · axioms unavailable

```lean
lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100
```

- `approx` · line 10725 · unverified · axioms unavailable

```lean
lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51
```

- `z_bound` · line 10742 · unverified · axioms unavailable

```lean
lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3
```

- `integral` · line 10763 · unverified · axioms unavailable

```lean
lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0
```

- `exclude` · line 10792 · unverified · axioms unavailable

```lean
lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False
```

- `two_terms` · line 10804 · unverified · axioms unavailable

```lean
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1
```

- `spacing` · line 10828 · unverified · axioms unavailable

```lean
lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J
```

- `close_of_bad` · line 10848 · unverified · axioms unavailable

```lean
lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1)
```

- `distinct_heights` · line 10882 · unverified · axioms unavailable

```lean
theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^125 < modalHeight m
```

- `good` · line 10913 · unverified · axioms unavailable

```lean
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(S:ℤ) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < S
```

- `bound` · line 10921 · unverified · axioms unavailable

```lean
lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 1
```

- `lower_bound` · line 10933 · unverified · axioms unavailable

```lean
lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.4 < (T:ℝ)*|K^2*d-z|
```

- `small` · line 10953 · unverified · axioms unavailable

```lean
lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105
```

- `separation` · line 10962 · unverified · axioms unavailable

```lean
theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^1000 < j
```

- `strict_short` · line 10973 · unverified · axioms unavailable

```lean
theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^1000) :
    K^2 < (chord i j : ℝ)
```

- `joint_return` · line 11002 · unverified · axioms unavailable

```lean
lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
```

- `joint_tiny` · line 11034 · unverified · axioms unavailable

```lean
lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ
```

- `steps` · line 11053 · unverified · axioms unavailable

```lean
lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r
```

- `forward` · line 11066 · unverified · axioms unavailable

```lean
lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1
```

- `joint_phase` · line 11080 · unverified · axioms unavailable

```lean
lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε
```

- `translate` · line 11133 · unverified · axioms unavailable

```lean
lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r
```

- `min_error` · line 11168 · unverified · axioms unavailable

```lean
lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `letters` · line 11182 · unverified · axioms unavailable

```lean
lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L
```

- `of_formula` · line 11194 · unverified · axioms unavailable

```lean
theorem of_formula (h : H3) : Recurrent
```

- `affine` · line 11232 · unverified · axioms unavailable

```lean
lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b
```

- `near_top` · line 11261 · unverified · axioms unavailable

```lean
lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε
```

- `flat` · line 11270 · unverified · axioms unavailable

```lean
lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε
```

- `of_recurrent` · line 11289 · unverified · axioms unavailable

```lean
theorem of_recurrent (h : Recurrent) : H3
```

- `recurrence_criterion` · line 11323 · unverified · axioms unavailable

```lean
theorem recurrence_criterion : H3 ↔ Recurrent
```

- `twice_criterion` · line 11328 · unverified · axioms unavailable

```lean
theorem twice_criterion : H3 ↔ Twice
```

- `fixed` · line 11361 · unverified · axioms unavailable

```lean
lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a
```

- `whole` · line 11365 · unverified · axioms unavailable

```lean
lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n
```

- `neg` · line 11371 · unverified · axioms unavailable

```lean
lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b)
```

- `div` · line 11376 · unverified · axioms unavailable

```lean
lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n)
```

- `add` · line 11385 · unverified · axioms unavailable

```lean
lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d)
```

- `sub` · line 11397 · unverified · axioms unavailable

```lean
lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d)
```

- `mul` · line 11400 · unverified · axioms unavailable

```lean
lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d)
```

- `eval_grade` · line 11433 · unverified · axioms unavailable

```lean
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v
```

- `origin` · line 11473 · unverified · axioms unavailable

```lean
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T)
```

- `accurate_pair` · line 11483 · unverified · axioms unavailable

```lean
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `base_bound` · line 11554 · unverified · axioms unavailable

```lean
lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a
```

- `assemble` · line 11556 · unverified · axioms unavailable

```lean
lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114)
```

- `inputs` · line 11578 · unverified · axioms unavailable

```lean
lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114)
```

- `sample_error` · line 11658 · unverified · axioms unavailable

```lean
lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a
```

- `pair_error` · line 11703 · unverified · axioms unavailable

```lean
lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a
```

- `State.near` · line 11745 · unverified · axioms unavailable

```lean
lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹
```

- `State.piece_bound` · line 11751 · unverified · axioms unavailable

```lean
lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1)
```

- `small_block` · line 11766 · unverified · axioms unavailable

```lean
lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1)
```

- `compare_block` · line 11793 · unverified · axioms unavailable

```lean
lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1)
```

- `cost` · line 11837 · unverified · axioms unavailable

```lean
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2
```

- `decay` · line 11840 · unverified · axioms unavailable

```lean
lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1)
```

- `compare` · line 11872 · unverified · axioms unavailable

```lean
lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2
```

- `state_of_small` · line 11904 · unverified · axioms unavailable

```lean
lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h
```

- `down_scaled` · line 11937 · unverified · axioms unavailable

```lean
lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105
```

- `up_scaled` · line 11946 · unverified · axioms unavailable

```lean
lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n
```

- `big` · line 11966 · unverified · axioms unavailable

```lean
lemma big : 10^7 < C
```

- `cpos` · line 11967 · unverified · axioms unavailable

```lean
lemma cpos : 0 < C
```

- `frac_pos` · line 11968 · unverified · axioms unavailable

```lean
lemma frac_pos (n : ℕ) : 0 < C/width n
```

- `small_frac` · line 11973 · unverified · axioms unavailable

```lean
lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n
```

- `down_eq` · line 11979 · unverified · axioms unavailable

```lean
lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1)
```

- `spread` · line 11989 · unverified · axioms unavailable

```lean
lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j
```

- `overlap` · line 12000 · unverified · axioms unavailable

```lean
lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j
```

- `common` · line 12031 · unverified · axioms unavailable

```lean
theorem common : ∃ c : ℝ, Common (K^2) c
```

- `violated` · line 12061 · unverified · axioms unavailable

```lean
lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j
```

- `up_eq` · line 12071 · unverified · axioms unavailable

```lean
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s
```

- `nonlocal` · line 12074 · unverified · axioms unavailable

```lean
lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i
```

- `directed` · line 12097 · unverified · axioms unavailable

```lean
lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j
```

- `backwards` · line 12120 · unverified · axioms unavailable

```lean
theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^1000) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j
```

- `near_height` · line 12137 · unverified · axioms unavailable

```lean
lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J
```

- `distant` · line 12152 · unverified · axioms unavailable

```lean
lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j
```

- `onset` · line 12178 · unverified · axioms unavailable

```lean
lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i
```

- `fraction_bound` · line 12195 · unverified · axioms unavailable

```lean
lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a)
```

- `small_error` · line 12211 · unverified · axioms unavailable

```lean
lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j)
```

- `denominator` · line 12237 · unverified · axioms unavailable

```lean
lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i
```

- `must_converge` · line 12245 · unverified · axioms unavailable

```lean
theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t
```

### [`Common.lean`](lean/unverified/Common.lean)

**unverified (not standalone, imports `Screen.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Screen'

- `big` · line 8 · unverified · axioms unavailable

```lean
lemma big : 10^7 < C
```

- `cpos` · line 9 · unverified · axioms unavailable

```lean
lemma cpos : 0 < C
```

- `frac_pos` · line 10 · unverified · axioms unavailable

```lean
lemma frac_pos (n : ℕ) : 0 < C/width n
```

- `small_frac` · line 15 · unverified · axioms unavailable

```lean
lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n
```

- `down_eq` · line 21 · unverified · axioms unavailable

```lean
lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1)
```

- `spread` · line 31 · unverified · axioms unavailable

```lean
lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j
```

- `overlap` · line 42 · unverified · axioms unavailable

```lean
lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j
```

- `common` · line 73 · unverified · axioms unavailable

```lean
theorem common : ∃ c : ℝ, Common (K^2) c
```

### [`Counter.lean`](lean/unverified/Counter.lean)

**unverified (not standalone, imports `Boxes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Boxes'

- `cutQ_real` · line 22 · unverified · axioms unavailable

```lean
lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i
```

- `from_residual` · line 27 · unverified · axioms unavailable

```lean
lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h
```

- `grid_cross` · line 46 · unverified · axioms unavailable

```lean
lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c
```

- `transfer_upper` · line 51 · unverified · axioms unavailable

```lean
lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t
```

- `excludes` · line 61 · unverified · axioms unavailable

```lean
lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3
```

- `perturb` · line 88 · unverified · axioms unavailable

```lean
lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t
```

- `rational_bounds` · line 102 · unverified · axioms unavailable

```lean
lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i
```

- `height_min` · line 125 · unverified · axioms unavailable

```lean
lemma height_min {h : ℕ} (hh : 18*10^499 < h+2) : 18*10^99 < h+2
```

- `enough` · line 128 · unverified · axioms unavailable

```lean
lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^499 < h+2) : lateTest (K^2) h
```

- `exact_certificate` · line 153 · unverified · axioms unavailable

```lean
theorem exact_certificate : H3 ↔ NoCounter
```

### [`Cross.lean`](lean/unverified/Cross.lean)

**unverified (not standalone, imports `ThirdD.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ThirdD'

- `first_pos` · line 9 · unverified · axioms unavailable

```lean
lemma first_pos {J : ℕ} (h : 3 ≤ J) : 2 ≤ first J
```

- `win_mode` · line 13 · unverified · axioms unavailable

```lean
lemma win_mode {J : ℕ} (h : 3 ≤ J) :
    J ≤ modalHeight (first J)+1 ∧ modalHeight (first J-1)+2 ≤ J
```

- `ends` · line 39 · unverified · axioms unavailable

```lean
lemma ends {s : ℝ} (hs : 0 < s) {J : ℕ} (h : 3 ≤ J) :
    s*r s J ≤ downR s (first J) ∧ up s (first J-1) ≤ s*(r s J+1)
```

- `forward_order` · line 59 · unverified · axioms unavailable

```lean
lemma forward_order {L J : ℕ} (hl : 3 ≤ L) (hj : 3 ≤ J) (he : r (K^2) J+1 ≤ r (K^2) L) :
    10^2048 ≤ L ∧ L+Dual.D < J
```

### [`Curved.lean`](lean/unverified/Curved.lean)

**unverified (not standalone, imports `SwitchErr.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SwitchErr'

- `convex` · line 5 · unverified · axioms unavailable

```lean
lemma convex {A B D x y z c e : ℝ} (ha : 0 < A) (hb : A < B) (hd : B < D)
    (hx : c-e ≤ A*x) (hy : B*y ≤ c+e) (hz : c-e ≤ D*z)
    (he : (D-A)*y = (D-B)*x+(B-A)*z) :
    (c-e)*((B-A)*(D-B)) ≤ 2*e*(A*D)
```

- `huge_pos` · line 21 · unverified · axioms unavailable

```lean
lemma huge_pos : 0 < huge
```

- `strong` · line 23 · unverified · axioms unavailable

```lean
lemma strong {L d : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) :
    eps L < 0.01 ∧ 18*eps L*(L+d)^2 < 0.07*d^2
```

- `curved` · line 41 · unverified · axioms unavailable

```lean
lemma curved {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ (L+d)^2*x) (hy : (L+2*d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+3*d)^2*z) :
    d*(4*y-3*x-z) - 2*(L+d)*(z-2*y+x) ≠ 0
```

### [`DB.lean`](lean/unverified/DB.lean)

**unverified (not standalone, imports `DG.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DG'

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

### [`DBT.lean`](lean/unverified/DBT.lean)

**unverified (not standalone, imports `DGT.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DGT'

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
lemma band7800 : Block 7800 8023
```

- `cover_end` · line 91 · unverified · axioms unavailable

```lean
lemma cover_end : (limit-1)^2 < start 8023
```

### [`DBlocks.lean`](lean/unverified/DBlocks.lean)

**unverified (not standalone, imports `DPair.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DPair'

- `State.near` · line 8 · unverified · axioms unavailable

```lean
lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹
```

- `State.piece_bound` · line 14 · unverified · axioms unavailable

```lean
lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1)
```

- `small_block` · line 29 · unverified · axioms unavailable

```lean
lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1)
```

- `compare_block` · line 56 · unverified · axioms unavailable

```lean
lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1)
```

### [`DBoxes.lean`](lean/unverified/DBoxes.lean)

**unverified (not standalone, imports `DRational.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DRational'

- `cast_test` · line 20 · unverified · axioms unavailable

```lean
lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k
```

- `Test.correct` · line 38 · unverified · axioms unavailable

```lean
lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v
```

- `b_limit` · line 70 · unverified · axioms unavailable

```lean
lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m))
```

- `c_limit` · line 78 · unverified · axioms unavailable

```lean
lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m))
```

- `exp_stage` · line 86 · unverified · axioms unavailable

```lean
lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k
```

- `base_stage` · line 103 · unverified · axioms unavailable

```lean
lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m
```

- `nearby_rat` · line 113 · unverified · axioms unavailable

```lean
lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u)
```

- `open_shift` · line 126 · unverified · axioms unavailable

```lean
lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0
```

- `shift_stage` · line 139 · unverified · axioms unavailable

```lean
lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0
```

- `arbitrary_precision` · line 153 · unverified · axioms unavailable

```lean
theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε
```

### [`DChords.lean`](lean/unverified/DChords.lean)

**unverified (not standalone, imports `DCounter.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DCounter'

- `low_cast` · line 10 · unverified · axioms unavailable

```lean
lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2
```

- `high_cast` · line 11 · unverified · axioms unavailable

```lean
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2
```

- `chord_cast` · line 12 · unverified · axioms unavailable

```lean
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ)
```

- `square_between` · line 17 · unverified · axioms unavailable

```lean
lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2
```

- `low_eq` · line 27 · unverified · axioms unavailable

```lean
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n
```

- `high_gt` · line 32 · unverified · axioms unavailable

```lean
lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ)
```

- `low_test` · line 40 · unverified · axioms unavailable

```lean
lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2)
```

- `low_error` · line 49 · unverified · axioms unavailable

```lean
lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105
```

- `replicate` · line 57 · unverified · axioms unavailable

```lean
lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2
```

- `strict_chords` · line 91 · unverified · axioms unavailable

```lean
theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ)
```

- `high_near` · line 104 · unverified · axioms unavailable

```lean
lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10
```

- `anchored_gt` · line 126 · unverified · axioms unavailable

```lean
lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ)
```

- `anchored_lt` · line 131 · unverified · axioms unavailable

```lean
lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x
```

- `anchor_criterion` · line 149 · unverified · axioms unavailable

```lean
theorem anchor_criterion : H3 ↔ Anchor
```

- `bounded_pairs` · line 157 · unverified · axioms unavailable

```lean
lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N
```

- `no_minimum` · line 187 · unverified · axioms unavailable

```lean
theorem no_minimum : H3 ↔ Improve
```

### [`DCommon.lean`](lean/unverified/DCommon.lean)

**unverified (not standalone, imports `DScreen.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DScreen'

- `big` · line 8 · unverified · axioms unavailable

```lean
lemma big : 10^7 < C
```

- `cpos` · line 9 · unverified · axioms unavailable

```lean
lemma cpos : 0 < C
```

- `frac_pos` · line 10 · unverified · axioms unavailable

```lean
lemma frac_pos (n : ℕ) : 0 < C/width n
```

- `small_frac` · line 15 · unverified · axioms unavailable

```lean
lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n
```

- `down_eq` · line 21 · unverified · axioms unavailable

```lean
lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1)
```

- `spread` · line 31 · unverified · axioms unavailable

```lean
lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j
```

- `overlap` · line 42 · unverified · axioms unavailable

```lean
lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j
```

- `common` · line 73 · unverified · axioms unavailable

```lean
theorem common : ∃ c : ℝ, Common (K^2) c
```

### [`DCounter.lean`](lean/unverified/DCounter.lean)

**unverified (not standalone, imports `DBoxes.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DBoxes'

- `cutQ_real` · line 22 · unverified · axioms unavailable

```lean
lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i
```

- `from_residual` · line 27 · unverified · axioms unavailable

```lean
lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h
```

- `grid_cross` · line 46 · unverified · axioms unavailable

```lean
lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c
```

- `transfer_upper` · line 51 · unverified · axioms unavailable

```lean
lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t
```

- `excludes` · line 61 · unverified · axioms unavailable

```lean
lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3
```

- `perturb` · line 88 · unverified · axioms unavailable

```lean
lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t
```

- `rational_bounds` · line 102 · unverified · axioms unavailable

```lean
lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i
```

- `height_min` · line 126 · unverified · axioms unavailable

```lean
lemma height_min {h : ℕ} (hh : 18*10^2047 < h+2) : 18*10^99 < h+2
```

- `enough` · line 129 · unverified · axioms unavailable

```lean
lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^2047 < h+2) : lateTest (K^2) h
```

- `exact_certificate` · line 154 · unverified · axioms unavailable

```lean
theorem exact_certificate : H3 ↔ NoCounter
```

### [`DDual.lean`](lean/unverified/DDual.lean)

**unverified (not standalone, imports `DChords.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DChords'

- `triples` · line 29 · unverified · axioms unavailable

```lean
theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p
```

- `largeD` · line 34 · unverified · axioms unavailable

```lean
lemma largeD : (100:ℝ) ≤ D
```

- `largeH` · line 35 · unverified · axioms unavailable

```lean
lemma largeH : (100:ℝ)*D ≤ H
```

- `dpos` · line 36 · unverified · axioms unavailable

```lean
lemma dpos : (0:ℝ) < D
```

- `hpos` · line 37 · unverified · axioms unavailable

```lean
lemma hpos : (0:ℝ) < H
```

- `use_box` · line 39 · unverified · axioms unavailable

```lean
lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100
```

- `approx` · line 50 · unverified · axioms unavailable

```lean
lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51
```

- `z_bound` · line 67 · unverified · axioms unavailable

```lean
lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3
```

- `integral` · line 88 · unverified · axioms unavailable

```lean
lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0
```

- `exclude` · line 117 · unverified · axioms unavailable

```lean
lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False
```

- `two_terms` · line 129 · unverified · axioms unavailable

```lean
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1
```

- `spacing` · line 153 · unverified · axioms unavailable

```lean
lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J
```

- `close_of_bad` · line 173 · unverified · axioms unavailable

```lean
lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1)
```

- `distinct_heights` · line 207 · unverified · axioms unavailable

```lean
theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^511 < modalHeight m
```

### [`DExtent.lean`](lean/unverified/DExtent.lean)

**unverified (not standalone, imports `DCommon.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DCommon'

- `violated` · line 9 · unverified · axioms unavailable

```lean
lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j
```

- `up_eq` · line 19 · unverified · axioms unavailable

```lean
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s
```

- `nonlocal` · line 22 · unverified · axioms unavailable

```lean
lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i
```

- `directed` · line 45 · unverified · axioms unavailable

```lean
lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j
```

- `backwards` · line 68 · unverified · axioms unavailable

```lean
theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^4096) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j
```

### [`DF.lean`](lean/unverified/DF.lean)

**unverified (not standalone, imports `DBT.lean`, `DS.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DBT'

- `grid_prefix` · line 9 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 19 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 31 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 63 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `certified_4096` · line 80 · unverified · axioms unavailable

```lean
theorem certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^128)^32) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

### [`DFraction.lean`](lean/unverified/DFraction.lean)

**unverified (not standalone, imports `DProximity.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DProximity'

- `fraction_bound` · line 7 · unverified · axioms unavailable

```lean
lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a)
```

- `small_error` · line 23 · unverified · axioms unavailable

```lean
lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j)
```

- `denominator` · line 49 · unverified · axioms unavailable

```lean
lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i
```

- `must_converge` · line 57 · unverified · axioms unavailable

```lean
theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t
```

### [`DG.lean`](lean/unverified/DG.lean)

**unverified (not standalone, imports `DS.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DS'

- `covered` · line 88 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `deep` · line 89 · unverified · axioms unavailable

```lean
lemma deep : 18*(10^204)^10*10^7 < limit
```

- `bit_ok` · line 91 · unverified · axioms unavailable

```lean
lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true
```

- `square_ok` · line 100 · unverified · axioms unavailable

```lean
lemma square_ok (L : ℕ) : passes (L^2) = true
```

- `clearRun_spec` · line 113 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 123 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 149 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False
```

- `mul_interval` · line 172 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 180 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 205 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 221 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 250 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 255 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

### [`DGT.lean`](lean/unverified/DGT.lean)

**unverified (not standalone, imports `DP.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DP'

- `covered` · line 88 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `deep` · line 89 · unverified · axioms unavailable

```lean
lemma deep : 18*(10^204)^10*10^7 < limit
```

- `bit_ok` · line 91 · unverified · axioms unavailable

```lean
lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true
```

- `square_ok` · line 100 · unverified · axioms unavailable

```lean
lemma square_ok (L : ℕ) : passes (L^2) = true
```

- `clearRun_spec` · line 113 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 123 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 149 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False
```

- `mul_interval` · line 172 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 180 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 205 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 221 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 250 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 255 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

### [`DGrade.lean`](lean/unverified/DGrade.lean)

**unverified (not standalone, imports `DReturn.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DReturn'

- `fixed` · line 17 · unverified · axioms unavailable

```lean
lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a
```

- `whole` · line 21 · unverified · axioms unavailable

```lean
lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n
```

- `neg` · line 27 · unverified · axioms unavailable

```lean
lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b)
```

- `div` · line 32 · unverified · axioms unavailable

```lean
lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n)
```

- `add` · line 41 · unverified · axioms unavailable

```lean
lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d)
```

- `sub` · line 53 · unverified · axioms unavailable

```lean
lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d)
```

- `mul` · line 56 · unverified · axioms unavailable

```lean
lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d)
```

### [`DInputs.lean`](lean/unverified/DInputs.lean)

**unverified (not standalone, imports `DJet.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DJet'

- `base_bound` · line 12 · unverified · axioms unavailable

```lean
lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a
```

- `assemble` · line 14 · unverified · axioms unavailable

```lean
lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114)
```

- `inputs` · line 36 · unverified · axioms unavailable

```lean
lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114)
```

### [`DJet.lean`](lean/unverified/DJet.lean)

**unverified (not standalone, imports `DGrade.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DGrade'

- `eval_grade` · line 11 · unverified · axioms unavailable

```lean
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v
```

- `origin` · line 51 · unverified · axioms unavailable

```lean
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T)
```

- `accurate_pair` · line 61 · unverified · axioms unavailable

```lean
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

### [`DP.lean`](lean/unverified/DP.lean)

**unverified (not standalone, imports `Scale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Scale'

- `S_pos` · line 8 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 19 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 40 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 45 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 50 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 52 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 56 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 63 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 72 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 87 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `powers_ok` · line 112 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 123 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `iter_ok` · line 142 · unverified · axioms unavailable

```lean
lemma iter_ok {b : Box} {v : ℝ} (hv : Fits b (exp v)) (j : ℕ) :
    Fits (squareIter b j) (exp (2^j*v))
```

- `binary_ok` · line 157 · unverified · axioms unavailable

```lean
lemma binary_ok {x : Box} {v : ℝ} (h : Fits x v) (n j : ℕ) (hj : n ≤ j) :
    Fits (binary x n j) (v^n)
```

- `series_accuracy` · line 179 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1/10^64) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 136, v^k/k.factorial)
```

- `ev_ok` · line 197 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 223 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (rapid (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 228 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 238 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 262 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

### [`DPair.lean`](lean/unverified/DPair.lean)

**unverified (not standalone, imports `DInputs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DInputs'

- `sample_error` · line 19 · unverified · axioms unavailable

```lean
lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a
```

- `pair_error` · line 64 · unverified · axioms unavailable

```lean
lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a
```

### [`DPhase.lean`](lean/unverified/DPhase.lean)

**unverified (not standalone, imports `DTorus.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DTorus'

- `steps` · line 6 · unverified · axioms unavailable

```lean
lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r
```

- `forward` · line 19 · unverified · axioms unavailable

```lean
lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1
```

- `joint_phase` · line 33 · unverified · axioms unavailable

```lean
lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε
```

### [`DPrefix.lean`](lean/unverified/DPrefix.lean)

**unverified (not standalone, imports `DSqueeze.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DSqueeze'

- `local_recurrence` · line 10 · unverified · axioms unavailable

```lean
lemma local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → x (K^2) L ≤ first L) :
    RepeatsThrough N
```

- `prefix_recurs` · line 40 · unverified · axioms unavailable

```lean
theorem prefix_recurs {N : ℕ} (hN : N+2 < Wide.Lattice.limit) : RepeatsThrough N
```

### [`DProximity.lean`](lean/unverified/DProximity.lean)

**unverified (not standalone, imports `DExtent.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DExtent'

- `near_height` · line 7 · unverified · axioms unavailable

```lean
lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J
```

- `distant` · line 22 · unverified · axioms unavailable

```lean
lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j
```

- `onset` · line 48 · unverified · axioms unavailable

```lean
lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i
```

### [`DRational.lean`](lean/unverified/DRational.lean)

**unverified (not standalone, imports `DResults.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DResults'

- `exp_pair` · line 27 · unverified · axioms unavailable

```lean
lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k
```

- `lower_lim` · line 44 · unverified · axioms unavailable

```lean
lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x)))
```

- `upper_lim` · line 47 · unverified · axioms unavailable

```lean
lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x)))
```

- `error_lim` · line 51 · unverified · axioms unavailable

```lean
lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0)
```

- `bmono` · line 56 · unverified · axioms unavailable

```lean
lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n
```

- `cmono` · line 64 · unverified · axioms unavailable

```lean
lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n
```

- `bcont` · line 74 · unverified · axioms unavailable

```lean
lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n)
```

- `ccont` · line 80 · unverified · axioms unavailable

```lean
lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n)
```

- `bfull` · line 87 · unverified · axioms unavailable

```lean
lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1)
```

- `cfull` · line 98 · unverified · axioms unavailable

```lean
lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1)
```

- `bsum` · line 112 · unverified · axioms unavailable

```lean
lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x)
```

- `csum` · line 118 · unverified · axioms unavailable

```lean
lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v)
```

- `tail_est` · line 127 · unverified · axioms unavailable

```lean
lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n
```

- `best` · line 148 · unverified · axioms unavailable

```lean
lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `cest` · line 168 · unverified · axioms unavailable

```lean
lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `base_sign` · line 176 · unverified · axioms unavailable

```lean
lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x)
```

### [`DResults.lean`](lean/unverified/DResults.lean)

**unverified (not standalone, imports `DF.lean`, `Small.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Small'

- `through_1000` · line 7 · unverified · axioms unavailable

```lean
theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `through_4096` · line 17 · unverified · axioms unavailable

```lean
theorem through_4096 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^4096 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊√(K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `power_limit` · line 27 · unverified · axioms unavailable

```lean
lemma power_limit : 18*10^2047 < Lattice.limit
```

- `integer_test` · line 32 · unverified · axioms unavailable

```lean
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^2047 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

### [`DReturn.lean`](lean/unverified/DReturn.lean)

**unverified (not standalone, imports `DWord.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DWord'

- `affine` · line 9 · unverified · axioms unavailable

```lean
lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b
```

- `near_top` · line 38 · unverified · axioms unavailable

```lean
lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε
```

- `flat` · line 47 · unverified · axioms unavailable

```lean
lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε
```

- `of_recurrent` · line 66 · unverified · axioms unavailable

```lean
theorem of_recurrent (h : Recurrent) : H3
```

- `recurrence_criterion` · line 100 · unverified · axioms unavailable

```lean
theorem recurrence_criterion : H3 ↔ Recurrent
```

- `twice_criterion` · line 105 · unverified · axioms unavailable

```lean
theorem twice_criterion : H3 ↔ Twice
```

### [`DRows.lean`](lean/unverified/DRows.lean)

**unverified (not standalone, imports `DDual.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DDual'

- `good` · line 12 · unverified · axioms unavailable

```lean
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(32*(S:ℤ)) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < 32*S
```

- `bound` · line 20 · unverified · axioms unavailable

```lean
lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 32
```

- `lower_bound` · line 32 · unverified · axioms unavailable

```lean
lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.3 < (T:ℝ)*|K^2*d-z|
```

- `small` · line 52 · unverified · axioms unavailable

```lean
lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105
```

- `separation` · line 61 · unverified · axioms unavailable

```lean
theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^4096 < j
```

- `strict_short` · line 72 · unverified · axioms unavailable

```lean
theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^4096) :
    K^2 < (chord i j : ℝ)
```

### [`DS.lean`](lean/unverified/DS.lean)

**unverified (not standalone, imports `DP.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DP'

- `sign_cert` · line 9 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 86).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 86).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 86).lo ∧
    (firstBoxes (testB betweenS rightQ) 86).hi < -(10^15)
```

- `far_terms` · line 16 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+87)^10*exp (-(((j:ℝ)+87)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 47 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 87 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 86 + ⟨-2,2⟩) v
```

- `base_eval` · line 79 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 86 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 101 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 86 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 115 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 122 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 131 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 135 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 142 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 147 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

### [`DScreen.lean`](lean/unverified/DScreen.lean)

**unverified (not standalone, imports `DTotal2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DTotal2'

- `state_of_small` · line 9 · unverified · axioms unavailable

```lean
lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h
```

- `down_scaled` · line 42 · unverified · axioms unavailable

```lean
lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105
```

- `up_scaled` · line 51 · unverified · axioms unavailable

```lean
lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n
```

### [`DSqueeze.lean`](lean/unverified/DSqueeze.lean)

**unverified (not standalone, imports `DTight.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DTight'

- `after_mode` · line 10 · unverified · axioms unavailable

```lean
lemma after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
    0 ≤ signTest n h
```

- `criterion` · line 19 · unverified · axioms unavailable

```lean
lemma criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Common (K^2) c) : H3 ↔ Safe (K^2) c
```

- `sandwich` · line 60 · unverified · axioms unavailable

```lean
theorem sandwich :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+bot c n)-1⌋ ≤ (m:ℤ) ∧ (m:ℤ) ≤ ⌊√(K^2*n+q+top c n)-1⌋ ∧
        Local.Left n m ∧ Local.Right n m) ∧ (H3 ↔ Safe (K^2) c)
```

### [`DTight.lean`](lean/unverified/DTight.lean)

**unverified (not standalone, imports `DFraction.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DFraction'

- `top_bot` · line 10 · unverified · axioms unavailable

```lean
lemma top_bot {c : ℝ} (n : ℕ) : top c n - bot c n ≤ 3*C/(width n)^2
```

- `band` · line 17 · unverified · axioms unavailable

```lean
lemma band {s c : ℝ} (hc : Common s c) {n : ℕ} (hn : 1 ≤ n) :
    downR s n ≤ top c n ∧ bot c n < up s n ∨ up s n ≤ 0
```

- `tight` · line 29 · unverified · axioms unavailable

```lean
lemma tight : ∃ c : ℝ, cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧ Common (K^2) c
```

- `full_band` · line 56 · unverified · axioms unavailable

```lean
lemma full_band {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    downR (K^2) n ≤ top c n ∧ bot c n < up (K^2) n
```

- `floors` · line 64 · unverified · axioms unavailable

```lean
theorem floors {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    adjust (K^2) (bot c n) n ≤ modalHeight n ∧
    (modalHeight n:ℤ) ≤ adjust (K^2) (top c n) n
```

### [`DTorus.lean`](lean/unverified/DTorus.lean)

**unverified (not standalone, imports `DRows.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DRows'

- `joint_return` · line 8 · unverified · axioms unavailable

```lean
lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
```

- `joint_tiny` · line 40 · unverified · axioms unavailable

```lean
lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ
```

### [`DTotal2.lean`](lean/unverified/DTotal2.lean)

**unverified (not standalone, imports `DBlocks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DBlocks'

- `cost` · line 8 · unverified · axioms unavailable

```lean
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2
```

- `decay` · line 11 · unverified · axioms unavailable

```lean
lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1)
```

- `compare` · line 43 · unverified · axioms unavailable

```lean
lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2
```

### [`DWord.lean`](lean/unverified/DWord.lean)

**unverified (not standalone, imports `DPhase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DPhase'

- `translate` · line 12 · unverified · axioms unavailable

```lean
lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r
```

- `min_error` · line 47 · unverified · axioms unavailable

```lean
lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `letters` · line 61 · unverified · axioms unavailable

```lean
lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L
```

- `of_formula` · line 73 · unverified · axioms unavailable

```lean
theorem of_formula (h : H3) : Recurrent
```

### [`Divisor.lean`](lean/unverified/Divisor.lean)

**unverified (not standalone, imports `Integral.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Integral'

- `integral_multiple` · line 7 · unverified · axioms unavailable

```lean
lemma integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
    let a
```

- `multiple_bound` · line 23 · unverified · axioms unavailable

```lean
lemma multiple_bound {L d g u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g) (hd' : 32*d ≤ g*L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < g
```

- `common_step` · line 48 · unverified · axioms unavailable

```lean
theorem common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L) (hd : 32*d ≤ g*L^2) :
    third L d ≤ 3
```

- `cubic` · line 80 · unverified · axioms unavailable

```lean
theorem cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32*t ≤ L^2) : third L (t*L) ≤ 3
```

### [`Dual.lean`](lean/unverified/Dual.lean)

**unverified (not standalone, imports `Chords.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Chords'

- `triples` · line 29 · unverified · axioms unavailable

```lean
theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p
```

- `largeD` · line 34 · unverified · axioms unavailable

```lean
lemma largeD : (100:ℝ) ≤ D
```

- `largeH` · line 35 · unverified · axioms unavailable

```lean
lemma largeH : (100:ℝ)*D ≤ H
```

- `dpos` · line 36 · unverified · axioms unavailable

```lean
lemma dpos : (0:ℝ) < D
```

- `hpos` · line 37 · unverified · axioms unavailable

```lean
lemma hpos : (0:ℝ) < H
```

- `use_box` · line 39 · unverified · axioms unavailable

```lean
lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100
```

- `approx` · line 50 · unverified · axioms unavailable

```lean
lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51
```

- `z_bound` · line 67 · unverified · axioms unavailable

```lean
lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3
```

- `integral` · line 88 · unverified · axioms unavailable

```lean
lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0
```

- `exclude` · line 117 · unverified · axioms unavailable

```lean
lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False
```

- `two_terms` · line 129 · unverified · axioms unavailable

```lean
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1
```

- `spacing` · line 153 · unverified · axioms unavailable

```lean
lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J
```

- `close_of_bad` · line 173 · unverified · axioms unavailable

```lean
lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1)
```

- `distinct_heights` · line 207 · unverified · axioms unavailable

```lean
theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^125 < modalHeight m
```

### [`Extent.lean`](lean/unverified/Extent.lean)

**unverified (not standalone, imports `Common.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Common'

- `violated` · line 9 · unverified · axioms unavailable

```lean
lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j
```

- `up_eq` · line 19 · unverified · axioms unavailable

```lean
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s
```

- `nonlocal` · line 22 · unverified · axioms unavailable

```lean
lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i
```

- `directed` · line 45 · unverified · axioms unavailable

```lean
lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j
```

- `backwards` · line 68 · unverified · axioms unavailable

```lean
theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^1000) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j
```

### [`Facts.lean`](lean/unverified/Facts.lean)

**unverified (not standalone, imports `Scale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Scale'

No named theorems or lemmas found.

### [`Fast.lean`](lean/unverified/Fast.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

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

### [`FinalAudit.lean`](lean/unverified/FinalAudit.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

No named theorems or lemmas found.

### [`Finite.lean`](lean/unverified/Finite.lean)

**unverified (not standalone, imports `Bands.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bands'

- `grid_prefix` · line 8 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 16 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 28 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 60 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

### [`First.lean`](lean/unverified/First.lean)

**unverified (not standalone, imports `Bridge.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bridge'

- `first_spec` · line 11 · unverified · axioms unavailable

```lean
lemma first_spec {L : ℕ} (h : 3 ≤ L) : win L (first L)
```

- `first_le` · line 18 · unverified · axioms unavailable

```lean
lemma first_le {L n : ℕ} (h : 3 ≤ L) : first L ≤ n ↔ win L n
```

- `as_ceil` · line 25 · unverified · axioms unavailable

```lean
lemma as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
    boundary s (shiftQ s) (L-2) = ⌈x s L⌉₊
```

- `first_bounds` · line 32 · unverified · axioms unavailable

```lean
lemma first_bounds {L : ℕ} (h : 3 ≤ L) :
    x (K^2) L - 1 ≤ first L ∧ (first L : ℝ) < x (K^2) L + 1
```

- `asymptotic_lower` · line 47 · unverified · axioms unavailable

```lean
lemma asymptotic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, x (K^2) L - ε ≤ first L
```

- `h3_first` · line 60 · unverified · axioms unavailable

```lean
theorem h3_first : H3 ↔ ∀ L : ℕ, 3 ≤ L → x (K^2) L ≤ first L
```

- `on_law` · line 79 · unverified · axioms unavailable

```lean
lemma on_law (ht : H3) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ (first L:ℝ)-x (K^2) L ∧ (first L:ℝ)-x (K^2) L < 1
```

### [`Four.lean`](lean/unverified/Four.lean)

**unverified (not standalone, imports `Prefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prefix'

- `joint` · line 12 · unverified · axioms unavailable

```lean
lemma joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ, |d*α-a-v| < ε ∧ |(d:ℝ)^2*α-b-w| < ε
```

- `hit` · line 37 · unverified · axioms unavailable

```lean
lemma hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ,
      |2*L*d*α-a+21*δ/16| < δ/1024 ∧ |(d:ℝ)^2*α-b-6*δ/16| < δ/1024
```

### [`FourD.lean`](lean/unverified/FourD.lean)

**unverified (not standalone, imports `BigFinal.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BigFinal'

- `joint` · line 12 · unverified · axioms unavailable

```lean
lemma joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ, |d*α-a-v| < ε ∧ |(d:ℝ)^2*α-b-w| < ε
```

- `hit` · line 37 · unverified · axioms unavailable

```lean
lemma hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ,
      |2*L*d*α-a+21*δ/16| < δ/1024 ∧ |(d:ℝ)^2*α-b-6*δ/16| < δ/1024
```

### [`Fraction.lean`](lean/unverified/Fraction.lean)

**unverified (not standalone, imports `Proximity.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Proximity'

- `fraction_bound` · line 7 · unverified · axioms unavailable

```lean
lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a)
```

- `small_error` · line 23 · unverified · axioms unavailable

```lean
lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j)
```

- `denominator` · line 49 · unverified · axioms unavailable

```lean
lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i
```

- `must_converge` · line 57 · unverified · axioms unavailable

```lean
theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t
```

### [`Gaps.lean`](lean/unverified/Gaps.lean)

**unverified (not standalone, imports `Scale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Scale'

- `bad_sharp` · line 11 · unverified · axioms unavailable

```lean
lemma bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < cutoff 2
```

- `bad_residual` · line 45 · unverified · axioms unavailable

```lean
lemma bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < 0.105
```

- `area` · line 50 · unverified · axioms unavailable

```lean
lemma area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h1 : j ≤ 3.52*i) (h2 : k ≤ 3.52*j)
    (hx : 0 < x ∧ i*x < 0.105) (hy : 0 < y ∧ j*y < 0.105)
    (hz : 0 < z ∧ k*z < 0.105) :
    |(k-j)*x + (j-i)*z - (k-i)*y| < 1
```

- `on_line` · line 68 · unverified · axioms unavailable

```lean
lemma on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k : ℕ} (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hu : Bad (K^2) k)
    (hij : NearPair i j) (hjk : NearPair j k) :
    ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = 0
```

- `line_step` · line 88 · unverified · axioms unavailable

```lean
lemma line_step {s a b : ℝ} {i j k : ℕ}
    (hi : R s i = a*i+b) (hj : R s j = a*j+b) (hij : i < j)
    (h : ((k:ℝ)-j)*R s i + (j-i:ℝ)*R s k - (k-i:ℝ)*R s j = 0) :
    R s k = a*k+b
```

- `unbounded_impossible` · line 96 · unverified · axioms unavailable

```lean
lemma unbounded_impossible {s a b : ℝ}
    (h : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ R s m = a*m+b ∧ 0 < R s m ∧ (m:ℝ)*R s m < 0.105) :
    False
```

- `long_intervals` · line 114 · unverified · axioms unavailable

```lean
theorem long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → 2*n ≤ 7*M → Local.Pass n (guess (K^2) n)
```

### [`Grade.lean`](lean/unverified/Grade.lean)

**unverified (not standalone, imports `Return.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Return'

- `fixed` · line 17 · unverified · axioms unavailable

```lean
lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a
```

- `whole` · line 21 · unverified · axioms unavailable

```lean
lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n
```

- `neg` · line 27 · unverified · axioms unavailable

```lean
lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b)
```

- `div` · line 32 · unverified · axioms unavailable

```lean
lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n)
```

- `add` · line 41 · unverified · axioms unavailable

```lean
lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d)
```

- `sub` · line 53 · unverified · axioms unavailable

```lean
lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d)
```

- `mul` · line 56 · unverified · axioms unavailable

```lean
lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d)
```

### [`Inputs.lean`](lean/unverified/Inputs.lean)

**unverified (not standalone, imports `Jet.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Jet'

- `base_bound` · line 12 · unverified · axioms unavailable

```lean
lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a
```

- `assemble` · line 14 · unverified · axioms unavailable

```lean
lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114)
```

- `inputs` · line 36 · unverified · axioms unavailable

```lean
lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114)
```

### [`Inspect.lean`](lean/unverified/Inspect.lean)

**unverified (not standalone, imports `Rows.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rows'

No named theorems or lemmas found.

### [`Integral.lean`](lean/unverified/Integral.lean)

**unverified (not standalone, imports `Both.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Both'

- `width_bound` · line 16 · unverified · axioms unavailable

```lean
lemma width_bound {J : ℕ} (h : 3 ≤ J) :
    |(first J:ℝ) - 1/K^2 * (J:ℝ)^2| ≤ 3
```

- `aligned_iff` · line 32 · unverified · axioms unavailable

```lean
lemma aligned_iff {d : ℕ} :
    Aligned d ↔ ∃ z : ℤ, (d:ℝ)*(1/K^2) = z
```

- `integer_obstruction` · line 65 · unverified · axioms unavailable

```lean
theorem integer_obstruction : H3 ↔ Avoid
```

### [`Jet.lean`](lean/unverified/Jet.lean)

**unverified (not standalone, imports `Grade.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Grade'

- `eval_grade` · line 11 · unverified · axioms unavailable

```lean
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v
```

- `origin` · line 51 · unverified · axioms unavailable

```lean
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T)
```

- `accurate_pair` · line 61 · unverified · axioms unavailable

```lean
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

### [`Last.lean`](lean/unverified/Last.lean)

**unverified (not standalone, imports `DGT.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DGT'

- `band7800` · line 9 · unverified · axioms unavailable

```lean
lemma band7800 : Block 7800 8023
```

- `cover_end` · line 12 · unverified · axioms unavailable

```lean
lemma cover_end : (limit-1)^2 < start 8023
```

### [`LastAudit.lean`](lean/unverified/LastAudit.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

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

### [`Latest.lean`](lean/unverified/Latest.lean)

**unverified (not standalone, imports `Results.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Results'

No named theorems or lemmas found.

### [`Micro.lean`](lean/unverified/Micro.lean)

**unverified (not standalone, imports `Bands.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bands'

- `first` · line 19 · unverified · axioms unavailable

```lean
theorem first : fastBench 40
```

- `second` · line 20 · unverified · axioms unavailable

```lean
theorem second : slowBench 40
```

- `third` · line 21 · unverified · axioms unavailable

```lean
theorem third : Block 1440 1460
```

### [`More.lean`](lean/unverified/More.lean)

**unverified (not standalone, imports `Results.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Results'

No named theorems or lemmas found.

### [`Multiple.lean`](lean/unverified/Multiple.lean)

**unverified (not standalone, imports `Divisor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Divisor'

- `jump_multiple` · line 10 · unverified · axioms unavailable

```lean
lemma jump_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ third L (t*L) = 4
```

- `echo_multiple` · line 50 · unverified · axioms unavailable

```lean
lemma echo_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ (∃ z : ℤ, (↑(t*L:ℕ):ℝ)*(1/K^2) = z) ∧ third L (t*L) = 1
```

- `last_test` · line 85 · unverified · axioms unavailable

```lean
theorem last_test : H3 ↔ Multiples
```

### [`Old.lean`](lean/unverified/Old.lean)

**unverified (not standalone, imports `RDefs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RDefs'

- `left` · line 16 · unverified · axioms unavailable

```lean
@[simp] lemma left (a b t : ℕ) : J a b t 0 = 0
```

- `right` · line 19 · unverified · axioms unavailable

```lean
lemma right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0
```

- `step` · line 22 · unverified · axioms unavailable

```lean
lemma step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
    J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
```

- `terminal` · line 28 · unverified · axioms unavailable

```lean
lemma terminal (a b t : ℕ) :
    E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t
```

- `diagonal` · line 35 · unverified · axioms unavailable

```lean
lemma diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1)
```

- `terminal_pos` · line 42 · unverified · axioms unavailable

```lean
lemma terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k)
```

- `cross` · line 49 · unverified · axioms unavailable

```lean
lemma cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
    (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
    (x + if A then 0 else p) * (v + if B then 0 else s) ≤
    (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `compare_space` · line 57 · unverified · axioms unavailable

```lean
lemma compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
    (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
    J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
    J (a+1) b (y+t) (i+1) * J a b (x+t) j
```

- `compare_time` · line 90 · unverified · axioms unavailable

```lean
lemma compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
    E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t)
```

- `W_zero` · line 100 · unverified · axioms unavailable

```lean
@[simp] lemma W_zero (a t : ℕ) : W a t 0 = 0
```

- `W_out` · line 102 · unverified · axioms unavailable

```lean
lemma W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0
```

- `W_init` · line 105 · unverified · axioms unavailable

```lean
@[simp] lemma W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0
```

- `W_step` · line 109 · unverified · axioms unavailable

```lean
lemma W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
    W a (t+1) i = W a t (i-1) + W a t (i+1)
```

- `J_first` · line 115 · unverified · axioms unavailable

```lean
lemma J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i
```

- `C_zero` · line 128 · unverified · axioms unavailable

```lean
@[simp] lemma C_zero (a b t : ℕ) : C a b t 0 = 0
```

- `C_step` · line 130 · unverified · axioms unavailable

```lean
lemma C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
    C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
      if i = 1 then W a t (a+1) else 0
```

- `J_second` · line 141 · unverified · axioms unavailable

```lean
lemma J_second (a b t i : ℕ) (hi : 0 < i) :
    J a b t (a+1+i) = C a b t i
```

- `E_swap` · line 158 · unverified · axioms unavailable

```lean
lemma E_swap (a b t : ℕ) : E a b t = E b a t
```

- `unfold_walk` · line 169 · unverified · axioms unavailable

```lean
lemma unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
    W (h+1) t i = W h t i + C h (h+1) t (h+3-i)
```

- `W_return` · line 189 · unverified · axioms unavailable

```lean
lemma W_return (h t : ℕ) :
    W (h+1) t 1 = W h t 1 + E h (h+1) t
```

- `mem_P` · line 201 · unverified · axioms unavailable

```lean
lemma mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
    p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)
```

- `trim` · line 207 · unverified · axioms unavailable

```lean
lemma trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
    (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
    (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
    q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1)
```

- `P_step` · line 239 · unverified · axioms unavailable

```lean
lemma P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
    #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1))
```

- `P_card` · line 271 · unverified · axioms unavailable

```lean
lemma P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i
```

- `count_E` · line 309 · unverified · axioms unavailable

```lean
lemma count_E (n h : ℕ) (hn : h+1 ≤ n) :
    dyckHeightCount n (h+1) = E h (h+1) (2*n)
```

- `count_pos` · line 337 · unverified · axioms unavailable

```lean
lemma count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `middle_pos` · line 343 · unverified · axioms unavailable

```lean
lemma middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1)
```

- `chain_ratio` · line 347 · unverified · axioms unavailable

```lean
lemma chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
    (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p
```

- `compare_next` · line 355 · unverified · axioms unavailable

```lean
lemma compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
    dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount (n+1) (h+1)
```

- `compare_rows` · line 372 · unverified · axioms unavailable

```lean
theorem compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
    dyckHeightCount m h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount m (h+1)
```

- `higher_later` · line 385 · unverified · axioms unavailable

```lean
theorem higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    dyckHeightCount m h < dyckHeightCount m (h+1)
```

- `compare_columns` · line 395 · unverified · axioms unavailable

```lean
theorem compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
    dyckHeightCount m i * dyckHeightCount n j ≤
    dyckHeightCount n i * dyckHeightCount m j
```

- `mode_spec` · line 404 · unverified · axioms unavailable

```lean
lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `mode_strict` · line 414 · unverified · axioms unavailable

```lean
lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `mode_mono` · line 423 · unverified · axioms unavailable

```lean
theorem mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    modalHeight n ≤ modalHeight m
```

- `peak` · line 437 · unverified · axioms unavailable

```lean
lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k
```

- `win_iff` · line 459 · unverified · axioms unavailable

```lean
lemma win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ f h ≤ n
```

- `mode_of_switches` · line 468 · unverified · axioms unavailable

```lean
lemma mode_of_switches {f : ℕ → ℕ} (hs : Switches f)
    (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hf : ∀ i : ℕ, 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) :
    modalHeight n = k
```

- `boundary_le` · line 482 · unverified · axioms unavailable

```lean
lemma boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) :
    boundary s q h ≤ n ↔ ((h : ℝ)+2)^2 ≤ s*n+q
```

- `floor_boundary` · line 487 · unverified · axioms unavailable

```lean
lemma floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s*n+q) :
    boundary s q h ≤ n ↔ (h : ℤ) < ⌊Real.sqrt (s*n+q)-1⌋
```

- `boundary_above` · line 493 · unverified · axioms unavailable

```lean
lemma boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h
```

- `boundary_incr` · line 499 · unverified · axioms unavailable

```lean
lemma boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
    boundary s q h < boundary s q (h+1)
```

- `formula_of_switches` · line 511 · unverified · axioms unavailable

```lean
lemma formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋
```

- `switches_of_formula` · line 533 · unverified · axioms unavailable

```lean
lemma switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) :
    Switches (boundary s q)
```

- `floor_criterion` · line 557 · unverified · axioms unavailable

```lean
theorem floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) ↔ Switches (boundary s q)
```

- `sufficient` · line 562 · unverified · axioms unavailable

```lean
theorem sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hs : 2 ≤ K^2) (hs' : K^2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary (K^2) q)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `term_sum` · line 582 · unverified · axioms unavailable

```lean
lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u)
```

- `term_deriv` · line 594 · unverified · axioms unavailable

```lean
lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u
```

- `G_deriv` · line 603 · unverified · axioms unavailable

```lean
lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u
```

- `theta_int` · line 619 · unverified · axioms unavailable

```lean
lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u
```

- `inversion` · line 633 · unverified · axioms unavailable

```lean
lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2))
```

- `density_eq` · line 643 · unverified · axioms unavailable

```lean
lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2)
```

- `G_sq` · line 655 · unverified · axioms unavailable

```lean
lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x
```

- `G_inv` · line 661 · unverified · axioms unavailable

```lean
lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x
```

- `inversion_one` · line 670 · unverified · axioms unavailable

```lean
lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2)
```

- `density_dual` · line 681 · unverified · axioms unavailable

```lean
lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x))
```

- `G_positive` · line 694 · unverified · axioms unavailable

```lean
lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u
```

- `G_grows` · line 699 · unverified · axioms unavailable

```lean
lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u
```

- `density_deriv` · line 706 · unverified · axioms unavailable

```lean
lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x
```

- `weighted_deriv` · line 717 · unverified · axioms unavailable

```lean
lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x
```

- `tail_negative` · line 724 · unverified · axioms unavailable

```lean
lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0
```

- `right_tail` · line 732 · unverified · axioms unavailable

```lean
lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3))
```

- `dual_tail` · line 742 · unverified · axioms unavailable

```lean
lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2))
```

- `left_tail` · line 756 · unverified · axioms unavailable

```lean
lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2)
```

- `scale_exists` · line 764 · unverified · axioms unavailable

```lean
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `major_start` · line 784 · unverified · axioms unavailable

```lean
lemma major_start {u : ℝ} (hu : 2 ≤ u) : major 2 u ≤ 6 * exp (-u)
```

- `major_step` · line 805 · unverified · axioms unavailable

```lean
lemma major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
    major (a+1) u ≤ major a u * (1/8)
```

- `major_bound` · line 832 · unverified · axioms unavailable

```lean
lemma major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    major ((n : ℝ)+2) u ≤ 6 * exp (-u) * (1/8)^n
```

- `summand_major` · line 844 · unverified · axioms unavailable

```lean
lemma summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    summand u (n+1) ≤ major ((n : ℝ)+2) u
```

- `curvature_neg` · line 855 · unverified · axioms unavailable

```lean
lemma curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : curvature u < 0
```

- `density_second` · line 872 · unverified · axioms unavailable

```lean
lemma density_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv heightDensity) (2*x*curvature (x^2)) x
```

- `slope_strict` · line 883 · unverified · axioms unavailable

```lean
lemma slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc (√2) (√3))
```

- `scale_range` · line 895 · unverified · axioms unavailable

```lean
lemma scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    K ∈ Set.Icc (√2) (√3)
```

- `scale_unique` · line 904 · unverified · axioms unavailable

```lean
theorem scale_unique : ∃! K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `bin_vanish` · line 914 · unverified · axioms unavailable

```lean
lemma bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0
```

- `bin_reflect` · line 921 · unverified · axioms unavailable

```lean
lemma bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z
```

- `bin_pascal` · line 927 · unverified · axioms unavailable

```lean
lemma bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z
```

- `per_sum` · line 937 · unverified · axioms unavailable

```lean
lemma per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    Summable (fun j : ℤ => bin t (z+j*L))
```

- `per_step` · line 949 · unverified · axioms unavailable

```lean
lemma per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    per (t+1) L z = per t L (z-1) + per t L z
```

- `per_symm` · line 957 · unverified · axioms unavailable

```lean
lemma per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z
```

- `per_shift` · line 965 · unverified · axioms unavailable

```lean
lemma per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z
```

- `per_init` · line 973 · unverified · axioms unavailable

```lean
lemma per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
    per 0 L z = if z = 0 then 1 else 0
```

- `images` · line 989 · unverified · axioms unavailable

```lean
lemma images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
    (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1)
```

- `B_symm` · line 1015 · unverified · axioms unavailable

```lean
lemma B_symm (n : ℕ) (k : ℤ) : B n (-k) = B n k
```

- `paired` · line 1019 · unverified · axioms unavailable

```lean
lemma paired {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ => f (↑j+1) + f (-(↑j+1))) ((∑' k, f k) - f 0)
```

- `reflection` · line 1029 · unverified · axioms unavailable

```lean
lemma reflection (a n : ℕ) :
    HasSum (fun j : ℕ => diff (B n) ((j+1 : ℤ)*(a+2)))
      (B n 0 - B n 1 - (W a (2*n) 1 : ℝ))
```

- `telescope_down` · line 1049 · unverified · axioms unavailable

```lean
lemma telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ v ∈ range m, diff f (k-v) = (f (k+1) - f k) - (f (k-m+1) - f (k-m))
```

- `telescope_up` · line 1058 · unverified · axioms unavailable

```lean
lemma telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, (f (k+u+1) - f (k+u)) = f (k+m) - f k
```

- `triangle` · line 1066 · unverified · axioms unavailable

```lean
lemma triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, ∑ v ∈ range m, diff f (k+u-v) =
      f (k+m) - 2*f k + f (k-m)
```

- `compare_sum` · line 1079 · unverified · axioms unavailable

```lean
lemma compare_sum (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (triangleTerm n (h+1))
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2))
```

- `bin_raise` · line 1093 · unverified · axioms unavailable

```lean
lemma bin_raise (t : ℕ) (z : ℤ) :
    bin t z * ((t:ℝ)+1) = bin (t+1) z * (t+1-(z:ℝ))
```

- `bin_raise'` · line 1103 · unverified · axioms unavailable

```lean
lemma bin_raise' (t : ℕ) (z : ℤ) :
    bin t (z-1) * ((t:ℝ)+1) = bin (t+1) z * (z:ℝ)
```

- `delta_step` · line 1115 · unverified · axioms unavailable

```lean
lemma delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ∀ z : ℤ, delta t k z = bin (t+k) z * p (t+k) (2*z-(t+k) : ℝ)) (z : ℤ) :
    delta t (k+1) z = bin (t+k+1) z *
      (((t+k:ℝ)+1-z) * p (t+k) (2*z-(t+k)) - z * p (t+k) (2*(z-1)-(t+k)))
```

- `delta_one` · line 1124 · unverified · axioms unavailable

```lean
lemma delta_one (t : ℕ) (z : ℤ) :
    delta t 1 z = bin (t+1) z * (-(2*(z:ℝ)-(t+1)))
```

- `delta_two` · line 1129 · unverified · axioms unavailable

```lean
lemma delta_two (t : ℕ) (z : ℤ) :
    delta t 2 z = bin (t+2) z * ((2*(z:ℝ)-(t+2))^2-(t+2))
```

- `delta_three` · line 1135 · unverified · axioms unavailable

```lean
lemma delta_three (t : ℕ) (z : ℤ) :
    delta t 3 z = bin (t+3) z *
      (-(2*(z:ℝ)-(t+3))^3+(3*(t+3)-2)*(2*z-(t+3)))
```

- `delta_four` · line 1142 · unverified · axioms unavailable

```lean
lemma delta_four (t : ℕ) (z : ℤ) :
    delta t 4 z = bin (t+4) z * ((2*(z:ℝ)-(t+4))^4 -
      (6*(t+4)-8)*(2*z-(t+4))^2 + 3*(t+4)*(t+2))
```

- `delta_diff` · line 1154 · unverified · axioms unavailable

```lean
lemma delta_diff (n : ℕ) (k : ℤ) :
    delta (2*n) 4 (n+k+2) = normFactor n * diff (diff (B n)) k
```

- `fourth` · line 1160 · unverified · axioms unavailable

```lean
lemma fourth (n : ℕ) (k : ℤ) :
    normFactor n * diff (diff (B n)) k = B (n+2) k * quartic n k
```

- `compare_weighted` · line 1172 · unverified · axioms unavailable

```lean
lemma compare_weighted (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (weighted n (h+1))
      (normFactor n * ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)))
```

- `width_pos` · line 1187 · unverified · axioms unavailable

```lean
lemma width_pos (n : ℕ) : 0 < width n
```

- `B_nonneg` · line 1189 · unverified · axioms unavailable

```lean
lemma B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ B n k
```

- `B_pos` · line 1193 · unverified · axioms unavailable

```lean
lemma B_pos (n : ℕ) : 0 < B n 0
```

- `ratio_nonneg` · line 1197 · unverified · axioms unavailable

```lean
lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k
```

- `ratio_zero` · line 1200 · unverified · axioms unavailable

```lean
@[simp] lemma ratio_zero (n : ℕ) : ratio n 0 = 1
```

- `B_next` · line 1203 · unverified · axioms unavailable

```lean
lemma B_next (n k : ℕ) :
    B n (k+1) * (n+1+(k:ℝ)) = B n k * (n-(k:ℝ))
```

- `ratio_step` · line 1213 · unverified · axioms unavailable

```lean
lemma ratio_step (n k : ℕ) :
    ratio n (k+1) = ratio n k * ((1 - gap (width n) k)/(1 + gap (width n) k))
```

- `loss_step` · line 1222 · unverified · axioms unavailable

```lean
lemma loss_step (m k : ℝ) (hm : 0 < m) :
    loss m (k+1) = loss m k + (2 * gap m k + 2 * (gap m k)^3/3)
```

- `ratio_exp` · line 1228 · unverified · axioms unavailable

```lean
lemma ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) = exp (-log ((1+v)/(1-v)))
```

- `step_upper` · line 1232 · unverified · axioms unavailable

```lean
lemma step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3))
```

- `step_lower` · line 1239 · unverified · axioms unavailable

```lean
lemma step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3)-3*v^5) ≤ (1-v)/(1+v)
```

- `ratio_upper` · line 1250 · unverified · axioms unavailable

```lean
lemma ratio_upper (n k : ℕ) : ratio n k ≤ exp (-loss (width n) k)
```

- `fifth` · line 1263 · unverified · axioms unavailable

```lean
lemma fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^6/m^5 + 3*(gap m k)^5 ≤ 3*(k+1)^6/m^5
```

- `ratio_lower` · line 1272 · unverified · axioms unavailable

```lean
lemma ratio_lower (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss (width n) k - 3*(k:ℝ)^6/(width n)^5) ≤ ratio n k
```

- `exp_upper` · line 1288 · unverified · axioms unavailable

```lean
lemma exp_upper {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2
```

- `loss_bounds` · line 1295 · unverified · axioms unavailable

```lean
lemma loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
    0 ≤ loss m k - qarg m k ∧ loss m k - qarg m k ≤ (qarg m k)^2/(6*m)
```

- `bin_error_hi` · line 1311 · unverified · axioms unavailable

```lean
lemma bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) * (1-p^2/(6*m) + errorPoly p/m^2)
```

- `bin_error_lo` · line 1327 · unverified · axioms unavailable

```lean
lemma bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    exp (-p) * (1-p^2/(6*m) - errorPoly p/m^2) ≤ ratio n k
```

- `bin_error` · line 1349 · unverified · axioms unavailable

```lean
lemma bin_error (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    |ratio n k - exp (-p)*(1-p^2/(6*m))| ≤ exp (-p) * (errorPoly p/m^2)
```

- `kernel_eq` · line 1360 · unverified · axioms unavailable

```lean
lemma kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    kernel n k = ratio n k * (pol p + lin p/m + 9/(4*m^2))
```

- `pol_bound` · line 1369 · unverified · axioms unavailable

```lean
lemma pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
    |pol p| ≤ 20*A^2 ∧ |lin p| ≤ 20*A ∧ errorPoly p ≤ 20*A^4
```

- `ratio_le` · line 1380 · unverified · axioms unavailable

```lean
lemma ratio_le (n k : ℕ) {m p : ℝ} (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p)
```

- `ratio_scaled` · line 1386 · unverified · axioms unavailable

```lean
lemma ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) :
    |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) ∧
    |m * (ratio n k - exp (-p))| ≤ exp (-p) * (21*A^4)
```

- `kernel_bound` · line 1409 · unverified · axioms unavailable

```lean
lemma kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hM : exp (-p) ≤ M) :
    |kernel n k - (leading p + corr p/m)| ≤ 1000*A^6*M/m^2
```

- `quad_der` · line 1446 · unverified · axioms unavailable

```lean
lemma quad_der (a b c p : ℝ) :
    HasDerivAt (fun x => exp (-x) * (a*x^2+b*x+c))
      (exp (-p) * (-a*p^2+(2*a-b)*p+(b-c))) p
```

- `lead_der1` · line 1455 · unverified · axioms unavailable

```lean
lemma lead_der1 (p : ℝ) : HasDerivAt leading (lead1 p) p
```

- `lead_der2` · line 1460 · unverified · axioms unavailable

```lean
lemma lead_der2 (p : ℝ) : HasDerivAt lead1 (lead2 p) p
```

- `lead_der3` · line 1464 · unverified · axioms unavailable

```lean
lemma lead_der3 (p : ℝ) : HasDerivAt lead2 (lead3 p) p
```

- `lead_der4` · line 1469 · unverified · axioms unavailable

```lean
lemma lead_der4 (p : ℝ) : HasDerivAt lead3 (lead4 p) p
```

- `corr_der1` · line 1473 · unverified · axioms unavailable

```lean
lemma corr_der1 (p : ℝ) : HasDerivAt corr (corr1 p) p
```

- `corr_der2` · line 1481 · unverified · axioms unavailable

```lean
lemma corr_der2 (p : ℝ) : HasDerivAt corr1 (corr2 p) p
```

- `lead_bounds` · line 1489 · unverified · axioms unavailable

```lean
lemma lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |lead2 p| ≤ 200*A^2*M ∧ |lead3 p| ≤ 200*A^2*M ∧ |lead4 p| ≤ 200*A^2*M
```

- `corr_bounds` · line 1502 · unverified · axioms unavailable

```lean
lemma corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |corr1 p| ≤ 100*A^4*M ∧ |corr2 p| ≤ 100*A^4*M
```

- `center_bound` · line 1516 · unverified · axioms unavailable

```lean
lemma center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p-x| ≤ |p-z|
```

- `cubic_der` · line 1527 · unverified · axioms unavailable

```lean
lemma cubic_der (p t : ℝ) :
    HasDerivAt (fun x => cubic x (p-x)) (lead4 t*(p-t)^3/6) t
```

- `taylor_lead` · line 1537 · unverified · axioms unavailable

```lean
lemma taylor_lead {p z F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ x ∈ Set.uIcc z p, |lead4 x| ≤ F) :
    |leading p - cubic z (p-z)| ≤ F*(p-z)^4
```

- `linear_der` · line 1552 · unverified · axioms unavailable

```lean
lemma linear_der (p t : ℝ) :
    HasDerivAt (fun x => corr x + corr1 x*(p-x)) (corr2 t*(p-t)) t
```

- `taylor_corr` · line 1557 · unverified · axioms unavailable

```lean
lemma taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |corr2 x| ≤ F) :
    |corr p - (corr z + corr1 z*(p-z))| ≤ F*(p-z)^2
```

- `kernel_taylor` · line 1568 · unverified · axioms unavailable

```lean
lemma kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A)
    (hM : exp (-p) ≤ M) (hzM : exp (-z) ≤ M) (hd : (p-z)^2 ≤ 4*A^2/m) :
    |kernel n k - (cubic z (p-z) + (corr z + corr1 z*(p-z))/m)| ≤ 5000*A^6*M/m^2
```

- `avg_eq` · line 1605 · unverified · axioms unavailable

```lean
lemma avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m^2*c^2 = m*r + t) :
    (approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r =
    (lead2 z * (b^2+t)/2 + lead3 z * b * (b^2/m + 3*m*c^2)/6 + corr1 z*b)/m^2
```

- `avg_bound` · line 1612 · unverified · axioms unavailable

```lean
lemma avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m^2*c^2 = m*r+t)
    (ha : 1 ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : exp (-z) ≤ M)
    (hb : |b| ≤ A) (hc : m*c^2 ≤ A^2) (ht : |t| ≤ A^2) :
    |(approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r| ≤
      1000*A^6*M/m^2
```

- `Window.square` · line 1655 · unverified · axioms unavailable

```lean
lemma Window.square (h : Window s m L) :
    2*m-8 ≤ L^2 ∧ L^2 ≤ 4*m ∧ 1 ≤ L
```

- `radius_ge` · line 1661 · unverified · axioms unavailable

```lean
lemma radius_ge (ha : 1 ≤ a) : 1 ≤ radius a
```

- `center_range` · line 1663 · unverified · axioms unavailable

```lean
lemma center_range (h : Window s m L) (_ha : 1 ≤ a) :
    0 ≤ a^2*s ∧ a^2*s ≤ radius a ∧ exp (-(a^2*s)) ≤ weight a
```

- `arg_range` · line 1671 · unverified · axioms unavailable

```lean
lemma arg_range (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ radius a
```

- `geom_bounds` · line 1689 · unverified · axioms unavailable

```lean
lemma geom_bounds (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    |drift s m L a r| ≤ radius a ∧ m*(tilt m L a r)^2 ≤ (radius a)^2 ∧
    |4*a^2*(L^2-s*m)*r^2| ≤ (radius a)^2
```

- `deviation` · line 1709 · unverified · axioms unavailable

```lean
lemma deviation (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    (drift s m L a r/m + tilt m L a r)^2 ≤ 4*(radius a)^2/m
```

- `kernel_window` · line 1722 · unverified · axioms unavailable

```lean
lemma kernel_window {n k : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*weight a/m^2
```

- `pair_estimate` · line 1739 · unverified · axioms unavailable

```lean
lemma pair_estimate {n k l : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*weight a/m^2
```

- `offset_ge` · line 1762 · unverified · axioms unavailable

```lean
lemma offset_ge (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    v ≤ (j+1)*(h+2)+u
```

- `offset_cast` · line 1768 · unverified · axioms unavailable

```lean
lemma offset_cast (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    (offset h j u v : ℝ) = ((j:ℝ)+1)*(h+2)+((u:ℝ)-v)
```

- `block_sum` · line 1781 · unverified · axioms unavailable

```lean
lemma block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    HasSum (block n h) (comparison n h)
```

- `block_avg` · line 1798 · unverified · axioms unavailable

```lean
lemma block_avg (n h j : ℕ) :
    block n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
      (kernel n (offset h j u v) + kernel n (offset h j v u))/2
```

- `sum_first` · line 1807 · unverified · axioms unavailable

```lean
lemma sum_first (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n*(n-1 : ℝ)/2
```

- `sum_square` · line 1812 · unverified · axioms unavailable

```lean
lemma sum_square (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n*(n-1 : ℝ)*(2*n-1)/6
```

- `moment` · line 1818 · unverified · axioms unavailable

```lean
lemma moment (n : ℕ) :
    ∑ u ∈ range n, ∑ v ∈ range n, ((u:ℝ)-v)^2 = (n:ℝ)^2*((n:ℝ)^2-1)/6
```

- `sum_local` · line 1831 · unverified · axioms unavailable

```lean
lemma sum_local (s m L : ℝ) (j : ℕ) :
    ∑ u ∈ range j, ∑ v ∈ range j, localApprox s m L j ((u:ℝ)-v) =
      model s m L j
```

- `block_estimate` · line 1846 · unverified · axioms unavailable

```lean
lemma block_estimate {n h j : ℕ} (hw : Window s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ cost (j+1)/(width n)^2
```

- `error_pos` · line 1882 · unverified · axioms unavailable

```lean
lemma error_pos : 0 < errorConstant
```

- `cost_sum` · line 1887 · unverified · axioms unavailable

```lean
lemma cost_sum :
    HasSum (fun j : ℕ => cost ((j:ℝ)+1)) errorConstant
```

- `bias_sum` · line 1894 · unverified · axioms unavailable

```lean
lemma bias_sum (hs : 0 < s) : HasSum (fun j : ℕ => constantTerm s ((j:ℝ)+1)) (bias s)
```

- `slope_sum` · line 1904 · unverified · axioms unavailable

```lean
lemma slope_sum (hs : 0 < s) :
    HasSum (fun j : ℕ => slopeTerm s ((j:ℝ)+1)) (-curvature s)
```

- `base_sum` · line 1913 · unverified · axioms unavailable

```lean
lemma base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    HasSum (fun j : ℕ => baseTerm (K^2) ((j:ℝ)+1)) 0
```

- `model_sum` · line 1927 · unverified · axioms unavailable

```lean
lemma model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
    HasSum (fun j : ℕ => model (K^2) m L ((j:ℝ)+1))
      ((-curvature (K^2)*(L^2-K^2*m) + bias (K^2))/m)
```

- `scale_bounds` · line 1937 · unverified · axioms unavailable

```lean
lemma scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `scale_curv` · line 1942 · unverified · axioms unavailable

```lean
lemma scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    curvature (K^2) < 0
```

- `shift_formula` · line 1946 · unverified · axioms unavailable

```lean
lemma shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    -curvature (K^2) * residual (K^2) n h =
    -curvature (K^2) * (((h:ℝ)+2)^2 - K^2*width n) + bias (K^2)
```

- `comparison_expansion` · line 1955 · unverified · axioms unavailable

```lean
theorem comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2)) :
    |comparison n h - (-curvature (K^2) * residual (K^2) n h)/width n| ≤
      errorConstant/(width n)^2
```

- `comparison_sign` · line 1969 · unverified · axioms unavailable

```lean
lemma comparison_sign (n h : ℕ) : comparison n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `outside_error` · line 1979 · unverified · axioms unavailable

```lean
theorem outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (hsep : errorConstant < -curvature (K^2) * |residual (K^2) n h| * width n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `exp_eight` · line 1996 · unverified · axioms unavailable

```lean
lemma exp_eight : 2900 ≤ exp 8
```

- `exp_large` · line 2002 · unverified · axioms unavailable

```lean
lemma exp_large : 1200000000 ≤ exp 21
```

- `two_bound` · line 2008 · unverified · axioms unavailable

```lean
lemma two_bound {s : ℝ} (hs : 8/3 ≤ s) :
    exp (-(2^2*s)) ≤ exp (-s)/2900
```

- `tail_power` · line 2014 · unverified · axioms unavailable

```lean
lemma tail_power {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    ((j:ℝ)+3)^10 * exp (-(((j:ℝ)+3)^2*s)) ≤ exp (-s)/20000 * (1/2)^j
```

- `three_tail` · line 2042 · unverified · axioms unavailable

```lean
lemma three_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 3 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2)| ≤ c * exp (-s)/10000
```

- `base_general` · line 2066 · unverified · axioms unavailable

```lean
lemma base_general {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm (x^2) ((j:ℝ)+1)) (-deriv heightDensity x)
```

- `base_small` · line 2077 · unverified · axioms unavailable

```lean
lemma base_small : 0 < deriv heightDensity (√(8/3))
```

- `scale_refined` · line 2095 · unverified · axioms unavailable

```lean
theorem scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    8/3 ≤ K^2 ∧ K^2 ≤ 11/4
```

- `test_eq` · line 2124 · unverified · axioms unavailable

```lean
lemma test_eq (s q a : ℝ) :
    correctionTest s q a = polyTest s q a * exp (-(a^2*s))
```

- `poly_bound` · line 2129 · unverified · axioms unavailable

```lean
lemma poly_bound {s q a : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
    |polyTest s q a| ≤ 1000*a^10
```

- `test_bounds` · line 2165 · unverified · axioms unavailable

```lean
lemma test_bounds {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    4 ≤ polyTest s 3 1 ∧ 0 ≤ polyTest s 3 2 ∧
    polyTest s 4 1 ≤ -4 ∧ polyTest s 4 2 ≤ 7000
```

- `test_tail` · line 2179 · unverified · axioms unavailable

```lean
lemma test_tail {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)))| ≤
      1000 * exp (-s)/10000
```

- `shift_range` · line 2195 · unverified · axioms unavailable

```lean
theorem shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    3 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 4
```

- `boundary_window` · line 2222 · unverified · axioms unavailable

```lean
lemma boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h)
    (hn : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h)
    (hn' : 25 ≤ width n) : Window (K^2) (width n) (h+2)
```

- `near_iff` · line 2238 · unverified · axioms unavailable

```lean
lemma near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `reduction` · line 2259 · unverified · axioms unavailable

```lean
theorem reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔
    ∀ n : ℕ, 1 ≤ n → 0 ≤ K^2*n + shiftQ (K^2) ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n + shiftQ (K^2)) - 1⌋
```

- `from_close` · line 2267 · unverified · axioms unavailable

```lean
theorem from_close (ht : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    CloseChecks (K^2)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `wave_positive` · line 2280 · unverified · axioms unavailable

```lean
lemma wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h+1) : 0 < wave h i
```

- `wave_zero` · line 2286 · unverified · axioms unavailable

```lean
@[simp] lemma wave_zero (h : ℕ) : wave h 0 = 0
```

- `wave_end` · line 2288 · unverified · axioms unavailable

```lean
@[simp] lemma wave_end (h : ℕ) : wave h (h+2) = 0
```

- `rate_pos` · line 2294 · unverified · axioms unavailable

```lean
lemma rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < rate h
```

- `rate_lt` · line 2302 · unverified · axioms unavailable

```lean
lemma rate_lt (h : ℕ) : rate h < rate (h+1)
```

- `wave_step` · line 2310 · unverified · axioms unavailable

```lean
lemma wave_step (h i : ℕ) (hi : 0 < i) :
    wave h (i-1) + wave h (i+1) = rate h * wave h i
```

- `W_reach` · line 2318 · unverified · axioms unavailable

```lean
lemma W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h+1)
    (ht : i ≤ t+1) (hp : i%2 = (t+1)%2) : 0 < W h t i
```

- `W_upper` · line 2328 · unverified · axioms unavailable

```lean
lemma W_upper (h t i : ℕ) (hi : i ≤ h+2) :
    (W h t i : ℝ)*wave h 1 ≤ rate h ^ t * wave h i
```

- `W_lower` · line 2348 · unverified · axioms unavailable

```lean
lemma W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h+2) (hp : i%2 = (t+1)%2) :
    rate h ^ t * wave h i ≤ (W h (2*h+t) i : ℝ)
```

- `W_return_upper` · line 2364 · unverified · axioms unavailable

```lean
lemma W_return_upper (h t : ℕ) : (W h t 1 : ℝ) ≤ rate h ^ t
```

- `W_growth` · line 2367 · unverified · axioms unavailable

```lean
lemma W_growth (h : ℕ) (hh : 1 ≤ h) : ∃ n : ℕ, h < n ∧ W h (2*n) 1 * 2 < W (h+1) (2*n) 1
```

- `eventually_win` · line 2383 · unverified · axioms unavailable

```lean
lemma eventually_win (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `mode_unbounded` · line 2394 · unverified · axioms unavailable

```lean
lemma mode_unbounded : Tendsto modalHeight atTop atTop
```

- `stable_sign` · line 2406 · unverified · axioms unavailable

```lean
lemma stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      ε ≤ |residual (K^2) n h| → |residual (K^2) n h| ≤ 3 →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ residual (K^2) n h ≤ 0)
```

- `wide_boundary` · line 2436 · unverified · axioms unavailable

```lean
lemma wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5)
    {h : ℕ} (hh : 2 ≤ h) : h+1 < boundary s q h
```

- `straddle` · line 2442 · unverified · axioms unavailable

```lean
lemma straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ boundary s q h) :
    s*((boundary s q h : ℝ)-1)+q < ((h:ℝ)+2)^2 ∧
      ((h:ℝ)+2)^2 ≤ s*boundary s q h+q
```

- `stable_comparisons` · line 2449 · unverified · axioms unavailable

```lean
theorem stable_comparisons {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      (residual (K^2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (ε < residual (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `mode_straddles` · line 2499 · unverified · axioms unavailable

```lean
theorem mode_straddles {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((modalHeight n : ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2)+ε ∧
      K^2*n+shiftQ (K^2)-ε < ((modalHeight n : ℝ)+2)^2
```

- `eventual_floor_bounds` · line 2528 · unverified · axioms unavailable

```lean
theorem eventual_floor_bounds {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌊√(K^2*n+shiftQ (K^2)-ε)-1⌋ ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ ⌊√(K^2*n+shiftQ (K^2)+ε)-1⌋
```

- `formula_cross` · line 2549 · unverified · axioms unavailable

```lean
lemma formula_cross {s q r : ℝ} (hf : Formula s q r) {n h : ℕ} (hn : 1 ≤ n)
    (hh : r ≤ (h:ℝ)+1) :
    h < modalHeight n ↔ ((h:ℝ)+1-r)^2 ≤ s*n+q
```

- `mode_cross` · line 2557 · unverified · axioms unavailable

```lean
lemma mode_cross {s q : ℝ} {n h : ℕ}
    (h₁ : ((modalHeight n : ℝ)+1)^2 ≤ s*n+q+1)
    (h₂ : s*n+q-1 < ((modalHeight n : ℝ)+2)^2) :
    (((h:ℝ)+2)^2 ≤ s*n+q-1 → h < modalHeight n) ∧
    (h < modalHeight n → ((h:ℝ)+2)^2 ≤ s*n+q+1)
```

- `formula_dist` · line 2572 · unverified · axioms unavailable

```lean
lemma formula_dist {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) :
    ∀ᶠ h : ℕ in atTop, |(((h:ℝ)+1-r)^2-((h:ℝ)+2)^2) - (q-shiftQ (K^2))| ≤ 4
```

- `forced_r` · line 2605 · unverified · axioms unavailable

```lean
theorem forced_r {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) : r = -1
```

- `circle_return` · line 2623 · unverified · axioms unavailable

```lean
lemma circle_return (x : Circle) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (fun i => f i • x) atTop (𝓝 0)
```

- `square_return` · line 2646 · unverified · axioms unavailable

```lean
lemma square_return (x : Circle) (N : ℕ) :
    (0 : Circle) ∈ closure {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y}
```

- `tiny_square` · line 2677 · unverified · axioms unavailable

```lean
lemma tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : ℤ, |(m:ℝ)^2*α-z| < δ
```

- `square_grid` · line 2686 · unverified · axioms unavailable

```lean
lemma square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1)
    (hs' : d < δ^2/8) (ht : 1 ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ |(k:ℝ)^2*d-t| < δ
```

- `signed_grid` · line 2714 · unverified · axioms unavailable

```lean
lemma signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0)
    (hs : |d| < 1) (hs' : |d| < δ^2/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*d - j - β| < δ
```

- `irrational_squares` · line 2735 · unverified · axioms unavailable

```lean
lemma irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ n : ℤ, |(L:ℝ)^2*α - n - β| < δ
```

- `gap_hits` · line 2751 · unverified · axioms unavailable

```lean
theorem gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s)
    (huv : u < v) (N : ℕ) :
    ∃ n h : ℕ, N ≤ n ∧ u < ((h:ℝ)+2)^2-s*n ∧ ((h:ℝ)+2)^2-s*n < v
```

- `forced_q` · line 2771 · unverified · axioms unavailable

```lean
theorem forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) (hf : Formula (K^2) q r) : q = shiftQ (K^2)
```

- `exact_criterion` · line 2797 · unverified · axioms unavailable

```lean
theorem exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) :
    (∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) ↔ CloseChecks (K^2)
```

- `loss2_step` · line 2818 · unverified · axioms unavailable

```lean
lemma loss2_step (m k : ℝ) (hm : 0 < m) :
    loss2 m (k+1) = loss2 m k +
      (2*gap m k + 2*(gap m k)^3/3 + 2*(gap m k)^5/5)
```

- `log_step2` · line 2826 · unverified · axioms unavailable

```lean
lemma log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-3*v^7) ≤ (1-v)/(1+v) ∧
      (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3+2*v^5/5))
```

- `seventh` · line 2839 · unverified · axioms unavailable

```lean
lemma seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^8/m^7 + 3*(gap m k)^7 ≤ 3*(k+1)^8/m^7
```

- `ratio_sandwich` · line 2848 · unverified · axioms unavailable

```lean
lemma ratio_sandwich (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - 3*(k:ℝ)^8/(width n)^7) ≤ ratio n k ∧
      ratio n k ≤ exp (-loss2 (width n) k)
```

- `loss2_cast` · line 2870 · unverified · axioms unavailable

```lean
lemma loss2_cast (m k c : ℝ) (hm : 0 < m) :
    -loss2 m k - c*k^8/m^7 =
      -qarg m k + (-(qarg m k)^2/6 / m + logFix (qarg m k) m⁻¹ c / m^2)
```

- `exp_small_limit` · line 2881 · unverified · axioms unavailable

```lean
lemma exp_small_limit (hm : Tendsto m l atTop) (hu : Tendsto u l (𝓝 U))
    (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => m i ^ 2 * (exp (u i/m i+v i/m i^2) - (1+u i/m i))) l
      (𝓝 (V + U^2/2))
```

- `exp_ratio_limit` · line 2918 · unverified · axioms unavailable

```lean
lemma exp_ratio_limit (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 z)) (c : ℝ) :
    Tendsto (fun i => m i ^ 2 * (exp (-p i+(-(p i)^2/6/m i + logFix (p i) (m i)⁻¹ c/m i^2)) -
      exp (-p i)*(1-(p i)^2/(6*m i)))) l (𝓝 (exp (-z)*bSecond z))
```

- `bin_second` · line 2939 · unverified · axioms unavailable

```lean
lemma bin_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (ratio (n i) (k i) - exp (-t)*(1-t^2/(6*w)))) l (𝓝 (exp (-z)*bSecond z))
```

- `kernel_second` · line 2963 · unverified · axioms unavailable

```lean
lemma kernel_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (kernel (n i) (k i) - (leading t + corr t/w))) l (𝓝 (kernel2 z))
```

- `remainder_point` · line 3002 · unverified · axioms unavailable

```lean
lemma remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ)
    (hf : ∀ x, HasDerivAt f (ψ x * G x) x)
    (hg : ∀ x, HasDerivAt g (G x) x)
    (hn : ∀ x, p ≠ x → G x ≠ 0) :
    ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `fourth_remainder` · line 3025 · unverified · axioms unavailable

```lean
lemma fourth_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, leading p - cubic z (p-z) = lead4 c * ((p-z)^4/24)
```

- `second_remainder` · line 3041 · unverified · axioms unavailable

```lean
lemma second_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, corr p - (corr z + corr1 z*(p-z)) = corr2 c * ((p-z)^2/2)
```

- `tendsto_mid` · line 3050 · unverified · axioms unavailable

```lean
lemma tendsto_mid {c : ι → ℝ} (hp : Tendsto p l (𝓝 z))
    (hc : ∀ i, c i ∈ Set.uIcc z (p i)) : Tendsto c l (𝓝 z)
```

- `point_limit` · line 3060 · unverified · axioms unavailable

```lean
lemma point_limit {D : ℝ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z))
    (hd : Tendsto (fun i => width (n i) * (qarg (width (n i)) (k i) - z)^2) l (𝓝 D)) :
    Tendsto (fun i => (width (n i))^2 * (kernel (n i) (k i) -
      approx z (width (n i)) (qarg (width (n i)) (k i)-z))) l (𝓝 (pointCorrection z D))
```

- `tilt_square_limit` · line 3082 · unverified · axioms unavailable

```lean
lemma tilt_square_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => m i * (tilt (m i) (L i) a r)^2) l (𝓝 (4*(a^2*s)*r^2))
```

- `tendsto_zero_sq` · line 3093 · unverified · axioms unavailable

```lean
lemma tendsto_zero_sq {u : ι → ℝ} (hu : Tendsto (fun i => u i ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0)
```

- `tilt_limit` · line 3100 · unverified · axioms unavailable

```lean
lemma tilt_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => tilt (m i) (L i) a r) l (𝓝 0)
```

- `drift_limit` · line 3108 · unverified · axioms unavailable

```lean
lemma drift_limit (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => drift s (m i) (L i) a r) l (𝓝 (a^2*w+r^2))
```

- `offset_limit` · line 3112 · unverified · axioms unavailable

```lean
lemma offset_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) :
    Tendsto (fun i => width (n i)^2 * (kernel (n i) (k i) -
      approx (a^2*s) (width (n i)) (drift s (width (n i)) (L i) a r/width (n i) +
        tilt (width (n i)) (L i) a r))) l (𝓝 (pointCorrection (a^2*s) (4*(a^2*s)*r^2)))
```

- `extra_limit` · line 3155 · unverified · axioms unavailable

```lean
lemma extra_limit (hpos : ∀ i, 0 < m i) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => L i ^ 2-s*m i) l (𝓝 w))
    (a r : ℝ) :
    Tendsto (fun i =>
      let b := drift s (m i) (L i) a r
      let c := tilt (m i) (L i) a r
      (m i)^2 * ((approx (a^2*s) (m i) (b/m i+c) + approx (a^2*s) (m i) (b/m i-c))/2 -
        localApprox s (m i) (L i) a r)) l
      (𝓝 (extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2)))
```

- `pair_limit` · line 3186 · unverified · axioms unavailable

```lean
lemma pair_limit {k' : ι → ℕ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) (hk' : ∀ i, (k' i : ℝ) = a*L i-r) :
    Tendsto (fun i => width (n i)^2 *
      ((kernel (n i) (k i)+kernel (n i) (k' i))/2-localApprox s (width (n i)) (L i) a r))
      l (𝓝 (coefficient s w a r))
```

- `block_limit` · line 3214 · unverified · axioms unavailable

```lean
lemma block_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-s*width (n i)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => width (n i)^2 * (block (n i) (h i) j -
      model s (width (n i)) (h i+2) (j+1))) l (𝓝 (blockCorrection s w j))
```

- `second_expansion` · line 3232 · unverified · axioms unavailable

```lean
lemma second_expansion {K : ℝ} (hk : 0 < K) (hK : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-K^2*width (n i)) l (𝓝 w))
    (hh : ∀ᶠ i in l, 1 ≤ h i ∧ h i < n i ∧ Window (K^2) (width (n i)) (h i+2)) :
    Tendsto (fun i => width (n i)^2 * (comparison (n i) (h i) -
      (-curvature (K^2)*residual (K^2) (n i) (h i))/width (n i))) l
        (𝓝 (nextCoeff (K^2) w))
```

- `exp_eight_up` · line 3255 · unverified · axioms unavailable

```lean
lemma exp_eight_up : exp (8+7/100) ≤ 3400
```

- `two_lower` · line 3264 · unverified · axioms unavailable

```lean
lemma two_lower {s : ℝ} (hs : s ≤ 269/100) :
    exp (-s)/3400 ≤ exp (-(2^2*s))
```

- `base_tail` · line 3270 · unverified · axioms unavailable

```lean
lemma base_tail {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)))| ≤ 100*exp (-s)/10000
```

- `sharp_scale` · line 3295 · unverified · axioms unavailable

```lean
lemma sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100
```

- `sharp_tests` · line 3318 · unverified · axioms unavailable

```lean
lemma sharp_tests {s : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100) :
    -102/100 ≤ polyTest s (354/100) 1 ∧ 3900 ≤ polyTest s (354/100) 2 ∧
    polyTest s (365/100) 1 ≤ -174/100 ∧ polyTest s (365/100) 2 ≤ 4600
```

- `sharp_shift` · line 3332 · unverified · axioms unavailable

```lean
lemma sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    354/100 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 365/100
```

- `coeff_plain` · line 3363 · unverified · axioms unavailable

```lean
lemma coeff_plain (s w a r : ℝ) :
    coefficient s w a r = plain s w a r * exp (-(a^2*s))
```

- `abs_monomial` · line 3368 · unverified · axioms unavailable

```lean
lemma abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) (i j k l : ℕ) (hk : k+l ≤ 12) :
    -(3^i*4^j*a^12) ≤ s^i*w^j*a^k*r^l ∧ s^i*w^j*a^k*r^l ≤ 3^i*4^j*a^12
```

- `plain_bound` · line 3380 · unverified · axioms unavailable

```lean
lemma plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) : |plain s w a r| ≤ 20000*a^12
```

- `block_plain` · line 3419 · unverified · axioms unavailable

```lean
lemma block_plain (s q : ℝ) (j : ℕ) :
    blockCorrection s (q-5*s/2) j = plainBlock s q j * exp (-(((j:ℝ)+1)^2*s))
```

- `shifted_bound` · line 3423 · unverified · axioms unavailable

```lean
lemma shifted_bound {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) (i j : ℕ) :
    -((1/100)^i*(6/100)^j) ≤ (s-268/100)^i * (q-36/10)^j ∧
      (s-268/100)^i * (q-36/10)^j ≤ (1/100)^i*(6/100)^j
```

- `eval_block_0` · line 3432 · unverified · axioms unavailable

```lean
lemma eval_block_0 (s q : ℝ) :
    plainBlock s q 0 = (2)*s^2*q^2 +
    (-44/3)*s^3*q +
    (3001/120)*s^4 +
    (-14)*s*q^2 +
    (153/2)*s^2*q +
    (-2119/20)*s^3 +
    (35/2)*q^2 +
    (-205/2)*s*q +
    (1175/8)*s^2 +
    (2/3)*s^4*q +
    (-21/10)*s^5 +
    (20)*q +
    (-199/4)*s +
    (9/4) +
    (1/18)*s^6
```

- `bound_block_0` · line 3452 · unverified · axioms unavailable

```lean
lemma bound_block_0 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 0 ≤ 51/100
```

- `eval_block_1` · line 3459 · unverified · axioms unavailable

```lean
lemma eval_block_1 (s q : ℝ) :
    plainBlock s q 1 = (2048)*s^2*q^2 +
    (-57344/3)*s^3*q +
    (30336)*s^2*q +
    (675968/15)*s^4 +
    (-323136/5)*s^3 +
    (32680)*s^2 +
    (-3584)*s*q^2 +
    (-13280)*s*q +
    (-4696)*s +
    (1120)*q^2 +
    (1160)*q +
    (84) +
    (8192/3)*s^4*q +
    (-169984/15)*s^5 +
    (8192/9)*s^6
```

- `bound_block_1` · line 3479 · unverified · axioms unavailable

```lean
lemma bound_block_1 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 1 ≤ -2600
```

- `eval_block_2` · line 3486 · unverified · axioms unavailable

```lean
lemma eval_block_2 (s q : ℝ) :
    plainBlock s q 2 = (118098)*s^2*q^2 +
    (-1495908)*s^3*q +
    (2473497/2)*s^2*q +
    (195537483/40)*s^4 +
    (-78229719/20)*s^3 +
    (8690895/8)*s^2 +
    (-91854)*s*q^2 +
    (-557685/2)*s*q +
    (-347679/4)*s +
    (25515/2)*q^2 +
    (12960)*q +
    (3561/4) +
    (354294)*s^4*q +
    (-20608101/10)*s^5 +
    (531441/2)*s^6
```

- `bound_block_2` · line 3506 · unverified · axioms unavailable

```lean
lemma bound_block_2 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 2 ≤ 0
```

- `correction_tail` · line 3513 · unverified · axioms unavailable

```lean
lemma correction_tail {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    20000*((j:ℝ)+4)^14 * exp (-(((j:ℝ)+4)^2*s)) ≤ exp (-s)/1000 * (1/2)^j
```

- `tail_actual` · line 3542 · unverified · axioms unavailable

```lean
lemma tail_actual {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (j : ℕ) : |blockCorrection s (q-5*s/2) (j+3)| ≤ exp (-s)/1000*(1/2)^j
```

- `correction_neg` · line 3570 · unverified · axioms unavailable

```lean
theorem correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    nextCoeff (K^2) (shiftQ (K^2)-5*K^2/2) < 0
```

- `tau_pos` · line 3608 · unverified · axioms unavailable

```lean
lemma tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    0 < tau (K^2)
```

- `focus_rows` · line 3620 · unverified · axioms unavailable

```lean
lemma focus_rows (s : ℝ) : Tendsto Prod.fst (focus s) (atTop : Filter ℕ)
```

- `width_top` · line 3623 · unverified · axioms unavailable

```lean
lemma width_top : Tendsto width atTop atTop
```

- `focus_mem` · line 3629 · unverified · axioms unavailable

```lean
lemma focus_mem (s : ℝ) : ∀ᶠ p in focus s, p ∈ closeSet s
```

- `focus_zero` · line 3633 · unverified · axioms unavailable

```lean
lemma focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => residual (K^2) p.1 p.2) (focus (K^2)) (𝓝 0)
```

- `focus_limit` · line 3647 · unverified · axioms unavailable

```lean
lemma focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => normalized (K^2) p.1 p.2 - scaled (K^2) p.1 p.2)
      (focus (K^2)) (𝓝 (-tau (K^2)))
```

- `normalized_sign` · line 3668 · unverified · axioms unavailable

```lean
lemma normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    normalized (K^2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `close_estimate` · line 3674 · unverified · axioms unavailable

```lean
lemma close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n,h) ∈ closeSet (K^2) →
      (scaled (K^2) n h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `near_close` · line 3690 · unverified · axioms unavailable

```lean
lemma near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (he : Near (K^2) n h) : (n,h) ∈ closeSet (K^2)
```

- `timely` · line 3701 · unverified · axioms unavailable

```lean
lemma timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `grid_facts` · line 3727 · unverified · axioms unavailable

```lean
lemma grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) :
    h < previous (K^2) h ∧ 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 ∧
    residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h ∧
    grid (K^2) h ≤ scaled (K^2) (previous (K^2) h) h ∧
    scaled (K^2) (previous (K^2) h) h ≤ grid (K^2) h + 8 * remainder (K^2) h
```

- `previous_estimate` · line 3754 · unverified · axioms unavailable

```lean
lemma previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `rational_spacing` · line 3797 · unverified · axioms unavailable

```lean
lemma rational_spacing {s : ℝ} (hr : ¬ Irrational s) :
    ∃ d : ℝ, 0 < d ∧ ∀ n h : ℕ, 0 < residual s n h → d ≤ residual s n h
```

- `rational_grid` · line 3818 · unverified · axioms unavailable

```lean
lemma rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ¬ Irrational (K^2)) :
    Tendsto (grid (K^2)) atTop atTop
```

- `required_grid_gap` · line 3837 · unverified · axioms unavailable

```lean
theorem required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : ∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, tau (K^2)-ε ≤ grid (K^2) h
```

- `eventual_switches` · line 3851 · unverified · axioms unavailable

```lean
theorem eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) (hg : ∀ᶠ h : ℕ in atTop, tau (K^2)+ε < grid (K^2) h) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `all_large_columns` · line 3860 · unverified · axioms unavailable

```lean
lemma all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h < n →
      (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `eventually_unimodal` · line 3885 · unverified · axioms unavailable

```lean
theorem eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j < n →
      dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
      dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `between_rows` · line 3899 · unverified · axioms unavailable

```lean
theorem between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, guess (K^2) n ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `guess_step` · line 3923 · unverified · axioms unavailable

```lean
lemma guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) : guess (K^2) (n+1) ≤ guess (K^2) n + 1
```

- `guess_mono` · line 3942 · unverified · axioms unavailable

```lean
lemma guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (guess s)
```

- `exceptions` · line 3949 · unverified · axioms unavailable

```lean
theorem exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∃ H : ℕ, ∀ N : ℕ, (misses (K^2) N : ℝ) ≤ H + √(K^2*N+shiftQ (K^2))
```

- `density_one` · line 3979 · unverified · axioms unavailable

```lean
theorem density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N : ℝ)/N) atTop (𝓝 0)
```

- `fastB_cast` · line 4013 · unverified · axioms unavailable

```lean
lemma fastB_cast (n k : ℕ) : (fastB n k : ℝ) = B n k
```

- `double_diff` · line 4019 · unverified · axioms unavailable

```lean
lemma double_diff (n : ℕ) (k : ℤ) :
    (2*n+1:ℝ)*(2*n+2)*diff (B n) k =
      (4*(k:ℝ)^2-(2*n+2))*B (n+1) k
```

- `unit_cast` · line 4030 · unverified · axioms unavailable

```lean
lemma unit_cast (n a j : ℕ) :
    (unitTerm n (a+2) (j+1) : ℝ) = ((2*n+1:ℝ)*(2*n+2))*diff (B n) ((j+1:ℤ)*(a+2))
```

- `fastSum_eq` · line 4038 · unverified · axioms unavailable

```lean
lemma fastSum_eq (n L u : ℕ) :
    (fastSum n L u : ℝ) = ∑ j ∈ range u, (unitTerm n L (j+1) : ℝ)
```

- `strip_eq` · line 4044 · unverified · axioms unavailable

```lean
lemma strip_eq (n a : ℕ) :
    (strip n a : ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      (B n 0-B n 1-(W a (2*n) 1 : ℝ))
```

- `sign_exact` · line 4055 · unverified · axioms unavailable

```lean
lemma sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `exp_interval` · line 4067 · unverified · axioms unavailable

```lean
lemma exp_interval {x : ℝ} (hx : |x| ≤ 1) :
    let S
```

- `exp_close_bounds` · line 4081 · unverified · axioms unavailable

```lean
lemma exp_close_bounds {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    (31023325/10000 ≤ exp (3*s) ∧ exp (3*s) ≤ 31023328/10000) ∧
    (2047000000 ≤ exp (8*s) ∧ exp (8*s) ≤ 2048000000)
```

- `four_tail` · line 4114 · unverified · axioms unavailable

```lean
lemma four_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 4 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2 + f 3)| ≤ c * exp (-s)/2500000000
```

- `rel_exp` · line 4145 · unverified · axioms unavailable

```lean
lemma rel_exp {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    exp (-s)/3102.3328 ≤ exp (-(2^2*s)) ∧ exp (-(2^2*s)) ≤ exp (-s)/3102.3325 ∧
    exp (-s)/2048000000 ≤ exp (-(3^2*s)) ∧ exp (-(3^2*s)) ≤ exp (-s)/2047000000
```

- `base_tail3` · line 4153 · unverified · axioms unavailable

```lean
lemma base_tail3 {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)) + 9 * pol (3^2*s) * exp (-(3^2*s)))| ≤ 100*exp (-s)/2500000000
```

- `precise_scale` · line 4178 · unverified · axioms unavailable

```lean
lemma precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    sLo ≤ K^2 ∧ K^2 ≤ sHi
```

- `tight_tests` · line 4210 · unverified · axioms unavailable

```lean
lemma tight_tests {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    -1.37235 ≤ polyTest s qLo 1 ∧ 4257.33 ≤ polyTest s qLo 2 ∧ 355700 ≤ polyTest s qLo 3 ∧
    polyTest s qHi 1 ≤ -1.37264 ∧ polyTest s qHi 2 ≤ 4257.46 ∧ polyTest s qHi 3 ≤ 355800
```

- `test_tail3` · line 4226 · unverified · axioms unavailable

```lean
lemma test_tail3 {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)) + polyTest s q 3 * exp (-(3^2*s)))| ≤
      1000 * exp (-s)/2500000000
```

- `precise_shift` · line 4242 · unverified · axioms unavailable

```lean
theorem precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    qLo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ qHi
```

- `segment_spec` · line 4280 · unverified · axioms unavailable

```lean
lemma segment_spec (a j : ℕ) (hs : segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a+j) :
    verify h = true
```

- `checked_row` · line 4290 · unverified · axioms unavailable

```lean
lemma checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hv : verify h = true) :
    boundary (K^2) (shiftQ (K^2)) h = firstRow h ∧
    h+1 < firstRow h ∧
    dyckHeightCount (firstRow h) h < dyckHeightCount (firstRow h) (h+1) ∧
    dyckHeightCount (firstRow h-1) (h+1) ≤ dyckHeightCount (firstRow h-1) h
```

- `quartic_pos` · line 4322 · unverified · axioms unavailable

```lean
lemma quartic_pos {n : ℕ} {k : ℤ} (hk : 11*((n:ℝ)+2) ≤ 4*(k:ℝ)^2) :
    0 < quartic n k
```

- `descending_tail` · line 4333 · unverified · axioms unavailable

```lean
theorem descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n)
    (ht : 11*(n+2) ≤ 4*(h+2)^2) : dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `win_of_check` · line 4359 · unverified · axioms unavailable

```lean
lemma win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hv : verify h = true) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `tail_agrees` · line 4370 · unverified · axioms unavailable

```lean
lemma tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11*(n+2) ≤ 4*(h+2)^2) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `first_segment` · line 4380 · unverified · axioms unavailable

```lean
lemma first_segment : segment 1 64 = true
```

- `second_segment` · line 4382 · unverified · axioms unavailable

```lean
lemma second_segment : segment 65 36 = true
```

- `verified_prefix` · line 4384 · unverified · axioms unavailable

```lean
theorem verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : verify h = true
```

- `prefix_comparison` · line 4389 · unverified · axioms unavailable

```lean
theorem prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hu : n ≤ 3855) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `prefix_formula` · line 4398 · unverified · axioms unavailable

```lean
theorem prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3855) :
    0 ≤ K^2*n+shiftQ (K^2) ∧ (modalHeight n : ℤ) = guess (K^2) n
```

- `S_pos` · line 4434 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 4445 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 4466 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 4471 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 4476 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 4478 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 4482 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 4489 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 4498 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 4513 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `compute_fits` · line 4559 · unverified · axioms unavailable

```lean
lemma compute_fits {z b D T x e i j k : ℝ}
    {z' b' D' T' x' e' i' j' k' : Box}
    (hz : Fits z' z)
    (hb : Fits b' b)
    (hD : Fits D' D)
    (hT : Fits T' T)
    (hx : Fits x' x)
    (he : Fits e' e)
    (hi : Fits i' i)
    (hj : Fits j' j)
    (hk : Fits k' k)
    :
    let c
```

- `valid_three` · line 4647 · unverified · axioms unavailable

```lean
lemma valid_three : valid 10 ∧ valid 1000 ∧ valid 27000
```

- `bounds_three` · line 4650 · unverified · axioms unavailable

```lean
lemma bounds_three :
    (-14)*S ≤ 10*(headBox 10).lo ∧ 10*(headBox 10).hi ≤ -4*S ∧
    (-12)*S ≤ (headBox 1000).lo ∧ (headBox 1000).hi ≤ 12*S ∧
    (-400)*S ≤ (headBox 27000).lo ∧ (headBox 27000).hi ≤ 400*S
```

- `scale_fits` · line 4655 · unverified · axioms unavailable

```lean
lemma scale_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) : Fits scaleBox s
```

- `x_fits` · line 4659 · unverified · axioms unavailable

```lean
lemma x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3800) : Fits xBox x
```

- `w_fits` · line 4663 · unverified · axioms unavailable

```lean
lemma w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h t : ℕ) (ht : |residual (K^2) n h| ≤ t/10000) :
    Fits (wBox t) (((h:ℝ)+2)^2-K^2*width n)
```

- `rem_fits` · line 4676 · unverified · axioms unavailable

```lean
lemma rem_fits {y : ℝ} (hy : |y| ≤ 3) : Fits remBox y
```

- `err_fits` · line 4681 · unverified · axioms unavailable

```lean
lemma err_fits (a : ℕ) {e : ℝ} (he : -(3*(a:ℝ)^2)^4/20-1 ≤ e) (he' : e ≤ (3*(a:ℝ)^2)^2) :
    Fits (errBox a) e
```

- `mult_fits` · line 4686 · unverified · axioms unavailable

```lean
lemma mult_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    Fits (multBox a) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `valid.safe_at` · line 4705 · unverified · axioms unavailable

```lean
lemma valid.safe_at {t : ℕ} (hv : valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
    safe t a r
```

- `box_approx` · line 4725 · unverified · axioms unavailable

```lean
lemma box_approx {a r : ℕ} {sb wb xb : Box} (hsa : passes (boxes sb wb xb a r)) {s w x e : ℝ}
    (hs : Fits sb s) (hw : Fits wb w) (hx : Fits xb x)
    (he : Fits (errBox a) e) :
    ApproxBox (boxes sb wb xb a r).2.2 ((a:ℝ)^2*s) ((a:ℝ)^2*w+(r:ℝ)^2)
      (4*((a:ℝ)^2*s)*(r:ℝ)^2) (4*((a:ℝ)^2*w)*(r:ℝ)^2) x e
```

- `jet_bound` · line 4754 · unverified · axioms unavailable

```lean
lemma jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) :
    |exp c| ≤ 3
```

- `exp_jet` · line 4765 · unverified · axioms unavailable

```lean
lemma exp_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ exp p = 1 + p + p^2/2 + p^3*u/6
```

- `cosh_jet` · line 4788 · unverified · axioms unavailable

```lean
lemma cosh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ cosh p = 1 + p^2/2 + p^4/24 + p^6*u/720
```

- `sinh_jet` · line 4822 · unverified · axioms unavailable

```lean
lemma sinh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ sinh p = p + p^3/6 + p^5*u/120
```

- `expo_split` · line 4859 · unverified · axioms unavailable

```lean
lemma expo_split (x e z b d c : ℝ) (hc : c^2 = x*d) :
    let v
```

- `quart_split` · line 4869 · unverified · axioms unavailable

```lean
lemma quart_split (x z b D T c : ℝ) (hc : c^2 = x*(D+x*T)) :
    let P
```

- `mean_exp` · line 4878 · unverified · axioms unavailable

```lean
lemma mean_exp (z y u V W : ℝ) :
    (exp (-z+y+u)*(V+W)+exp (-z+y+(-u))*(V+(-W)))/2 =
    exp (-z)*exp y*(V*cosh u+W*sinh u)
```

- `cosh_expand` · line 4884 · unverified · axioms unavailable

```lean
lemma cosh_expand (x d D T B B1 i c : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (hi : cosh (c*B) = 1+(c*B)^2/2+(c*B)^4/24+(c*B)^6*i/720) :
    cosh (c*B) = 1+x*D/2+x^2*((T+d*B1*(B-1))/2+
      (d*d)*((B*B)*(B*B))/24*(1+x*d*(B*B)*i/30))
```

- `sinh_expand` · line 4893 · unverified · axioms unavailable

```lean
lemma sinh_expand (x d B j c : ℝ) (hc : c^2 = x*d)
    (hj : sinh (c*B) = c*B+(c*B)^3/6+(c*B)^5*j/120) :
    sinh (c*B) = c*B*(1+x*(d*(B*B)/6*(1+x*d*(B*B)*j/20)))
```

- `exp_expand` · line 4900 · unverified · axioms unavailable

```lean
lemma exp_expand (x A A0 A1 k : ℝ) (ha : A = A0+x*A1)
    (hk : exp (x*A) = 1+x*A+(x*A)^2/2+(x*A)^3*k/6) :
    exp (x*A) = 1+x*A0+x^2*(A1+(A*A)/2*(1+x*A*k/3))
```

- `inside_expand` · line 4906 · unverified · axioms unavailable

```lean
lemma inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (he : E = E0+x*E1) (ho : O = O0+x*O1) :
    let M
```

- `outer_expand` · line 4915 · unverified · axioms unavailable

```lean
lemma outer_expand (x A0 H P M N : ℝ) :
    (1+x*A0+x^2*H)*(P+x*(M+x*N)) =
    P+x*(M+A0*P)+x^2*(N+A0*(M+x*N)+H*(P+x*(M+x*N)))
```

- `localX_eq` · line 4921 · unverified · axioms unavailable

```lean
lemma localX_eq (z x b D : ℝ) :
    let P
```

- `sample_pair` · line 4932 · unverified · axioms unavailable

```lean
lemma sample_pair {bnd : Box} {z b D T x e c : ℝ}
    (h : ApproxBox bnd z b D T x e) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, Fits bnd R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `small_log` · line 4986 · unverified · axioms unavailable

```lean
lemma small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/6) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-2*v^7/5) ≤ (1-v)/(1+v)
```

- `seventh_tight` · line 4997 · unverified · axioms unavailable

```lean
lemma seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    k^8/20/m^7 + 2*(gap m k)^7/5 ≤ (k+1)^8/20/m^7
```

- `ratio_refined` · line 5005 · unverified · axioms unavailable

```lean
lemma ratio_refined (n k : ℕ) (hk : 6*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - (k:ℝ)^8/20/(width n)^7) ≤ ratio n k
```

- `ratio_pair` · line 5020 · unverified · axioms unavailable

```lean
lemma ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    exp (expo x (-U^4/20-1) p) ≤ ratio n k ∧ ratio n k ≤ exp (expo x (U^2) p)
```

- `Sharp.arg` · line 5060 · unverified · axioms unavailable

```lean
lemma Sharp.arg {s m L a r : ℝ} (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    5/2*a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ 3*a^2
```

- `quart_nonneg` · line 5084 · unverified · axioms unavailable

```lean
lemma quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ quart x p
```

- `ratio_weight` · line 5088 · unverified · axioms unavailable

```lean
lemma ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    (0 ≤ quart x p →
      sample x (-U^4/20-1) p ≤ kernel n k ∧ kernel n k ≤ sample x (U^2) p) ∧
    (quart x p ≤ 0 →
      sample x (U^2) p ≤ kernel n k ∧ kernel n k ≤ sample x (-U^4/20-1) p)
```

- `real_pair_sandwich` · line 5103 · unverified · axioms unavailable

```lean
lemma real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ}
    (h : Sharp s (width n) L) (hx : x = (width n)⁻¹)
    (ha : 1 ≤ a) (ha' : 36*(3*a^2) ≤ width n) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    let U
```

- `fit_sandwich` · line 5138 · unverified · axioms unavailable

```lean
lemma fit_sandwich {b : Box} {u v y : ℝ} (hu : Fits b u) (hv : Fits b v)
    (h : u ≤ y ∧ y ≤ v) : Fits b y
```

- `scaled_sample` · line 5145 · unverified · axioms unavailable

```lean
lemma scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : Box}
    (h : Sharp s m L) (hs : Fits sb s) (hw : Fits wb (L^2-s*m)) (hx : Fits xb m⁻¹)
    (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s))) (hsa : passes (boxes sb wb xb a r))
    {e : ℝ} (he : Fits (errBox a) e) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r))
```

- `paired_box` · line 5182 · unverified · axioms unavailable

```lean
lemma paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : Box}
    (h : Sharp s (width n) L) (hsc : Fits sb s) (hw : Fits wb (L^2-s*width n))
    (hx : Fits xb (width n)⁻¹) (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s)))
    (hsa : passes (boxes sb wb xb a r)) (ha : 36*(3*(a:ℝ)^2) ≤ width n) (hr : r < a)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r))
```

- `piece_fits` · line 5214 · unverified · axioms unavailable

```lean
lemma piece_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t)
    (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
    Fits (unitBox t (j+1) r) (piece s n h j r)
```

- `measured_eq` · line 5232 · unverified · axioms unavailable

```lean
lemma measured_eq (s : ℝ) (n h j : ℕ) :
    measured s n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), piece s n h j (u-v+(v-u))
```

- `head_fits` · line 5261 · unverified · axioms unavailable

```lean
lemma head_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t) :
    Fits (headBox t) (∑ j ∈ range 4, measured s n h j)
```

- `Sharp.weight` · line 5292 · unverified · axioms unavailable

```lean
lemma Sharp.weight {s m L a : ℝ} (h : Sharp s m L) : exp (-(a^2*s)) ≤ sharpWeight a
```

- `sharp_kernel_window` · line 5301 · unverified · axioms unavailable

```lean
lemma sharp_kernel_window {n k : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_pair_estimate` · line 5315 · unverified · axioms unavailable

```lean
lemma sharp_pair_estimate {n k l : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_block_estimate` · line 5336 · unverified · axioms unavailable

```lean
lemma sharp_block_estimate {n h j : ℕ} (hw : Sharp s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ sharpCost (j+1)/(width n)^2
```

- `sharpCost_eq` · line 5364 · unverified · axioms unavailable

```lean
lemma sharpCost_eq (a : ℝ) : sharpCost a = 6000000000*a^14*exp (-(5/2*a^2))
```

- `sharp_tail` · line 5368 · unverified · axioms unavailable

```lean
lemma sharp_tail (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+5) ≤ exp (-s)/1000 * (1/2)^j
```

- `measured_tail` · line 5399 · unverified · axioms unavailable

```lean
lemma measured_tail {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+4)| ≤ 1/1000*(1/2)^j
```

- `measured_sum` · line 5416 · unverified · axioms unavailable

```lean
lemma measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    HasSum (measured (K^2) n h) (adjustment (K^2) n h)
```

- `effective_tail` · line 5428 · unverified · axioms unavailable

```lean
lemma effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j| ≤ 1/500
```

- `slope_term_bound` · line 5443 · unverified · axioms unavailable

```lean
lemma slope_term_bound (hs : 8/3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
    |slopeTerm s a| ≤ 200*(a^10 * exp (-(a^2*s)))
```

- `slope_scale_bound` · line 5461 · unverified · axioms unavailable

```lean
lemma slope_scale_bound (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    8 ≤ slopeScale s ∧ slopeScale s ≤ 9
```

- `fit_bounds` · line 5483 · unverified · axioms unavailable

```lean
lemma fit_bounds {b : Box} {v : ℝ} {l u p : ℤ} (h : Fits b v) (hp : 0 < p)
    (hl : l*S ≤ p*b.lo) (hu : p*b.hi ≤ u*S) :
    l ≤ (p:ℝ)*v ∧ (p:ℝ)*v ≤ u
```

- `adjustment_bounds` · line 5497 · unverified · axioms unavailable

```lean
lemma adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    (|residual (K^2) n h| ≤ 0.001 →
      -1.41 ≤ adjustment (K^2) n h ∧ adjustment (K^2) n h ≤ -0.39) ∧
    (|residual (K^2) n h| ≤ 0.1 → |adjustment (K^2) n h| ≤ 13) ∧
    (|residual (K^2) n h| ≤ 2.7 → |adjustment (K^2) n h| ≤ 401)
```

- `switch_estimates` · line 5526 · unverified · axioms unavailable

```lean
lemma switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hb : SwitchRow (K^2) n h) :
    Sharp (K^2) (width n) (h+2) ∧ |residual (K^2) n h| ≤ 2.7
```

- `sign_arithmetic` · line 5547 · unverified · axioms unavailable

```lean
lemma sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
    (h₁ : |R| ≤ 0.001 → -1.41 ≤ V - C*(m*R) ∧ V - C*(m*R) ≤ -0.39)
    (h₂ : |R| ≤ 0.1 → |V - C*(m*R)| ≤ 13) (h₃ : |V - C*(m*R)| ≤ 401) :
    (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V)
```

- `observed_sign` · line 5577 · unverified · axioms unavailable

```lean
lemma observed_sign (s : ℝ) (n h : ℕ) : observed s n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `switch_signs` · line 5582 · unverified · axioms unavailable

```lean
theorem switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : SwitchRow (K^2) n h) :
    (scaled (K^2) n h ≤ 0.04 → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (0.18 ≤ scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `all_timely` · line 5593 · unverified · axioms unavailable

```lean
theorem all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 1 ≤ h) :
    let n
```

- `extra_certificate` · line 5609 · unverified · axioms unavailable

```lean
lemma extra_certificate : valid 54000 ∧ (-1100)*S ≤ (headBox 54000).lo ∧
    (headBox 54000).hi ≤ 1100*S
```

- `two_before` · line 5612 · unverified · axioms unavailable

```lean
lemma two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `column_bounds` · line 5649 · unverified · axioms unavailable

```lean
theorem column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `unimodal` · line 5665 · unverified · axioms unavailable

```lean
theorem unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
    (h₄ : dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `all_rows` · line 5675 · unverified · axioms unavailable

```lean
theorem all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hp : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n : ℤ) ∧ (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `rational_repeat` · line 5704 · unverified · axioms unavailable

```lean
lemma rational_repeat (hp : 0 < s) (hi : ¬ Irrational s) (n h N : ℕ) :
    ∃ i j : ℕ, N < i ∧ ((j:ℝ)+2)^2-s*i = ((h:ℝ)+2)^2-s*n
```

- `exact_residual` · line 5727 · unverified · axioms unavailable

```lean
lemma exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
    residual (K^2) n h ≤ 0
```

- `forced_prediction` · line 5751 · unverified · axioms unavailable

```lean
theorem forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n : ℕ) (hn : 1 ≤ n) : (modalHeight n:ℤ) = guess (K^2) n
```

- `law_iff_switches` · line 5768 · unverified · axioms unavailable

```lean
theorem law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `before_boundary` · line 5781 · unverified · axioms unavailable

```lean
lemma before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    h < previous (K^2) h ∧ previous (K^2) h + 1 = boundary (K^2) (shiftQ (K^2)) h
```

- `late_iff` · line 5790 · unverified · axioms unavailable

```lean
lemma late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    lateTest (K^2) h ↔ dyckHeightCount (previous (K^2) h) (h+1) ≤
      dyckHeightCount (previous (K^2) h) h
```

- `late_bounds` · line 5796 · unverified · axioms unavailable

```lean
theorem late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    (lateTest (K^2) h → 0.039 ≤ grid (K^2) h) ∧
    (0.18 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `law_iff_late` · line 5812 · unverified · axioms unavailable

```lean
theorem law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → lateTest (K^2) h
```

- `effective_reduction` · line 5831 · unverified · axioms unavailable

```lean
theorem effective_reduction {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `of_grid_bound` · line 5843 · unverified · axioms unavailable

```lean
theorem of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 100 < h → 0.18 ≤ grid (K^2) h) : Law
```

- `powers_ok` · line 5857 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 5868 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 5885 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 280, v^k/k.factorial)
```

- `ev_ok` · line 5900 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 5925 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 5930 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 5940 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 5964 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 5980 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 20).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 20).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 20).lo ∧
    (firstBoxes (testB betweenS rightQ) 20).hi < -(10^15)
```

- `far_terms` · line 5986 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+21)^10*exp (-(((j:ℝ)+21)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 6017 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 20 + ⟨-2,2⟩) v
```

- `base_eval` · line 6049 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 20 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 6071 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 20 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 6085 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 6092 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 6101 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 6105 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 6112 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 6117 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `clearRun_spec` · line 6214 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 6224 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 6249 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 6272 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 6280 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 6305 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 6321 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 6343 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 6351 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 6363 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 6396 · unverified · axioms unavailable

```lean
lemma covered : 18*10^99 < limit
```

- `certified_200` · line 6398 · unverified · axioms unavailable

```lean
theorem certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^200) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `unbounded_test` · line 6414 · unverified · axioms unavailable

```lean
theorem unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `tail13` · line 6467 · unverified · axioms unavailable

```lean
lemma tail13 (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+14) ≤ exp (-s)/(2*10^180) * (1/2)^j
```

- `measured13` · line 6498 · unverified · axioms unavailable

```lean
lemma measured13 {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+13)| ≤ 1/(2*10^180)*(1/2)^j
```

- `effective13` · line 6511 · unverified · axioms unavailable

```lean
lemma effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j| ≤ 1/10^180
```

- `audit_ok` · line 6526 · unverified · axioms unavailable

```lean
lemma audit_ok (a b : ℕ) (h : audit a b = true) (r : ℕ) (hr : r < b) :
    passes (boxes betweenS narrowW tinyX a r)
```

- `tested_ok` · line 6536 · unverified · axioms unavailable

```lean
lemma tested_ok (n : ℕ) (h : tested n = true) (j r : ℕ) (hj : j < n) (hr : r ≤ j) :
    passes (boxes betweenS narrowW tinyX (j+1) r)
```

- `sumB_ok` · line 6546 · unverified · axioms unavailable

```lean
lemma sumB_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j, j < n → Fits (f j) (g j)) : Fits (sumB f n) (∑ j ∈ range n, g j)
```

- `fine_power` · line 6554 · unverified · axioms unavailable

```lean
lemma fine_power (hs : Fits betweenS s) (hl : 2 ≤ s) (hu : s ≤ 3)
    {a : ℕ} (ha : 1 ≤ a) :
    Fits (powers (evBox betweenS) (a^2-1)) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `precise_piece` · line 6562 · unverified · axioms unavailable

```lean
lemma precise_piece {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true)
    (j r : ℕ) (hj : j < 13) (hr : r ≤ j) :
    Fits (fineUnit (j+1) r) (piece s n h j r)
```

- `double_eq` · line 6580 · unverified · axioms unavailable

```lean
lemma double_eq (f : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, f (u-v+(v-u))) =
    ∑ u ∈ range n, (f 0 + 2*∑ v ∈ range u, f (v+1))
```

- `total_fit` · line 6597 · unverified · axioms unavailable

```lean
lemma total_fit {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true) :
    Fits total (∑ j ∈ range 13, measured s n h j)
```

- `slope_fit` · line 6613 · unverified · axioms unavailable

```lean
lemma slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits slopeBox (-curvature (K^2))
```

- `close_input` · line 6623 · unverified · axioms unavailable

```lean
lemma close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) :
    let n
```

- `cutoff_fit` · line 6671 · unverified · axioms unavailable

```lean
lemma cutoff_fit (i : ℤ) : Fits (edge i) (cutoff i)
```

- `threshold_fit` · line 6675 · unverified · axioms unavailable

```lean
lemma threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18)
    (hv : tested 13 = true) (i : ℤ) :
    let n
```

- `sign_cut` · line 6699 · unverified · axioms unavailable

```lean
lemma sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) (hc : Certificate) :
    let n
```

- `edge_bounds` · line 6727 · unverified · axioms unavailable

```lean
lemma edge_bounds :
    cutoff 2 < 0.18 ∧ cutoff (-2) + 1/10^190 ≤ cutoff (-1) ∧
    0.10471295192345 < cutoff (-2) ∧ cutoff 2 < 0.10471295192346
```

- `sharp_late` · line 6732 · unverified · axioms unavailable

```lean
lemma sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hc : Certificate) :
    (lateTest (K^2) h → cutoff (-2) < grid (K^2) h) ∧
    (cutoff 2 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `with_cutoff` · line 6748 · unverified · axioms unavailable

```lean
lemma with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Certificate) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `width_cutoff` · line 6765 · unverified · axioms unavailable

```lean
lemma width_cutoff : cutoff 2 - cutoff (-2) = 4/10^160
```

- `tight_cert` · line 6771 · unverified · axioms unavailable

```lean
lemma tight_cert :
    tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo
```

- `exact_test` · line 6774 · unverified · axioms unavailable

```lean
theorem exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `sufficient_gap` · line 6779 · unverified · axioms unavailable

```lean
theorem sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 18*10^99 < h+2 → cutoff 2 ≤ grid (K^2) h) : Law
```

- `residual_small` · line 6796 · unverified · axioms unavailable

```lean
lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2
```

- `triangle` · line 6819 · unverified · axioms unavailable

```lean
lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2)
```

- `rational_cert` · line 6863 · unverified · axioms unavailable

```lean
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S
```

- `rational_est` · line 6867 · unverified · axioms unavailable

```lean
lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149
```

- `separated` · line 6881 · unverified · axioms unavailable

```lean
lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150)
```

- `isolated` · line 6913 · unverified · axioms unavailable

```lean
theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49)
```

- `irr_sep` · line 6924 · unverified · axioms unavailable

```lean
lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ
```

- `sparse_all` · line 6950 · unverified · axioms unavailable

```lean
theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D
```

- `miss_position` · line 6968 · unverified · axioms unavailable

```lean
lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h
```

- `sort_three` · line 7007 · unverified · axioms unavailable

```lean
lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `sparse_card` · line 7022 · unverified · axioms unavailable

```lean
lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1)
```

- `sparse_misses` · line 7041 · unverified · axioms unavailable

```lean
lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1)
```

- `sparse_estimate` · line 7078 · unverified · axioms unavailable

```lean
lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ)
```

- `uniform_exceptions` · line 7104 · unverified · axioms unavailable

```lean
theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49
```

- `negligible` · line 7110 · unverified · axioms unavailable

```lean
theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0)
```

- `record_exists` · line 7143 · unverified · axioms unavailable

```lean
lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1)
```

- `class_forced` · line 7165 · unverified · axioms unavailable

```lean
lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋
```

- `record_coprime` · line 7188 · unverified · axioms unavailable

```lean
lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs
```

- `unique_class` · line 7206 · unverified · axioms unavailable

```lean
lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)]
```

- `check_star` · line 7217 · unverified · axioms unavailable

```lean
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S
```

- `star_est` · line 7221 · unverified · axioms unavailable

```lean
lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200
```

- `record_large` · line 7235 · unverified · axioms unavailable

```lean
lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m
```

- `candidate_exists` · line 7265 · unverified · axioms unavailable

```lean
lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2)
```

- `record_criterion` · line 7299 · unverified · axioms unavailable

```lean
theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `record_opposite` · line 7317 · unverified · axioms unavailable

```lean
lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0
```

- `records_double` · line 7344 · unverified · axioms unavailable

```lean
theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k
```

- `determinant_ne` · line 7354 · unverified · axioms unavailable

```lean
lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0
```

- `candidate_span` · line 7372 · unverified · axioms unavailable

```lean
lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n
```

- `candidate_unique` · line 7393 · unverified · axioms unavailable

```lean
lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y
```

- `later_record` · line 7409 · unverified · axioms unavailable

```lean
lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n
```

- `finite_step` · line 7428 · unverified · axioms unavailable

```lean
theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite
```

- `sparse_criterion` · line 7443 · unverified · axioms unavailable

```lean
theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `rootClass_spec` · line 7460 · unverified · axioms unavailable

```lean
lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]
```

- `candidate_mod` · line 7485 · unverified · axioms unavailable

```lean
lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m
```

- `candidate_index` · line 7496 · unverified · axioms unavailable

```lean
lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n
```

- `final_criterion` · line 7517 · unverified · axioms unavailable

```lean
theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j
```

- `by_records` · line 7532 · unverified · axioms unavailable

```lean
theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `first_best` · line 7548 · unverified · axioms unavailable

```lean
lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n
```

- `best_step` · line 7563 · unverified · axioms unavailable

```lean
lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ)
```

- `best_convergent` · line 7629 · unverified · axioms unavailable

```lean
lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n
```

- `record_convergent` · line 7646 · unverified · axioms unavailable

```lean
theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m
```

- `convergent_criterion` · line 7659 · unverified · axioms unavailable

```lean
theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m
```

- `sufficient_nonsquare` · line 7670 · unverified · axioms unavailable

```lean
theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law
```

- `empirical_shift_fails` · line 7691 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

- `empirical_example` · line 7717 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

- `law_through_200` · line 7745 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 7753 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

### [`Opt.lean`](lean/unverified/Opt.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

- `test1` · line 93 · unverified · axioms unavailable

```lean
lemma test1 : Block 1440 1460
```

- `test2` · line 94 · unverified · axioms unavailable

```lean
lemma test2 : Block 1440 1600
```

### [`Pair.lean`](lean/unverified/Pair.lean)

**unverified (not standalone, imports `Inputs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Inputs'

- `sample_error` · line 19 · unverified · axioms unavailable

```lean
lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a
```

- `pair_error` · line 64 · unverified · axioms unavailable

```lean
lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a
```

### [`Pending.lean`](lean/unverified/Pending.lean)

**unverified (not standalone, imports `All.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'All'

- `OMA.solution` · line 2 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a259899_R1.H3
```

### [`Phase.lean`](lean/unverified/Phase.lean)

**unverified (not standalone, imports `Torus.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Torus'

- `steps` · line 6 · unverified · axioms unavailable

```lean
lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r
```

- `forward` · line 19 · unverified · axioms unavailable

```lean
lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1
```

- `joint_phase` · line 33 · unverified · axioms unavailable

```lean
lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε
```

### [`Prec.lean`](lean/unverified/Prec.lean)

**unverified (not standalone, imports `Scale.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Scale'

- `S_pos` · line 8 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 19 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 40 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 45 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 50 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 52 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 56 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 63 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 72 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 87 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `powers_ok` · line 112 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 123 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 141 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 900, v^k/k.factorial)
```

- `ev_ok` · line 156 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 180 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 185 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 195 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 219 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

### [`Prefix.lean`](lean/unverified/Prefix.lean)

**unverified (not standalone, imports `Squeeze.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Squeeze'

- `local_recurrence` · line 10 · unverified · axioms unavailable

```lean
lemma local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → x (K^2) L ≤ first L) :
    RepeatsThrough N
```

- `prefix_recurs` · line 40 · unverified · axioms unavailable

```lean
theorem prefix_recurs {N : ℕ} (hN : N+2 < Wide.Lattice.limit) : RepeatsThrough N
```

### [`Proximity.lean`](lean/unverified/Proximity.lean)

**unverified (not standalone, imports `Extent.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Extent'

- `near_height` · line 7 · unverified · axioms unavailable

```lean
lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J
```

- `distant` · line 22 · unverified · axioms unavailable

```lean
lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j
```

- `onset` · line 48 · unverified · axioms unavailable

```lean
lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i
```

### [`QCheck.lean`](lean/unverified/QCheck.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

No named theorems or lemmas found.

### [`Quick.lean`](lean/unverified/Quick.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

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

### [`RDefs.lean`](lean/unverified/RDefs.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `least_peak` · line 72 · unverified · axioms unavailable

```lean
lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

### [`Rational.lean`](lean/unverified/Rational.lean)

**unverified (not standalone, imports `Results.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Results'

- `exp_pair` · line 27 · unverified · axioms unavailable

```lean
lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k
```

- `lower_lim` · line 44 · unverified · axioms unavailable

```lean
lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x)))
```

- `upper_lim` · line 47 · unverified · axioms unavailable

```lean
lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x)))
```

- `error_lim` · line 51 · unverified · axioms unavailable

```lean
lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0)
```

- `bmono` · line 56 · unverified · axioms unavailable

```lean
lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n
```

- `cmono` · line 64 · unverified · axioms unavailable

```lean
lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n
```

- `bcont` · line 74 · unverified · axioms unavailable

```lean
lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n)
```

- `ccont` · line 80 · unverified · axioms unavailable

```lean
lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n)
```

- `bfull` · line 87 · unverified · axioms unavailable

```lean
lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1)
```

- `cfull` · line 98 · unverified · axioms unavailable

```lean
lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1)
```

- `bsum` · line 112 · unverified · axioms unavailable

```lean
lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x)
```

- `csum` · line 118 · unverified · axioms unavailable

```lean
lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v)
```

- `tail_est` · line 127 · unverified · axioms unavailable

```lean
lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n
```

- `best` · line 148 · unverified · axioms unavailable

```lean
lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `cest` · line 168 · unverified · axioms unavailable

```lean
lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `base_sign` · line 176 · unverified · axioms unavailable

```lean
lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x)
```

### [`ReduceTest.lean`](lean/unverified/ReduceTest.lean)

**unverified (not standalone, imports `RDefs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RDefs'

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

### [`ReductionSteps.lean`](lean/unverified/ReductionSteps.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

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

- `spectral_step` · line 213 · unverified · axioms unavailable

```lean
theorem spectral_step : H1
```

- `analytic_step` · line 220 · unverified · axioms unavailable

```lean
theorem analytic_step : H2
```

- `integer_step` · line 234 · unverified · axioms unavailable

```lean
theorem integer_step : H3 ↔ Repeat.Twice
```

- `exact_remaining` · line 236 · unverified · axioms unavailable

```lean
theorem exact_remaining : H3 ↔ OMA.R_oeis_a259899_R1.H3
```

- `verified_blocks` · line 239 · unverified · axioms unavailable

```lean
theorem verified_blocks : ∀ N : ℕ, N ≤ 10^2048 → ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → Repeat.letter (L+d) = Repeat.letter L
```

### [`Results.lean`](lean/unverified/Results.lean)

**unverified (not standalone, imports `Finite.lean`, `Small.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Small'

- `through_1000` · line 7 · unverified · axioms unavailable

```lean
theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `integer_test` · line 17 · unverified · axioms unavailable

```lean
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^499 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

### [`Return.lean`](lean/unverified/Return.lean)

**unverified (not standalone, imports `Word.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Word'

- `affine` · line 9 · unverified · axioms unavailable

```lean
lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b
```

- `near_top` · line 38 · unverified · axioms unavailable

```lean
lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε
```

- `flat` · line 47 · unverified · axioms unavailable

```lean
lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε
```

- `of_recurrent` · line 66 · unverified · axioms unavailable

```lean
theorem of_recurrent (h : Recurrent) : H3
```

- `recurrence_criterion` · line 100 · unverified · axioms unavailable

```lean
theorem recurrence_criterion : H3 ↔ Recurrent
```

- `twice_criterion` · line 105 · unverified · axioms unavailable

```lean
theorem twice_criterion : H3 ↔ Twice
```

### [`Reverse.lean`](lean/unverified/Reverse.lean)

**unverified (not standalone, imports `Stride.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Stride'

- `area0` · line 7 · unverified · axioms unavailable

```lean
lemma area0 (s : ℝ) (L d : ℕ) :
    let a
```

- `area0_bound` · line 20 · unverified · axioms unavailable

```lean
lemma area0_bound {L d a b c : ℝ}
    (hl : 0 ≤ L) (hd : huge ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : (L+d)^2*(a+3*c) < 0.42) (hv : (L+d)^2*b < 0.105) :
    |d*(4*b-3*a-c) - 2*L*(c-2*b+a)| < 1
```

- `first_lower` · line 43 · unverified · axioms unavailable

```lean
lemma first_lower {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) : 0.08 < ((L:ℝ)^2+10)*(r (K^2) L+1)
```

- `curved0` · line 52 · unverified · axioms unavailable

```lean
lemma curved0 {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ L^2*x) (hy : (L+d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+2*d)^2*z) :
    d*(4*y-3*x-z) - 2*L*(z-2*y+x) ≠ 0
```

### [`Roots.lean`](lean/unverified/Roots.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Rows.lean`](lean/unverified/Rows.lean)

**unverified (not standalone, imports `Dual.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Dual'

- `good` · line 12 · unverified · axioms unavailable

```lean
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(S:ℤ) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < S
```

- `bound` · line 20 · unverified · axioms unavailable

```lean
lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 1
```

- `lower_bound` · line 32 · unverified · axioms unavailable

```lean
lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.4 < (T:ℝ)*|K^2*d-z|
```

- `small` · line 52 · unverified · axioms unavailable

```lean
lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105
```

- `separation` · line 61 · unverified · axioms unavailable

```lean
theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^1000 < j
```

- `strict_short` · line 72 · unverified · axioms unavailable

```lean
theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^1000) :
    K^2 < (chord i j : ℝ)
```

### [`Scale.lean`](lean/unverified/Scale.lean)

**unverified (not standalone, imports `First.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'First'

- `dilate_phase` · line 6 · unverified · axioms unavailable

```lean
lemma dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ ∃ z : ℤ, 0 ≤ z-((D:ℝ)^2-1)*α ∧ z-((D:ℝ)^2-1)*α < δ
```

- `x_mul` · line 28 · unverified · axioms unavailable

```lean
lemma x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
    x s (D*L) = x s L + ((z:ℝ) - delta s D z)*L^2
```

- `large` · line 40 · unverified · axioms unavailable

```lean
lemma large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D*L
```

- `match_gain` · line 46 · unverified · axioms unavailable

```lean
lemma match_gain (ht : H3) {L : ℕ} (hl : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, 1 ≤ D → ∀ z : ℤ,
      0 ≤ delta (K^2) D z → delta (K^2) D z < ε → gain D L = z*L^2
```

- `pair_repeat` · line 65 · unverified · axioms unavailable

```lean
theorem pair_repeat (ht : H3) (L J N : ℕ) (hl : 3 ≤ L) (hj : 3 ≤ J) :
    ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧ ∃ z : ℤ, gain D L = z*L^2 ∧ gain D J = z*J^2
```

- `from_pairs` · line 73 · unverified · axioms unavailable

```lean
theorem from_pairs (hp : Balanced) : H3
```

- `integer_criterion` · line 104 · unverified · axioms unavailable

```lean
theorem integer_criterion : H3 ↔ Balanced
```

### [`Screen.lean`](lean/unverified/Screen.lean)

**unverified (not standalone, imports `Total2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Total2'

- `state_of_small` · line 9 · unverified · axioms unavailable

```lean
lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h
```

- `down_scaled` · line 42 · unverified · axioms unavailable

```lean
lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105
```

- `up_scaled` · line 51 · unverified · axioms unavailable

```lean
lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n
```

### [`Sieve.lean`](lean/unverified/Sieve.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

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

### [`Sign.lean`](lean/unverified/Sign.lean)

**unverified (not standalone, imports `Prec.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prec'

- `sign_cert` · line 9 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 43).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 43).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 43).lo ∧
    (firstBoxes (testB betweenS rightQ) 43).hi < -(10^15)
```

- `far_terms` · line 15 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+44)^10*exp (-(((j:ℝ)+44)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 46 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 44 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 43 + ⟨-2,2⟩) v
```

- `base_eval` · line 78 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 43 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 100 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 43 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 114 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 121 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 130 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 134 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 141 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 146 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

### [`Small.lean`](lean/unverified/Small.lean)

**unverified (not standalone, imports `Sparse.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sparse'

- `small_check` · line 13 · unverified · axioms unavailable

```lean
lemma small_check : ∀ h ∈ Icc 1 100, guard h
```

- `slope_bounds` · line 15 · unverified · axioms unavailable

```lean
lemma slope_bounds :
    0 < cutoff (-2) ∧ cutoff (-2) < cutoff 3 ∧ cutoff 3 < 0.105 ∧
      cutoff 3 = cutoff 2 + 1/10^160 ∧ cutoff 3 - cutoff (-2) = 5/10^160
```

- `small_residual` · line 23 · unverified · axioms unavailable

```lean
lemma small_residual {h n : ℕ} (hh : 1 ≤ h) (hu : h ≤ 100)
    (hn : n = previous (K^2) h) : 0.105 < ((n:ℝ)+3)*residual (K^2) n h
```

- `previous_grid` · line 41 · unverified · axioms unavailable

```lean
lemma previous_grid {n h : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) :
    grid (K^2) h ≤ ((n:ℝ)+3)*residual (K^2) n h ∧
    (n:ℝ)*residual (K^2) n h ≤ grid (K^2) h
```

- `lower_aux` · line 56 · unverified · axioms unavailable

```lean
lemma lower_aux {n h : ℕ} (hh : 1 ≤ h)
    (hl : n = previous (K^2) h)
    (hw : h < n → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n h
```

- `lower_residual` · line 73 · unverified · axioms unavailable

```lean
lemma lower_residual {n : ℕ} (hn : 1 ≤ n) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n (modalHeight n)
```

- `upper_residual` · line 93 · unverified · axioms unavailable

```lean
lemma upper_residual {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+3)*Gaps.R (K^2) n ≤ cutoff 3
```

- `bracket` · line 123 · unverified · axioms unavailable

```lean
theorem bracket {n : ℕ} (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ refined (K^2) (cutoff 3) n
```

- `exact_prediction` · line 145 · unverified · axioms unavailable

```lean
theorem exact_prediction :
    H3 ↔ ∀ n : ℕ, 1 ≤ n → (modalHeight n:ℤ) = guess (K^2) n
```

- `prediction_mono` · line 159 · unverified · axioms unavailable

```lean
lemma prediction_mono {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    guess (K^2) n ≤ refined (K^2) c n
```

- `necessary` · line 166 · unverified · axioms unavailable

```lean
theorem necessary (ht : H3) (n : ℕ) (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n = guess (K^2) n
```

- `sufficient` · line 171 · unverified · axioms unavailable

```lean
theorem sufficient (ht : ∀ n : ℕ, 1 ≤ n → refined (K^2) (cutoff 3) n = guess (K^2) n) : H3
```

- `uniform_envelope` · line 177 · unverified · axioms unavailable

```lean
theorem uniform_envelope :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      0 < q ∧ 0.10471295192345 < c ∧ c < 0.10471295192346 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+c/((n:ℝ)+3))-1⌋ ≤ (m:ℤ) ∧
        (m:ℤ) ≤ ⌊√(K^2*n+q+(c+5/10^160)/((n:ℝ)+3))-1⌋ ∧
        Local.Left n m ∧ Local.Right n m
```

### [`Sparse.lean`](lean/unverified/Sparse.lean)

**unverified (not standalone, imports `Gaps.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Gaps'

- `choose_scale` · line 9 · unverified · axioms unavailable

```lean
lemma choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*e < 1) (h₂ : 100*(C:ℝ)^4*d*e < 1) :
    ∃ M : ℕ, N ≤ M ∧ 10*(C:ℝ)^2*d < (M:ℝ) ∧
      1 ≤ 10*(C:ℝ)^2*M*e ∧ 10*(C:ℝ)^2*M*e < 2
```

- `integer_separation` · line 35 · unverified · axioms unavailable

```lean
lemma integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
    (h : |(d:ℝ)*(R s u - R s v)| < 0.2)
    (h' : |((v:ℝ)-u)*(d*s-p)| < 0.5) :
    (d:ℝ)*(R s u - R s v) = ((v:ℝ)-u)*(d*s-p)
```

- `rational_finite` · line 56 · unverified · axioms unavailable

```lean
lemma rational_finite (hi : ¬ Irrational (K^2)) :
    ∀ᶠ n : ℕ in atTop, ¬ Bad (K^2) n
```

- `dense_irrational` · line 65 · unverified · axioms unavailable

```lean
lemma dense_irrational {N C : ℕ} (h : Dense (K^2) N C) : Irrational (K^2)
```

- `scale_forbidden` · line 71 · unverified · axioms unavailable

```lean
lemma scale_forbidden {C M u v d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (hu : Bad (K^2) u) (hv : Bad (K^2) v)
    (hu' : M ≤ u) (hv' : 2*u ≤ v) (hv'' : v ≤ 2*C^2*M)
    (ht : 10*(C:ℝ)^2*d < (M:ℝ))
    (hl : 1 ≤ 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p|)
    (hh : 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p| < 2) : False
```

- `no_small_approx` · line 111 · unverified · axioms unavailable

```lean
lemma no_small_approx {N C d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (h : Dense (K^2) N C) (hd : 0 < d)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*|(d:ℝ)*K^2-p| < 1)
    (h₂ : 100*(C:ℝ)^4*d*|(d:ℝ)*K^2-p| < 1) : False
```

- `bounded_type` · line 127 · unverified · axioms unavailable

```lean
theorem bounded_type {N C : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C) :
    BadlyApproximable (K^2)
```

- `multiplicative_gap` · line 151 · unverified · axioms unavailable

```lean
theorem multiplicative_gap {N C i j : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C)
    (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hij : i < j)
    (hi' : 2*C^2*(N+1) ≤ i) : 9*i < 100*C^4*(j-i)
```

- `gap_alternative` · line 177 · unverified · axioms unavailable

```lean
theorem gap_alternative (C : ℕ) (hc : 1 ≤ C) :
    (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → n ≤ C*M → Local.Pass n (guess (K^2) n)) ∨
    (BadlyApproximable (K^2) ∧ ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j →
      Bad (K^2) i → Bad (K^2) j → 9*i < 100*C^4*(j-i))
```

### [`Spectrum.lean`](lean/unverified/Spectrum.lean)

**unverified (not standalone, imports `RDefs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RDefs'

- `telescope` · line 11 · unverified · axioms unavailable

```lean
lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2)
```

- `cosineSum_value` · line 23 · unverified · axioms unavailable

```lean
lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi)
```

- `cosineSum_skip` · line 47 · unverified · axioms unavailable

```lean
lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2)
```

- `initial` · line 59 · unverified · axioms unavailable

```lean
lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0
```

- `left_boundary` · line 84 · unverified · axioms unavailable

```lean
lemma left_boundary (h t : ℕ) : kernel h t 0 = 0
```

- `right_boundary` · line 86 · unverified · axioms unavailable

```lean
lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0
```

- `propagate` · line 93 · unverified · axioms unavailable

```lean
lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2)
```

- `paths_left` · line 113 · unverified · axioms unavailable

```lean
lemma paths_left (h t : ℕ) : paths h t 0 = 0
```

- `paths_right` · line 114 · unverified · axioms unavailable

```lean
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0
```

- `kernel_eq` · line 117 · unverified · axioms unavailable

```lean
lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ)
```

- `returns` · line 133 · unverified · axioms unavailable

```lean
theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a
```

- `ends_mem` · line 152 · unverified · axioms unavailable

```lean
lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x
```

- `edges_snoc` · line 157 · unverified · axioms unavailable

```lean
lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val)
```

- `ends_succ` · line 164 · unverified · axioms unavailable

```lean
lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card
```

- `ends_bound` · line 200 · unverified · axioms unavailable

```lean
lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1
```

- `word_count` · line 206 · unverified · axioms unavailable

```lean
lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x
```

- `travel` · line 254 · unverified · axioms unavailable

```lean
lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val)
```

- `midpoint_bound` · line 271 · unverified · axioms unavailable

```lean
lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n
```

- `resize_val` · line 288 · unverified · axioms unavailable

```lean
lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val
```

- `move_end` · line 291 · unverified · axioms unavailable

```lean
lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x
```

- `capped_card` · line 296 · unverified · axioms unavailable

```lean
lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card
```

- `layer` · line 321 · unverified · axioms unavailable

```lean
lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card
```

- `height_spectral` · line 345 · unverified · axioms unavailable

```lean
theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1
```

- `spectralH1` · line 355 · unverified · axioms unavailable

```lean
theorem spectralH1 : OMA.R_oeis_a259899_R1.H1
```

### [`Split.lean`](lean/unverified/Split.lean)

**unverified (not standalone, imports `Sign.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sign'

- `clearRun_spec` · line 75 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 85 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 111 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 134 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 142 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 167 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 183 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 212 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 217 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `band0` · line 225 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 160
```

- `band160` · line 228 · unverified · axioms unavailable

```lean
lemma band160 : Block 160 320
```

- `band320` · line 231 · unverified · axioms unavailable

```lean
lemma band320 : Block 320 480
```

- `band480` · line 234 · unverified · axioms unavailable

```lean
lemma band480 : Block 480 640
```

- `band640` · line 237 · unverified · axioms unavailable

```lean
lemma band640 : Block 640 800
```

- `band800` · line 240 · unverified · axioms unavailable

```lean
lemma band800 : Block 800 960
```

- `band960` · line 243 · unverified · axioms unavailable

```lean
lemma band960 : Block 960 1120
```

- `band1120` · line 246 · unverified · axioms unavailable

```lean
lemma band1120 : Block 1120 1280
```

- `band1280` · line 249 · unverified · axioms unavailable

```lean
lemma band1280 : Block 1280 1440
```

- `band1440` · line 252 · unverified · axioms unavailable

```lean
lemma band1440 : Block 1440 1600
```

- `band1600` · line 255 · unverified · axioms unavailable

```lean
lemma band1600 : Block 1600 1760
```

- `band1760` · line 258 · unverified · axioms unavailable

```lean
lemma band1760 : Block 1760 1921
```

- `grid_prefix` · line 260 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 268 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 280 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 313 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `certified_1000` · line 316 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

### [`Squeeze.lean`](lean/unverified/Squeeze.lean)

**unverified (not standalone, imports `Tight.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tight'

- `after_mode` · line 10 · unverified · axioms unavailable

```lean
lemma after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
    0 ≤ signTest n h
```

- `criterion` · line 19 · unverified · axioms unavailable

```lean
lemma criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Common (K^2) c) : H3 ↔ Safe (K^2) c
```

- `sandwich` · line 60 · unverified · axioms unavailable

```lean
theorem sandwich :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+bot c n)-1⌋ ≤ (m:ℤ) ∧ (m:ℤ) ≤ ⌊√(K^2*n+q+top c n)-1⌋ ∧
        Local.Left n m ∧ Local.Right n m) ∧ (H3 ↔ Safe (K^2) c)
```

### [`Stride.lean`](lean/unverified/Stride.lean)

**unverified (not standalone, imports `Area.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Area'

- `ordered` · line 7 · unverified · axioms unavailable

```lean
lemma ordered {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L d : ℕ} (hl : 3 ≤ L) (h : 4 ≤ third L d) :
    r (K^2) (L+3*d)+1 < r (K^2) L ∧
    3*(r (K^2) (L+d)+1)+(r (K^2) (L+3*d)+1) ≤ r (K^2) L+3*r (K^2) (L+2*d)
```

- `moderate` · line 19 · unverified · axioms unavailable

```lean
theorem moderate (L d : ℕ) (hl : 3 ≤ L) (hd : 32*d ≤ L^2) :
    third L d ≤ 3
```

- `far_criterion` · line 47 · unverified · axioms unavailable

```lean
theorem far_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 10^2048 ≤ L → L^2 < 32*d → third L d ≤ 3
```

### [`SwitchErr.lean`](lean/unverified/SwitchErr.lean)

**unverified (not standalone, imports `Cross.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cross'

- `lengths` · line 9 · unverified · axioms unavailable

```lean
lemma lengths {J : ℕ} (h : 3 ≤ J) :
    (J:ℝ)^2 ≤ width (first J)*K^2 ∧ width (first J)*K^2 ≤ (J:ℝ)^2+10
```

- `right_positive` · line 19 · unverified · axioms unavailable

```lean
lemma right_positive {J : ℕ} (h : 3 ≤ J) : 0 < r (K^2) J + 1
```

- `left_small` · line 23 · unverified · axioms unavailable

```lean
lemma left_small {J : ℕ} (h : 3 ≤ J) : (J:ℝ)^2*r (K^2) J < 0.105
```

- `transport` · line 33 · unverified · axioms unavailable

```lean
lemma transport {J L : ℕ} (h : 3 ≤ L) (hj : L ≤ J) {c : ℝ} (hc : Common (K^2) c) :
    (J:ℝ)^2*r (K^2) J ≤ c+eps L ∧ c-eps L ≤ (J:ℝ)^2*(r (K^2) J + 1)
```

### [`T.lean`](lean/unverified/T.lean)

**unverified (not standalone, imports `First.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'First'

No named theorems or lemmas found.

### [`Third.lean`](lean/unverified/Third.lean)

**unverified (not standalone, imports `Trip.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Trip'

- `limit_four` · line 9 · unverified · axioms unavailable

```lean
lemma limit_four {L d : ℕ} (hl : 3 ≤ L)
    (h : ∀ j : ℕ, L ≤ j → j ≤ L+3*d → x (K^2) j ≤ first j) :
    third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/K^2) = z) → third L d = 0)
```

- `progression_criterion` · line 38 · unverified · axioms unavailable

```lean
theorem progression_criterion : H3 ↔ Regular (K^2)
```

- `irrational_criterion` · line 51 · unverified · axioms unavailable

```lean
theorem irrational_criterion (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → third L d ≤ 3
```

### [`ThirdD.lean`](lean/unverified/ThirdD.lean)

**unverified (not standalone, imports `TripD.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TripD'

- `limit_four` · line 9 · unverified · axioms unavailable

```lean
lemma limit_four {L d : ℕ} (hl : 3 ≤ L)
    (h : ∀ j : ℕ, L ≤ j → j ≤ L+3*d → x (K^2) j ≤ first j) :
    third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/K^2) = z) → third L d = 0)
```

- `progression_criterion` · line 38 · unverified · axioms unavailable

```lean
theorem progression_criterion : H3 ↔ Regular (K^2)
```

- `irrational_criterion` · line 51 · unverified · axioms unavailable

```lean
theorem irrational_criterion (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → third L d ≤ 3
```

### [`Tight.lean`](lean/unverified/Tight.lean)

**unverified (not standalone, imports `Fraction.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Fraction'

- `top_bot` · line 10 · unverified · axioms unavailable

```lean
lemma top_bot {c : ℝ} (n : ℕ) : top c n - bot c n ≤ 3*C/(width n)^2
```

- `band` · line 17 · unverified · axioms unavailable

```lean
lemma band {s c : ℝ} (hc : Common s c) {n : ℕ} (hn : 1 ≤ n) :
    downR s n ≤ top c n ∧ bot c n < up s n ∨ up s n ≤ 0
```

- `tight` · line 29 · unverified · axioms unavailable

```lean
lemma tight : ∃ c : ℝ, cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧ Common (K^2) c
```

- `full_band` · line 56 · unverified · axioms unavailable

```lean
lemma full_band {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    downR (K^2) n ≤ top c n ∧ bot c n < up (K^2) n
```

- `floors` · line 64 · unverified · axioms unavailable

```lean
theorem floors {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    adjust (K^2) (bot c n) n ≤ modalHeight n ∧
    (modalHeight n:ℤ) ≤ adjust (K^2) (top c n) n
```

### [`Torus.lean`](lean/unverified/Torus.lean)

**unverified (not standalone, imports `Rows.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rows'

- `joint_return` · line 8 · unverified · axioms unavailable

```lean
lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
```

- `joint_tiny` · line 40 · unverified · axioms unavailable

```lean
lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ
```

### [`Total.lean`](lean/unverified/Total.lean)

**unverified (not standalone, imports `Blocks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Blocks'

- `cost` · line 8 · unverified · axioms unavailable

```lean
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2
```

- `decay` · line 11 · unverified · axioms unavailable

```lean
lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1)
```

- `compare` · line 43 · unverified · axioms unavailable

```lean
lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2
```

### [`Total2.lean`](lean/unverified/Total2.lean)

**unverified (not standalone, imports `Blocks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Blocks'

- `cost` · line 8 · unverified · axioms unavailable

```lean
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2
```

- `decay` · line 11 · unverified · axioms unavailable

```lean
lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1)
```

- `compare` · line 43 · unverified · axioms unavailable

```lean
lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2
```

### [`Trip.lean`](lean/unverified/Trip.lean)

**unverified (not standalone, imports `Four.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Four'

- `trip` · line 9 · unverified · axioms unavailable

```lean
lemma trip {L d : ℕ} {a b i j k : ℤ}
    (hi : (first (L+1*d):ℤ) = offset L a b 1+i)
    (hj : (first (L+2*d):ℤ) = offset L a b 2+j)
    (hk : (first (L+3*d):ℤ) = offset L a b 3+k) :
    third L d = k-3*j+3*i
```

- `rem_eq` · line 18 · unverified · axioms unavailable

```lean
lemma rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
    x s (L+k*d) - offset L a b k =
      (x s L-first L) + k*(2*L*d*(1/s)-a) + (k:ℝ)^2*((d:ℝ)^2*(1/s)-b)
```

- `ceil_correct` · line 25 · unverified · axioms unavailable

```lean
lemma ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
    (hl : x s (L+k*d) - ε ≤ first (L+k*d)) (hu : (first (L+k*d):ℝ) < x s (L+k*d) + 1)
    (he : (z:ℝ)-1+ε < x s (L+k*d)-offset L a b k ∧
      x s (L+k*d)-offset L a b k ≤ z) :
    (first (L+k*d):ℤ) = offset L a b k + z
```

- `jump` · line 39 · unverified · axioms unavailable

```lean
lemma jump {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ third L d = 4
```

- `echo` · line 62 · unverified · axioms unavailable

```lean
lemma echo {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ (∃ z : ℤ, (d:ℝ)*(1/K^2) = z) ∧ third L d = 1
```

### [`TripD.lean`](lean/unverified/TripD.lean)

**unverified (not standalone, imports `FourD.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FourD'

- `trip` · line 9 · unverified · axioms unavailable

```lean
lemma trip {L d : ℕ} {a b i j k : ℤ}
    (hi : (first (L+1*d):ℤ) = offset L a b 1+i)
    (hj : (first (L+2*d):ℤ) = offset L a b 2+j)
    (hk : (first (L+3*d):ℤ) = offset L a b 3+k) :
    third L d = k-3*j+3*i
```

- `rem_eq` · line 18 · unverified · axioms unavailable

```lean
lemma rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
    x s (L+k*d) - offset L a b k =
      (x s L-first L) + k*(2*L*d*(1/s)-a) + (k:ℝ)^2*((d:ℝ)^2*(1/s)-b)
```

- `ceil_correct` · line 25 · unverified · axioms unavailable

```lean
lemma ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
    (hl : x s (L+k*d) - ε ≤ first (L+k*d)) (hu : (first (L+k*d):ℝ) < x s (L+k*d) + 1)
    (he : (z:ℝ)-1+ε < x s (L+k*d)-offset L a b k ∧
      x s (L+k*d)-offset L a b k ≤ z) :
    (first (L+k*d):ℤ) = offset L a b k + z
```

- `jump` · line 39 · unverified · axioms unavailable

```lean
lemma jump {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ third L d = 4
```

- `echo` · line 62 · unverified · axioms unavailable

```lean
lemma echo {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ (∃ z : ℤ, (d:ℝ)*(1/K^2) = z) ∧ third L d = 1
```

### [`Variation.lean`](lean/unverified/Variation.lean)

**unverified (not standalone, imports `salvage.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'salvage'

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

### [`Word.lean`](lean/unverified/Word.lean)

**unverified (not standalone, imports `Phase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Phase'

- `translate` · line 12 · unverified · axioms unavailable

```lean
lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r
```

- `min_error` · line 47 · unverified · axioms unavailable

```lean
lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `letters` · line 61 · unverified · axioms unavailable

```lean
lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L
```

- `of_formula` · line 73 · unverified · axioms unavailable

```lean
theorem of_formula (h : H3) : Recurrent
```

### [`attempt.lean`](lean/unverified/attempt.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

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

- `boundary_above` · line 495 · unverified · axioms unavailable

```lean
lemma boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h
```

- `boundary_incr` · line 501 · unverified · axioms unavailable

```lean
lemma boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
    boundary s q h < boundary s q (h+1)
```

- `formula_of_switches` · line 513 · unverified · axioms unavailable

```lean
lemma formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋
```

- `switches_of_formula` · line 535 · unverified · axioms unavailable

```lean
lemma switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) :
    Switches (boundary s q)
```

- `floor_criterion` · line 559 · unverified · axioms unavailable

```lean
theorem floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) ↔ Switches (boundary s q)
```

- `sufficient` · line 564 · unverified · axioms unavailable

```lean
theorem sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hs : 2 ≤ K^2) (hs' : K^2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary (K^2) q)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `term_sum` · line 584 · unverified · axioms unavailable

```lean
lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u)
```

- `term_deriv` · line 596 · unverified · axioms unavailable

```lean
lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u
```

- `G_deriv` · line 605 · unverified · axioms unavailable

```lean
lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u
```

- `theta_int` · line 621 · unverified · axioms unavailable

```lean
lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u
```

- `inversion` · line 635 · unverified · axioms unavailable

```lean
lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2))
```

- `density_eq` · line 645 · unverified · axioms unavailable

```lean
lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2)
```

- `G_sq` · line 657 · unverified · axioms unavailable

```lean
lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x
```

- `G_inv` · line 663 · unverified · axioms unavailable

```lean
lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x
```

- `inversion_one` · line 672 · unverified · axioms unavailable

```lean
lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2)
```

- `density_dual` · line 683 · unverified · axioms unavailable

```lean
lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x))
```

- `G_positive` · line 696 · unverified · axioms unavailable

```lean
lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u
```

- `G_grows` · line 701 · unverified · axioms unavailable

```lean
lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u
```

- `density_deriv` · line 708 · unverified · axioms unavailable

```lean
lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x
```

- `weighted_deriv` · line 719 · unverified · axioms unavailable

```lean
lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x
```

- `tail_negative` · line 726 · unverified · axioms unavailable

```lean
lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0
```

- `right_tail` · line 734 · unverified · axioms unavailable

```lean
lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3))
```

- `dual_tail` · line 744 · unverified · axioms unavailable

```lean
lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2))
```

- `left_tail` · line 758 · unverified · axioms unavailable

```lean
lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2)
```

- `scale_exists` · line 766 · unverified · axioms unavailable

```lean
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `major_start` · line 786 · unverified · axioms unavailable

```lean
lemma major_start {u : ℝ} (hu : 2 ≤ u) : major 2 u ≤ 6 * exp (-u)
```

- `major_step` · line 807 · unverified · axioms unavailable

```lean
lemma major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
    major (a+1) u ≤ major a u * (1/8)
```

- `major_bound` · line 834 · unverified · axioms unavailable

```lean
lemma major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    major ((n : ℝ)+2) u ≤ 6 * exp (-u) * (1/8)^n
```

- `summand_major` · line 846 · unverified · axioms unavailable

```lean
lemma summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    summand u (n+1) ≤ major ((n : ℝ)+2) u
```

- `curvature_neg` · line 857 · unverified · axioms unavailable

```lean
lemma curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : curvature u < 0
```

- `density_second` · line 874 · unverified · axioms unavailable

```lean
lemma density_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv heightDensity) (2*x*curvature (x^2)) x
```

- `slope_strict` · line 885 · unverified · axioms unavailable

```lean
lemma slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc (√2) (√3))
```

- `scale_range` · line 897 · unverified · axioms unavailable

```lean
lemma scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    K ∈ Set.Icc (√2) (√3)
```

- `scale_unique` · line 906 · unverified · axioms unavailable

```lean
theorem scale_unique : ∃! K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `bin_vanish` · line 916 · unverified · axioms unavailable

```lean
lemma bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0
```

- `bin_reflect` · line 923 · unverified · axioms unavailable

```lean
lemma bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z
```

- `bin_pascal` · line 929 · unverified · axioms unavailable

```lean
lemma bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z
```

- `per_sum` · line 939 · unverified · axioms unavailable

```lean
lemma per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    Summable (fun j : ℤ => bin t (z+j*L))
```

- `per_step` · line 951 · unverified · axioms unavailable

```lean
lemma per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    per (t+1) L z = per t L (z-1) + per t L z
```

- `per_symm` · line 959 · unverified · axioms unavailable

```lean
lemma per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z
```

- `per_shift` · line 967 · unverified · axioms unavailable

```lean
lemma per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z
```

- `per_init` · line 975 · unverified · axioms unavailable

```lean
lemma per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
    per 0 L z = if z = 0 then 1 else 0
```

- `images` · line 991 · unverified · axioms unavailable

```lean
lemma images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
    (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1)
```

- `B_symm` · line 1017 · unverified · axioms unavailable

```lean
lemma B_symm (n : ℕ) (k : ℤ) : B n (-k) = B n k
```

- `paired` · line 1021 · unverified · axioms unavailable

```lean
lemma paired {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ => f (↑j+1) + f (-(↑j+1))) ((∑' k, f k) - f 0)
```

- `reflection` · line 1031 · unverified · axioms unavailable

```lean
lemma reflection (a n : ℕ) :
    HasSum (fun j : ℕ => diff (B n) ((j+1 : ℤ)*(a+2)))
      (B n 0 - B n 1 - (W a (2*n) 1 : ℝ))
```

- `telescope_down` · line 1051 · unverified · axioms unavailable

```lean
lemma telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ v ∈ range m, diff f (k-v) = (f (k+1) - f k) - (f (k-m+1) - f (k-m))
```

- `telescope_up` · line 1060 · unverified · axioms unavailable

```lean
lemma telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, (f (k+u+1) - f (k+u)) = f (k+m) - f k
```

- `triangle` · line 1068 · unverified · axioms unavailable

```lean
lemma triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, ∑ v ∈ range m, diff f (k+u-v) =
      f (k+m) - 2*f k + f (k-m)
```

- `compare_sum` · line 1081 · unverified · axioms unavailable

```lean
lemma compare_sum (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (triangleTerm n (h+1))
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2))
```

- `bin_raise` · line 1095 · unverified · axioms unavailable

```lean
lemma bin_raise (t : ℕ) (z : ℤ) :
    bin t z * ((t:ℝ)+1) = bin (t+1) z * (t+1-(z:ℝ))
```

- `bin_raise'` · line 1105 · unverified · axioms unavailable

```lean
lemma bin_raise' (t : ℕ) (z : ℤ) :
    bin t (z-1) * ((t:ℝ)+1) = bin (t+1) z * (z:ℝ)
```

- `delta_step` · line 1117 · unverified · axioms unavailable

```lean
lemma delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ∀ z : ℤ, delta t k z = bin (t+k) z * p (t+k) (2*z-(t+k) : ℝ)) (z : ℤ) :
    delta t (k+1) z = bin (t+k+1) z *
      (((t+k:ℝ)+1-z) * p (t+k) (2*z-(t+k)) - z * p (t+k) (2*(z-1)-(t+k)))
```

- `delta_one` · line 1126 · unverified · axioms unavailable

```lean
lemma delta_one (t : ℕ) (z : ℤ) :
    delta t 1 z = bin (t+1) z * (-(2*(z:ℝ)-(t+1)))
```

- `delta_two` · line 1131 · unverified · axioms unavailable

```lean
lemma delta_two (t : ℕ) (z : ℤ) :
    delta t 2 z = bin (t+2) z * ((2*(z:ℝ)-(t+2))^2-(t+2))
```

- `delta_three` · line 1137 · unverified · axioms unavailable

```lean
lemma delta_three (t : ℕ) (z : ℤ) :
    delta t 3 z = bin (t+3) z *
      (-(2*(z:ℝ)-(t+3))^3+(3*(t+3)-2)*(2*z-(t+3)))
```

- `delta_four` · line 1144 · unverified · axioms unavailable

```lean
lemma delta_four (t : ℕ) (z : ℤ) :
    delta t 4 z = bin (t+4) z * ((2*(z:ℝ)-(t+4))^4 -
      (6*(t+4)-8)*(2*z-(t+4))^2 + 3*(t+4)*(t+2))
```

- `delta_diff` · line 1156 · unverified · axioms unavailable

```lean
lemma delta_diff (n : ℕ) (k : ℤ) :
    delta (2*n) 4 (n+k+2) = normFactor n * diff (diff (B n)) k
```

- `fourth` · line 1162 · unverified · axioms unavailable

```lean
lemma fourth (n : ℕ) (k : ℤ) :
    normFactor n * diff (diff (B n)) k = B (n+2) k * quartic n k
```

- `compare_weighted` · line 1174 · unverified · axioms unavailable

```lean
lemma compare_weighted (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (weighted n (h+1))
      (normFactor n * ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)))
```

- `width_pos` · line 1189 · unverified · axioms unavailable

```lean
lemma width_pos (n : ℕ) : 0 < width n
```

- `B_nonneg` · line 1191 · unverified · axioms unavailable

```lean
lemma B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ B n k
```

- `B_pos` · line 1195 · unverified · axioms unavailable

```lean
lemma B_pos (n : ℕ) : 0 < B n 0
```

- `ratio_nonneg` · line 1199 · unverified · axioms unavailable

```lean
lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k
```

- `ratio_zero` · line 1202 · unverified · axioms unavailable

```lean
@[simp] lemma ratio_zero (n : ℕ) : ratio n 0 = 1
```

- `B_next` · line 1205 · unverified · axioms unavailable

```lean
lemma B_next (n k : ℕ) :
    B n (k+1) * (n+1+(k:ℝ)) = B n k * (n-(k:ℝ))
```

- `ratio_step` · line 1215 · unverified · axioms unavailable

```lean
lemma ratio_step (n k : ℕ) :
    ratio n (k+1) = ratio n k * ((1 - gap (width n) k)/(1 + gap (width n) k))
```

- `loss_step` · line 1224 · unverified · axioms unavailable

```lean
lemma loss_step (m k : ℝ) (hm : 0 < m) :
    loss m (k+1) = loss m k + (2 * gap m k + 2 * (gap m k)^3/3)
```

- `ratio_exp` · line 1230 · unverified · axioms unavailable

```lean
lemma ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) = exp (-log ((1+v)/(1-v)))
```

- `step_upper` · line 1234 · unverified · axioms unavailable

```lean
lemma step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3))
```

- `step_lower` · line 1241 · unverified · axioms unavailable

```lean
lemma step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3)-3*v^5) ≤ (1-v)/(1+v)
```

- `ratio_upper` · line 1252 · unverified · axioms unavailable

```lean
lemma ratio_upper (n k : ℕ) : ratio n k ≤ exp (-loss (width n) k)
```

- `fifth` · line 1265 · unverified · axioms unavailable

```lean
lemma fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^6/m^5 + 3*(gap m k)^5 ≤ 3*(k+1)^6/m^5
```

- `ratio_lower` · line 1274 · unverified · axioms unavailable

```lean
lemma ratio_lower (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss (width n) k - 3*(k:ℝ)^6/(width n)^5) ≤ ratio n k
```

- `exp_upper` · line 1290 · unverified · axioms unavailable

```lean
lemma exp_upper {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2
```

- `loss_bounds` · line 1297 · unverified · axioms unavailable

```lean
lemma loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
    0 ≤ loss m k - qarg m k ∧ loss m k - qarg m k ≤ (qarg m k)^2/(6*m)
```

- `bin_error_hi` · line 1313 · unverified · axioms unavailable

```lean
lemma bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) * (1-p^2/(6*m) + errorPoly p/m^2)
```

- `bin_error_lo` · line 1329 · unverified · axioms unavailable

```lean
lemma bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    exp (-p) * (1-p^2/(6*m) - errorPoly p/m^2) ≤ ratio n k
```

- `bin_error` · line 1351 · unverified · axioms unavailable

```lean
lemma bin_error (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    |ratio n k - exp (-p)*(1-p^2/(6*m))| ≤ exp (-p) * (errorPoly p/m^2)
```

- `kernel_eq` · line 1362 · unverified · axioms unavailable

```lean
lemma kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    kernel n k = ratio n k * (pol p + lin p/m + 9/(4*m^2))
```

- `pol_bound` · line 1371 · unverified · axioms unavailable

```lean
lemma pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
    |pol p| ≤ 20*A^2 ∧ |lin p| ≤ 20*A ∧ errorPoly p ≤ 20*A^4
```

- `ratio_le` · line 1382 · unverified · axioms unavailable

```lean
lemma ratio_le (n k : ℕ) {m p : ℝ} (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p)
```

- `ratio_scaled` · line 1388 · unverified · axioms unavailable

```lean
lemma ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) :
    |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) ∧
    |m * (ratio n k - exp (-p))| ≤ exp (-p) * (21*A^4)
```

- `kernel_bound` · line 1411 · unverified · axioms unavailable

```lean
lemma kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hM : exp (-p) ≤ M) :
    |kernel n k - (leading p + corr p/m)| ≤ 1000*A^6*M/m^2
```

- `quad_der` · line 1448 · unverified · axioms unavailable

```lean
lemma quad_der (a b c p : ℝ) :
    HasDerivAt (fun x => exp (-x) * (a*x^2+b*x+c))
      (exp (-p) * (-a*p^2+(2*a-b)*p+(b-c))) p
```

- `lead_der1` · line 1457 · unverified · axioms unavailable

```lean
lemma lead_der1 (p : ℝ) : HasDerivAt leading (lead1 p) p
```

- `lead_der2` · line 1462 · unverified · axioms unavailable

```lean
lemma lead_der2 (p : ℝ) : HasDerivAt lead1 (lead2 p) p
```

- `lead_der3` · line 1466 · unverified · axioms unavailable

```lean
lemma lead_der3 (p : ℝ) : HasDerivAt lead2 (lead3 p) p
```

- `lead_der4` · line 1471 · unverified · axioms unavailable

```lean
lemma lead_der4 (p : ℝ) : HasDerivAt lead3 (lead4 p) p
```

- `corr_der1` · line 1475 · unverified · axioms unavailable

```lean
lemma corr_der1 (p : ℝ) : HasDerivAt corr (corr1 p) p
```

- `corr_der2` · line 1483 · unverified · axioms unavailable

```lean
lemma corr_der2 (p : ℝ) : HasDerivAt corr1 (corr2 p) p
```

- `lead_bounds` · line 1491 · unverified · axioms unavailable

```lean
lemma lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |lead2 p| ≤ 200*A^2*M ∧ |lead3 p| ≤ 200*A^2*M ∧ |lead4 p| ≤ 200*A^2*M
```

- `corr_bounds` · line 1504 · unverified · axioms unavailable

```lean
lemma corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |corr1 p| ≤ 100*A^4*M ∧ |corr2 p| ≤ 100*A^4*M
```

- `center_bound` · line 1518 · unverified · axioms unavailable

```lean
lemma center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p-x| ≤ |p-z|
```

- `cubic_der` · line 1529 · unverified · axioms unavailable

```lean
lemma cubic_der (p t : ℝ) :
    HasDerivAt (fun x => cubic x (p-x)) (lead4 t*(p-t)^3/6) t
```

- `taylor_lead` · line 1539 · unverified · axioms unavailable

```lean
lemma taylor_lead {p z F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ x ∈ Set.uIcc z p, |lead4 x| ≤ F) :
    |leading p - cubic z (p-z)| ≤ F*(p-z)^4
```

- `linear_der` · line 1554 · unverified · axioms unavailable

```lean
lemma linear_der (p t : ℝ) :
    HasDerivAt (fun x => corr x + corr1 x*(p-x)) (corr2 t*(p-t)) t
```

- `taylor_corr` · line 1559 · unverified · axioms unavailable

```lean
lemma taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |corr2 x| ≤ F) :
    |corr p - (corr z + corr1 z*(p-z))| ≤ F*(p-z)^2
```

- `kernel_taylor` · line 1570 · unverified · axioms unavailable

```lean
lemma kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A)
    (hM : exp (-p) ≤ M) (hzM : exp (-z) ≤ M) (hd : (p-z)^2 ≤ 4*A^2/m) :
    |kernel n k - (cubic z (p-z) + (corr z + corr1 z*(p-z))/m)| ≤ 5000*A^6*M/m^2
```

- `avg_eq` · line 1607 · unverified · axioms unavailable

```lean
lemma avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m^2*c^2 = m*r + t) :
    (approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r =
    (lead2 z * (b^2+t)/2 + lead3 z * b * (b^2/m + 3*m*c^2)/6 + corr1 z*b)/m^2
```

- `avg_bound` · line 1614 · unverified · axioms unavailable

```lean
lemma avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m^2*c^2 = m*r+t)
    (ha : 1 ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : exp (-z) ≤ M)
    (hb : |b| ≤ A) (hc : m*c^2 ≤ A^2) (ht : |t| ≤ A^2) :
    |(approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r| ≤
      1000*A^6*M/m^2
```

- `Window.square` · line 1657 · unverified · axioms unavailable

```lean
lemma Window.square (h : Window s m L) :
    2*m-8 ≤ L^2 ∧ L^2 ≤ 4*m ∧ 1 ≤ L
```

- `radius_ge` · line 1663 · unverified · axioms unavailable

```lean
lemma radius_ge (ha : 1 ≤ a) : 1 ≤ radius a
```

- `center_range` · line 1665 · unverified · axioms unavailable

```lean
lemma center_range (h : Window s m L) (_ha : 1 ≤ a) :
    0 ≤ a^2*s ∧ a^2*s ≤ radius a ∧ exp (-(a^2*s)) ≤ weight a
```

- `arg_range` · line 1673 · unverified · axioms unavailable

```lean
lemma arg_range (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ radius a
```

- `geom_bounds` · line 1691 · unverified · axioms unavailable

```lean
lemma geom_bounds (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    |drift s m L a r| ≤ radius a ∧ m*(tilt m L a r)^2 ≤ (radius a)^2 ∧
    |4*a^2*(L^2-s*m)*r^2| ≤ (radius a)^2
```

- `deviation` · line 1711 · unverified · axioms unavailable

```lean
lemma deviation (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    (drift s m L a r/m + tilt m L a r)^2 ≤ 4*(radius a)^2/m
```

- `kernel_window` · line 1724 · unverified · axioms unavailable

```lean
lemma kernel_window {n k : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*weight a/m^2
```

- `pair_estimate` · line 1741 · unverified · axioms unavailable

```lean
lemma pair_estimate {n k l : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*weight a/m^2
```

- `offset_ge` · line 1764 · unverified · axioms unavailable

```lean
lemma offset_ge (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    v ≤ (j+1)*(h+2)+u
```

- `offset_cast` · line 1770 · unverified · axioms unavailable

```lean
lemma offset_cast (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    (offset h j u v : ℝ) = ((j:ℝ)+1)*(h+2)+((u:ℝ)-v)
```

- `block_sum` · line 1783 · unverified · axioms unavailable

```lean
lemma block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    HasSum (block n h) (comparison n h)
```

- `block_avg` · line 1800 · unverified · axioms unavailable

```lean
lemma block_avg (n h j : ℕ) :
    block n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
      (kernel n (offset h j u v) + kernel n (offset h j v u))/2
```

- `sum_first` · line 1809 · unverified · axioms unavailable

```lean
lemma sum_first (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n*(n-1 : ℝ)/2
```

- `sum_square` · line 1814 · unverified · axioms unavailable

```lean
lemma sum_square (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n*(n-1 : ℝ)*(2*n-1)/6
```

- `moment` · line 1820 · unverified · axioms unavailable

```lean
lemma moment (n : ℕ) :
    ∑ u ∈ range n, ∑ v ∈ range n, ((u:ℝ)-v)^2 = (n:ℝ)^2*((n:ℝ)^2-1)/6
```

- `sum_local` · line 1833 · unverified · axioms unavailable

```lean
lemma sum_local (s m L : ℝ) (j : ℕ) :
    ∑ u ∈ range j, ∑ v ∈ range j, localApprox s m L j ((u:ℝ)-v) =
      model s m L j
```

- `block_estimate` · line 1848 · unverified · axioms unavailable

```lean
lemma block_estimate {n h j : ℕ} (hw : Window s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ cost (j+1)/(width n)^2
```

- `error_pos` · line 1884 · unverified · axioms unavailable

```lean
lemma error_pos : 0 < errorConstant
```

- `cost_sum` · line 1889 · unverified · axioms unavailable

```lean
lemma cost_sum :
    HasSum (fun j : ℕ => cost ((j:ℝ)+1)) errorConstant
```

- `bias_sum` · line 1896 · unverified · axioms unavailable

```lean
lemma bias_sum (hs : 0 < s) : HasSum (fun j : ℕ => constantTerm s ((j:ℝ)+1)) (bias s)
```

- `slope_sum` · line 1906 · unverified · axioms unavailable

```lean
lemma slope_sum (hs : 0 < s) :
    HasSum (fun j : ℕ => slopeTerm s ((j:ℝ)+1)) (-curvature s)
```

- `base_sum` · line 1915 · unverified · axioms unavailable

```lean
lemma base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    HasSum (fun j : ℕ => baseTerm (K^2) ((j:ℝ)+1)) 0
```

- `model_sum` · line 1929 · unverified · axioms unavailable

```lean
lemma model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
    HasSum (fun j : ℕ => model (K^2) m L ((j:ℝ)+1))
      ((-curvature (K^2)*(L^2-K^2*m) + bias (K^2))/m)
```

- `scale_bounds` · line 1939 · unverified · axioms unavailable

```lean
lemma scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `scale_curv` · line 1944 · unverified · axioms unavailable

```lean
lemma scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    curvature (K^2) < 0
```

- `shift_formula` · line 1948 · unverified · axioms unavailable

```lean
lemma shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    -curvature (K^2) * residual (K^2) n h =
    -curvature (K^2) * (((h:ℝ)+2)^2 - K^2*width n) + bias (K^2)
```

- `comparison_expansion` · line 1957 · unverified · axioms unavailable

```lean
theorem comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2)) :
    |comparison n h - (-curvature (K^2) * residual (K^2) n h)/width n| ≤
      errorConstant/(width n)^2
```

- `comparison_sign` · line 1971 · unverified · axioms unavailable

```lean
lemma comparison_sign (n h : ℕ) : comparison n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `outside_error` · line 1981 · unverified · axioms unavailable

```lean
theorem outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (hsep : errorConstant < -curvature (K^2) * |residual (K^2) n h| * width n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `exp_eight` · line 1998 · unverified · axioms unavailable

```lean
lemma exp_eight : 2900 ≤ exp 8
```

- `exp_large` · line 2004 · unverified · axioms unavailable

```lean
lemma exp_large : 1200000000 ≤ exp 21
```

- `two_bound` · line 2010 · unverified · axioms unavailable

```lean
lemma two_bound {s : ℝ} (hs : 8/3 ≤ s) :
    exp (-(2^2*s)) ≤ exp (-s)/2900
```

- `tail_power` · line 2016 · unverified · axioms unavailable

```lean
lemma tail_power {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    ((j:ℝ)+3)^10 * exp (-(((j:ℝ)+3)^2*s)) ≤ exp (-s)/20000 * (1/2)^j
```

- `three_tail` · line 2044 · unverified · axioms unavailable

```lean
lemma three_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 3 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2)| ≤ c * exp (-s)/10000
```

- `base_general` · line 2068 · unverified · axioms unavailable

```lean
lemma base_general {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm (x^2) ((j:ℝ)+1)) (-deriv heightDensity x)
```

- `base_small` · line 2079 · unverified · axioms unavailable

```lean
lemma base_small : 0 < deriv heightDensity (√(8/3))
```

- `scale_refined` · line 2097 · unverified · axioms unavailable

```lean
theorem scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    8/3 ≤ K^2 ∧ K^2 ≤ 11/4
```

- `test_eq` · line 2126 · unverified · axioms unavailable

```lean
lemma test_eq (s q a : ℝ) :
    correctionTest s q a = polyTest s q a * exp (-(a^2*s))
```

- `poly_bound` · line 2131 · unverified · axioms unavailable

```lean
lemma poly_bound {s q a : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
    |polyTest s q a| ≤ 1000*a^10
```

- `test_bounds` · line 2167 · unverified · axioms unavailable

```lean
lemma test_bounds {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    4 ≤ polyTest s 3 1 ∧ 0 ≤ polyTest s 3 2 ∧
    polyTest s 4 1 ≤ -4 ∧ polyTest s 4 2 ≤ 7000
```

- `test_tail` · line 2181 · unverified · axioms unavailable

```lean
lemma test_tail {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)))| ≤
      1000 * exp (-s)/10000
```

- `shift_range` · line 2197 · unverified · axioms unavailable

```lean
theorem shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    3 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 4
```

- `boundary_window` · line 2224 · unverified · axioms unavailable

```lean
lemma boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h)
    (hn : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h)
    (hn' : 25 ≤ width n) : Window (K^2) (width n) (h+2)
```

- `near_iff` · line 2240 · unverified · axioms unavailable

```lean
lemma near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `reduction` · line 2261 · unverified · axioms unavailable

```lean
theorem reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔
    ∀ n : ℕ, 1 ≤ n → 0 ≤ K^2*n + shiftQ (K^2) ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n + shiftQ (K^2)) - 1⌋
```

- `from_close` · line 2269 · unverified · axioms unavailable

```lean
theorem from_close (ht : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    CloseChecks (K^2)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `wave_positive` · line 2282 · unverified · axioms unavailable

```lean
lemma wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h+1) : 0 < wave h i
```

- `wave_zero` · line 2288 · unverified · axioms unavailable

```lean
@[simp] lemma wave_zero (h : ℕ) : wave h 0 = 0
```

- `wave_end` · line 2290 · unverified · axioms unavailable

```lean
@[simp] lemma wave_end (h : ℕ) : wave h (h+2) = 0
```

- `rate_pos` · line 2296 · unverified · axioms unavailable

```lean
lemma rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < rate h
```

- `rate_lt` · line 2304 · unverified · axioms unavailable

```lean
lemma rate_lt (h : ℕ) : rate h < rate (h+1)
```

- `wave_step` · line 2312 · unverified · axioms unavailable

```lean
lemma wave_step (h i : ℕ) (hi : 0 < i) :
    wave h (i-1) + wave h (i+1) = rate h * wave h i
```

- `W_reach` · line 2320 · unverified · axioms unavailable

```lean
lemma W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h+1)
    (ht : i ≤ t+1) (hp : i%2 = (t+1)%2) : 0 < W h t i
```

- `W_upper` · line 2330 · unverified · axioms unavailable

```lean
lemma W_upper (h t i : ℕ) (hi : i ≤ h+2) :
    (W h t i : ℝ)*wave h 1 ≤ rate h ^ t * wave h i
```

- `W_lower` · line 2350 · unverified · axioms unavailable

```lean
lemma W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h+2) (hp : i%2 = (t+1)%2) :
    rate h ^ t * wave h i ≤ (W h (2*h+t) i : ℝ)
```

- `W_return_upper` · line 2366 · unverified · axioms unavailable

```lean
lemma W_return_upper (h t : ℕ) : (W h t 1 : ℝ) ≤ rate h ^ t
```

- `W_growth` · line 2369 · unverified · axioms unavailable

```lean
lemma W_growth (h : ℕ) (hh : 1 ≤ h) : ∃ n : ℕ, h < n ∧ W h (2*n) 1 * 2 < W (h+1) (2*n) 1
```

- `eventually_win` · line 2385 · unverified · axioms unavailable

```lean
lemma eventually_win (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `mode_unbounded` · line 2396 · unverified · axioms unavailable

```lean
lemma mode_unbounded : Tendsto modalHeight atTop atTop
```

- `stable_sign` · line 2408 · unverified · axioms unavailable

```lean
lemma stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      ε ≤ |residual (K^2) n h| → |residual (K^2) n h| ≤ 3 →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ residual (K^2) n h ≤ 0)
```

- `wide_boundary` · line 2438 · unverified · axioms unavailable

```lean
lemma wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5)
    {h : ℕ} (hh : 2 ≤ h) : h+1 < boundary s q h
```

- `straddle` · line 2444 · unverified · axioms unavailable

```lean
lemma straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ boundary s q h) :
    s*((boundary s q h : ℝ)-1)+q < ((h:ℝ)+2)^2 ∧
      ((h:ℝ)+2)^2 ≤ s*boundary s q h+q
```

- `stable_comparisons` · line 2451 · unverified · axioms unavailable

```lean
theorem stable_comparisons {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      (residual (K^2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (ε < residual (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `mode_straddles` · line 2501 · unverified · axioms unavailable

```lean
theorem mode_straddles {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((modalHeight n : ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2)+ε ∧
      K^2*n+shiftQ (K^2)-ε < ((modalHeight n : ℝ)+2)^2
```

- `eventual_floor_bounds` · line 2530 · unverified · axioms unavailable

```lean
theorem eventual_floor_bounds {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌊√(K^2*n+shiftQ (K^2)-ε)-1⌋ ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ ⌊√(K^2*n+shiftQ (K^2)+ε)-1⌋
```

- `formula_cross` · line 2551 · unverified · axioms unavailable

```lean
lemma formula_cross {s q r : ℝ} (hf : Formula s q r) {n h : ℕ} (hn : 1 ≤ n)
    (hh : r ≤ (h:ℝ)+1) :
    h < modalHeight n ↔ ((h:ℝ)+1-r)^2 ≤ s*n+q
```

- `mode_cross` · line 2559 · unverified · axioms unavailable

```lean
lemma mode_cross {s q : ℝ} {n h : ℕ}
    (h₁ : ((modalHeight n : ℝ)+1)^2 ≤ s*n+q+1)
    (h₂ : s*n+q-1 < ((modalHeight n : ℝ)+2)^2) :
    (((h:ℝ)+2)^2 ≤ s*n+q-1 → h < modalHeight n) ∧
    (h < modalHeight n → ((h:ℝ)+2)^2 ≤ s*n+q+1)
```

- `formula_dist` · line 2574 · unverified · axioms unavailable

```lean
lemma formula_dist {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) :
    ∀ᶠ h : ℕ in atTop, |(((h:ℝ)+1-r)^2-((h:ℝ)+2)^2) - (q-shiftQ (K^2))| ≤ 4
```

- `forced_r` · line 2607 · unverified · axioms unavailable

```lean
theorem forced_r {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) : r = -1
```

- `circle_return` · line 2625 · unverified · axioms unavailable

```lean
lemma circle_return (x : Circle) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (fun i => f i • x) atTop (𝓝 0)
```

- `square_return` · line 2648 · unverified · axioms unavailable

```lean
lemma square_return (x : Circle) (N : ℕ) :
    (0 : Circle) ∈ closure {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y}
```

- `tiny_square` · line 2679 · unverified · axioms unavailable

```lean
lemma tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : ℤ, |(m:ℝ)^2*α-z| < δ
```

- `square_grid` · line 2688 · unverified · axioms unavailable

```lean
lemma square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1)
    (hs' : d < δ^2/8) (ht : 1 ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ |(k:ℝ)^2*d-t| < δ
```

- `signed_grid` · line 2716 · unverified · axioms unavailable

```lean
lemma signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0)
    (hs : |d| < 1) (hs' : |d| < δ^2/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*d - j - β| < δ
```

- `irrational_squares` · line 2737 · unverified · axioms unavailable

```lean
lemma irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ n : ℤ, |(L:ℝ)^2*α - n - β| < δ
```

- `gap_hits` · line 2753 · unverified · axioms unavailable

```lean
theorem gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s)
    (huv : u < v) (N : ℕ) :
    ∃ n h : ℕ, N ≤ n ∧ u < ((h:ℝ)+2)^2-s*n ∧ ((h:ℝ)+2)^2-s*n < v
```

- `forced_q` · line 2773 · unverified · axioms unavailable

```lean
theorem forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) (hf : Formula (K^2) q r) : q = shiftQ (K^2)
```

- `exact_criterion` · line 2799 · unverified · axioms unavailable

```lean
theorem exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) :
    (∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) ↔ CloseChecks (K^2)
```

- `loss2_step` · line 2820 · unverified · axioms unavailable

```lean
lemma loss2_step (m k : ℝ) (hm : 0 < m) :
    loss2 m (k+1) = loss2 m k +
      (2*gap m k + 2*(gap m k)^3/3 + 2*(gap m k)^5/5)
```

- `log_step2` · line 2828 · unverified · axioms unavailable

```lean
lemma log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-3*v^7) ≤ (1-v)/(1+v) ∧
      (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3+2*v^5/5))
```

- `seventh` · line 2841 · unverified · axioms unavailable

```lean
lemma seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^8/m^7 + 3*(gap m k)^7 ≤ 3*(k+1)^8/m^7
```

- `ratio_sandwich` · line 2850 · unverified · axioms unavailable

```lean
lemma ratio_sandwich (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - 3*(k:ℝ)^8/(width n)^7) ≤ ratio n k ∧
      ratio n k ≤ exp (-loss2 (width n) k)
```

- `loss2_cast` · line 2872 · unverified · axioms unavailable

```lean
lemma loss2_cast (m k c : ℝ) (hm : 0 < m) :
    -loss2 m k - c*k^8/m^7 =
      -qarg m k + (-(qarg m k)^2/6 / m + logFix (qarg m k) m⁻¹ c / m^2)
```

- `exp_small_limit` · line 2883 · unverified · axioms unavailable

```lean
lemma exp_small_limit (hm : Tendsto m l atTop) (hu : Tendsto u l (𝓝 U))
    (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => m i ^ 2 * (exp (u i/m i+v i/m i^2) - (1+u i/m i))) l
      (𝓝 (V + U^2/2))
```

- `exp_ratio_limit` · line 2920 · unverified · axioms unavailable

```lean
lemma exp_ratio_limit (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 z)) (c : ℝ) :
    Tendsto (fun i => m i ^ 2 * (exp (-p i+(-(p i)^2/6/m i + logFix (p i) (m i)⁻¹ c/m i^2)) -
      exp (-p i)*(1-(p i)^2/(6*m i)))) l (𝓝 (exp (-z)*bSecond z))
```

- `bin_second` · line 2941 · unverified · axioms unavailable

```lean
lemma bin_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (ratio (n i) (k i) - exp (-t)*(1-t^2/(6*w)))) l (𝓝 (exp (-z)*bSecond z))
```

- `kernel_second` · line 2965 · unverified · axioms unavailable

```lean
lemma kernel_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (kernel (n i) (k i) - (leading t + corr t/w))) l (𝓝 (kernel2 z))
```

- `remainder_point` · line 3004 · unverified · axioms unavailable

```lean
lemma remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ)
    (hf : ∀ x, HasDerivAt f (ψ x * G x) x)
    (hg : ∀ x, HasDerivAt g (G x) x)
    (hn : ∀ x, p ≠ x → G x ≠ 0) :
    ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `fourth_remainder` · line 3027 · unverified · axioms unavailable

```lean
lemma fourth_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, leading p - cubic z (p-z) = lead4 c * ((p-z)^4/24)
```

- `second_remainder` · line 3043 · unverified · axioms unavailable

```lean
lemma second_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, corr p - (corr z + corr1 z*(p-z)) = corr2 c * ((p-z)^2/2)
```

- `tendsto_mid` · line 3052 · unverified · axioms unavailable

```lean
lemma tendsto_mid {c : ι → ℝ} (hp : Tendsto p l (𝓝 z))
    (hc : ∀ i, c i ∈ Set.uIcc z (p i)) : Tendsto c l (𝓝 z)
```

- `point_limit` · line 3062 · unverified · axioms unavailable

```lean
lemma point_limit {D : ℝ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z))
    (hd : Tendsto (fun i => width (n i) * (qarg (width (n i)) (k i) - z)^2) l (𝓝 D)) :
    Tendsto (fun i => (width (n i))^2 * (kernel (n i) (k i) -
      approx z (width (n i)) (qarg (width (n i)) (k i)-z))) l (𝓝 (pointCorrection z D))
```

- `tilt_square_limit` · line 3084 · unverified · axioms unavailable

```lean
lemma tilt_square_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => m i * (tilt (m i) (L i) a r)^2) l (𝓝 (4*(a^2*s)*r^2))
```

- `tendsto_zero_sq` · line 3095 · unverified · axioms unavailable

```lean
lemma tendsto_zero_sq {u : ι → ℝ} (hu : Tendsto (fun i => u i ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0)
```

- `tilt_limit` · line 3102 · unverified · axioms unavailable

```lean
lemma tilt_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => tilt (m i) (L i) a r) l (𝓝 0)
```

- `drift_limit` · line 3110 · unverified · axioms unavailable

```lean
lemma drift_limit (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => drift s (m i) (L i) a r) l (𝓝 (a^2*w+r^2))
```

- `offset_limit` · line 3114 · unverified · axioms unavailable

```lean
lemma offset_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) :
    Tendsto (fun i => width (n i)^2 * (kernel (n i) (k i) -
      approx (a^2*s) (width (n i)) (drift s (width (n i)) (L i) a r/width (n i) +
        tilt (width (n i)) (L i) a r))) l (𝓝 (pointCorrection (a^2*s) (4*(a^2*s)*r^2)))
```

- `extra_limit` · line 3157 · unverified · axioms unavailable

```lean
lemma extra_limit (hpos : ∀ i, 0 < m i) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => L i ^ 2-s*m i) l (𝓝 w))
    (a r : ℝ) :
    Tendsto (fun i =>
      let b := drift s (m i) (L i) a r
      let c := tilt (m i) (L i) a r
      (m i)^2 * ((approx (a^2*s) (m i) (b/m i+c) + approx (a^2*s) (m i) (b/m i-c))/2 -
        localApprox s (m i) (L i) a r)) l
      (𝓝 (extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2)))
```

- `pair_limit` · line 3188 · unverified · axioms unavailable

```lean
lemma pair_limit {k' : ι → ℕ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) (hk' : ∀ i, (k' i : ℝ) = a*L i-r) :
    Tendsto (fun i => width (n i)^2 *
      ((kernel (n i) (k i)+kernel (n i) (k' i))/2-localApprox s (width (n i)) (L i) a r))
      l (𝓝 (coefficient s w a r))
```

- `block_limit` · line 3216 · unverified · axioms unavailable

```lean
lemma block_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-s*width (n i)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => width (n i)^2 * (block (n i) (h i) j -
      model s (width (n i)) (h i+2) (j+1))) l (𝓝 (blockCorrection s w j))
```

- `second_expansion` · line 3234 · unverified · axioms unavailable

```lean
lemma second_expansion {K : ℝ} (hk : 0 < K) (hK : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-K^2*width (n i)) l (𝓝 w))
    (hh : ∀ᶠ i in l, 1 ≤ h i ∧ h i < n i ∧ Window (K^2) (width (n i)) (h i+2)) :
    Tendsto (fun i => width (n i)^2 * (comparison (n i) (h i) -
      (-curvature (K^2)*residual (K^2) (n i) (h i))/width (n i))) l
        (𝓝 (nextCoeff (K^2) w))
```

- `exp_eight_up` · line 3257 · unverified · axioms unavailable

```lean
lemma exp_eight_up : exp (8+7/100) ≤ 3400
```

- `two_lower` · line 3266 · unverified · axioms unavailable

```lean
lemma two_lower {s : ℝ} (hs : s ≤ 269/100) :
    exp (-s)/3400 ≤ exp (-(2^2*s))
```

- `base_tail` · line 3272 · unverified · axioms unavailable

```lean
lemma base_tail {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)))| ≤ 100*exp (-s)/10000
```

- `sharp_scale` · line 3297 · unverified · axioms unavailable

```lean
lemma sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100
```

- `sharp_tests` · line 3320 · unverified · axioms unavailable

```lean
lemma sharp_tests {s : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100) :
    -102/100 ≤ polyTest s (354/100) 1 ∧ 3900 ≤ polyTest s (354/100) 2 ∧
    polyTest s (365/100) 1 ≤ -174/100 ∧ polyTest s (365/100) 2 ≤ 4600
```

- `sharp_shift` · line 3334 · unverified · axioms unavailable

```lean
lemma sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    354/100 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 365/100
```

- `coeff_plain` · line 3365 · unverified · axioms unavailable

```lean
lemma coeff_plain (s w a r : ℝ) :
    coefficient s w a r = plain s w a r * exp (-(a^2*s))
```

- `abs_monomial` · line 3370 · unverified · axioms unavailable

```lean
lemma abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) (i j k l : ℕ) (hk : k+l ≤ 12) :
    -(3^i*4^j*a^12) ≤ s^i*w^j*a^k*r^l ∧ s^i*w^j*a^k*r^l ≤ 3^i*4^j*a^12
```

- `plain_bound` · line 3382 · unverified · axioms unavailable

```lean
lemma plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) : |plain s w a r| ≤ 20000*a^12
```

- `block_plain` · line 3421 · unverified · axioms unavailable

```lean
lemma block_plain (s q : ℝ) (j : ℕ) :
    blockCorrection s (q-5*s/2) j = plainBlock s q j * exp (-(((j:ℝ)+1)^2*s))
```

- `shifted_bound` · line 3425 · unverified · axioms unavailable

```lean
lemma shifted_bound {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) (i j : ℕ) :
    -((1/100)^i*(6/100)^j) ≤ (s-268/100)^i * (q-36/10)^j ∧
      (s-268/100)^i * (q-36/10)^j ≤ (1/100)^i*(6/100)^j
```

- `eval_block_0` · line 3434 · unverified · axioms unavailable

```lean
lemma eval_block_0 (s q : ℝ) :
    plainBlock s q 0 = (2)*s^2*q^2 +
    (-44/3)*s^3*q +
    (3001/120)*s^4 +
    (-14)*s*q^2 +
    (153/2)*s^2*q +
    (-2119/20)*s^3 +
    (35/2)*q^2 +
    (-205/2)*s*q +
    (1175/8)*s^2 +
    (2/3)*s^4*q +
    (-21/10)*s^5 +
    (20)*q +
    (-199/4)*s +
    (9/4) +
    (1/18)*s^6
```

- `bound_block_0` · line 3454 · unverified · axioms unavailable

```lean
lemma bound_block_0 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 0 ≤ 51/100
```

- `eval_block_1` · line 3461 · unverified · axioms unavailable

```lean
lemma eval_block_1 (s q : ℝ) :
    plainBlock s q 1 = (2048)*s^2*q^2 +
    (-57344/3)*s^3*q +
    (30336)*s^2*q +
    (675968/15)*s^4 +
    (-323136/5)*s^3 +
    (32680)*s^2 +
    (-3584)*s*q^2 +
    (-13280)*s*q +
    (-4696)*s +
    (1120)*q^2 +
    (1160)*q +
    (84) +
    (8192/3)*s^4*q +
    (-169984/15)*s^5 +
    (8192/9)*s^6
```

- `bound_block_1` · line 3481 · unverified · axioms unavailable

```lean
lemma bound_block_1 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 1 ≤ -2600
```

- `eval_block_2` · line 3488 · unverified · axioms unavailable

```lean
lemma eval_block_2 (s q : ℝ) :
    plainBlock s q 2 = (118098)*s^2*q^2 +
    (-1495908)*s^3*q +
    (2473497/2)*s^2*q +
    (195537483/40)*s^4 +
    (-78229719/20)*s^3 +
    (8690895/8)*s^2 +
    (-91854)*s*q^2 +
    (-557685/2)*s*q +
    (-347679/4)*s +
    (25515/2)*q^2 +
    (12960)*q +
    (3561/4) +
    (354294)*s^4*q +
    (-20608101/10)*s^5 +
    (531441/2)*s^6
```

- `bound_block_2` · line 3508 · unverified · axioms unavailable

```lean
lemma bound_block_2 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 2 ≤ 0
```

- `correction_tail` · line 3515 · unverified · axioms unavailable

```lean
lemma correction_tail {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    20000*((j:ℝ)+4)^14 * exp (-(((j:ℝ)+4)^2*s)) ≤ exp (-s)/1000 * (1/2)^j
```

- `tail_actual` · line 3544 · unverified · axioms unavailable

```lean
lemma tail_actual {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (j : ℕ) : |blockCorrection s (q-5*s/2) (j+3)| ≤ exp (-s)/1000*(1/2)^j
```

- `correction_neg` · line 3572 · unverified · axioms unavailable

```lean
theorem correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    nextCoeff (K^2) (shiftQ (K^2)-5*K^2/2) < 0
```

- `tau_pos` · line 3610 · unverified · axioms unavailable

```lean
lemma tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    0 < tau (K^2)
```

- `focus_rows` · line 3622 · unverified · axioms unavailable

```lean
lemma focus_rows (s : ℝ) : Tendsto Prod.fst (focus s) (atTop : Filter ℕ)
```

- `width_top` · line 3625 · unverified · axioms unavailable

```lean
lemma width_top : Tendsto width atTop atTop
```

- `focus_mem` · line 3631 · unverified · axioms unavailable

```lean
lemma focus_mem (s : ℝ) : ∀ᶠ p in focus s, p ∈ closeSet s
```

- `focus_zero` · line 3635 · unverified · axioms unavailable

```lean
lemma focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => residual (K^2) p.1 p.2) (focus (K^2)) (𝓝 0)
```

- `focus_limit` · line 3649 · unverified · axioms unavailable

```lean
lemma focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => normalized (K^2) p.1 p.2 - scaled (K^2) p.1 p.2)
      (focus (K^2)) (𝓝 (-tau (K^2)))
```

- `normalized_sign` · line 3670 · unverified · axioms unavailable

```lean
lemma normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    normalized (K^2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `close_estimate` · line 3676 · unverified · axioms unavailable

```lean
lemma close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n,h) ∈ closeSet (K^2) →
      (scaled (K^2) n h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `near_close` · line 3692 · unverified · axioms unavailable

```lean
lemma near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (he : Near (K^2) n h) : (n,h) ∈ closeSet (K^2)
```

- `timely` · line 3703 · unverified · axioms unavailable

```lean
lemma timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `grid_facts` · line 3729 · unverified · axioms unavailable

```lean
lemma grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) :
    h < previous (K^2) h ∧ 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 ∧
    residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h ∧
    grid (K^2) h ≤ scaled (K^2) (previous (K^2) h) h ∧
    scaled (K^2) (previous (K^2) h) h ≤ grid (K^2) h + 8 * remainder (K^2) h
```

- `previous_estimate` · line 3756 · unverified · axioms unavailable

```lean
lemma previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `rational_spacing` · line 3799 · unverified · axioms unavailable

```lean
lemma rational_spacing {s : ℝ} (hr : ¬ Irrational s) :
    ∃ d : ℝ, 0 < d ∧ ∀ n h : ℕ, 0 < residual s n h → d ≤ residual s n h
```

- `rational_grid` · line 3820 · unverified · axioms unavailable

```lean
lemma rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ¬ Irrational (K^2)) :
    Tendsto (grid (K^2)) atTop atTop
```

- `required_grid_gap` · line 3839 · unverified · axioms unavailable

```lean
theorem required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : ∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, tau (K^2)-ε ≤ grid (K^2) h
```

- `eventual_switches` · line 3853 · unverified · axioms unavailable

```lean
theorem eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) (hg : ∀ᶠ h : ℕ in atTop, tau (K^2)+ε < grid (K^2) h) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `all_large_columns` · line 3862 · unverified · axioms unavailable

```lean
lemma all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h < n →
      (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `eventually_unimodal` · line 3887 · unverified · axioms unavailable

```lean
theorem eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j < n →
      dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
      dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `between_rows` · line 3901 · unverified · axioms unavailable

```lean
theorem between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, guess (K^2) n ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `guess_step` · line 3925 · unverified · axioms unavailable

```lean
lemma guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) : guess (K^2) (n+1) ≤ guess (K^2) n + 1
```

- `guess_mono` · line 3944 · unverified · axioms unavailable

```lean
lemma guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (guess s)
```

- `exceptions` · line 3951 · unverified · axioms unavailable

```lean
theorem exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∃ H : ℕ, ∀ N : ℕ, (misses (K^2) N : ℝ) ≤ H + √(K^2*N+shiftQ (K^2))
```

- `density_one` · line 3981 · unverified · axioms unavailable

```lean
theorem density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N : ℝ)/N) atTop (𝓝 0)
```

- `fastB_cast` · line 4015 · unverified · axioms unavailable

```lean
lemma fastB_cast (n k : ℕ) : (fastB n k : ℝ) = B n k
```

- `double_diff` · line 4021 · unverified · axioms unavailable

```lean
lemma double_diff (n : ℕ) (k : ℤ) :
    (2*n+1:ℝ)*(2*n+2)*diff (B n) k =
      (4*(k:ℝ)^2-(2*n+2))*B (n+1) k
```

- `unit_cast` · line 4032 · unverified · axioms unavailable

```lean
lemma unit_cast (n a j : ℕ) :
    (unitTerm n (a+2) (j+1) : ℝ) = ((2*n+1:ℝ)*(2*n+2))*diff (B n) ((j+1:ℤ)*(a+2))
```

- `fastSum_eq` · line 4040 · unverified · axioms unavailable

```lean
lemma fastSum_eq (n L u : ℕ) :
    (fastSum n L u : ℝ) = ∑ j ∈ range u, (unitTerm n L (j+1) : ℝ)
```

- `strip_eq` · line 4046 · unverified · axioms unavailable

```lean
lemma strip_eq (n a : ℕ) :
    (strip n a : ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      (B n 0-B n 1-(W a (2*n) 1 : ℝ))
```

- `sign_exact` · line 4057 · unverified · axioms unavailable

```lean
lemma sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `exp_interval` · line 4069 · unverified · axioms unavailable

```lean
lemma exp_interval {x : ℝ} (hx : |x| ≤ 1) :
    let S
```

- `exp_close_bounds` · line 4083 · unverified · axioms unavailable

```lean
lemma exp_close_bounds {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    (31023325/10000 ≤ exp (3*s) ∧ exp (3*s) ≤ 31023328/10000) ∧
    (2047000000 ≤ exp (8*s) ∧ exp (8*s) ≤ 2048000000)
```

- `four_tail` · line 4116 · unverified · axioms unavailable

```lean
lemma four_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 4 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2 + f 3)| ≤ c * exp (-s)/2500000000
```

- `rel_exp` · line 4147 · unverified · axioms unavailable

```lean
lemma rel_exp {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    exp (-s)/3102.3328 ≤ exp (-(2^2*s)) ∧ exp (-(2^2*s)) ≤ exp (-s)/3102.3325 ∧
    exp (-s)/2048000000 ≤ exp (-(3^2*s)) ∧ exp (-(3^2*s)) ≤ exp (-s)/2047000000
```

- `base_tail3` · line 4155 · unverified · axioms unavailable

```lean
lemma base_tail3 {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)) + 9 * pol (3^2*s) * exp (-(3^2*s)))| ≤ 100*exp (-s)/2500000000
```

- `precise_scale` · line 4180 · unverified · axioms unavailable

```lean
lemma precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    sLo ≤ K^2 ∧ K^2 ≤ sHi
```

- `tight_tests` · line 4212 · unverified · axioms unavailable

```lean
lemma tight_tests {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    -1.37235 ≤ polyTest s qLo 1 ∧ 4257.33 ≤ polyTest s qLo 2 ∧ 355700 ≤ polyTest s qLo 3 ∧
    polyTest s qHi 1 ≤ -1.37264 ∧ polyTest s qHi 2 ≤ 4257.46 ∧ polyTest s qHi 3 ≤ 355800
```

- `test_tail3` · line 4228 · unverified · axioms unavailable

```lean
lemma test_tail3 {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)) + polyTest s q 3 * exp (-(3^2*s)))| ≤
      1000 * exp (-s)/2500000000
```

- `precise_shift` · line 4244 · unverified · axioms unavailable

```lean
theorem precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    qLo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ qHi
```

- `segment_spec` · line 4282 · unverified · axioms unavailable

```lean
lemma segment_spec (a j : ℕ) (hs : segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a+j) :
    verify h = true
```

- `checked_row` · line 4292 · unverified · axioms unavailable

```lean
lemma checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hv : verify h = true) :
    boundary (K^2) (shiftQ (K^2)) h = firstRow h ∧
    h+1 < firstRow h ∧
    dyckHeightCount (firstRow h) h < dyckHeightCount (firstRow h) (h+1) ∧
    dyckHeightCount (firstRow h-1) (h+1) ≤ dyckHeightCount (firstRow h-1) h
```

- `quartic_pos` · line 4324 · unverified · axioms unavailable

```lean
lemma quartic_pos {n : ℕ} {k : ℤ} (hk : 11*((n:ℝ)+2) ≤ 4*(k:ℝ)^2) :
    0 < quartic n k
```

- `descending_tail` · line 4335 · unverified · axioms unavailable

```lean
theorem descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n)
    (ht : 11*(n+2) ≤ 4*(h+2)^2) : dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `win_of_check` · line 4361 · unverified · axioms unavailable

```lean
lemma win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hv : verify h = true) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `tail_agrees` · line 4372 · unverified · axioms unavailable

```lean
lemma tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11*(n+2) ≤ 4*(h+2)^2) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `first_segment` · line 4382 · unverified · axioms unavailable

```lean
lemma first_segment : segment 1 64 = true
```

- `second_segment` · line 4384 · unverified · axioms unavailable

```lean
lemma second_segment : segment 65 36 = true
```

- `verified_prefix` · line 4386 · unverified · axioms unavailable

```lean
theorem verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : verify h = true
```

- `prefix_comparison` · line 4391 · unverified · axioms unavailable

```lean
theorem prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hu : n ≤ 3855) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `prefix_formula` · line 4400 · unverified · axioms unavailable

```lean
theorem prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3855) :
    0 ≤ K^2*n+shiftQ (K^2) ∧ (modalHeight n : ℤ) = guess (K^2) n
```

- `S_pos` · line 4436 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 4447 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 4468 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 4473 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 4478 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 4480 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 4484 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 4491 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 4500 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 4515 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `compute_fits` · line 4561 · unverified · axioms unavailable

```lean
lemma compute_fits {z b D T x e i j k : ℝ}
    {z' b' D' T' x' e' i' j' k' : Box}
    (hz : Fits z' z)
    (hb : Fits b' b)
    (hD : Fits D' D)
    (hT : Fits T' T)
    (hx : Fits x' x)
    (he : Fits e' e)
    (hi : Fits i' i)
    (hj : Fits j' j)
    (hk : Fits k' k)
    :
    let c
```

- `valid_three` · line 4649 · unverified · axioms unavailable

```lean
lemma valid_three : valid 10 ∧ valid 1000 ∧ valid 27000
```

- `bounds_three` · line 4652 · unverified · axioms unavailable

```lean
lemma bounds_three :
    (-14)*S ≤ 10*(headBox 10).lo ∧ 10*(headBox 10).hi ≤ -4*S ∧
    (-12)*S ≤ (headBox 1000).lo ∧ (headBox 1000).hi ≤ 12*S ∧
    (-400)*S ≤ (headBox 27000).lo ∧ (headBox 27000).hi ≤ 400*S
```

- `scale_fits` · line 4657 · unverified · axioms unavailable

```lean
lemma scale_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) : Fits scaleBox s
```

- `x_fits` · line 4661 · unverified · axioms unavailable

```lean
lemma x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3800) : Fits xBox x
```

- `w_fits` · line 4665 · unverified · axioms unavailable

```lean
lemma w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h t : ℕ) (ht : |residual (K^2) n h| ≤ t/10000) :
    Fits (wBox t) (((h:ℝ)+2)^2-K^2*width n)
```

- `rem_fits` · line 4678 · unverified · axioms unavailable

```lean
lemma rem_fits {y : ℝ} (hy : |y| ≤ 3) : Fits remBox y
```

- `err_fits` · line 4683 · unverified · axioms unavailable

```lean
lemma err_fits (a : ℕ) {e : ℝ} (he : -(3*(a:ℝ)^2)^4/20-1 ≤ e) (he' : e ≤ (3*(a:ℝ)^2)^2) :
    Fits (errBox a) e
```

- `mult_fits` · line 4688 · unverified · axioms unavailable

```lean
lemma mult_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    Fits (multBox a) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `valid.safe_at` · line 4707 · unverified · axioms unavailable

```lean
lemma valid.safe_at {t : ℕ} (hv : valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
    safe t a r
```

- `box_approx` · line 4727 · unverified · axioms unavailable

```lean
lemma box_approx {a r : ℕ} {sb wb xb : Box} (hsa : passes (boxes sb wb xb a r)) {s w x e : ℝ}
    (hs : Fits sb s) (hw : Fits wb w) (hx : Fits xb x)
    (he : Fits (errBox a) e) :
    ApproxBox (boxes sb wb xb a r).2.2 ((a:ℝ)^2*s) ((a:ℝ)^2*w+(r:ℝ)^2)
      (4*((a:ℝ)^2*s)*(r:ℝ)^2) (4*((a:ℝ)^2*w)*(r:ℝ)^2) x e
```

- `jet_bound` · line 4756 · unverified · axioms unavailable

```lean
lemma jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) :
    |exp c| ≤ 3
```

- `exp_jet` · line 4767 · unverified · axioms unavailable

```lean
lemma exp_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ exp p = 1 + p + p^2/2 + p^3*u/6
```

- `cosh_jet` · line 4790 · unverified · axioms unavailable

```lean
lemma cosh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ cosh p = 1 + p^2/2 + p^4/24 + p^6*u/720
```

- `sinh_jet` · line 4824 · unverified · axioms unavailable

```lean
lemma sinh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ sinh p = p + p^3/6 + p^5*u/120
```

- `expo_split` · line 4861 · unverified · axioms unavailable

```lean
lemma expo_split (x e z b d c : ℝ) (hc : c^2 = x*d) :
    let v
```

- `quart_split` · line 4871 · unverified · axioms unavailable

```lean
lemma quart_split (x z b D T c : ℝ) (hc : c^2 = x*(D+x*T)) :
    let P
```

- `mean_exp` · line 4880 · unverified · axioms unavailable

```lean
lemma mean_exp (z y u V W : ℝ) :
    (exp (-z+y+u)*(V+W)+exp (-z+y+(-u))*(V+(-W)))/2 =
    exp (-z)*exp y*(V*cosh u+W*sinh u)
```

- `cosh_expand` · line 4886 · unverified · axioms unavailable

```lean
lemma cosh_expand (x d D T B B1 i c : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (hi : cosh (c*B) = 1+(c*B)^2/2+(c*B)^4/24+(c*B)^6*i/720) :
    cosh (c*B) = 1+x*D/2+x^2*((T+d*B1*(B-1))/2+
      (d*d)*((B*B)*(B*B))/24*(1+x*d*(B*B)*i/30))
```

- `sinh_expand` · line 4895 · unverified · axioms unavailable

```lean
lemma sinh_expand (x d B j c : ℝ) (hc : c^2 = x*d)
    (hj : sinh (c*B) = c*B+(c*B)^3/6+(c*B)^5*j/120) :
    sinh (c*B) = c*B*(1+x*(d*(B*B)/6*(1+x*d*(B*B)*j/20)))
```

- `exp_expand` · line 4902 · unverified · axioms unavailable

```lean
lemma exp_expand (x A A0 A1 k : ℝ) (ha : A = A0+x*A1)
    (hk : exp (x*A) = 1+x*A+(x*A)^2/2+(x*A)^3*k/6) :
    exp (x*A) = 1+x*A0+x^2*(A1+(A*A)/2*(1+x*A*k/3))
```

- `inside_expand` · line 4908 · unverified · axioms unavailable

```lean
lemma inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (he : E = E0+x*E1) (ho : O = O0+x*O1) :
    let M
```

- `outer_expand` · line 4917 · unverified · axioms unavailable

```lean
lemma outer_expand (x A0 H P M N : ℝ) :
    (1+x*A0+x^2*H)*(P+x*(M+x*N)) =
    P+x*(M+A0*P)+x^2*(N+A0*(M+x*N)+H*(P+x*(M+x*N)))
```

- `localX_eq` · line 4923 · unverified · axioms unavailable

```lean
lemma localX_eq (z x b D : ℝ) :
    let P
```

- `sample_pair` · line 4934 · unverified · axioms unavailable

```lean
lemma sample_pair {bnd : Box} {z b D T x e c : ℝ}
    (h : ApproxBox bnd z b D T x e) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, Fits bnd R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `small_log` · line 4988 · unverified · axioms unavailable

```lean
lemma small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/6) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-2*v^7/5) ≤ (1-v)/(1+v)
```

- `seventh_tight` · line 4999 · unverified · axioms unavailable

```lean
lemma seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    k^8/20/m^7 + 2*(gap m k)^7/5 ≤ (k+1)^8/20/m^7
```

- `ratio_refined` · line 5007 · unverified · axioms unavailable

```lean
lemma ratio_refined (n k : ℕ) (hk : 6*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - (k:ℝ)^8/20/(width n)^7) ≤ ratio n k
```

- `ratio_pair` · line 5022 · unverified · axioms unavailable

```lean
lemma ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    exp (expo x (-U^4/20-1) p) ≤ ratio n k ∧ ratio n k ≤ exp (expo x (U^2) p)
```

- `Sharp.arg` · line 5062 · unverified · axioms unavailable

```lean
lemma Sharp.arg {s m L a r : ℝ} (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    5/2*a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ 3*a^2
```

- `quart_nonneg` · line 5086 · unverified · axioms unavailable

```lean
lemma quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ quart x p
```

- `ratio_weight` · line 5090 · unverified · axioms unavailable

```lean
lemma ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    (0 ≤ quart x p →
      sample x (-U^4/20-1) p ≤ kernel n k ∧ kernel n k ≤ sample x (U^2) p) ∧
    (quart x p ≤ 0 →
      sample x (U^2) p ≤ kernel n k ∧ kernel n k ≤ sample x (-U^4/20-1) p)
```

- `real_pair_sandwich` · line 5105 · unverified · axioms unavailable

```lean
lemma real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ}
    (h : Sharp s (width n) L) (hx : x = (width n)⁻¹)
    (ha : 1 ≤ a) (ha' : 36*(3*a^2) ≤ width n) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    let U
```

- `fit_sandwich` · line 5140 · unverified · axioms unavailable

```lean
lemma fit_sandwich {b : Box} {u v y : ℝ} (hu : Fits b u) (hv : Fits b v)
    (h : u ≤ y ∧ y ≤ v) : Fits b y
```

- `scaled_sample` · line 5147 · unverified · axioms unavailable

```lean
lemma scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : Box}
    (h : Sharp s m L) (hs : Fits sb s) (hw : Fits wb (L^2-s*m)) (hx : Fits xb m⁻¹)
    (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s))) (hsa : passes (boxes sb wb xb a r))
    {e : ℝ} (he : Fits (errBox a) e) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r))
```

- `paired_box` · line 5184 · unverified · axioms unavailable

```lean
lemma paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : Box}
    (h : Sharp s (width n) L) (hsc : Fits sb s) (hw : Fits wb (L^2-s*width n))
    (hx : Fits xb (width n)⁻¹) (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s)))
    (hsa : passes (boxes sb wb xb a r)) (ha : 36*(3*(a:ℝ)^2) ≤ width n) (hr : r < a)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r))
```

- `piece_fits` · line 5216 · unverified · axioms unavailable

```lean
lemma piece_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t)
    (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
    Fits (unitBox t (j+1) r) (piece s n h j r)
```

- `measured_eq` · line 5234 · unverified · axioms unavailable

```lean
lemma measured_eq (s : ℝ) (n h j : ℕ) :
    measured s n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), piece s n h j (u-v+(v-u))
```

- `head_fits` · line 5263 · unverified · axioms unavailable

```lean
lemma head_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t) :
    Fits (headBox t) (∑ j ∈ range 4, measured s n h j)
```

- `Sharp.weight` · line 5294 · unverified · axioms unavailable

```lean
lemma Sharp.weight {s m L a : ℝ} (h : Sharp s m L) : exp (-(a^2*s)) ≤ sharpWeight a
```

- `sharp_kernel_window` · line 5303 · unverified · axioms unavailable

```lean
lemma sharp_kernel_window {n k : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_pair_estimate` · line 5317 · unverified · axioms unavailable

```lean
lemma sharp_pair_estimate {n k l : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_block_estimate` · line 5338 · unverified · axioms unavailable

```lean
lemma sharp_block_estimate {n h j : ℕ} (hw : Sharp s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ sharpCost (j+1)/(width n)^2
```

- `sharpCost_eq` · line 5366 · unverified · axioms unavailable

```lean
lemma sharpCost_eq (a : ℝ) : sharpCost a = 6000000000*a^14*exp (-(5/2*a^2))
```

- `sharp_tail` · line 5370 · unverified · axioms unavailable

```lean
lemma sharp_tail (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+5) ≤ exp (-s)/1000 * (1/2)^j
```

- `measured_tail` · line 5401 · unverified · axioms unavailable

```lean
lemma measured_tail {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+4)| ≤ 1/1000*(1/2)^j
```

- `measured_sum` · line 5418 · unverified · axioms unavailable

```lean
lemma measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    HasSum (measured (K^2) n h) (adjustment (K^2) n h)
```

- `effective_tail` · line 5430 · unverified · axioms unavailable

```lean
lemma effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j| ≤ 1/500
```

- `slope_term_bound` · line 5445 · unverified · axioms unavailable

```lean
lemma slope_term_bound (hs : 8/3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
    |slopeTerm s a| ≤ 200*(a^10 * exp (-(a^2*s)))
```

- `slope_scale_bound` · line 5463 · unverified · axioms unavailable

```lean
lemma slope_scale_bound (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    8 ≤ slopeScale s ∧ slopeScale s ≤ 9
```

- `fit_bounds` · line 5485 · unverified · axioms unavailable

```lean
lemma fit_bounds {b : Box} {v : ℝ} {l u p : ℤ} (h : Fits b v) (hp : 0 < p)
    (hl : l*S ≤ p*b.lo) (hu : p*b.hi ≤ u*S) :
    l ≤ (p:ℝ)*v ∧ (p:ℝ)*v ≤ u
```

- `adjustment_bounds` · line 5499 · unverified · axioms unavailable

```lean
lemma adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    (|residual (K^2) n h| ≤ 0.001 →
      -1.41 ≤ adjustment (K^2) n h ∧ adjustment (K^2) n h ≤ -0.39) ∧
    (|residual (K^2) n h| ≤ 0.1 → |adjustment (K^2) n h| ≤ 13) ∧
    (|residual (K^2) n h| ≤ 2.7 → |adjustment (K^2) n h| ≤ 401)
```

- `switch_estimates` · line 5528 · unverified · axioms unavailable

```lean
lemma switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hb : SwitchRow (K^2) n h) :
    Sharp (K^2) (width n) (h+2) ∧ |residual (K^2) n h| ≤ 2.7
```

- `sign_arithmetic` · line 5549 · unverified · axioms unavailable

```lean
lemma sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
    (h₁ : |R| ≤ 0.001 → -1.41 ≤ V - C*(m*R) ∧ V - C*(m*R) ≤ -0.39)
    (h₂ : |R| ≤ 0.1 → |V - C*(m*R)| ≤ 13) (h₃ : |V - C*(m*R)| ≤ 401) :
    (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V)
```

- `observed_sign` · line 5579 · unverified · axioms unavailable

```lean
lemma observed_sign (s : ℝ) (n h : ℕ) : observed s n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `switch_signs` · line 5584 · unverified · axioms unavailable

```lean
theorem switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : SwitchRow (K^2) n h) :
    (scaled (K^2) n h ≤ 0.04 → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (0.18 ≤ scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `all_timely` · line 5595 · unverified · axioms unavailable

```lean
theorem all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 1 ≤ h) :
    let n
```

- `extra_certificate` · line 5611 · unverified · axioms unavailable

```lean
lemma extra_certificate : valid 54000 ∧ (-1100)*S ≤ (headBox 54000).lo ∧
    (headBox 54000).hi ≤ 1100*S
```

- `two_before` · line 5614 · unverified · axioms unavailable

```lean
lemma two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `column_bounds` · line 5651 · unverified · axioms unavailable

```lean
theorem column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `unimodal` · line 5667 · unverified · axioms unavailable

```lean
theorem unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
    (h₄ : dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `all_rows` · line 5677 · unverified · axioms unavailable

```lean
theorem all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hp : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n : ℤ) ∧ (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `rational_repeat` · line 5706 · unverified · axioms unavailable

```lean
lemma rational_repeat (hp : 0 < s) (hi : ¬ Irrational s) (n h N : ℕ) :
    ∃ i j : ℕ, N < i ∧ ((j:ℝ)+2)^2-s*i = ((h:ℝ)+2)^2-s*n
```

- `exact_residual` · line 5729 · unverified · axioms unavailable

```lean
lemma exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
    residual (K^2) n h ≤ 0
```

- `forced_prediction` · line 5753 · unverified · axioms unavailable

```lean
theorem forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n : ℕ) (hn : 1 ≤ n) : (modalHeight n:ℤ) = guess (K^2) n
```

- `law_iff_switches` · line 5770 · unverified · axioms unavailable

```lean
theorem law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `before_boundary` · line 5783 · unverified · axioms unavailable

```lean
lemma before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    h < previous (K^2) h ∧ previous (K^2) h + 1 = boundary (K^2) (shiftQ (K^2)) h
```

- `late_iff` · line 5792 · unverified · axioms unavailable

```lean
lemma late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    lateTest (K^2) h ↔ dyckHeightCount (previous (K^2) h) (h+1) ≤
      dyckHeightCount (previous (K^2) h) h
```

- `late_bounds` · line 5798 · unverified · axioms unavailable

```lean
theorem late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    (lateTest (K^2) h → 0.039 ≤ grid (K^2) h) ∧
    (0.18 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `law_iff_late` · line 5814 · unverified · axioms unavailable

```lean
theorem law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → lateTest (K^2) h
```

- `effective_reduction` · line 5833 · unverified · axioms unavailable

```lean
theorem effective_reduction {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `of_grid_bound` · line 5845 · unverified · axioms unavailable

```lean
theorem of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 100 < h → 0.18 ≤ grid (K^2) h) : Law
```

- `powers_ok` · line 5859 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 5870 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 5887 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 280, v^k/k.factorial)
```

- `ev_ok` · line 5902 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 5927 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 5932 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 5942 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 5966 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 5982 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 20).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 20).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 20).lo ∧
    (firstBoxes (testB betweenS rightQ) 20).hi < -(10^15)
```

- `far_terms` · line 5988 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+21)^10*exp (-(((j:ℝ)+21)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 6019 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 20 + ⟨-2,2⟩) v
```

- `base_eval` · line 6051 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 20 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 6073 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 20 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 6087 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 6094 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 6103 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 6107 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 6114 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 6119 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `clearRun_spec` · line 6216 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 6226 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 6251 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 6274 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 6282 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 6307 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 6323 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 6345 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 6353 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 6365 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 6398 · unverified · axioms unavailable

```lean
lemma covered : 18*10^99 < limit
```

- `certified_200` · line 6400 · unverified · axioms unavailable

```lean
theorem certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^200) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `unbounded_test` · line 6416 · unverified · axioms unavailable

```lean
theorem unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `tail13` · line 6469 · unverified · axioms unavailable

```lean
lemma tail13 (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+14) ≤ exp (-s)/(2*10^180) * (1/2)^j
```

- `measured13` · line 6500 · unverified · axioms unavailable

```lean
lemma measured13 {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+13)| ≤ 1/(2*10^180)*(1/2)^j
```

- `effective13` · line 6513 · unverified · axioms unavailable

```lean
lemma effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j| ≤ 1/10^180
```

- `audit_ok` · line 6528 · unverified · axioms unavailable

```lean
lemma audit_ok (a b : ℕ) (h : audit a b = true) (r : ℕ) (hr : r < b) :
    passes (boxes betweenS narrowW tinyX a r)
```

- `tested_ok` · line 6538 · unverified · axioms unavailable

```lean
lemma tested_ok (n : ℕ) (h : tested n = true) (j r : ℕ) (hj : j < n) (hr : r ≤ j) :
    passes (boxes betweenS narrowW tinyX (j+1) r)
```

- `sumB_ok` · line 6548 · unverified · axioms unavailable

```lean
lemma sumB_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j, j < n → Fits (f j) (g j)) : Fits (sumB f n) (∑ j ∈ range n, g j)
```

- `fine_power` · line 6556 · unverified · axioms unavailable

```lean
lemma fine_power (hs : Fits betweenS s) (hl : 2 ≤ s) (hu : s ≤ 3)
    {a : ℕ} (ha : 1 ≤ a) :
    Fits (powers (evBox betweenS) (a^2-1)) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `precise_piece` · line 6564 · unverified · axioms unavailable

```lean
lemma precise_piece {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true)
    (j r : ℕ) (hj : j < 13) (hr : r ≤ j) :
    Fits (fineUnit (j+1) r) (piece s n h j r)
```

- `double_eq` · line 6582 · unverified · axioms unavailable

```lean
lemma double_eq (f : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, f (u-v+(v-u))) =
    ∑ u ∈ range n, (f 0 + 2*∑ v ∈ range u, f (v+1))
```

- `total_fit` · line 6599 · unverified · axioms unavailable

```lean
lemma total_fit {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true) :
    Fits total (∑ j ∈ range 13, measured s n h j)
```

- `slope_fit` · line 6615 · unverified · axioms unavailable

```lean
lemma slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits slopeBox (-curvature (K^2))
```

- `close_input` · line 6625 · unverified · axioms unavailable

```lean
lemma close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) :
    let n
```

- `cutoff_fit` · line 6673 · unverified · axioms unavailable

```lean
lemma cutoff_fit (i : ℤ) : Fits (edge i) (cutoff i)
```

- `threshold_fit` · line 6677 · unverified · axioms unavailable

```lean
lemma threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18)
    (hv : tested 13 = true) (i : ℤ) :
    let n
```

- `sign_cut` · line 6701 · unverified · axioms unavailable

```lean
lemma sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) (hc : Certificate) :
    let n
```

- `edge_bounds` · line 6729 · unverified · axioms unavailable

```lean
lemma edge_bounds :
    cutoff 2 < 0.18 ∧ cutoff (-2) + 1/10^190 ≤ cutoff (-1) ∧
    0.10471295192345 < cutoff (-2) ∧ cutoff 2 < 0.10471295192346
```

- `sharp_late` · line 6734 · unverified · axioms unavailable

```lean
lemma sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hc : Certificate) :
    (lateTest (K^2) h → cutoff (-2) < grid (K^2) h) ∧
    (cutoff 2 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `with_cutoff` · line 6750 · unverified · axioms unavailable

```lean
lemma with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Certificate) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `width_cutoff` · line 6767 · unverified · axioms unavailable

```lean
lemma width_cutoff : cutoff 2 - cutoff (-2) = 4/10^160
```

- `tight_cert` · line 6773 · unverified · axioms unavailable

```lean
lemma tight_cert :
    tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo
```

- `exact_test` · line 6776 · unverified · axioms unavailable

```lean
theorem exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `sufficient_gap` · line 6781 · unverified · axioms unavailable

```lean
theorem sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 18*10^99 < h+2 → cutoff 2 ≤ grid (K^2) h) : Law
```

- `residual_small` · line 6798 · unverified · axioms unavailable

```lean
lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2
```

- `triangle` · line 6821 · unverified · axioms unavailable

```lean
lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2)
```

- `rational_cert` · line 6865 · unverified · axioms unavailable

```lean
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S
```

- `rational_est` · line 6869 · unverified · axioms unavailable

```lean
lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149
```

- `separated` · line 6883 · unverified · axioms unavailable

```lean
lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150)
```

- `isolated` · line 6915 · unverified · axioms unavailable

```lean
theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49)
```

- `irr_sep` · line 6926 · unverified · axioms unavailable

```lean
lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ
```

- `sparse_all` · line 6952 · unverified · axioms unavailable

```lean
theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D
```

- `miss_position` · line 6970 · unverified · axioms unavailable

```lean
lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h
```

- `sort_three` · line 7009 · unverified · axioms unavailable

```lean
lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `sparse_card` · line 7024 · unverified · axioms unavailable

```lean
lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1)
```

- `sparse_misses` · line 7043 · unverified · axioms unavailable

```lean
lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1)
```

- `sparse_estimate` · line 7080 · unverified · axioms unavailable

```lean
lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ)
```

- `uniform_exceptions` · line 7106 · unverified · axioms unavailable

```lean
theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49
```

- `negligible` · line 7112 · unverified · axioms unavailable

```lean
theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0)
```

- `record_exists` · line 7145 · unverified · axioms unavailable

```lean
lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1)
```

- `class_forced` · line 7167 · unverified · axioms unavailable

```lean
lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋
```

- `record_coprime` · line 7190 · unverified · axioms unavailable

```lean
lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs
```

- `unique_class` · line 7208 · unverified · axioms unavailable

```lean
lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)]
```

- `check_star` · line 7219 · unverified · axioms unavailable

```lean
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S
```

- `star_est` · line 7223 · unverified · axioms unavailable

```lean
lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200
```

- `record_large` · line 7237 · unverified · axioms unavailable

```lean
lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m
```

- `candidate_exists` · line 7267 · unverified · axioms unavailable

```lean
lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2)
```

- `record_criterion` · line 7301 · unverified · axioms unavailable

```lean
theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `record_opposite` · line 7319 · unverified · axioms unavailable

```lean
lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0
```

- `records_double` · line 7346 · unverified · axioms unavailable

```lean
theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k
```

- `determinant_ne` · line 7356 · unverified · axioms unavailable

```lean
lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0
```

- `candidate_span` · line 7374 · unverified · axioms unavailable

```lean
lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n
```

- `candidate_unique` · line 7395 · unverified · axioms unavailable

```lean
lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y
```

- `later_record` · line 7411 · unverified · axioms unavailable

```lean
lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n
```

- `finite_step` · line 7430 · unverified · axioms unavailable

```lean
theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite
```

- `sparse_criterion` · line 7445 · unverified · axioms unavailable

```lean
theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `rootClass_spec` · line 7462 · unverified · axioms unavailable

```lean
lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]
```

- `candidate_mod` · line 7487 · unverified · axioms unavailable

```lean
lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m
```

- `candidate_index` · line 7498 · unverified · axioms unavailable

```lean
lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n
```

- `final_criterion` · line 7519 · unverified · axioms unavailable

```lean
theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j
```

- `by_records` · line 7534 · unverified · axioms unavailable

```lean
theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `first_best` · line 7550 · unverified · axioms unavailable

```lean
lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n
```

- `best_step` · line 7565 · unverified · axioms unavailable

```lean
lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ)
```

- `best_convergent` · line 7631 · unverified · axioms unavailable

```lean
lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n
```

- `record_convergent` · line 7648 · unverified · axioms unavailable

```lean
theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m
```

- `convergent_criterion` · line 7661 · unverified · axioms unavailable

```lean
theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m
```

- `sufficient_nonsquare` · line 7672 · unverified · axioms unavailable

```lean
theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law
```

- `empirical_shift_fails` · line 7693 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

- `empirical_example` · line 7719 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

- `law_through_200` · line 7747 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 7755 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `telescope` · line 7779 · unverified · axioms unavailable

```lean
lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2)
```

- `cosineSum_value` · line 7791 · unverified · axioms unavailable

```lean
lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi)
```

- `cosineSum_skip` · line 7815 · unverified · axioms unavailable

```lean
lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2)
```

- `initial` · line 7827 · unverified · axioms unavailable

```lean
lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0
```

- `left_boundary` · line 7852 · unverified · axioms unavailable

```lean
lemma left_boundary (h t : ℕ) : kernel h t 0 = 0
```

- `right_boundary` · line 7854 · unverified · axioms unavailable

```lean
lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0
```

- `propagate` · line 7861 · unverified · axioms unavailable

```lean
lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2)
```

- `paths_left` · line 7881 · unverified · axioms unavailable

```lean
lemma paths_left (h t : ℕ) : paths h t 0 = 0
```

- `paths_right` · line 7882 · unverified · axioms unavailable

```lean
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0
```

- `kernel_eq` · line 7885 · unverified · axioms unavailable

```lean
lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ)
```

- `returns` · line 7901 · unverified · axioms unavailable

```lean
theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a
```

- `ends_mem` · line 7920 · unverified · axioms unavailable

```lean
lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x
```

- `edges_snoc` · line 7925 · unverified · axioms unavailable

```lean
lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val)
```

- `ends_succ` · line 7932 · unverified · axioms unavailable

```lean
lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card
```

- `ends_bound` · line 7968 · unverified · axioms unavailable

```lean
lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1
```

- `word_count` · line 7974 · unverified · axioms unavailable

```lean
lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x
```

- `travel` · line 8022 · unverified · axioms unavailable

```lean
lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val)
```

- `midpoint_bound` · line 8039 · unverified · axioms unavailable

```lean
lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n
```

- `resize_val` · line 8056 · unverified · axioms unavailable

```lean
lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val
```

- `move_end` · line 8059 · unverified · axioms unavailable

```lean
lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x
```

- `capped_card` · line 8064 · unverified · axioms unavailable

```lean
lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card
```

- `layer` · line 8089 · unverified · axioms unavailable

```lean
lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card
```

- `height_spectral` · line 8113 · unverified · axioms unavailable

```lean
theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1
```

- `spectralH1` · line 8123 · unverified · axioms unavailable

```lean
theorem spectralH1 : OMA.R_oeis_a259899_R1.H1
```

- `comparison` · line 8153 · unverified · axioms unavailable

```lean
lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2)
```

- `pass_iff` · line 8161 · unverified · axioms unavailable

```lean
lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v
```

- `h3_iff_law` · line 8181 · unverified · axioms unavailable

```lean
lemma h3_iff_law : H3 ↔ Law
```

- `exact_gap` · line 8192 · unverified · axioms unavailable

```lean
theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `prefix200` · line 8198 · unverified · axioms unavailable

```lean
theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋
```

- `left_always` · line 8206 · unverified · axioms unavailable

```lean
lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m
```

- `S_pos` · line 8241 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 8252 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 8273 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 8278 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 8283 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 8285 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 8289 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 8296 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 8305 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 8320 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `powers_ok` · line 8345 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 8356 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `iter_ok` · line 8375 · unverified · axioms unavailable

```lean
lemma iter_ok {b : Box} {v : ℝ} (hv : Fits b (exp v)) (j : ℕ) :
    Fits (squareIter b j) (exp (2^j*v))
```

- `binary_ok` · line 8390 · unverified · axioms unavailable

```lean
lemma binary_ok {x : Box} {v : ℝ} (h : Fits x v) (n j : ℕ) (hj : n ≤ j) :
    Fits (binary x n j) (v^n)
```

- `series_accuracy` · line 8412 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1/10^64) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 136, v^k/k.factorial)
```

- `ev_ok` · line 8430 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 8456 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (rapid (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 8461 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 8471 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 8495 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 8523 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 86).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 86).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 86).lo ∧
    (firstBoxes (testB betweenS rightQ) 86).hi < -(10^15)
```

- `far_terms` · line 8529 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+87)^10*exp (-(((j:ℝ)+87)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 8560 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 87 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 86 + ⟨-2,2⟩) v
```

- `base_eval` · line 8592 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 86 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 8614 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 86 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 8628 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 8635 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 8644 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 8648 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 8655 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 8660 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `covered` · line 8793 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `deep` · line 8794 · unverified · axioms unavailable

```lean
lemma deep : 18*(10^204)^10*10^7 < limit
```

- `bit_ok` · line 8796 · unverified · axioms unavailable

```lean
lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true
```

- `square_ok` · line 8805 · unverified · axioms unavailable

```lean
lemma square_ok (L : ℕ) : passes (L^2) = true
```

- `clearRun_spec` · line 8818 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 8828 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 8854 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False
```

- `mul_interval` · line 8877 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 8885 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 8910 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 8926 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 8955 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 8960 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `band0` · line 8981 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 300
```

- `band300` · line 8984 · unverified · axioms unavailable

```lean
lemma band300 : Block 300 600
```

- `band600` · line 8987 · unverified · axioms unavailable

```lean
lemma band600 : Block 600 900
```

- `band900` · line 8990 · unverified · axioms unavailable

```lean
lemma band900 : Block 900 1200
```

- `band1200` · line 8993 · unverified · axioms unavailable

```lean
lemma band1200 : Block 1200 1500
```

- `band1500` · line 8996 · unverified · axioms unavailable

```lean
lemma band1500 : Block 1500 1800
```

- `band1800` · line 8999 · unverified · axioms unavailable

```lean
lemma band1800 : Block 1800 2100
```

- `band2100` · line 9002 · unverified · axioms unavailable

```lean
lemma band2100 : Block 2100 2400
```

- `band2400` · line 9005 · unverified · axioms unavailable

```lean
lemma band2400 : Block 2400 2700
```

- `band2700` · line 9008 · unverified · axioms unavailable

```lean
lemma band2700 : Block 2700 3000
```

- `band3000` · line 9011 · unverified · axioms unavailable

```lean
lemma band3000 : Block 3000 3300
```

- `band3300` · line 9014 · unverified · axioms unavailable

```lean
lemma band3300 : Block 3300 3600
```

- `band3600` · line 9017 · unverified · axioms unavailable

```lean
lemma band3600 : Block 3600 3900
```

- `band3900` · line 9020 · unverified · axioms unavailable

```lean
lemma band3900 : Block 3900 4200
```

- `band4200` · line 9023 · unverified · axioms unavailable

```lean
lemma band4200 : Block 4200 4500
```

- `band4500` · line 9026 · unverified · axioms unavailable

```lean
lemma band4500 : Block 4500 4800
```

- `band4800` · line 9029 · unverified · axioms unavailable

```lean
lemma band4800 : Block 4800 5100
```

- `band5100` · line 9032 · unverified · axioms unavailable

```lean
lemma band5100 : Block 5100 5400
```

- `band5400` · line 9035 · unverified · axioms unavailable

```lean
lemma band5400 : Block 5400 5700
```

- `band5700` · line 9038 · unverified · axioms unavailable

```lean
lemma band5700 : Block 5700 6000
```

- `band6000` · line 9041 · unverified · axioms unavailable

```lean
lemma band6000 : Block 6000 6300
```

- `band6300` · line 9044 · unverified · axioms unavailable

```lean
lemma band6300 : Block 6300 6600
```

- `band6600` · line 9047 · unverified · axioms unavailable

```lean
lemma band6600 : Block 6600 6900
```

- `band6900` · line 9050 · unverified · axioms unavailable

```lean
lemma band6900 : Block 6900 7200
```

- `band7200` · line 9053 · unverified · axioms unavailable

```lean
lemma band7200 : Block 7200 7500
```

- `band7500` · line 9056 · unverified · axioms unavailable

```lean
lemma band7500 : Block 7500 7800
```

- `band7800` · line 9059 · unverified · axioms unavailable

```lean
lemma band7800 : Block 7800 8023
```

- `cover_end` · line 9062 · unverified · axioms unavailable

```lean
lemma cover_end : (limit-1)^2 < start 8023
```

- `grid_prefix` · line 9076 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 9086 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 9098 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 9129 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `certified_4096` · line 9145 · unverified · axioms unavailable

```lean
theorem certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^128)^32) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `through_1000` · line 9172 · unverified · axioms unavailable

```lean
theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `through_4096` · line 9182 · unverified · axioms unavailable

```lean
theorem through_4096 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^4096 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊√(K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `power_limit` · line 9192 · unverified · axioms unavailable

```lean
lemma power_limit : 18*10^2047 < Lattice.limit
```

- `integer_test` · line 9196 · unverified · axioms unavailable

```lean
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^2047 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `OMA.solution` · line 9216 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a259899_R1.H3
```

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached or process killed

- `least_peak` · line 72 · unverified · axioms unavailable

```lean
lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m
```

- `left` · line 130 · unverified · axioms unavailable

```lean
@[simp] lemma left (a b t : ℕ) : J a b t 0 = 0
```

- `right` · line 133 · unverified · axioms unavailable

```lean
lemma right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0
```

- `step` · line 136 · unverified · axioms unavailable

```lean
lemma step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
    J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
```

- `terminal` · line 142 · unverified · axioms unavailable

```lean
lemma terminal (a b t : ℕ) :
    E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t
```

- `diagonal` · line 149 · unverified · axioms unavailable

```lean
lemma diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1)
```

- `terminal_pos` · line 156 · unverified · axioms unavailable

```lean
lemma terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k)
```

- `cross` · line 163 · unverified · axioms unavailable

```lean
lemma cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
    (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
    (x + if A then 0 else p) * (v + if B then 0 else s) ≤
    (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `compare_space` · line 171 · unverified · axioms unavailable

```lean
lemma compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
    (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
    J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
    J (a+1) b (y+t) (i+1) * J a b (x+t) j
```

- `compare_time` · line 204 · unverified · axioms unavailable

```lean
lemma compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
    E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t)
```

- `W_zero` · line 214 · unverified · axioms unavailable

```lean
@[simp] lemma W_zero (a t : ℕ) : W a t 0 = 0
```

- `W_out` · line 216 · unverified · axioms unavailable

```lean
lemma W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0
```

- `W_init` · line 219 · unverified · axioms unavailable

```lean
@[simp] lemma W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0
```

- `W_step` · line 223 · unverified · axioms unavailable

```lean
lemma W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
    W a (t+1) i = W a t (i-1) + W a t (i+1)
```

- `J_first` · line 229 · unverified · axioms unavailable

```lean
lemma J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i
```

- `C_zero` · line 242 · unverified · axioms unavailable

```lean
@[simp] lemma C_zero (a b t : ℕ) : C a b t 0 = 0
```

- `C_step` · line 244 · unverified · axioms unavailable

```lean
lemma C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
    C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
      if i = 1 then W a t (a+1) else 0
```

- `J_second` · line 255 · unverified · axioms unavailable

```lean
lemma J_second (a b t i : ℕ) (hi : 0 < i) :
    J a b t (a+1+i) = C a b t i
```

- `E_swap` · line 272 · unverified · axioms unavailable

```lean
lemma E_swap (a b t : ℕ) : E a b t = E b a t
```

- `unfold_walk` · line 283 · unverified · axioms unavailable

```lean
lemma unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
    W (h+1) t i = W h t i + C h (h+1) t (h+3-i)
```

- `W_return` · line 303 · unverified · axioms unavailable

```lean
lemma W_return (h t : ℕ) :
    W (h+1) t 1 = W h t 1 + E h (h+1) t
```

- `mem_P` · line 315 · unverified · axioms unavailable

```lean
lemma mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
    p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)
```

- `trim` · line 321 · unverified · axioms unavailable

```lean
lemma trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
    (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
    (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
    q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1)
```

- `P_step` · line 353 · unverified · axioms unavailable

```lean
lemma P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
    #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1))
```

- `P_card` · line 385 · unverified · axioms unavailable

```lean
lemma P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i
```

- `count_E` · line 423 · unverified · axioms unavailable

```lean
lemma count_E (n h : ℕ) (hn : h+1 ≤ n) :
    dyckHeightCount n (h+1) = E h (h+1) (2*n)
```

- `count_pos` · line 451 · unverified · axioms unavailable

```lean
lemma count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `middle_pos` · line 457 · unverified · axioms unavailable

```lean
lemma middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1)
```

- `chain_ratio` · line 461 · unverified · axioms unavailable

```lean
lemma chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
    (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p
```

- `compare_next` · line 469 · unverified · axioms unavailable

```lean
lemma compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
    dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount (n+1) (h+1)
```

- `compare_rows` · line 486 · unverified · axioms unavailable

```lean
theorem compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
    dyckHeightCount m h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount m (h+1)
```

- `higher_later` · line 499 · unverified · axioms unavailable

```lean
theorem higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    dyckHeightCount m h < dyckHeightCount m (h+1)
```

- `compare_columns` · line 509 · unverified · axioms unavailable

```lean
theorem compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
    dyckHeightCount m i * dyckHeightCount n j ≤
    dyckHeightCount n i * dyckHeightCount m j
```

- `mode_spec` · line 518 · unverified · axioms unavailable

```lean
lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `mode_strict` · line 528 · unverified · axioms unavailable

```lean
lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `mode_mono` · line 537 · unverified · axioms unavailable

```lean
theorem mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    modalHeight n ≤ modalHeight m
```

- `peak` · line 551 · unverified · axioms unavailable

```lean
lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k
```

- `win_iff` · line 573 · unverified · axioms unavailable

```lean
lemma win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ f h ≤ n
```

- `mode_of_switches` · line 582 · unverified · axioms unavailable

```lean
lemma mode_of_switches {f : ℕ → ℕ} (hs : Switches f)
    (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hf : ∀ i : ℕ, 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) :
    modalHeight n = k
```

- `boundary_le` · line 596 · unverified · axioms unavailable

```lean
lemma boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) :
    boundary s q h ≤ n ↔ ((h : ℝ)+2)^2 ≤ s*n+q
```

- `floor_boundary` · line 601 · unverified · axioms unavailable

```lean
lemma floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s*n+q) :
    boundary s q h ≤ n ↔ (h : ℤ) < ⌊Real.sqrt (s*n+q)-1⌋
```

- `boundary_above` · line 607 · unverified · axioms unavailable

```lean
lemma boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h
```

- `boundary_incr` · line 613 · unverified · axioms unavailable

```lean
lemma boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
    boundary s q h < boundary s q (h+1)
```

- `formula_of_switches` · line 625 · unverified · axioms unavailable

```lean
lemma formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋
```

- `switches_of_formula` · line 647 · unverified · axioms unavailable

```lean
lemma switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) :
    Switches (boundary s q)
```

- `floor_criterion` · line 671 · unverified · axioms unavailable

```lean
theorem floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) ↔ Switches (boundary s q)
```

- `sufficient` · line 676 · unverified · axioms unavailable

```lean
theorem sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hs : 2 ≤ K^2) (hs' : K^2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary (K^2) q)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `term_sum` · line 696 · unverified · axioms unavailable

```lean
lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u)
```

- `term_deriv` · line 708 · unverified · axioms unavailable

```lean
lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u
```

- `G_deriv` · line 717 · unverified · axioms unavailable

```lean
lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u
```

- `theta_int` · line 733 · unverified · axioms unavailable

```lean
lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u
```

- `inversion` · line 747 · unverified · axioms unavailable

```lean
lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2))
```

- `density_eq` · line 757 · unverified · axioms unavailable

```lean
lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2)
```

- `G_sq` · line 769 · unverified · axioms unavailable

```lean
lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x
```

- `G_inv` · line 775 · unverified · axioms unavailable

```lean
lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x
```

- `inversion_one` · line 784 · unverified · axioms unavailable

```lean
lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2)
```

- `density_dual` · line 795 · unverified · axioms unavailable

```lean
lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x))
```

- `G_positive` · line 808 · unverified · axioms unavailable

```lean
lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u
```

- `G_grows` · line 813 · unverified · axioms unavailable

```lean
lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u
```

- `density_deriv` · line 820 · unverified · axioms unavailable

```lean
lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x
```

- `weighted_deriv` · line 831 · unverified · axioms unavailable

```lean
lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x
```

- `tail_negative` · line 838 · unverified · axioms unavailable

```lean
lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0
```

- `right_tail` · line 846 · unverified · axioms unavailable

```lean
lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3))
```

- `dual_tail` · line 856 · unverified · axioms unavailable

```lean
lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2))
```

- `left_tail` · line 870 · unverified · axioms unavailable

```lean
lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2)
```

- `scale_exists` · line 878 · unverified · axioms unavailable

```lean
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `major_start` · line 898 · unverified · axioms unavailable

```lean
lemma major_start {u : ℝ} (hu : 2 ≤ u) : major 2 u ≤ 6 * exp (-u)
```

- `major_step` · line 919 · unverified · axioms unavailable

```lean
lemma major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
    major (a+1) u ≤ major a u * (1/8)
```

- `major_bound` · line 946 · unverified · axioms unavailable

```lean
lemma major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    major ((n : ℝ)+2) u ≤ 6 * exp (-u) * (1/8)^n
```

- `summand_major` · line 958 · unverified · axioms unavailable

```lean
lemma summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    summand u (n+1) ≤ major ((n : ℝ)+2) u
```

- `curvature_neg` · line 969 · unverified · axioms unavailable

```lean
lemma curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : curvature u < 0
```

- `density_second` · line 986 · unverified · axioms unavailable

```lean
lemma density_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv heightDensity) (2*x*curvature (x^2)) x
```

- `slope_strict` · line 997 · unverified · axioms unavailable

```lean
lemma slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc (√2) (√3))
```

- `scale_range` · line 1009 · unverified · axioms unavailable

```lean
lemma scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    K ∈ Set.Icc (√2) (√3)
```

- `scale_unique` · line 1018 · unverified · axioms unavailable

```lean
theorem scale_unique : ∃! K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `bin_vanish` · line 1028 · unverified · axioms unavailable

```lean
lemma bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0
```

- `bin_reflect` · line 1035 · unverified · axioms unavailable

```lean
lemma bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z
```

- `bin_pascal` · line 1041 · unverified · axioms unavailable

```lean
lemma bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z
```

- `per_sum` · line 1051 · unverified · axioms unavailable

```lean
lemma per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    Summable (fun j : ℤ => bin t (z+j*L))
```

- `per_step` · line 1063 · unverified · axioms unavailable

```lean
lemma per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    per (t+1) L z = per t L (z-1) + per t L z
```

- `per_symm` · line 1071 · unverified · axioms unavailable

```lean
lemma per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z
```

- `per_shift` · line 1079 · unverified · axioms unavailable

```lean
lemma per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z
```

- `per_init` · line 1087 · unverified · axioms unavailable

```lean
lemma per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
    per 0 L z = if z = 0 then 1 else 0
```

- `images` · line 1103 · unverified · axioms unavailable

```lean
lemma images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
    (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1)
```

- `B_symm` · line 1129 · unverified · axioms unavailable

```lean
lemma B_symm (n : ℕ) (k : ℤ) : B n (-k) = B n k
```

- `paired` · line 1133 · unverified · axioms unavailable

```lean
lemma paired {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ => f (↑j+1) + f (-(↑j+1))) ((∑' k, f k) - f 0)
```

- `reflection` · line 1143 · unverified · axioms unavailable

```lean
lemma reflection (a n : ℕ) :
    HasSum (fun j : ℕ => diff (B n) ((j+1 : ℤ)*(a+2)))
      (B n 0 - B n 1 - (W a (2*n) 1 : ℝ))
```

- `telescope_down` · line 1163 · unverified · axioms unavailable

```lean
lemma telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ v ∈ range m, diff f (k-v) = (f (k+1) - f k) - (f (k-m+1) - f (k-m))
```

- `telescope_up` · line 1172 · unverified · axioms unavailable

```lean
lemma telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, (f (k+u+1) - f (k+u)) = f (k+m) - f k
```

- `triangle` · line 1180 · unverified · axioms unavailable

```lean
lemma triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, ∑ v ∈ range m, diff f (k+u-v) =
      f (k+m) - 2*f k + f (k-m)
```

- `compare_sum` · line 1193 · unverified · axioms unavailable

```lean
lemma compare_sum (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (triangleTerm n (h+1))
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2))
```

- `bin_raise` · line 1207 · unverified · axioms unavailable

```lean
lemma bin_raise (t : ℕ) (z : ℤ) :
    bin t z * ((t:ℝ)+1) = bin (t+1) z * (t+1-(z:ℝ))
```

- `bin_raise'` · line 1217 · unverified · axioms unavailable

```lean
lemma bin_raise' (t : ℕ) (z : ℤ) :
    bin t (z-1) * ((t:ℝ)+1) = bin (t+1) z * (z:ℝ)
```

- `delta_step` · line 1229 · unverified · axioms unavailable

```lean
lemma delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ∀ z : ℤ, delta t k z = bin (t+k) z * p (t+k) (2*z-(t+k) : ℝ)) (z : ℤ) :
    delta t (k+1) z = bin (t+k+1) z *
      (((t+k:ℝ)+1-z) * p (t+k) (2*z-(t+k)) - z * p (t+k) (2*(z-1)-(t+k)))
```

- `delta_one` · line 1238 · unverified · axioms unavailable

```lean
lemma delta_one (t : ℕ) (z : ℤ) :
    delta t 1 z = bin (t+1) z * (-(2*(z:ℝ)-(t+1)))
```

- `delta_two` · line 1243 · unverified · axioms unavailable

```lean
lemma delta_two (t : ℕ) (z : ℤ) :
    delta t 2 z = bin (t+2) z * ((2*(z:ℝ)-(t+2))^2-(t+2))
```

- `delta_three` · line 1249 · unverified · axioms unavailable

```lean
lemma delta_three (t : ℕ) (z : ℤ) :
    delta t 3 z = bin (t+3) z *
      (-(2*(z:ℝ)-(t+3))^3+(3*(t+3)-2)*(2*z-(t+3)))
```

- `delta_four` · line 1256 · unverified · axioms unavailable

```lean
lemma delta_four (t : ℕ) (z : ℤ) :
    delta t 4 z = bin (t+4) z * ((2*(z:ℝ)-(t+4))^4 -
      (6*(t+4)-8)*(2*z-(t+4))^2 + 3*(t+4)*(t+2))
```

- `delta_diff` · line 1268 · unverified · axioms unavailable

```lean
lemma delta_diff (n : ℕ) (k : ℤ) :
    delta (2*n) 4 (n+k+2) = normFactor n * diff (diff (B n)) k
```

- `fourth` · line 1274 · unverified · axioms unavailable

```lean
lemma fourth (n : ℕ) (k : ℤ) :
    normFactor n * diff (diff (B n)) k = B (n+2) k * quartic n k
```

- `compare_weighted` · line 1286 · unverified · axioms unavailable

```lean
lemma compare_weighted (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (weighted n (h+1))
      (normFactor n * ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)))
```

- `width_pos` · line 1301 · unverified · axioms unavailable

```lean
lemma width_pos (n : ℕ) : 0 < width n
```

- `B_nonneg` · line 1303 · unverified · axioms unavailable

```lean
lemma B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ B n k
```

- `B_pos` · line 1307 · unverified · axioms unavailable

```lean
lemma B_pos (n : ℕ) : 0 < B n 0
```

- `ratio_nonneg` · line 1311 · unverified · axioms unavailable

```lean
lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k
```

- `ratio_zero` · line 1314 · unverified · axioms unavailable

```lean
@[simp] lemma ratio_zero (n : ℕ) : ratio n 0 = 1
```

- `B_next` · line 1317 · unverified · axioms unavailable

```lean
lemma B_next (n k : ℕ) :
    B n (k+1) * (n+1+(k:ℝ)) = B n k * (n-(k:ℝ))
```

- `ratio_step` · line 1327 · unverified · axioms unavailable

```lean
lemma ratio_step (n k : ℕ) :
    ratio n (k+1) = ratio n k * ((1 - gap (width n) k)/(1 + gap (width n) k))
```

- `loss_step` · line 1336 · unverified · axioms unavailable

```lean
lemma loss_step (m k : ℝ) (hm : 0 < m) :
    loss m (k+1) = loss m k + (2 * gap m k + 2 * (gap m k)^3/3)
```

- `ratio_exp` · line 1342 · unverified · axioms unavailable

```lean
lemma ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) = exp (-log ((1+v)/(1-v)))
```

- `step_upper` · line 1346 · unverified · axioms unavailable

```lean
lemma step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3))
```

- `step_lower` · line 1353 · unverified · axioms unavailable

```lean
lemma step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3)-3*v^5) ≤ (1-v)/(1+v)
```

- `ratio_upper` · line 1364 · unverified · axioms unavailable

```lean
lemma ratio_upper (n k : ℕ) : ratio n k ≤ exp (-loss (width n) k)
```

- `fifth` · line 1377 · unverified · axioms unavailable

```lean
lemma fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^6/m^5 + 3*(gap m k)^5 ≤ 3*(k+1)^6/m^5
```

- `ratio_lower` · line 1386 · unverified · axioms unavailable

```lean
lemma ratio_lower (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss (width n) k - 3*(k:ℝ)^6/(width n)^5) ≤ ratio n k
```

- `exp_upper` · line 1402 · unverified · axioms unavailable

```lean
lemma exp_upper {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2
```

- `loss_bounds` · line 1409 · unverified · axioms unavailable

```lean
lemma loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
    0 ≤ loss m k - qarg m k ∧ loss m k - qarg m k ≤ (qarg m k)^2/(6*m)
```

- `bin_error_hi` · line 1425 · unverified · axioms unavailable

```lean
lemma bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) * (1-p^2/(6*m) + errorPoly p/m^2)
```

- `bin_error_lo` · line 1441 · unverified · axioms unavailable

```lean
lemma bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    exp (-p) * (1-p^2/(6*m) - errorPoly p/m^2) ≤ ratio n k
```

- `bin_error` · line 1463 · unverified · axioms unavailable

```lean
lemma bin_error (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    |ratio n k - exp (-p)*(1-p^2/(6*m))| ≤ exp (-p) * (errorPoly p/m^2)
```

- `kernel_eq` · line 1474 · unverified · axioms unavailable

```lean
lemma kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    kernel n k = ratio n k * (pol p + lin p/m + 9/(4*m^2))
```

- `pol_bound` · line 1483 · unverified · axioms unavailable

```lean
lemma pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
    |pol p| ≤ 20*A^2 ∧ |lin p| ≤ 20*A ∧ errorPoly p ≤ 20*A^4
```

- `ratio_le` · line 1494 · unverified · axioms unavailable

```lean
lemma ratio_le (n k : ℕ) {m p : ℝ} (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p)
```

- `ratio_scaled` · line 1500 · unverified · axioms unavailable

```lean
lemma ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) :
    |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) ∧
    |m * (ratio n k - exp (-p))| ≤ exp (-p) * (21*A^4)
```

- `kernel_bound` · line 1523 · unverified · axioms unavailable

```lean
lemma kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hM : exp (-p) ≤ M) :
    |kernel n k - (leading p + corr p/m)| ≤ 1000*A^6*M/m^2
```

- `quad_der` · line 1560 · unverified · axioms unavailable

```lean
lemma quad_der (a b c p : ℝ) :
    HasDerivAt (fun x => exp (-x) * (a*x^2+b*x+c))
      (exp (-p) * (-a*p^2+(2*a-b)*p+(b-c))) p
```

- `lead_der1` · line 1569 · unverified · axioms unavailable

```lean
lemma lead_der1 (p : ℝ) : HasDerivAt leading (lead1 p) p
```

- `lead_der2` · line 1574 · unverified · axioms unavailable

```lean
lemma lead_der2 (p : ℝ) : HasDerivAt lead1 (lead2 p) p
```

- `lead_der3` · line 1578 · unverified · axioms unavailable

```lean
lemma lead_der3 (p : ℝ) : HasDerivAt lead2 (lead3 p) p
```

- `lead_der4` · line 1583 · unverified · axioms unavailable

```lean
lemma lead_der4 (p : ℝ) : HasDerivAt lead3 (lead4 p) p
```

- `corr_der1` · line 1587 · unverified · axioms unavailable

```lean
lemma corr_der1 (p : ℝ) : HasDerivAt corr (corr1 p) p
```

- `corr_der2` · line 1595 · unverified · axioms unavailable

```lean
lemma corr_der2 (p : ℝ) : HasDerivAt corr1 (corr2 p) p
```

- `lead_bounds` · line 1603 · unverified · axioms unavailable

```lean
lemma lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |lead2 p| ≤ 200*A^2*M ∧ |lead3 p| ≤ 200*A^2*M ∧ |lead4 p| ≤ 200*A^2*M
```

- `corr_bounds` · line 1616 · unverified · axioms unavailable

```lean
lemma corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |corr1 p| ≤ 100*A^4*M ∧ |corr2 p| ≤ 100*A^4*M
```

- `center_bound` · line 1630 · unverified · axioms unavailable

```lean
lemma center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p-x| ≤ |p-z|
```

- `cubic_der` · line 1641 · unverified · axioms unavailable

```lean
lemma cubic_der (p t : ℝ) :
    HasDerivAt (fun x => cubic x (p-x)) (lead4 t*(p-t)^3/6) t
```

- `taylor_lead` · line 1651 · unverified · axioms unavailable

```lean
lemma taylor_lead {p z F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ x ∈ Set.uIcc z p, |lead4 x| ≤ F) :
    |leading p - cubic z (p-z)| ≤ F*(p-z)^4
```

- `linear_der` · line 1666 · unverified · axioms unavailable

```lean
lemma linear_der (p t : ℝ) :
    HasDerivAt (fun x => corr x + corr1 x*(p-x)) (corr2 t*(p-t)) t
```

- `taylor_corr` · line 1671 · unverified · axioms unavailable

```lean
lemma taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |corr2 x| ≤ F) :
    |corr p - (corr z + corr1 z*(p-z))| ≤ F*(p-z)^2
```

- `kernel_taylor` · line 1682 · unverified · axioms unavailable

```lean
lemma kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A)
    (hM : exp (-p) ≤ M) (hzM : exp (-z) ≤ M) (hd : (p-z)^2 ≤ 4*A^2/m) :
    |kernel n k - (cubic z (p-z) + (corr z + corr1 z*(p-z))/m)| ≤ 5000*A^6*M/m^2
```

- `avg_eq` · line 1719 · unverified · axioms unavailable

```lean
lemma avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m^2*c^2 = m*r + t) :
    (approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r =
    (lead2 z * (b^2+t)/2 + lead3 z * b * (b^2/m + 3*m*c^2)/6 + corr1 z*b)/m^2
```

- `avg_bound` · line 1726 · unverified · axioms unavailable

```lean
lemma avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m^2*c^2 = m*r+t)
    (ha : 1 ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : exp (-z) ≤ M)
    (hb : |b| ≤ A) (hc : m*c^2 ≤ A^2) (ht : |t| ≤ A^2) :
    |(approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r| ≤
      1000*A^6*M/m^2
```

- `Window.square` · line 1769 · unverified · axioms unavailable

```lean
lemma Window.square (h : Window s m L) :
    2*m-8 ≤ L^2 ∧ L^2 ≤ 4*m ∧ 1 ≤ L
```

- `radius_ge` · line 1775 · unverified · axioms unavailable

```lean
lemma radius_ge (ha : 1 ≤ a) : 1 ≤ radius a
```

- `center_range` · line 1777 · unverified · axioms unavailable

```lean
lemma center_range (h : Window s m L) (_ha : 1 ≤ a) :
    0 ≤ a^2*s ∧ a^2*s ≤ radius a ∧ exp (-(a^2*s)) ≤ weight a
```

- `arg_range` · line 1785 · unverified · axioms unavailable

```lean
lemma arg_range (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ radius a
```

- `geom_bounds` · line 1803 · unverified · axioms unavailable

```lean
lemma geom_bounds (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    |drift s m L a r| ≤ radius a ∧ m*(tilt m L a r)^2 ≤ (radius a)^2 ∧
    |4*a^2*(L^2-s*m)*r^2| ≤ (radius a)^2
```

- `deviation` · line 1823 · unverified · axioms unavailable

```lean
lemma deviation (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    (drift s m L a r/m + tilt m L a r)^2 ≤ 4*(radius a)^2/m
```

- `kernel_window` · line 1836 · unverified · axioms unavailable

```lean
lemma kernel_window {n k : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*weight a/m^2
```

- `pair_estimate` · line 1853 · unverified · axioms unavailable

```lean
lemma pair_estimate {n k l : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*weight a/m^2
```

- `offset_ge` · line 1876 · unverified · axioms unavailable

```lean
lemma offset_ge (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    v ≤ (j+1)*(h+2)+u
```

- `offset_cast` · line 1882 · unverified · axioms unavailable

```lean
lemma offset_cast (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    (offset h j u v : ℝ) = ((j:ℝ)+1)*(h+2)+((u:ℝ)-v)
```

- `block_sum` · line 1895 · unverified · axioms unavailable

```lean
lemma block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    HasSum (block n h) (comparison n h)
```

- `block_avg` · line 1912 · unverified · axioms unavailable

```lean
lemma block_avg (n h j : ℕ) :
    block n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
      (kernel n (offset h j u v) + kernel n (offset h j v u))/2
```

- `sum_first` · line 1921 · unverified · axioms unavailable

```lean
lemma sum_first (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n*(n-1 : ℝ)/2
```

- `sum_square` · line 1926 · unverified · axioms unavailable

```lean
lemma sum_square (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n*(n-1 : ℝ)*(2*n-1)/6
```

- `moment` · line 1932 · unverified · axioms unavailable

```lean
lemma moment (n : ℕ) :
    ∑ u ∈ range n, ∑ v ∈ range n, ((u:ℝ)-v)^2 = (n:ℝ)^2*((n:ℝ)^2-1)/6
```

- `sum_local` · line 1945 · unverified · axioms unavailable

```lean
lemma sum_local (s m L : ℝ) (j : ℕ) :
    ∑ u ∈ range j, ∑ v ∈ range j, localApprox s m L j ((u:ℝ)-v) =
      model s m L j
```

- `block_estimate` · line 1960 · unverified · axioms unavailable

```lean
lemma block_estimate {n h j : ℕ} (hw : Window s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ cost (j+1)/(width n)^2
```

- `error_pos` · line 1996 · unverified · axioms unavailable

```lean
lemma error_pos : 0 < errorConstant
```

- `cost_sum` · line 2001 · unverified · axioms unavailable

```lean
lemma cost_sum :
    HasSum (fun j : ℕ => cost ((j:ℝ)+1)) errorConstant
```

- `bias_sum` · line 2008 · unverified · axioms unavailable

```lean
lemma bias_sum (hs : 0 < s) : HasSum (fun j : ℕ => constantTerm s ((j:ℝ)+1)) (bias s)
```

- `slope_sum` · line 2018 · unverified · axioms unavailable

```lean
lemma slope_sum (hs : 0 < s) :
    HasSum (fun j : ℕ => slopeTerm s ((j:ℝ)+1)) (-curvature s)
```

- `base_sum` · line 2027 · unverified · axioms unavailable

```lean
lemma base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    HasSum (fun j : ℕ => baseTerm (K^2) ((j:ℝ)+1)) 0
```

- `model_sum` · line 2041 · unverified · axioms unavailable

```lean
lemma model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
    HasSum (fun j : ℕ => model (K^2) m L ((j:ℝ)+1))
      ((-curvature (K^2)*(L^2-K^2*m) + bias (K^2))/m)
```

- `scale_bounds` · line 2051 · unverified · axioms unavailable

```lean
lemma scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `scale_curv` · line 2056 · unverified · axioms unavailable

```lean
lemma scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    curvature (K^2) < 0
```

- `shift_formula` · line 2060 · unverified · axioms unavailable

```lean
lemma shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    -curvature (K^2) * residual (K^2) n h =
    -curvature (K^2) * (((h:ℝ)+2)^2 - K^2*width n) + bias (K^2)
```

- `comparison_expansion` · line 2069 · unverified · axioms unavailable

```lean
theorem comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2)) :
    |comparison n h - (-curvature (K^2) * residual (K^2) n h)/width n| ≤
      errorConstant/(width n)^2
```

- `comparison_sign` · line 2083 · unverified · axioms unavailable

```lean
lemma comparison_sign (n h : ℕ) : comparison n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `outside_error` · line 2093 · unverified · axioms unavailable

```lean
theorem outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (hsep : errorConstant < -curvature (K^2) * |residual (K^2) n h| * width n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `exp_eight` · line 2110 · unverified · axioms unavailable

```lean
lemma exp_eight : 2900 ≤ exp 8
```

- `exp_large` · line 2116 · unverified · axioms unavailable

```lean
lemma exp_large : 1200000000 ≤ exp 21
```

- `two_bound` · line 2122 · unverified · axioms unavailable

```lean
lemma two_bound {s : ℝ} (hs : 8/3 ≤ s) :
    exp (-(2^2*s)) ≤ exp (-s)/2900
```

- `tail_power` · line 2128 · unverified · axioms unavailable

```lean
lemma tail_power {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    ((j:ℝ)+3)^10 * exp (-(((j:ℝ)+3)^2*s)) ≤ exp (-s)/20000 * (1/2)^j
```

- `three_tail` · line 2156 · unverified · axioms unavailable

```lean
lemma three_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 3 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2)| ≤ c * exp (-s)/10000
```

- `base_general` · line 2180 · unverified · axioms unavailable

```lean
lemma base_general {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm (x^2) ((j:ℝ)+1)) (-deriv heightDensity x)
```

- `base_small` · line 2191 · unverified · axioms unavailable

```lean
lemma base_small : 0 < deriv heightDensity (√(8/3))
```

- `scale_refined` · line 2209 · unverified · axioms unavailable

```lean
theorem scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    8/3 ≤ K^2 ∧ K^2 ≤ 11/4
```

- `test_eq` · line 2238 · unverified · axioms unavailable

```lean
lemma test_eq (s q a : ℝ) :
    correctionTest s q a = polyTest s q a * exp (-(a^2*s))
```

- `poly_bound` · line 2243 · unverified · axioms unavailable

```lean
lemma poly_bound {s q a : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
    |polyTest s q a| ≤ 1000*a^10
```

- `test_bounds` · line 2279 · unverified · axioms unavailable

```lean
lemma test_bounds {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    4 ≤ polyTest s 3 1 ∧ 0 ≤ polyTest s 3 2 ∧
    polyTest s 4 1 ≤ -4 ∧ polyTest s 4 2 ≤ 7000
```

- `test_tail` · line 2293 · unverified · axioms unavailable

```lean
lemma test_tail {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)))| ≤
      1000 * exp (-s)/10000
```

- `shift_range` · line 2309 · unverified · axioms unavailable

```lean
theorem shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    3 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 4
```

- `boundary_window` · line 2336 · unverified · axioms unavailable

```lean
lemma boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h)
    (hn : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h)
    (hn' : 25 ≤ width n) : Window (K^2) (width n) (h+2)
```

- `near_iff` · line 2352 · unverified · axioms unavailable

```lean
lemma near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `reduction` · line 2373 · unverified · axioms unavailable

```lean
theorem reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔
    ∀ n : ℕ, 1 ≤ n → 0 ≤ K^2*n + shiftQ (K^2) ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n + shiftQ (K^2)) - 1⌋
```

- `from_close` · line 2381 · unverified · axioms unavailable

```lean
theorem from_close (ht : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    CloseChecks (K^2)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `wave_positive` · line 2394 · unverified · axioms unavailable

```lean
lemma wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h+1) : 0 < wave h i
```

- `wave_zero` · line 2400 · unverified · axioms unavailable

```lean
@[simp] lemma wave_zero (h : ℕ) : wave h 0 = 0
```

- `wave_end` · line 2402 · unverified · axioms unavailable

```lean
@[simp] lemma wave_end (h : ℕ) : wave h (h+2) = 0
```

- `rate_pos` · line 2408 · unverified · axioms unavailable

```lean
lemma rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < rate h
```

- `rate_lt` · line 2416 · unverified · axioms unavailable

```lean
lemma rate_lt (h : ℕ) : rate h < rate (h+1)
```

- `wave_step` · line 2424 · unverified · axioms unavailable

```lean
lemma wave_step (h i : ℕ) (hi : 0 < i) :
    wave h (i-1) + wave h (i+1) = rate h * wave h i
```

- `W_reach` · line 2432 · unverified · axioms unavailable

```lean
lemma W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h+1)
    (ht : i ≤ t+1) (hp : i%2 = (t+1)%2) : 0 < W h t i
```

- `W_upper` · line 2442 · unverified · axioms unavailable

```lean
lemma W_upper (h t i : ℕ) (hi : i ≤ h+2) :
    (W h t i : ℝ)*wave h 1 ≤ rate h ^ t * wave h i
```

- `W_lower` · line 2462 · unverified · axioms unavailable

```lean
lemma W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h+2) (hp : i%2 = (t+1)%2) :
    rate h ^ t * wave h i ≤ (W h (2*h+t) i : ℝ)
```

- `W_return_upper` · line 2478 · unverified · axioms unavailable

```lean
lemma W_return_upper (h t : ℕ) : (W h t 1 : ℝ) ≤ rate h ^ t
```

- `W_growth` · line 2481 · unverified · axioms unavailable

```lean
lemma W_growth (h : ℕ) (hh : 1 ≤ h) : ∃ n : ℕ, h < n ∧ W h (2*n) 1 * 2 < W (h+1) (2*n) 1
```

- `eventually_win` · line 2497 · unverified · axioms unavailable

```lean
lemma eventually_win (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `mode_unbounded` · line 2508 · unverified · axioms unavailable

```lean
lemma mode_unbounded : Tendsto modalHeight atTop atTop
```

- `stable_sign` · line 2520 · unverified · axioms unavailable

```lean
lemma stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      ε ≤ |residual (K^2) n h| → |residual (K^2) n h| ≤ 3 →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ residual (K^2) n h ≤ 0)
```

- `wide_boundary` · line 2550 · unverified · axioms unavailable

```lean
lemma wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5)
    {h : ℕ} (hh : 2 ≤ h) : h+1 < boundary s q h
```

- `straddle` · line 2556 · unverified · axioms unavailable

```lean
lemma straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ boundary s q h) :
    s*((boundary s q h : ℝ)-1)+q < ((h:ℝ)+2)^2 ∧
      ((h:ℝ)+2)^2 ≤ s*boundary s q h+q
```

- `stable_comparisons` · line 2563 · unverified · axioms unavailable

```lean
theorem stable_comparisons {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      (residual (K^2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (ε < residual (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `mode_straddles` · line 2613 · unverified · axioms unavailable

```lean
theorem mode_straddles {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((modalHeight n : ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2)+ε ∧
      K^2*n+shiftQ (K^2)-ε < ((modalHeight n : ℝ)+2)^2
```

- `eventual_floor_bounds` · line 2642 · unverified · axioms unavailable

```lean
theorem eventual_floor_bounds {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌊√(K^2*n+shiftQ (K^2)-ε)-1⌋ ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ ⌊√(K^2*n+shiftQ (K^2)+ε)-1⌋
```

- `formula_cross` · line 2663 · unverified · axioms unavailable

```lean
lemma formula_cross {s q r : ℝ} (hf : Formula s q r) {n h : ℕ} (hn : 1 ≤ n)
    (hh : r ≤ (h:ℝ)+1) :
    h < modalHeight n ↔ ((h:ℝ)+1-r)^2 ≤ s*n+q
```

- `mode_cross` · line 2671 · unverified · axioms unavailable

```lean
lemma mode_cross {s q : ℝ} {n h : ℕ}
    (h₁ : ((modalHeight n : ℝ)+1)^2 ≤ s*n+q+1)
    (h₂ : s*n+q-1 < ((modalHeight n : ℝ)+2)^2) :
    (((h:ℝ)+2)^2 ≤ s*n+q-1 → h < modalHeight n) ∧
    (h < modalHeight n → ((h:ℝ)+2)^2 ≤ s*n+q+1)
```

- `formula_dist` · line 2686 · unverified · axioms unavailable

```lean
lemma formula_dist {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) :
    ∀ᶠ h : ℕ in atTop, |(((h:ℝ)+1-r)^2-((h:ℝ)+2)^2) - (q-shiftQ (K^2))| ≤ 4
```

- `forced_r` · line 2719 · unverified · axioms unavailable

```lean
theorem forced_r {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) : r = -1
```

- `circle_return` · line 2737 · unverified · axioms unavailable

```lean
lemma circle_return (x : Circle) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (fun i => f i • x) atTop (𝓝 0)
```

- `square_return` · line 2760 · unverified · axioms unavailable

```lean
lemma square_return (x : Circle) (N : ℕ) :
    (0 : Circle) ∈ closure {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y}
```

- `tiny_square` · line 2791 · unverified · axioms unavailable

```lean
lemma tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : ℤ, |(m:ℝ)^2*α-z| < δ
```

- `square_grid` · line 2800 · unverified · axioms unavailable

```lean
lemma square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1)
    (hs' : d < δ^2/8) (ht : 1 ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ |(k:ℝ)^2*d-t| < δ
```

- `signed_grid` · line 2828 · unverified · axioms unavailable

```lean
lemma signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0)
    (hs : |d| < 1) (hs' : |d| < δ^2/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*d - j - β| < δ
```

- `irrational_squares` · line 2849 · unverified · axioms unavailable

```lean
lemma irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ n : ℤ, |(L:ℝ)^2*α - n - β| < δ
```

- `gap_hits` · line 2865 · unverified · axioms unavailable

```lean
theorem gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s)
    (huv : u < v) (N : ℕ) :
    ∃ n h : ℕ, N ≤ n ∧ u < ((h:ℝ)+2)^2-s*n ∧ ((h:ℝ)+2)^2-s*n < v
```

- `forced_q` · line 2885 · unverified · axioms unavailable

```lean
theorem forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) (hf : Formula (K^2) q r) : q = shiftQ (K^2)
```

- `exact_criterion` · line 2911 · unverified · axioms unavailable

```lean
theorem exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) :
    (∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) ↔ CloseChecks (K^2)
```

- `loss2_step` · line 2932 · unverified · axioms unavailable

```lean
lemma loss2_step (m k : ℝ) (hm : 0 < m) :
    loss2 m (k+1) = loss2 m k +
      (2*gap m k + 2*(gap m k)^3/3 + 2*(gap m k)^5/5)
```

- `log_step2` · line 2940 · unverified · axioms unavailable

```lean
lemma log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-3*v^7) ≤ (1-v)/(1+v) ∧
      (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3+2*v^5/5))
```

- `seventh` · line 2953 · unverified · axioms unavailable

```lean
lemma seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^8/m^7 + 3*(gap m k)^7 ≤ 3*(k+1)^8/m^7
```

- `ratio_sandwich` · line 2962 · unverified · axioms unavailable

```lean
lemma ratio_sandwich (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - 3*(k:ℝ)^8/(width n)^7) ≤ ratio n k ∧
      ratio n k ≤ exp (-loss2 (width n) k)
```

- `loss2_cast` · line 2984 · unverified · axioms unavailable

```lean
lemma loss2_cast (m k c : ℝ) (hm : 0 < m) :
    -loss2 m k - c*k^8/m^7 =
      -qarg m k + (-(qarg m k)^2/6 / m + logFix (qarg m k) m⁻¹ c / m^2)
```

- `exp_small_limit` · line 2995 · unverified · axioms unavailable

```lean
lemma exp_small_limit (hm : Tendsto m l atTop) (hu : Tendsto u l (𝓝 U))
    (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => m i ^ 2 * (exp (u i/m i+v i/m i^2) - (1+u i/m i))) l
      (𝓝 (V + U^2/2))
```

- `exp_ratio_limit` · line 3032 · unverified · axioms unavailable

```lean
lemma exp_ratio_limit (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 z)) (c : ℝ) :
    Tendsto (fun i => m i ^ 2 * (exp (-p i+(-(p i)^2/6/m i + logFix (p i) (m i)⁻¹ c/m i^2)) -
      exp (-p i)*(1-(p i)^2/(6*m i)))) l (𝓝 (exp (-z)*bSecond z))
```

- `bin_second` · line 3053 · unverified · axioms unavailable

```lean
lemma bin_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (ratio (n i) (k i) - exp (-t)*(1-t^2/(6*w)))) l (𝓝 (exp (-z)*bSecond z))
```

- `kernel_second` · line 3077 · unverified · axioms unavailable

```lean
lemma kernel_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (kernel (n i) (k i) - (leading t + corr t/w))) l (𝓝 (kernel2 z))
```

- `remainder_point` · line 3116 · unverified · axioms unavailable

```lean
lemma remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ)
    (hf : ∀ x, HasDerivAt f (ψ x * G x) x)
    (hg : ∀ x, HasDerivAt g (G x) x)
    (hn : ∀ x, p ≠ x → G x ≠ 0) :
    ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `fourth_remainder` · line 3139 · unverified · axioms unavailable

```lean
lemma fourth_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, leading p - cubic z (p-z) = lead4 c * ((p-z)^4/24)
```

- `second_remainder` · line 3155 · unverified · axioms unavailable

```lean
lemma second_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, corr p - (corr z + corr1 z*(p-z)) = corr2 c * ((p-z)^2/2)
```

- `tendsto_mid` · line 3164 · unverified · axioms unavailable

```lean
lemma tendsto_mid {c : ι → ℝ} (hp : Tendsto p l (𝓝 z))
    (hc : ∀ i, c i ∈ Set.uIcc z (p i)) : Tendsto c l (𝓝 z)
```

- `point_limit` · line 3174 · unverified · axioms unavailable

```lean
lemma point_limit {D : ℝ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z))
    (hd : Tendsto (fun i => width (n i) * (qarg (width (n i)) (k i) - z)^2) l (𝓝 D)) :
    Tendsto (fun i => (width (n i))^2 * (kernel (n i) (k i) -
      approx z (width (n i)) (qarg (width (n i)) (k i)-z))) l (𝓝 (pointCorrection z D))
```

- `tilt_square_limit` · line 3196 · unverified · axioms unavailable

```lean
lemma tilt_square_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => m i * (tilt (m i) (L i) a r)^2) l (𝓝 (4*(a^2*s)*r^2))
```

- `tendsto_zero_sq` · line 3207 · unverified · axioms unavailable

```lean
lemma tendsto_zero_sq {u : ι → ℝ} (hu : Tendsto (fun i => u i ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0)
```

- `tilt_limit` · line 3214 · unverified · axioms unavailable

```lean
lemma tilt_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => tilt (m i) (L i) a r) l (𝓝 0)
```

- `drift_limit` · line 3222 · unverified · axioms unavailable

```lean
lemma drift_limit (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => drift s (m i) (L i) a r) l (𝓝 (a^2*w+r^2))
```

- `offset_limit` · line 3226 · unverified · axioms unavailable

```lean
lemma offset_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) :
    Tendsto (fun i => width (n i)^2 * (kernel (n i) (k i) -
      approx (a^2*s) (width (n i)) (drift s (width (n i)) (L i) a r/width (n i) +
        tilt (width (n i)) (L i) a r))) l (𝓝 (pointCorrection (a^2*s) (4*(a^2*s)*r^2)))
```

- `extra_limit` · line 3269 · unverified · axioms unavailable

```lean
lemma extra_limit (hpos : ∀ i, 0 < m i) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => L i ^ 2-s*m i) l (𝓝 w))
    (a r : ℝ) :
    Tendsto (fun i =>
      let b := drift s (m i) (L i) a r
      let c := tilt (m i) (L i) a r
      (m i)^2 * ((approx (a^2*s) (m i) (b/m i+c) + approx (a^2*s) (m i) (b/m i-c))/2 -
        localApprox s (m i) (L i) a r)) l
      (𝓝 (extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2)))
```

- `pair_limit` · line 3300 · unverified · axioms unavailable

```lean
lemma pair_limit {k' : ι → ℕ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) (hk' : ∀ i, (k' i : ℝ) = a*L i-r) :
    Tendsto (fun i => width (n i)^2 *
      ((kernel (n i) (k i)+kernel (n i) (k' i))/2-localApprox s (width (n i)) (L i) a r))
      l (𝓝 (coefficient s w a r))
```

- `block_limit` · line 3328 · unverified · axioms unavailable

```lean
lemma block_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-s*width (n i)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => width (n i)^2 * (block (n i) (h i) j -
      model s (width (n i)) (h i+2) (j+1))) l (𝓝 (blockCorrection s w j))
```

- `second_expansion` · line 3346 · unverified · axioms unavailable

```lean
lemma second_expansion {K : ℝ} (hk : 0 < K) (hK : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-K^2*width (n i)) l (𝓝 w))
    (hh : ∀ᶠ i in l, 1 ≤ h i ∧ h i < n i ∧ Window (K^2) (width (n i)) (h i+2)) :
    Tendsto (fun i => width (n i)^2 * (comparison (n i) (h i) -
      (-curvature (K^2)*residual (K^2) (n i) (h i))/width (n i))) l
        (𝓝 (nextCoeff (K^2) w))
```

- `exp_eight_up` · line 3369 · unverified · axioms unavailable

```lean
lemma exp_eight_up : exp (8+7/100) ≤ 3400
```

- `two_lower` · line 3378 · unverified · axioms unavailable

```lean
lemma two_lower {s : ℝ} (hs : s ≤ 269/100) :
    exp (-s)/3400 ≤ exp (-(2^2*s))
```

- `base_tail` · line 3384 · unverified · axioms unavailable

```lean
lemma base_tail {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)))| ≤ 100*exp (-s)/10000
```

- `sharp_scale` · line 3409 · unverified · axioms unavailable

```lean
lemma sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100
```

- `sharp_tests` · line 3432 · unverified · axioms unavailable

```lean
lemma sharp_tests {s : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100) :
    -102/100 ≤ polyTest s (354/100) 1 ∧ 3900 ≤ polyTest s (354/100) 2 ∧
    polyTest s (365/100) 1 ≤ -174/100 ∧ polyTest s (365/100) 2 ≤ 4600
```

- `sharp_shift` · line 3446 · unverified · axioms unavailable

```lean
lemma sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    354/100 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 365/100
```

- `coeff_plain` · line 3477 · unverified · axioms unavailable

```lean
lemma coeff_plain (s w a r : ℝ) :
    coefficient s w a r = plain s w a r * exp (-(a^2*s))
```

- `abs_monomial` · line 3482 · unverified · axioms unavailable

```lean
lemma abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) (i j k l : ℕ) (hk : k+l ≤ 12) :
    -(3^i*4^j*a^12) ≤ s^i*w^j*a^k*r^l ∧ s^i*w^j*a^k*r^l ≤ 3^i*4^j*a^12
```

- `plain_bound` · line 3494 · unverified · axioms unavailable

```lean
lemma plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) : |plain s w a r| ≤ 20000*a^12
```

- `block_plain` · line 3533 · unverified · axioms unavailable

```lean
lemma block_plain (s q : ℝ) (j : ℕ) :
    blockCorrection s (q-5*s/2) j = plainBlock s q j * exp (-(((j:ℝ)+1)^2*s))
```

- `shifted_bound` · line 3537 · unverified · axioms unavailable

```lean
lemma shifted_bound {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) (i j : ℕ) :
    -((1/100)^i*(6/100)^j) ≤ (s-268/100)^i * (q-36/10)^j ∧
      (s-268/100)^i * (q-36/10)^j ≤ (1/100)^i*(6/100)^j
```

- `eval_block_0` · line 3546 · unverified · axioms unavailable

```lean
lemma eval_block_0 (s q : ℝ) :
    plainBlock s q 0 = (2)*s^2*q^2 +
    (-44/3)*s^3*q +
    (3001/120)*s^4 +
    (-14)*s*q^2 +
    (153/2)*s^2*q +
    (-2119/20)*s^3 +
    (35/2)*q^2 +
    (-205/2)*s*q +
    (1175/8)*s^2 +
    (2/3)*s^4*q +
    (-21/10)*s^5 +
    (20)*q +
    (-199/4)*s +
    (9/4) +
    (1/18)*s^6
```

- `bound_block_0` · line 3566 · unverified · axioms unavailable

```lean
lemma bound_block_0 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 0 ≤ 51/100
```

- `eval_block_1` · line 3573 · unverified · axioms unavailable

```lean
lemma eval_block_1 (s q : ℝ) :
    plainBlock s q 1 = (2048)*s^2*q^2 +
    (-57344/3)*s^3*q +
    (30336)*s^2*q +
    (675968/15)*s^4 +
    (-323136/5)*s^3 +
    (32680)*s^2 +
    (-3584)*s*q^2 +
    (-13280)*s*q +
    (-4696)*s +
    (1120)*q^2 +
    (1160)*q +
    (84) +
    (8192/3)*s^4*q +
    (-169984/15)*s^5 +
    (8192/9)*s^6
```

- `bound_block_1` · line 3593 · unverified · axioms unavailable

```lean
lemma bound_block_1 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 1 ≤ -2600
```

- `eval_block_2` · line 3600 · unverified · axioms unavailable

```lean
lemma eval_block_2 (s q : ℝ) :
    plainBlock s q 2 = (118098)*s^2*q^2 +
    (-1495908)*s^3*q +
    (2473497/2)*s^2*q +
    (195537483/40)*s^4 +
    (-78229719/20)*s^3 +
    (8690895/8)*s^2 +
    (-91854)*s*q^2 +
    (-557685/2)*s*q +
    (-347679/4)*s +
    (25515/2)*q^2 +
    (12960)*q +
    (3561/4) +
    (354294)*s^4*q +
    (-20608101/10)*s^5 +
    (531441/2)*s^6
```

- `bound_block_2` · line 3620 · unverified · axioms unavailable

```lean
lemma bound_block_2 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 2 ≤ 0
```

- `correction_tail` · line 3627 · unverified · axioms unavailable

```lean
lemma correction_tail {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    20000*((j:ℝ)+4)^14 * exp (-(((j:ℝ)+4)^2*s)) ≤ exp (-s)/1000 * (1/2)^j
```

- `tail_actual` · line 3656 · unverified · axioms unavailable

```lean
lemma tail_actual {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (j : ℕ) : |blockCorrection s (q-5*s/2) (j+3)| ≤ exp (-s)/1000*(1/2)^j
```

- `correction_neg` · line 3684 · unverified · axioms unavailable

```lean
theorem correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    nextCoeff (K^2) (shiftQ (K^2)-5*K^2/2) < 0
```

- `tau_pos` · line 3722 · unverified · axioms unavailable

```lean
lemma tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    0 < tau (K^2)
```

- `focus_rows` · line 3734 · unverified · axioms unavailable

```lean
lemma focus_rows (s : ℝ) : Tendsto Prod.fst (focus s) (atTop : Filter ℕ)
```

- `width_top` · line 3737 · unverified · axioms unavailable

```lean
lemma width_top : Tendsto width atTop atTop
```

- `focus_mem` · line 3743 · unverified · axioms unavailable

```lean
lemma focus_mem (s : ℝ) : ∀ᶠ p in focus s, p ∈ closeSet s
```

- `focus_zero` · line 3747 · unverified · axioms unavailable

```lean
lemma focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => residual (K^2) p.1 p.2) (focus (K^2)) (𝓝 0)
```

- `focus_limit` · line 3761 · unverified · axioms unavailable

```lean
lemma focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => normalized (K^2) p.1 p.2 - scaled (K^2) p.1 p.2)
      (focus (K^2)) (𝓝 (-tau (K^2)))
```

- `normalized_sign` · line 3782 · unverified · axioms unavailable

```lean
lemma normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    normalized (K^2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `close_estimate` · line 3788 · unverified · axioms unavailable

```lean
lemma close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n,h) ∈ closeSet (K^2) →
      (scaled (K^2) n h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `near_close` · line 3804 · unverified · axioms unavailable

```lean
lemma near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (he : Near (K^2) n h) : (n,h) ∈ closeSet (K^2)
```

- `timely` · line 3815 · unverified · axioms unavailable

```lean
lemma timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `grid_facts` · line 3841 · unverified · axioms unavailable

```lean
lemma grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) :
    h < previous (K^2) h ∧ 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 ∧
    residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h ∧
    grid (K^2) h ≤ scaled (K^2) (previous (K^2) h) h ∧
    scaled (K^2) (previous (K^2) h) h ≤ grid (K^2) h + 8 * remainder (K^2) h
```

- `previous_estimate` · line 3868 · unverified · axioms unavailable

```lean
lemma previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `rational_spacing` · line 3911 · unverified · axioms unavailable

```lean
lemma rational_spacing {s : ℝ} (hr : ¬ Irrational s) :
    ∃ d : ℝ, 0 < d ∧ ∀ n h : ℕ, 0 < residual s n h → d ≤ residual s n h
```

- `rational_grid` · line 3932 · unverified · axioms unavailable

```lean
lemma rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ¬ Irrational (K^2)) :
    Tendsto (grid (K^2)) atTop atTop
```

- `required_grid_gap` · line 3951 · unverified · axioms unavailable

```lean
theorem required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : ∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, tau (K^2)-ε ≤ grid (K^2) h
```

- `eventual_switches` · line 3965 · unverified · axioms unavailable

```lean
theorem eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) (hg : ∀ᶠ h : ℕ in atTop, tau (K^2)+ε < grid (K^2) h) :
    ∀ᶠ h : ℕ in atTop,
      let n
```

- `all_large_columns` · line 3974 · unverified · axioms unavailable

```lean
lemma all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h < n →
      (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `eventually_unimodal` · line 3999 · unverified · axioms unavailable

```lean
theorem eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j < n →
      dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
      dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `between_rows` · line 4013 · unverified · axioms unavailable

```lean
theorem between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, guess (K^2) n ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `guess_step` · line 4037 · unverified · axioms unavailable

```lean
lemma guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) : guess (K^2) (n+1) ≤ guess (K^2) n + 1
```

- `guess_mono` · line 4056 · unverified · axioms unavailable

```lean
lemma guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (guess s)
```

- `exceptions` · line 4063 · unverified · axioms unavailable

```lean
theorem exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∃ H : ℕ, ∀ N : ℕ, (misses (K^2) N : ℝ) ≤ H + √(K^2*N+shiftQ (K^2))
```

- `density_one` · line 4093 · unverified · axioms unavailable

```lean
theorem density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N : ℝ)/N) atTop (𝓝 0)
```

- `fastB_cast` · line 4127 · unverified · axioms unavailable

```lean
lemma fastB_cast (n k : ℕ) : (fastB n k : ℝ) = B n k
```

- `double_diff` · line 4133 · unverified · axioms unavailable

```lean
lemma double_diff (n : ℕ) (k : ℤ) :
    (2*n+1:ℝ)*(2*n+2)*diff (B n) k =
      (4*(k:ℝ)^2-(2*n+2))*B (n+1) k
```

- `unit_cast` · line 4144 · unverified · axioms unavailable

```lean
lemma unit_cast (n a j : ℕ) :
    (unitTerm n (a+2) (j+1) : ℝ) = ((2*n+1:ℝ)*(2*n+2))*diff (B n) ((j+1:ℤ)*(a+2))
```

- `fastSum_eq` · line 4152 · unverified · axioms unavailable

```lean
lemma fastSum_eq (n L u : ℕ) :
    (fastSum n L u : ℝ) = ∑ j ∈ range u, (unitTerm n L (j+1) : ℝ)
```

- `strip_eq` · line 4158 · unverified · axioms unavailable

```lean
lemma strip_eq (n a : ℕ) :
    (strip n a : ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      (B n 0-B n 1-(W a (2*n) 1 : ℝ))
```

- `sign_exact` · line 4169 · unverified · axioms unavailable

```lean
lemma sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `exp_interval` · line 4181 · unverified · axioms unavailable

```lean
lemma exp_interval {x : ℝ} (hx : |x| ≤ 1) :
    let S
```

- `exp_close_bounds` · line 4195 · unverified · axioms unavailable

```lean
lemma exp_close_bounds {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    (31023325/10000 ≤ exp (3*s) ∧ exp (3*s) ≤ 31023328/10000) ∧
    (2047000000 ≤ exp (8*s) ∧ exp (8*s) ≤ 2048000000)
```

- `four_tail` · line 4228 · unverified · axioms unavailable

```lean
lemma four_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 4 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2 + f 3)| ≤ c * exp (-s)/2500000000
```

- `rel_exp` · line 4259 · unverified · axioms unavailable

```lean
lemma rel_exp {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    exp (-s)/3102.3328 ≤ exp (-(2^2*s)) ∧ exp (-(2^2*s)) ≤ exp (-s)/3102.3325 ∧
    exp (-s)/2048000000 ≤ exp (-(3^2*s)) ∧ exp (-(3^2*s)) ≤ exp (-s)/2047000000
```

- `base_tail3` · line 4267 · unverified · axioms unavailable

```lean
lemma base_tail3 {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)) + 9 * pol (3^2*s) * exp (-(3^2*s)))| ≤ 100*exp (-s)/2500000000
```

- `precise_scale` · line 4292 · unverified · axioms unavailable

```lean
lemma precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    sLo ≤ K^2 ∧ K^2 ≤ sHi
```

- `tight_tests` · line 4324 · unverified · axioms unavailable

```lean
lemma tight_tests {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    -1.37235 ≤ polyTest s qLo 1 ∧ 4257.33 ≤ polyTest s qLo 2 ∧ 355700 ≤ polyTest s qLo 3 ∧
    polyTest s qHi 1 ≤ -1.37264 ∧ polyTest s qHi 2 ≤ 4257.46 ∧ polyTest s qHi 3 ≤ 355800
```

- `test_tail3` · line 4340 · unverified · axioms unavailable

```lean
lemma test_tail3 {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)) + polyTest s q 3 * exp (-(3^2*s)))| ≤
      1000 * exp (-s)/2500000000
```

- `precise_shift` · line 4356 · unverified · axioms unavailable

```lean
theorem precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    qLo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ qHi
```

- `segment_spec` · line 4394 · unverified · axioms unavailable

```lean
lemma segment_spec (a j : ℕ) (hs : segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a+j) :
    verify h = true
```

- `checked_row` · line 4404 · unverified · axioms unavailable

```lean
lemma checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hv : verify h = true) :
    boundary (K^2) (shiftQ (K^2)) h = firstRow h ∧
    h+1 < firstRow h ∧
    dyckHeightCount (firstRow h) h < dyckHeightCount (firstRow h) (h+1) ∧
    dyckHeightCount (firstRow h-1) (h+1) ≤ dyckHeightCount (firstRow h-1) h
```

- `quartic_pos` · line 4436 · unverified · axioms unavailable

```lean
lemma quartic_pos {n : ℕ} {k : ℤ} (hk : 11*((n:ℝ)+2) ≤ 4*(k:ℝ)^2) :
    0 < quartic n k
```

- `descending_tail` · line 4447 · unverified · axioms unavailable

```lean
theorem descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n)
    (ht : 11*(n+2) ≤ 4*(h+2)^2) : dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `win_of_check` · line 4473 · unverified · axioms unavailable

```lean
lemma win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hv : verify h = true) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `tail_agrees` · line 4484 · unverified · axioms unavailable

```lean
lemma tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11*(n+2) ≤ 4*(h+2)^2) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `first_segment` · line 4494 · unverified · axioms unavailable

```lean
lemma first_segment : segment 1 64 = true
```

- `second_segment` · line 4496 · unverified · axioms unavailable

```lean
lemma second_segment : segment 65 36 = true
```

- `verified_prefix` · line 4498 · unverified · axioms unavailable

```lean
theorem verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : verify h = true
```

- `prefix_comparison` · line 4503 · unverified · axioms unavailable

```lean
theorem prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hu : n ≤ 3855) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `prefix_formula` · line 4512 · unverified · axioms unavailable

```lean
theorem prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3855) :
    0 ≤ K^2*n+shiftQ (K^2) ∧ (modalHeight n : ℤ) = guess (K^2) n
```

- `S_pos` · line 4548 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 4559 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 4580 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 4585 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 4590 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 4592 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 4596 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 4603 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 4612 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 4627 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `compute_fits` · line 4673 · unverified · axioms unavailable

```lean
lemma compute_fits {z b D T x e i j k : ℝ}
    {z' b' D' T' x' e' i' j' k' : Box}
    (hz : Fits z' z)
    (hb : Fits b' b)
    (hD : Fits D' D)
    (hT : Fits T' T)
    (hx : Fits x' x)
    (he : Fits e' e)
    (hi : Fits i' i)
    (hj : Fits j' j)
    (hk : Fits k' k)
    :
    let c
```

- `valid_three` · line 4761 · unverified · axioms unavailable

```lean
lemma valid_three : valid 10 ∧ valid 1000 ∧ valid 27000
```

- `bounds_three` · line 4764 · unverified · axioms unavailable

```lean
lemma bounds_three :
    (-14)*S ≤ 10*(headBox 10).lo ∧ 10*(headBox 10).hi ≤ -4*S ∧
    (-12)*S ≤ (headBox 1000).lo ∧ (headBox 1000).hi ≤ 12*S ∧
    (-400)*S ≤ (headBox 27000).lo ∧ (headBox 27000).hi ≤ 400*S
```

- `scale_fits` · line 4769 · unverified · axioms unavailable

```lean
lemma scale_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) : Fits scaleBox s
```

- `x_fits` · line 4773 · unverified · axioms unavailable

```lean
lemma x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3800) : Fits xBox x
```

- `w_fits` · line 4777 · unverified · axioms unavailable

```lean
lemma w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h t : ℕ) (ht : |residual (K^2) n h| ≤ t/10000) :
    Fits (wBox t) (((h:ℝ)+2)^2-K^2*width n)
```

- `rem_fits` · line 4790 · unverified · axioms unavailable

```lean
lemma rem_fits {y : ℝ} (hy : |y| ≤ 3) : Fits remBox y
```

- `err_fits` · line 4795 · unverified · axioms unavailable

```lean
lemma err_fits (a : ℕ) {e : ℝ} (he : -(3*(a:ℝ)^2)^4/20-1 ≤ e) (he' : e ≤ (3*(a:ℝ)^2)^2) :
    Fits (errBox a) e
```

- `mult_fits` · line 4800 · unverified · axioms unavailable

```lean
lemma mult_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    Fits (multBox a) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `valid.safe_at` · line 4819 · unverified · axioms unavailable

```lean
lemma valid.safe_at {t : ℕ} (hv : valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
    safe t a r
```

- `box_approx` · line 4839 · unverified · axioms unavailable

```lean
lemma box_approx {a r : ℕ} {sb wb xb : Box} (hsa : passes (boxes sb wb xb a r)) {s w x e : ℝ}
    (hs : Fits sb s) (hw : Fits wb w) (hx : Fits xb x)
    (he : Fits (errBox a) e) :
    ApproxBox (boxes sb wb xb a r).2.2 ((a:ℝ)^2*s) ((a:ℝ)^2*w+(r:ℝ)^2)
      (4*((a:ℝ)^2*s)*(r:ℝ)^2) (4*((a:ℝ)^2*w)*(r:ℝ)^2) x e
```

- `jet_bound` · line 4868 · unverified · axioms unavailable

```lean
lemma jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) :
    |exp c| ≤ 3
```

- `exp_jet` · line 4879 · unverified · axioms unavailable

```lean
lemma exp_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ exp p = 1 + p + p^2/2 + p^3*u/6
```

- `cosh_jet` · line 4902 · unverified · axioms unavailable

```lean
lemma cosh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ cosh p = 1 + p^2/2 + p^4/24 + p^6*u/720
```

- `sinh_jet` · line 4936 · unverified · axioms unavailable

```lean
lemma sinh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ sinh p = p + p^3/6 + p^5*u/120
```

- `expo_split` · line 4973 · unverified · axioms unavailable

```lean
lemma expo_split (x e z b d c : ℝ) (hc : c^2 = x*d) :
    let v
```

- `quart_split` · line 4983 · unverified · axioms unavailable

```lean
lemma quart_split (x z b D T c : ℝ) (hc : c^2 = x*(D+x*T)) :
    let P
```

- `mean_exp` · line 4992 · unverified · axioms unavailable

```lean
lemma mean_exp (z y u V W : ℝ) :
    (exp (-z+y+u)*(V+W)+exp (-z+y+(-u))*(V+(-W)))/2 =
    exp (-z)*exp y*(V*cosh u+W*sinh u)
```

- `cosh_expand` · line 4998 · unverified · axioms unavailable

```lean
lemma cosh_expand (x d D T B B1 i c : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (hi : cosh (c*B) = 1+(c*B)^2/2+(c*B)^4/24+(c*B)^6*i/720) :
    cosh (c*B) = 1+x*D/2+x^2*((T+d*B1*(B-1))/2+
      (d*d)*((B*B)*(B*B))/24*(1+x*d*(B*B)*i/30))
```

- `sinh_expand` · line 5007 · unverified · axioms unavailable

```lean
lemma sinh_expand (x d B j c : ℝ) (hc : c^2 = x*d)
    (hj : sinh (c*B) = c*B+(c*B)^3/6+(c*B)^5*j/120) :
    sinh (c*B) = c*B*(1+x*(d*(B*B)/6*(1+x*d*(B*B)*j/20)))
```

- `exp_expand` · line 5014 · unverified · axioms unavailable

```lean
lemma exp_expand (x A A0 A1 k : ℝ) (ha : A = A0+x*A1)
    (hk : exp (x*A) = 1+x*A+(x*A)^2/2+(x*A)^3*k/6) :
    exp (x*A) = 1+x*A0+x^2*(A1+(A*A)/2*(1+x*A*k/3))
```

- `inside_expand` · line 5020 · unverified · axioms unavailable

```lean
lemma inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (he : E = E0+x*E1) (ho : O = O0+x*O1) :
    let M
```

- `outer_expand` · line 5029 · unverified · axioms unavailable

```lean
lemma outer_expand (x A0 H P M N : ℝ) :
    (1+x*A0+x^2*H)*(P+x*(M+x*N)) =
    P+x*(M+A0*P)+x^2*(N+A0*(M+x*N)+H*(P+x*(M+x*N)))
```

- `localX_eq` · line 5035 · unverified · axioms unavailable

```lean
lemma localX_eq (z x b D : ℝ) :
    let P
```

- `sample_pair` · line 5046 · unverified · axioms unavailable

```lean
lemma sample_pair {bnd : Box} {z b D T x e c : ℝ}
    (h : ApproxBox bnd z b D T x e) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, Fits bnd R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `small_log` · line 5100 · unverified · axioms unavailable

```lean
lemma small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/6) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-2*v^7/5) ≤ (1-v)/(1+v)
```

- `seventh_tight` · line 5111 · unverified · axioms unavailable

```lean
lemma seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    k^8/20/m^7 + 2*(gap m k)^7/5 ≤ (k+1)^8/20/m^7
```

- `ratio_refined` · line 5119 · unverified · axioms unavailable

```lean
lemma ratio_refined (n k : ℕ) (hk : 6*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - (k:ℝ)^8/20/(width n)^7) ≤ ratio n k
```

- `ratio_pair` · line 5134 · unverified · axioms unavailable

```lean
lemma ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    exp (expo x (-U^4/20-1) p) ≤ ratio n k ∧ ratio n k ≤ exp (expo x (U^2) p)
```

- `Sharp.arg` · line 5174 · unverified · axioms unavailable

```lean
lemma Sharp.arg {s m L a r : ℝ} (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    5/2*a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ 3*a^2
```

- `quart_nonneg` · line 5198 · unverified · axioms unavailable

```lean
lemma quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ quart x p
```

- `ratio_weight` · line 5202 · unverified · axioms unavailable

```lean
lemma ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    (0 ≤ quart x p →
      sample x (-U^4/20-1) p ≤ kernel n k ∧ kernel n k ≤ sample x (U^2) p) ∧
    (quart x p ≤ 0 →
      sample x (U^2) p ≤ kernel n k ∧ kernel n k ≤ sample x (-U^4/20-1) p)
```

- `real_pair_sandwich` · line 5217 · unverified · axioms unavailable

```lean
lemma real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ}
    (h : Sharp s (width n) L) (hx : x = (width n)⁻¹)
    (ha : 1 ≤ a) (ha' : 36*(3*a^2) ≤ width n) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    let U
```

- `fit_sandwich` · line 5252 · unverified · axioms unavailable

```lean
lemma fit_sandwich {b : Box} {u v y : ℝ} (hu : Fits b u) (hv : Fits b v)
    (h : u ≤ y ∧ y ≤ v) : Fits b y
```

- `scaled_sample` · line 5259 · unverified · axioms unavailable

```lean
lemma scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : Box}
    (h : Sharp s m L) (hs : Fits sb s) (hw : Fits wb (L^2-s*m)) (hx : Fits xb m⁻¹)
    (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s))) (hsa : passes (boxes sb wb xb a r))
    {e : ℝ} (he : Fits (errBox a) e) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r))
```

- `paired_box` · line 5296 · unverified · axioms unavailable

```lean
lemma paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : Box}
    (h : Sharp s (width n) L) (hsc : Fits sb s) (hw : Fits wb (L^2-s*width n))
    (hx : Fits xb (width n)⁻¹) (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s)))
    (hsa : passes (boxes sb wb xb a r)) (ha : 36*(3*(a:ℝ)^2) ≤ width n) (hr : r < a)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r))
```

- `piece_fits` · line 5328 · unverified · axioms unavailable

```lean
lemma piece_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t)
    (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
    Fits (unitBox t (j+1) r) (piece s n h j r)
```

- `measured_eq` · line 5346 · unverified · axioms unavailable

```lean
lemma measured_eq (s : ℝ) (n h j : ℕ) :
    measured s n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), piece s n h j (u-v+(v-u))
```

- `head_fits` · line 5375 · unverified · axioms unavailable

```lean
lemma head_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t) :
    Fits (headBox t) (∑ j ∈ range 4, measured s n h j)
```

- `Sharp.weight` · line 5406 · unverified · axioms unavailable

```lean
lemma Sharp.weight {s m L a : ℝ} (h : Sharp s m L) : exp (-(a^2*s)) ≤ sharpWeight a
```

- `sharp_kernel_window` · line 5415 · unverified · axioms unavailable

```lean
lemma sharp_kernel_window {n k : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_pair_estimate` · line 5429 · unverified · axioms unavailable

```lean
lemma sharp_pair_estimate {n k l : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*sharpWeight a/m^2
```

- `sharp_block_estimate` · line 5450 · unverified · axioms unavailable

```lean
lemma sharp_block_estimate {n h j : ℕ} (hw : Sharp s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ sharpCost (j+1)/(width n)^2
```

- `sharpCost_eq` · line 5478 · unverified · axioms unavailable

```lean
lemma sharpCost_eq (a : ℝ) : sharpCost a = 6000000000*a^14*exp (-(5/2*a^2))
```

- `sharp_tail` · line 5482 · unverified · axioms unavailable

```lean
lemma sharp_tail (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+5) ≤ exp (-s)/1000 * (1/2)^j
```

- `measured_tail` · line 5513 · unverified · axioms unavailable

```lean
lemma measured_tail {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+4)| ≤ 1/1000*(1/2)^j
```

- `measured_sum` · line 5530 · unverified · axioms unavailable

```lean
lemma measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    HasSum (measured (K^2) n h) (adjustment (K^2) n h)
```

- `effective_tail` · line 5542 · unverified · axioms unavailable

```lean
lemma effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j| ≤ 1/500
```

- `slope_term_bound` · line 5557 · unverified · axioms unavailable

```lean
lemma slope_term_bound (hs : 8/3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
    |slopeTerm s a| ≤ 200*(a^10 * exp (-(a^2*s)))
```

- `slope_scale_bound` · line 5575 · unverified · axioms unavailable

```lean
lemma slope_scale_bound (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    8 ≤ slopeScale s ∧ slopeScale s ≤ 9
```

- `fit_bounds` · line 5597 · unverified · axioms unavailable

```lean
lemma fit_bounds {b : Box} {v : ℝ} {l u p : ℤ} (h : Fits b v) (hp : 0 < p)
    (hl : l*S ≤ p*b.lo) (hu : p*b.hi ≤ u*S) :
    l ≤ (p:ℝ)*v ∧ (p:ℝ)*v ≤ u
```

- `adjustment_bounds` · line 5611 · unverified · axioms unavailable

```lean
lemma adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    (|residual (K^2) n h| ≤ 0.001 →
      -1.41 ≤ adjustment (K^2) n h ∧ adjustment (K^2) n h ≤ -0.39) ∧
    (|residual (K^2) n h| ≤ 0.1 → |adjustment (K^2) n h| ≤ 13) ∧
    (|residual (K^2) n h| ≤ 2.7 → |adjustment (K^2) n h| ≤ 401)
```

- `switch_estimates` · line 5640 · unverified · axioms unavailable

```lean
lemma switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hb : SwitchRow (K^2) n h) :
    Sharp (K^2) (width n) (h+2) ∧ |residual (K^2) n h| ≤ 2.7
```

- `sign_arithmetic` · line 5661 · unverified · axioms unavailable

```lean
lemma sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
    (h₁ : |R| ≤ 0.001 → -1.41 ≤ V - C*(m*R) ∧ V - C*(m*R) ≤ -0.39)
    (h₂ : |R| ≤ 0.1 → |V - C*(m*R)| ≤ 13) (h₃ : |V - C*(m*R)| ≤ 401) :
    (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V)
```

- `observed_sign` · line 5691 · unverified · axioms unavailable

```lean
lemma observed_sign (s : ℝ) (n h : ℕ) : observed s n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1)
```

- `switch_signs` · line 5696 · unverified · axioms unavailable

```lean
theorem switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : SwitchRow (K^2) n h) :
    (scaled (K^2) n h ≤ 0.04 → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (0.18 ≤ scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `all_timely` · line 5707 · unverified · axioms unavailable

```lean
theorem all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 1 ≤ h) :
    let n
```

- `extra_certificate` · line 5723 · unverified · axioms unavailable

```lean
lemma extra_certificate : valid 54000 ∧ (-1100)*S ≤ (headBox 54000).lo ∧
    (headBox 54000).hi ≤ 1100*S
```

- `two_before` · line 5726 · unverified · axioms unavailable

```lean
lemma two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    dyckHeightCount n (h+1) ≤ dyckHeightCount n h
```

- `column_bounds` · line 5763 · unverified · axioms unavailable

```lean
theorem column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h)
```

- `unimodal` · line 5779 · unverified · axioms unavailable

```lean
theorem unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
    (h₄ : dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j
```

- `all_rows` · line 5789 · unverified · axioms unavailable

```lean
theorem all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hp : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n : ℤ) ∧ (modalHeight n : ℤ) ≤ guess (K^2) (n+1)
```

- `rational_repeat` · line 5818 · unverified · axioms unavailable

```lean
lemma rational_repeat (hp : 0 < s) (hi : ¬ Irrational s) (n h N : ℕ) :
    ∃ i j : ℕ, N < i ∧ ((j:ℝ)+2)^2-s*i = ((h:ℝ)+2)^2-s*n
```

- `exact_residual` · line 5841 · unverified · axioms unavailable

```lean
lemma exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
    residual (K^2) n h ≤ 0
```

- `forced_prediction` · line 5865 · unverified · axioms unavailable

```lean
theorem forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n : ℕ) (hn : 1 ≤ n) : (modalHeight n:ℤ) = guess (K^2) n
```

- `law_iff_switches` · line 5882 · unverified · axioms unavailable

```lean
theorem law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ Switches (boundary (K^2) (shiftQ (K^2)))
```

- `before_boundary` · line 5895 · unverified · axioms unavailable

```lean
lemma before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    h < previous (K^2) h ∧ previous (K^2) h + 1 = boundary (K^2) (shiftQ (K^2)) h
```

- `late_iff` · line 5904 · unverified · axioms unavailable

```lean
lemma late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    lateTest (K^2) h ↔ dyckHeightCount (previous (K^2) h) (h+1) ≤
      dyckHeightCount (previous (K^2) h) h
```

- `late_bounds` · line 5910 · unverified · axioms unavailable

```lean
theorem late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    (lateTest (K^2) h → 0.039 ≤ grid (K^2) h) ∧
    (0.18 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `law_iff_late` · line 5926 · unverified · axioms unavailable

```lean
theorem law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → lateTest (K^2) h
```

- `effective_reduction` · line 5945 · unverified · axioms unavailable

```lean
theorem effective_reduction {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `of_grid_bound` · line 5957 · unverified · axioms unavailable

```lean
theorem of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 100 < h → 0.18 ≤ grid (K^2) h) : Law
```

- `powers_ok` · line 5971 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 5982 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `series_accuracy` · line 5999 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 280, v^k/k.factorial)
```

- `ev_ok` · line 6014 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 6039 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 6044 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 6054 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 6078 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 6094 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 20).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 20).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 20).lo ∧
    (firstBoxes (testB betweenS rightQ) 20).hi < -(10^15)
```

- `far_terms` · line 6100 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+21)^10*exp (-(((j:ℝ)+21)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 6131 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 20 + ⟨-2,2⟩) v
```

- `base_eval` · line 6163 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 20 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 6185 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 20 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 6199 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 6206 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 6215 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 6219 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 6226 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 6231 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `clearRun_spec` · line 6328 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 6338 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 6363 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False
```

- `mul_interval` · line 6386 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 6394 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 6419 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 6435 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `grid_prefix` · line 6457 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 6465 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 6477 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `covered` · line 6510 · unverified · axioms unavailable

```lean
lemma covered : 18*10^99 < limit
```

- `certified_200` · line 6512 · unverified · axioms unavailable

```lean
theorem certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^200) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `unbounded_test` · line 6528 · unverified · axioms unavailable

```lean
theorem unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h
```

- `tail13` · line 6581 · unverified · axioms unavailable

```lean
lemma tail13 (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+14) ≤ exp (-s)/(2*10^180) * (1/2)^j
```

- `measured13` · line 6612 · unverified · axioms unavailable

```lean
lemma measured13 {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+13)| ≤ 1/(2*10^180)*(1/2)^j
```

- `effective13` · line 6625 · unverified · axioms unavailable

```lean
lemma effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j| ≤ 1/10^180
```

- `audit_ok` · line 6640 · unverified · axioms unavailable

```lean
lemma audit_ok (a b : ℕ) (h : audit a b = true) (r : ℕ) (hr : r < b) :
    passes (boxes betweenS narrowW tinyX a r)
```

- `tested_ok` · line 6650 · unverified · axioms unavailable

```lean
lemma tested_ok (n : ℕ) (h : tested n = true) (j r : ℕ) (hj : j < n) (hr : r ≤ j) :
    passes (boxes betweenS narrowW tinyX (j+1) r)
```

- `sumB_ok` · line 6660 · unverified · axioms unavailable

```lean
lemma sumB_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j, j < n → Fits (f j) (g j)) : Fits (sumB f n) (∑ j ∈ range n, g j)
```

- `fine_power` · line 6668 · unverified · axioms unavailable

```lean
lemma fine_power (hs : Fits betweenS s) (hl : 2 ≤ s) (hu : s ≤ 3)
    {a : ℕ} (ha : 1 ≤ a) :
    Fits (powers (evBox betweenS) (a^2-1)) (exp (-((a:ℝ)^2*s))/exp (-s))
```

- `precise_piece` · line 6676 · unverified · axioms unavailable

```lean
lemma precise_piece {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true)
    (j r : ℕ) (hj : j < 13) (hr : r ≤ j) :
    Fits (fineUnit (j+1) r) (piece s n h j r)
```

- `double_eq` · line 6694 · unverified · axioms unavailable

```lean
lemma double_eq (f : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, f (u-v+(v-u))) =
    ∑ u ∈ range n, (f 0 + 2*∑ v ∈ range u, f (v+1))
```

- `total_fit` · line 6711 · unverified · axioms unavailable

```lean
lemma total_fit {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true) :
    Fits total (∑ j ∈ range 13, measured s n h j)
```

- `slope_fit` · line 6727 · unverified · axioms unavailable

```lean
lemma slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits slopeBox (-curvature (K^2))
```

- `close_input` · line 6737 · unverified · axioms unavailable

```lean
lemma close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) :
    let n
```

- `cutoff_fit` · line 6785 · unverified · axioms unavailable

```lean
lemma cutoff_fit (i : ℤ) : Fits (edge i) (cutoff i)
```

- `threshold_fit` · line 6789 · unverified · axioms unavailable

```lean
lemma threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18)
    (hv : tested 13 = true) (i : ℤ) :
    let n
```

- `sign_cut` · line 6813 · unverified · axioms unavailable

```lean
lemma sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) (hc : Certificate) :
    let n
```

- `edge_bounds` · line 6841 · unverified · axioms unavailable

```lean
lemma edge_bounds :
    cutoff 2 < 0.18 ∧ cutoff (-2) + 1/10^190 ≤ cutoff (-1) ∧
    0.10471295192345 < cutoff (-2) ∧ cutoff 2 < 0.10471295192346
```

- `sharp_late` · line 6846 · unverified · axioms unavailable

```lean
lemma sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hc : Certificate) :
    (lateTest (K^2) h → cutoff (-2) < grid (K^2) h) ∧
    (cutoff 2 ≤ grid (K^2) h → lateTest (K^2) h)
```

- `with_cutoff` · line 6862 · unverified · axioms unavailable

```lean
lemma with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Certificate) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `width_cutoff` · line 6879 · unverified · axioms unavailable

```lean
lemma width_cutoff : cutoff 2 - cutoff (-2) = 4/10^160
```

- `tight_cert` · line 6885 · unverified · axioms unavailable

```lean
lemma tight_cert :
    tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo
```

- `exact_test` · line 6888 · unverified · axioms unavailable

```lean
theorem exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `sufficient_gap` · line 6893 · unverified · axioms unavailable

```lean
theorem sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 18*10^99 < h+2 → cutoff 2 ≤ grid (K^2) h) : Law
```

- `residual_small` · line 6910 · unverified · axioms unavailable

```lean
lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2
```

- `triangle` · line 6933 · unverified · axioms unavailable

```lean
lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2)
```

- `rational_cert` · line 6977 · unverified · axioms unavailable

```lean
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S
```

- `rational_est` · line 6981 · unverified · axioms unavailable

```lean
lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149
```

- `separated` · line 6995 · unverified · axioms unavailable

```lean
lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150)
```

- `isolated` · line 7027 · unverified · axioms unavailable

```lean
theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49)
```

- `irr_sep` · line 7038 · unverified · axioms unavailable

```lean
lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ
```

- `sparse_all` · line 7064 · unverified · axioms unavailable

```lean
theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D
```

- `miss_position` · line 7082 · unverified · axioms unavailable

```lean
lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h
```

- `sort_three` · line 7121 · unverified · axioms unavailable

```lean
lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `sparse_card` · line 7136 · unverified · axioms unavailable

```lean
lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1)
```

- `sparse_misses` · line 7155 · unverified · axioms unavailable

```lean
lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1)
```

- `sparse_estimate` · line 7192 · unverified · axioms unavailable

```lean
lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ)
```

- `uniform_exceptions` · line 7218 · unverified · axioms unavailable

```lean
theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49
```

- `negligible` · line 7224 · unverified · axioms unavailable

```lean
theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0)
```

- `record_exists` · line 7257 · unverified · axioms unavailable

```lean
lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1)
```

- `class_forced` · line 7279 · unverified · axioms unavailable

```lean
lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋
```

- `record_coprime` · line 7302 · unverified · axioms unavailable

```lean
lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs
```

- `unique_class` · line 7320 · unverified · axioms unavailable

```lean
lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)]
```

- `check_star` · line 7331 · unverified · axioms unavailable

```lean
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S
```

- `star_est` · line 7335 · unverified · axioms unavailable

```lean
lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200
```

- `record_large` · line 7349 · unverified · axioms unavailable

```lean
lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m
```

- `candidate_exists` · line 7379 · unverified · axioms unavailable

```lean
lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2)
```

- `record_criterion` · line 7413 · unverified · axioms unavailable

```lean
theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `record_opposite` · line 7431 · unverified · axioms unavailable

```lean
lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0
```

- `records_double` · line 7458 · unverified · axioms unavailable

```lean
theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k
```

- `determinant_ne` · line 7468 · unverified · axioms unavailable

```lean
lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0
```

- `candidate_span` · line 7486 · unverified · axioms unavailable

```lean
lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n
```

- `candidate_unique` · line 7507 · unverified · axioms unavailable

```lean
lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y
```

- `later_record` · line 7523 · unverified · axioms unavailable

```lean
lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n
```

- `finite_step` · line 7542 · unverified · axioms unavailable

```lean
theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite
```

- `sparse_criterion` · line 7557 · unverified · axioms unavailable

```lean
theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `rootClass_spec` · line 7574 · unverified · axioms unavailable

```lean
lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]
```

- `candidate_mod` · line 7599 · unverified · axioms unavailable

```lean
lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m
```

- `candidate_index` · line 7610 · unverified · axioms unavailable

```lean
lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n
```

- `final_criterion` · line 7631 · unverified · axioms unavailable

```lean
theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j
```

- `by_records` · line 7646 · unverified · axioms unavailable

```lean
theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `first_best` · line 7662 · unverified · axioms unavailable

```lean
lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n
```

- `best_step` · line 7677 · unverified · axioms unavailable

```lean
lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ)
```

- `best_convergent` · line 7743 · unverified · axioms unavailable

```lean
lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n
```

- `record_convergent` · line 7760 · unverified · axioms unavailable

```lean
theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m
```

- `convergent_criterion` · line 7773 · unverified · axioms unavailable

```lean
theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m
```

- `sufficient_nonsquare` · line 7784 · unverified · axioms unavailable

```lean
theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law
```

- `empirical_shift_fails` · line 7805 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

- `empirical_example` · line 7831 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

- `law_through_200` · line 7859 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 7867 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `telescope` · line 7891 · unverified · axioms unavailable

```lean
lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2)
```

- `cosineSum_value` · line 7903 · unverified · axioms unavailable

```lean
lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi)
```

- `cosineSum_skip` · line 7927 · unverified · axioms unavailable

```lean
lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2)
```

- `initial` · line 7939 · unverified · axioms unavailable

```lean
lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0
```

- `left_boundary` · line 7964 · unverified · axioms unavailable

```lean
lemma left_boundary (h t : ℕ) : kernel h t 0 = 0
```

- `right_boundary` · line 7966 · unverified · axioms unavailable

```lean
lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0
```

- `propagate` · line 7973 · unverified · axioms unavailable

```lean
lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2)
```

- `paths_left` · line 7993 · unverified · axioms unavailable

```lean
lemma paths_left (h t : ℕ) : paths h t 0 = 0
```

- `paths_right` · line 7994 · unverified · axioms unavailable

```lean
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0
```

- `kernel_eq` · line 7997 · unverified · axioms unavailable

```lean
lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ)
```

- `returns` · line 8013 · unverified · axioms unavailable

```lean
theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a
```

- `ends_mem` · line 8032 · unverified · axioms unavailable

```lean
lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x
```

- `edges_snoc` · line 8037 · unverified · axioms unavailable

```lean
lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val)
```

- `ends_succ` · line 8044 · unverified · axioms unavailable

```lean
lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card
```

- `ends_bound` · line 8080 · unverified · axioms unavailable

```lean
lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1
```

- `word_count` · line 8086 · unverified · axioms unavailable

```lean
lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x
```

- `travel` · line 8134 · unverified · axioms unavailable

```lean
lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val)
```

- `midpoint_bound` · line 8151 · unverified · axioms unavailable

```lean
lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n
```

- `resize_val` · line 8168 · unverified · axioms unavailable

```lean
lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val
```

- `move_end` · line 8171 · unverified · axioms unavailable

```lean
lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x
```

- `capped_card` · line 8176 · unverified · axioms unavailable

```lean
lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card
```

- `layer` · line 8201 · unverified · axioms unavailable

```lean
lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card
```

- `height_spectral` · line 8225 · unverified · axioms unavailable

```lean
theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1
```

- `spectralH1` · line 8235 · unverified · axioms unavailable

```lean
theorem spectralH1 : OMA.R_oeis_a259899_R1.H1
```

- `comparison` · line 8265 · unverified · axioms unavailable

```lean
lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2)
```

- `pass_iff` · line 8273 · unverified · axioms unavailable

```lean
lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v
```

- `h3_iff_law` · line 8293 · unverified · axioms unavailable

```lean
lemma h3_iff_law : H3 ↔ Law
```

- `exact_gap` · line 8304 · unverified · axioms unavailable

```lean
theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

- `prefix200` · line 8310 · unverified · axioms unavailable

```lean
theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋
```

- `left_always` · line 8318 · unverified · axioms unavailable

```lean
lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m
```

- `first_spec` · line 8356 · unverified · axioms unavailable

```lean
lemma first_spec {L : ℕ} (h : 3 ≤ L) : win L (first L)
```

- `first_le` · line 8363 · unverified · axioms unavailable

```lean
lemma first_le {L n : ℕ} (h : 3 ≤ L) : first L ≤ n ↔ win L n
```

- `as_ceil` · line 8370 · unverified · axioms unavailable

```lean
lemma as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
    boundary s (shiftQ s) (L-2) = ⌈x s L⌉₊
```

- `first_bounds` · line 8377 · unverified · axioms unavailable

```lean
lemma first_bounds {L : ℕ} (h : 3 ≤ L) :
    x (K^2) L - 1 ≤ first L ∧ (first L : ℝ) < x (K^2) L + 1
```

- `asymptotic_lower` · line 8392 · unverified · axioms unavailable

```lean
lemma asymptotic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, x (K^2) L - ε ≤ first L
```

- `h3_first` · line 8405 · unverified · axioms unavailable

```lean
theorem h3_first : H3 ↔ ∀ L : ℕ, 3 ≤ L → x (K^2) L ≤ first L
```

- `on_law` · line 8424 · unverified · axioms unavailable

```lean
lemma on_law (ht : H3) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ (first L:ℝ)-x (K^2) L ∧ (first L:ℝ)-x (K^2) L < 1
```

- `dilate_phase` · line 8438 · unverified · axioms unavailable

```lean
lemma dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ ∃ z : ℤ, 0 ≤ z-((D:ℝ)^2-1)*α ∧ z-((D:ℝ)^2-1)*α < δ
```

- `x_mul` · line 8460 · unverified · axioms unavailable

```lean
lemma x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
    x s (D*L) = x s L + ((z:ℝ) - delta s D z)*L^2
```

- `large` · line 8472 · unverified · axioms unavailable

```lean
lemma large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D*L
```

- `match_gain` · line 8478 · unverified · axioms unavailable

```lean
lemma match_gain (ht : H3) {L : ℕ} (hl : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, 1 ≤ D → ∀ z : ℤ,
      0 ≤ delta (K^2) D z → delta (K^2) D z < ε → gain D L = z*L^2
```

- `pair_repeat` · line 8497 · unverified · axioms unavailable

```lean
theorem pair_repeat (ht : H3) (L J N : ℕ) (hl : 3 ≤ L) (hj : 3 ≤ J) :
    ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧ ∃ z : ℤ, gain D L = z*L^2 ∧ gain D J = z*J^2
```

- `from_pairs` · line 8505 · unverified · axioms unavailable

```lean
theorem from_pairs (hp : Balanced) : H3
```

- `integer_criterion` · line 8536 · unverified · axioms unavailable

```lean
theorem integer_criterion : H3 ↔ Balanced
```

- `bad_sharp` · line 8558 · unverified · axioms unavailable

```lean
lemma bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < cutoff 2
```

- `bad_residual` · line 8592 · unverified · axioms unavailable

```lean
lemma bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < 0.105
```

- `area` · line 8597 · unverified · axioms unavailable

```lean
lemma area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h1 : j ≤ 3.52*i) (h2 : k ≤ 3.52*j)
    (hx : 0 < x ∧ i*x < 0.105) (hy : 0 < y ∧ j*y < 0.105)
    (hz : 0 < z ∧ k*z < 0.105) :
    |(k-j)*x + (j-i)*z - (k-i)*y| < 1
```

- `on_line` · line 8615 · unverified · axioms unavailable

```lean
lemma on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k : ℕ} (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hu : Bad (K^2) k)
    (hij : NearPair i j) (hjk : NearPair j k) :
    ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = 0
```

- `line_step` · line 8635 · unverified · axioms unavailable

```lean
lemma line_step {s a b : ℝ} {i j k : ℕ}
    (hi : R s i = a*i+b) (hj : R s j = a*j+b) (hij : i < j)
    (h : ((k:ℝ)-j)*R s i + (j-i:ℝ)*R s k - (k-i:ℝ)*R s j = 0) :
    R s k = a*k+b
```

- `unbounded_impossible` · line 8643 · unverified · axioms unavailable

```lean
lemma unbounded_impossible {s a b : ℝ}
    (h : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ R s m = a*m+b ∧ 0 < R s m ∧ (m:ℝ)*R s m < 0.105) :
    False
```

- `long_intervals` · line 8661 · unverified · axioms unavailable

```lean
theorem long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → 2*n ≤ 7*M → Local.Pass n (guess (K^2) n)
```

- `choose_scale` · line 8705 · unverified · axioms unavailable

```lean
lemma choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*e < 1) (h₂ : 100*(C:ℝ)^4*d*e < 1) :
    ∃ M : ℕ, N ≤ M ∧ 10*(C:ℝ)^2*d < (M:ℝ) ∧
      1 ≤ 10*(C:ℝ)^2*M*e ∧ 10*(C:ℝ)^2*M*e < 2
```

- `integer_separation` · line 8731 · unverified · axioms unavailable

```lean
lemma integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
    (h : |(d:ℝ)*(R s u - R s v)| < 0.2)
    (h' : |((v:ℝ)-u)*(d*s-p)| < 0.5) :
    (d:ℝ)*(R s u - R s v) = ((v:ℝ)-u)*(d*s-p)
```

- `rational_finite` · line 8752 · unverified · axioms unavailable

```lean
lemma rational_finite (hi : ¬ Irrational (K^2)) :
    ∀ᶠ n : ℕ in atTop, ¬ Bad (K^2) n
```

- `dense_irrational` · line 8761 · unverified · axioms unavailable

```lean
lemma dense_irrational {N C : ℕ} (h : Dense (K^2) N C) : Irrational (K^2)
```

- `scale_forbidden` · line 8767 · unverified · axioms unavailable

```lean
lemma scale_forbidden {C M u v d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (hu : Bad (K^2) u) (hv : Bad (K^2) v)
    (hu' : M ≤ u) (hv' : 2*u ≤ v) (hv'' : v ≤ 2*C^2*M)
    (ht : 10*(C:ℝ)^2*d < (M:ℝ))
    (hl : 1 ≤ 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p|)
    (hh : 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p| < 2) : False
```

- `no_small_approx` · line 8807 · unverified · axioms unavailable

```lean
lemma no_small_approx {N C d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (h : Dense (K^2) N C) (hd : 0 < d)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*|(d:ℝ)*K^2-p| < 1)
    (h₂ : 100*(C:ℝ)^4*d*|(d:ℝ)*K^2-p| < 1) : False
```

- `bounded_type` · line 8823 · unverified · axioms unavailable

```lean
theorem bounded_type {N C : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C) :
    BadlyApproximable (K^2)
```

- `multiplicative_gap` · line 8847 · unverified · axioms unavailable

```lean
theorem multiplicative_gap {N C i j : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C)
    (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hij : i < j)
    (hi' : 2*C^2*(N+1) ≤ i) : 9*i < 100*C^4*(j-i)
```

- `gap_alternative` · line 8873 · unverified · axioms unavailable

```lean
theorem gap_alternative (C : ℕ) (hc : 1 ≤ C) :
    (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → n ≤ C*M → Local.Pass n (guess (K^2) n)) ∨
    (BadlyApproximable (K^2) ∧ ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j →
      Bad (K^2) i → Bad (K^2) j → 9*i < 100*C^4*(j-i))
```

- `small_check` · line 8906 · unverified · axioms unavailable

```lean
lemma small_check : ∀ h ∈ Icc 1 100, guard h
```

- `slope_bounds` · line 8908 · unverified · axioms unavailable

```lean
lemma slope_bounds :
    0 < cutoff (-2) ∧ cutoff (-2) < cutoff 3 ∧ cutoff 3 < 0.105 ∧
      cutoff 3 = cutoff 2 + 1/10^160 ∧ cutoff 3 - cutoff (-2) = 5/10^160
```

- `small_residual` · line 8916 · unverified · axioms unavailable

```lean
lemma small_residual {h n : ℕ} (hh : 1 ≤ h) (hu : h ≤ 100)
    (hn : n = previous (K^2) h) : 0.105 < ((n:ℝ)+3)*residual (K^2) n h
```

- `previous_grid` · line 8934 · unverified · axioms unavailable

```lean
lemma previous_grid {n h : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) :
    grid (K^2) h ≤ ((n:ℝ)+3)*residual (K^2) n h ∧
    (n:ℝ)*residual (K^2) n h ≤ grid (K^2) h
```

- `lower_aux` · line 8949 · unverified · axioms unavailable

```lean
lemma lower_aux {n h : ℕ} (hh : 1 ≤ h)
    (hl : n = previous (K^2) h)
    (hw : h < n → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n h
```

- `lower_residual` · line 8966 · unverified · axioms unavailable

```lean
lemma lower_residual {n : ℕ} (hn : 1 ≤ n) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n (modalHeight n)
```

- `upper_residual` · line 8986 · unverified · axioms unavailable

```lean
lemma upper_residual {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+3)*Gaps.R (K^2) n ≤ cutoff 3
```

- `bracket` · line 9016 · unverified · axioms unavailable

```lean
theorem bracket {n : ℕ} (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ refined (K^2) (cutoff 3) n
```

- `exact_prediction` · line 9038 · unverified · axioms unavailable

```lean
theorem exact_prediction :
    H3 ↔ ∀ n : ℕ, 1 ≤ n → (modalHeight n:ℤ) = guess (K^2) n
```

- `prediction_mono` · line 9053 · unverified · axioms unavailable

```lean
lemma prediction_mono {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    guess (K^2) n ≤ refined (K^2) c n
```

- `necessary` · line 9060 · unverified · axioms unavailable

```lean
theorem necessary (ht : H3) (n : ℕ) (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n = guess (K^2) n
```

- `sufficient` · line 9065 · unverified · axioms unavailable

```lean
theorem sufficient (ht : ∀ n : ℕ, 1 ≤ n → refined (K^2) (cutoff 3) n = guess (K^2) n) : H3
```

- `uniform_envelope` · line 9071 · unverified · axioms unavailable

```lean
theorem uniform_envelope :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      0 < q ∧ 0.10471295192345 < c ∧ c < 0.10471295192346 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+c/((n:ℝ)+3))-1⌋ ≤ (m:ℤ) ∧
        (m:ℤ) ≤ ⌊√(K^2*n+q+(c+5/10^160)/((n:ℝ)+3))-1⌋ ∧
        Local.Left n m ∧ Local.Right n m
```

- `S_pos` · line 9100 · unverified · axioms unavailable

```lean
lemma S_pos : (0:ℝ) < S
```

- `Fits.whole` · line 9111 · unverified · axioms unavailable

```lean
lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a
```

- `Fits.add` · line 9132 · unverified · axioms unavailable

```lean
lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y)
```

- `Fits.neg` · line 9137 · unverified · axioms unavailable

```lean
lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x)
```

- `Fits.sub` · line 9142 · unverified · axioms unavailable

```lean
lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y)
```

- `down_le` · line 9144 · unverified · axioms unavailable

```lean
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a
```

- `le_up` · line 9148 · unverified · axioms unavailable

```lean
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b
```

- `Fits.div` · line 9155 · unverified · axioms unavailable

```lean
lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n)
```

- `mul_corners` · line 9164 · unverified · axioms unavailable

```lean
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v))
```

- `Fits.mul` · line 9179 · unverified · axioms unavailable

```lean
lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y)
```

- `powers_ok` · line 9204 · unverified · axioms unavailable

```lean
lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n)
```

- `series_ok` · line 9215 · unverified · axioms unavailable

```lean
lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial)
```

- `iter_ok` · line 9234 · unverified · axioms unavailable

```lean
lemma iter_ok {b : Box} {v : ℝ} (hv : Fits b (exp v)) (j : ℕ) :
    Fits (squareIter b j) (exp (2^j*v))
```

- `binary_ok` · line 9249 · unverified · axioms unavailable

```lean
lemma binary_ok {x : Box} {v : ℝ} (h : Fits x v) (n j : ℕ) (hj : n ≤ j) :
    Fits (binary x n j) (v^n)
```

- `series_accuracy` · line 9271 · unverified · axioms unavailable

```lean
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1/10^64) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 136, v^k/k.factorial)
```

- `ev_ok` · line 9289 · unverified · axioms unavailable

```lean
lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s))
```

- `ev_power` · line 9315 · unverified · axioms unavailable

```lean
lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (rapid (evBox b) (a^2)) (exp (-((a:ℝ)^2*s)))
```

- `baseB_ok` · line 9320 · unverified · axioms unavailable

```lean
lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a)
```

- `testB_ok` · line 9330 · unverified · axioms unavailable

```lean
lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a)
```

- `first_ok` · line 9354 · unverified · axioms unavailable

```lean
lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1))
```

- `sign_cert` · line 9382 · unverified · axioms unavailable

```lean
lemma sign_cert :
    (firstBoxes (baseB leftS) 86).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 86).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 86).lo ∧
    (firstBoxes (testB betweenS rightQ) 86).hi < -(10^15)
```

- `far_terms` · line 9389 · unverified · axioms unavailable

```lean
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+87)^10*exp (-(((j:ℝ)+87)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j
```

- `far_fit` · line 9420 · unverified · axioms unavailable

```lean
lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 87 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 86 + ⟨-2,2⟩) v
```

- `base_eval` · line 9452 · unverified · axioms unavailable

```lean
lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 86 + ⟨-2,2⟩) (-deriv heightDensity (√s))
```

- `test_eval` · line 9474 · unverified · axioms unavailable

```lean
lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 86 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q))
```

- `neg_of_cert` · line 9488 · unverified · axioms unavailable

```lean
lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0
```

- `pos_of_cert` · line 9495 · unverified · axioms unavailable

```lean
lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s
```

- `val_ok` · line 9504 · unverified · axioms unavailable

```lean
lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo)
```

- `val_s` · line 9508 · unverified · axioms unavailable

```lean
lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4
```

- `val_q` · line 9515 · unverified · axioms unavailable

```lean
lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4
```

- `fine_bounds` · line 9520 · unverified · axioms unavailable

```lean
theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2))
```

- `covered` · line 9653 · unverified · axioms unavailable

```lean
lemma covered : 18*(10^249)^2*10 < limit
```

- `deep` · line 9654 · unverified · axioms unavailable

```lean
lemma deep : 18*(10^204)^10*10^7 < limit
```

- `bit_ok` · line 9656 · unverified · axioms unavailable

```lean
lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true
```

- `square_ok` · line 9665 · unverified · axioms unavailable

```lean
lemma square_ok (L : ℕ) : passes (L^2) = true
```

- `clearRun_spec` · line 9678 · unverified · axioms unavailable

```lean
lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true
```

- `excluded` · line 9688 · unverified · axioms unavailable

```lean
lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False
```

- `band_impossible` · line 9714 · unverified · axioms unavailable

```lean
lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False
```

- `mul_interval` · line 9737 · unverified · axioms unavailable

```lean
lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N
```

- `threat_impossible` · line 9745 · unverified · axioms unavailable

```lean
lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False
```

- `scan_safe` · line 9770 · unverified · axioms unavailable

```lean
lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L
```

- `threat_of_small` · line 9786 · unverified · axioms unavailable

```lean
lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2)
```

- `block_safe` · line 9815 · unverified · axioms unavailable

```lean
lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j
```

- `Safe.join` · line 9820 · unverified · axioms unavailable

```lean
lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k
```

- `band0` · line 9841 · unverified · axioms unavailable

```lean
lemma band0 : Block 0 300
```

- `band300` · line 9844 · unverified · axioms unavailable

```lean
lemma band300 : Block 300 600
```

- `band600` · line 9847 · unverified · axioms unavailable

```lean
lemma band600 : Block 600 900
```

- `band900` · line 9850 · unverified · axioms unavailable

```lean
lemma band900 : Block 900 1200
```

- `band1200` · line 9853 · unverified · axioms unavailable

```lean
lemma band1200 : Block 1200 1500
```

- `band1500` · line 9856 · unverified · axioms unavailable

```lean
lemma band1500 : Block 1500 1800
```

- `band1800` · line 9859 · unverified · axioms unavailable

```lean
lemma band1800 : Block 1800 2100
```

- `band2100` · line 9862 · unverified · axioms unavailable

```lean
lemma band2100 : Block 2100 2400
```

- `band2400` · line 9865 · unverified · axioms unavailable

```lean
lemma band2400 : Block 2400 2700
```

- `band2700` · line 9868 · unverified · axioms unavailable

```lean
lemma band2700 : Block 2700 3000
```

- `band3000` · line 9871 · unverified · axioms unavailable

```lean
lemma band3000 : Block 3000 3300
```

- `band3300` · line 9874 · unverified · axioms unavailable

```lean
lemma band3300 : Block 3300 3600
```

- `band3600` · line 9877 · unverified · axioms unavailable

```lean
lemma band3600 : Block 3600 3900
```

- `band3900` · line 9880 · unverified · axioms unavailable

```lean
lemma band3900 : Block 3900 4200
```

- `band4200` · line 9883 · unverified · axioms unavailable

```lean
lemma band4200 : Block 4200 4500
```

- `band4500` · line 9886 · unverified · axioms unavailable

```lean
lemma band4500 : Block 4500 4800
```

- `band4800` · line 9889 · unverified · axioms unavailable

```lean
lemma band4800 : Block 4800 5100
```

- `band5100` · line 9892 · unverified · axioms unavailable

```lean
lemma band5100 : Block 5100 5400
```

- `band5400` · line 9895 · unverified · axioms unavailable

```lean
lemma band5400 : Block 5400 5700
```

- `band5700` · line 9898 · unverified · axioms unavailable

```lean
lemma band5700 : Block 5700 6000
```

- `band6000` · line 9901 · unverified · axioms unavailable

```lean
lemma band6000 : Block 6000 6300
```

- `band6300` · line 9904 · unverified · axioms unavailable

```lean
lemma band6300 : Block 6300 6600
```

- `band6600` · line 9907 · unverified · axioms unavailable

```lean
lemma band6600 : Block 6600 6900
```

- `band6900` · line 9910 · unverified · axioms unavailable

```lean
lemma band6900 : Block 6900 7200
```

- `band7200` · line 9913 · unverified · axioms unavailable

```lean
lemma band7200 : Block 7200 7500
```

- `band7500` · line 9916 · unverified · axioms unavailable

```lean
lemma band7500 : Block 7500 7800
```

- `band7800` · line 9919 · unverified · axioms unavailable

```lean
lemma band7800 : Block 7800 8023
```

- `cover_end` · line 9922 · unverified · axioms unavailable

```lean
lemma cover_end : (limit-1)^2 < start 8023
```

- `grid_prefix` · line 9936 · unverified · axioms unavailable

```lean
lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h
```

- `known_prefix` · line 9946 · unverified · axioms unavailable

```lean
lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n
```

- `long_prefix` · line 9958 · unverified · axioms unavailable

```lean
theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n
```

- `certified_1000` · line 9990 · unverified · axioms unavailable

```lean
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `certified_4096` · line 10007 · unverified · axioms unavailable

```lean
theorem certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^128)^32) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋
```

- `through_1000` · line 10034 · unverified · axioms unavailable

```lean
theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `through_4096` · line 10044 · unverified · axioms unavailable

```lean
theorem through_4096 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^4096 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊√(K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m
```

- `power_limit` · line 10054 · unverified · axioms unavailable

```lean
lemma power_limit : 18*10^2047 < Lattice.limit
```

- `integer_test` · line 10059 · unverified · axioms unavailable

```lean
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^2047 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h)
```

- `exp_pair` · line 10104 · unverified · axioms unavailable

```lean
lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k
```

- `lower_lim` · line 10121 · unverified · axioms unavailable

```lean
lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x)))
```

- `upper_lim` · line 10124 · unverified · axioms unavailable

```lean
lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x)))
```

- `error_lim` · line 10128 · unverified · axioms unavailable

```lean
lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0)
```

- `bmono` · line 10133 · unverified · axioms unavailable

```lean
lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n
```

- `cmono` · line 10141 · unverified · axioms unavailable

```lean
lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n
```

- `bcont` · line 10151 · unverified · axioms unavailable

```lean
lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n)
```

- `ccont` · line 10157 · unverified · axioms unavailable

```lean
lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n)
```

- `bfull` · line 10164 · unverified · axioms unavailable

```lean
lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1)
```

- `cfull` · line 10175 · unverified · axioms unavailable

```lean
lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1)
```

- `bsum` · line 10189 · unverified · axioms unavailable

```lean
lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x)
```

- `csum` · line 10195 · unverified · axioms unavailable

```lean
lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v)
```

- `tail_est` · line 10204 · unverified · axioms unavailable

```lean
lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n
```

- `best` · line 10225 · unverified · axioms unavailable

```lean
lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `cest` · line 10245 · unverified · axioms unavailable

```lean
lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n
```

- `base_sign` · line 10253 · unverified · axioms unavailable

```lean
lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x)
```

- `cast_test` · line 10291 · unverified · axioms unavailable

```lean
lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k
```

- `Test.correct` · line 10309 · unverified · axioms unavailable

```lean
lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v
```

- `b_limit` · line 10341 · unverified · axioms unavailable

```lean
lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m))
```

- `c_limit` · line 10349 · unverified · axioms unavailable

```lean
lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m))
```

- `exp_stage` · line 10357 · unverified · axioms unavailable

```lean
lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k
```

- `base_stage` · line 10374 · unverified · axioms unavailable

```lean
lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m
```

- `nearby_rat` · line 10384 · unverified · axioms unavailable

```lean
lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u)
```

- `open_shift` · line 10397 · unverified · axioms unavailable

```lean
lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0
```

- `shift_stage` · line 10410 · unverified · axioms unavailable

```lean
lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0
```

- `arbitrary_precision` · line 10424 · unverified · axioms unavailable

```lean
theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε
```

- `cutQ_real` · line 10480 · unverified · axioms unavailable

```lean
lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i
```

- `from_residual` · line 10485 · unverified · axioms unavailable

```lean
lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h
```

- `grid_cross` · line 10504 · unverified · axioms unavailable

```lean
lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c
```

- `transfer_upper` · line 10509 · unverified · axioms unavailable

```lean
lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t
```

- `excludes` · line 10519 · unverified · axioms unavailable

```lean
lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3
```

- `perturb` · line 10546 · unverified · axioms unavailable

```lean
lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t
```

- `rational_bounds` · line 10560 · unverified · axioms unavailable

```lean
lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i
```

- `height_min` · line 10584 · unverified · axioms unavailable

```lean
lemma height_min {h : ℕ} (hh : 18*10^2047 < h+2) : 18*10^99 < h+2
```

- `enough` · line 10587 · unverified · axioms unavailable

```lean
lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^2047 < h+2) : lateTest (K^2) h
```

- `exact_certificate` · line 10612 · unverified · axioms unavailable

```lean
theorem exact_certificate : H3 ↔ NoCounter
```

- `low_cast` · line 10637 · unverified · axioms unavailable

```lean
lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2
```

- `high_cast` · line 10638 · unverified · axioms unavailable

```lean
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2
```

- `chord_cast` · line 10639 · unverified · axioms unavailable

```lean
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ)
```

- `square_between` · line 10644 · unverified · axioms unavailable

```lean
lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2
```

- `low_eq` · line 10654 · unverified · axioms unavailable

```lean
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n
```

- `high_gt` · line 10659 · unverified · axioms unavailable

```lean
lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ)
```

- `low_test` · line 10667 · unverified · axioms unavailable

```lean
lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2)
```

- `low_error` · line 10676 · unverified · axioms unavailable

```lean
lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105
```

- `replicate` · line 10684 · unverified · axioms unavailable

```lean
lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2
```

- `strict_chords` · line 10718 · unverified · axioms unavailable

```lean
theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ)
```

- `high_near` · line 10731 · unverified · axioms unavailable

```lean
lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10
```

- `anchored_gt` · line 10753 · unverified · axioms unavailable

```lean
lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ)
```

- `anchored_lt` · line 10758 · unverified · axioms unavailable

```lean
lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x
```

- `anchor_criterion` · line 10776 · unverified · axioms unavailable

```lean
theorem anchor_criterion : H3 ↔ Anchor
```

- `bounded_pairs` · line 10784 · unverified · axioms unavailable

```lean
lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N
```

- `no_minimum` · line 10814 · unverified · axioms unavailable

```lean
theorem no_minimum : H3 ↔ Improve
```

- `triples` · line 10872 · unverified · axioms unavailable

```lean
theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p
```

- `largeD` · line 10877 · unverified · axioms unavailable

```lean
lemma largeD : (100:ℝ) ≤ D
```

- `largeH` · line 10878 · unverified · axioms unavailable

```lean
lemma largeH : (100:ℝ)*D ≤ H
```

- `dpos` · line 10879 · unverified · axioms unavailable

```lean
lemma dpos : (0:ℝ) < D
```

- `hpos` · line 10880 · unverified · axioms unavailable

```lean
lemma hpos : (0:ℝ) < H
```

- `use_box` · line 10882 · unverified · axioms unavailable

```lean
lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100
```

- `approx` · line 10893 · unverified · axioms unavailable

```lean
lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51
```

- `z_bound` · line 10910 · unverified · axioms unavailable

```lean
lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3
```

- `integral` · line 10931 · unverified · axioms unavailable

```lean
lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0
```

- `exclude` · line 10960 · unverified · axioms unavailable

```lean
lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False
```

- `two_terms` · line 10972 · unverified · axioms unavailable

```lean
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1
```

- `spacing` · line 10996 · unverified · axioms unavailable

```lean
lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J
```

- `close_of_bad` · line 11016 · unverified · axioms unavailable

```lean
lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1)
```

- `distinct_heights` · line 11050 · unverified · axioms unavailable

```lean
theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^511 < modalHeight m
```

- `good` · line 11081 · unverified · axioms unavailable

```lean
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(32*(S:ℤ)) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < 32*S
```

- `bound` · line 11089 · unverified · axioms unavailable

```lean
lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 32
```

- `lower_bound` · line 11101 · unverified · axioms unavailable

```lean
lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.3 < (T:ℝ)*|K^2*d-z|
```

- `small` · line 11121 · unverified · axioms unavailable

```lean
lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105
```

- `separation` · line 11130 · unverified · axioms unavailable

```lean
theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^4096 < j
```

- `strict_short` · line 11141 · unverified · axioms unavailable

```lean
theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^4096) :
    K^2 < (chord i j : ℝ)
```

- `joint_return` · line 11170 · unverified · axioms unavailable

```lean
lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
```

- `joint_tiny` · line 11202 · unverified · axioms unavailable

```lean
lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ
```

- `steps` · line 11221 · unverified · axioms unavailable

```lean
lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r
```

- `forward` · line 11234 · unverified · axioms unavailable

```lean
lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1
```

- `joint_phase` · line 11248 · unverified · axioms unavailable

```lean
lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε
```

- `translate` · line 11301 · unverified · axioms unavailable

```lean
lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r
```

- `min_error` · line 11336 · unverified · axioms unavailable

```lean
lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1
```

- `letters` · line 11350 · unverified · axioms unavailable

```lean
lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L
```

- `local_recurrence` · line 11365 · unverified · axioms unavailable

```lean
lemma local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → x (K^2) L ≤ first L) :
    RepeatsThrough N
```

- `prefix_recurs` · line 11395 · unverified · axioms unavailable

```lean
theorem prefix_recurs {N : ℕ} (hN : N+2 < Wide.Lattice.limit) : RepeatsThrough N
```

- `of_formula` · line 11403 · unverified · axioms unavailable

```lean
theorem of_formula (h : H3) : Recurrent
```

- `affine` · line 11420 · unverified · axioms unavailable

```lean
lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b
```

- `near_top` · line 11449 · unverified · axioms unavailable

```lean
lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε
```

- `flat` · line 11458 · unverified · axioms unavailable

```lean
lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε
```

- `of_recurrent` · line 11477 · unverified · axioms unavailable

```lean
theorem of_recurrent (h : Recurrent) : H3
```

- `recurrence_criterion` · line 11511 · unverified · axioms unavailable

```lean
theorem recurrence_criterion : H3 ↔ Recurrent
```

- `twice_criterion` · line 11516 · unverified · axioms unavailable

```lean
theorem twice_criterion : H3 ↔ Twice
```

- `fixed` · line 11549 · unverified · axioms unavailable

```lean
lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a
```

- `whole` · line 11553 · unverified · axioms unavailable

```lean
lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n
```

- `neg` · line 11559 · unverified · axioms unavailable

```lean
lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b)
```

- `div` · line 11564 · unverified · axioms unavailable

```lean
lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n)
```

- `add` · line 11573 · unverified · axioms unavailable

```lean
lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d)
```

- `sub` · line 11585 · unverified · axioms unavailable

```lean
lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d)
```

- `mul` · line 11588 · unverified · axioms unavailable

```lean
lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d)
```

- `eval_grade` · line 11621 · unverified · axioms unavailable

```lean
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v
```

- `origin` · line 11661 · unverified · axioms unavailable

```lean
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T)
```

- `accurate_pair` · line 11671 · unverified · axioms unavailable

```lean
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R
```

- `base_bound` · line 11742 · unverified · axioms unavailable

```lean
lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a
```

- `assemble` · line 11744 · unverified · axioms unavailable

```lean
lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114)
```

- `inputs` · line 11766 · unverified · axioms unavailable

```lean
lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114)
```

- `sample_error` · line 11846 · unverified · axioms unavailable

```lean
lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a
```

- `pair_error` · line 11891 · unverified · axioms unavailable

```lean
lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a
```

- `State.near` · line 11933 · unverified · axioms unavailable

```lean
lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹
```

- `State.piece_bound` · line 11939 · unverified · axioms unavailable

```lean
lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1)
```

- `small_block` · line 11954 · unverified · axioms unavailable

```lean
lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1)
```

- `compare_block` · line 11981 · unverified · axioms unavailable

```lean
lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1)
```

- `cost` · line 12025 · unverified · axioms unavailable

```lean
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2
```

- `decay` · line 12028 · unverified · axioms unavailable

```lean
lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1)
```

- `compare` · line 12060 · unverified · axioms unavailable

```lean
lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2
```

- `state_of_small` · line 12092 · unverified · axioms unavailable

```lean
lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h
```

- `down_scaled` · line 12125 · unverified · axioms unavailable

```lean
lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105
```

- `up_scaled` · line 12134 · unverified · axioms unavailable

```lean
lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n
```

- `big` · line 12154 · unverified · axioms unavailable

```lean
lemma big : 10^7 < C
```

- `cpos` · line 12155 · unverified · axioms unavailable

```lean
lemma cpos : 0 < C
```

- `frac_pos` · line 12156 · unverified · axioms unavailable

```lean
lemma frac_pos (n : ℕ) : 0 < C/width n
```

- `small_frac` · line 12161 · unverified · axioms unavailable

```lean
lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n
```

- `down_eq` · line 12167 · unverified · axioms unavailable

```lean
lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1)
```

- `spread` · line 12177 · unverified · axioms unavailable

```lean
lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j
```

- `overlap` · line 12188 · unverified · axioms unavailable

```lean
lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j
```

- `common` · line 12219 · unverified · axioms unavailable

```lean
theorem common : ∃ c : ℝ, Common (K^2) c
```

- `violated` · line 12249 · unverified · axioms unavailable

```lean
lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j
```

- `up_eq` · line 12259 · unverified · axioms unavailable

```lean
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s
```

- `nonlocal` · line 12262 · unverified · axioms unavailable

```lean
lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i
```

- `directed` · line 12285 · unverified · axioms unavailable

```lean
lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j
```

- `backwards` · line 12308 · unverified · axioms unavailable

```lean
theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^4096) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j
```

- `near_height` · line 12325 · unverified · axioms unavailable

```lean
lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J
```

- `distant` · line 12340 · unverified · axioms unavailable

```lean
lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j
```

- `onset` · line 12366 · unverified · axioms unavailable

```lean
lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i
```

- `fraction_bound` · line 12383 · unverified · axioms unavailable

```lean
lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a)
```

- `small_error` · line 12399 · unverified · axioms unavailable

```lean
lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j)
```

- `denominator` · line 12425 · unverified · axioms unavailable

```lean
lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i
```

- `must_converge` · line 12433 · unverified · axioms unavailable

```lean
theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t
```

- `top_bot` · line 12462 · unverified · axioms unavailable

```lean
lemma top_bot {c : ℝ} (n : ℕ) : top c n - bot c n ≤ 3*C/(width n)^2
```

- `band` · line 12469 · unverified · axioms unavailable

```lean
lemma band {s c : ℝ} (hc : Common s c) {n : ℕ} (hn : 1 ≤ n) :
    downR s n ≤ top c n ∧ bot c n < up s n ∨ up s n ≤ 0
```

- `tight` · line 12481 · unverified · axioms unavailable

```lean
lemma tight : ∃ c : ℝ, cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧ Common (K^2) c
```

- `full_band` · line 12508 · unverified · axioms unavailable

```lean
lemma full_band {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    downR (K^2) n ≤ top c n ∧ bot c n < up (K^2) n
```

- `floors` · line 12516 · unverified · axioms unavailable

```lean
theorem floors {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    adjust (K^2) (bot c n) n ≤ modalHeight n ∧
    (modalHeight n:ℤ) ≤ adjust (K^2) (top c n) n
```

- `after_mode` · line 12550 · unverified · axioms unavailable

```lean
lemma after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
    0 ≤ signTest n h
```

- `criterion` · line 12559 · unverified · axioms unavailable

```lean
lemma criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Common (K^2) c) : H3 ↔ Safe (K^2) c
```

- `sandwich` · line 12600 · unverified · axioms unavailable

```lean
theorem sandwich :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+bot c n)-1⌋ ≤ (m:ℤ) ∧ (m:ℤ) ≤ ⌊√(K^2*n+q+top c n)-1⌋ ∧
        Local.Left n m ∧ Local.Right n m) ∧ (H3 ↔ Safe (K^2) c)
```

- `prefix_4096` · line 12627 · unverified · axioms unavailable

```lean
theorem prefix_4096 : Repeat.RepeatsThrough (10^2048)
```

- `joint` · line 12650 · unverified · axioms unavailable

```lean
lemma joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ, |d*α-a-v| < ε ∧ |(d:ℝ)^2*α-b-w| < ε
```

- `hit` · line 12675 · unverified · axioms unavailable

```lean
lemma hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ,
      |2*L*d*α-a+21*δ/16| < δ/1024 ∧ |(d:ℝ)^2*α-b-6*δ/16| < δ/1024
```

- `trip` · line 12702 · unverified · axioms unavailable

```lean
lemma trip {L d : ℕ} {a b i j k : ℤ}
    (hi : (first (L+1*d):ℤ) = offset L a b 1+i)
    (hj : (first (L+2*d):ℤ) = offset L a b 2+j)
    (hk : (first (L+3*d):ℤ) = offset L a b 3+k) :
    third L d = k-3*j+3*i
```

- `rem_eq` · line 12711 · unverified · axioms unavailable

```lean
lemma rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
    x s (L+k*d) - offset L a b k =
      (x s L-first L) + k*(2*L*d*(1/s)-a) + (k:ℝ)^2*((d:ℝ)^2*(1/s)-b)
```

- `ceil_correct` · line 12718 · unverified · axioms unavailable

```lean
lemma ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
    (hl : x s (L+k*d) - ε ≤ first (L+k*d)) (hu : (first (L+k*d):ℝ) < x s (L+k*d) + 1)
    (he : (z:ℝ)-1+ε < x s (L+k*d)-offset L a b k ∧
      x s (L+k*d)-offset L a b k ≤ z) :
    (first (L+k*d):ℤ) = offset L a b k + z
```

- `jump` · line 12732 · unverified · axioms unavailable

```lean
lemma jump {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ third L d = 4
```

- `echo` · line 12755 · unverified · axioms unavailable

```lean
lemma echo {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ (∃ z : ℤ, (d:ℝ)*(1/K^2) = z) ∧ third L d = 1
```

- `limit_four` · line 12797 · unverified · axioms unavailable

```lean
lemma limit_four {L d : ℕ} (hl : 3 ≤ L)
    (h : ∀ j : ℕ, L ≤ j → j ≤ L+3*d → x (K^2) j ≤ first j) :
    third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/K^2) = z) → third L d = 0)
```

- `progression_criterion` · line 12826 · unverified · axioms unavailable

```lean
theorem progression_criterion : H3 ↔ Regular (K^2)
```

- `irrational_criterion` · line 12839 · unverified · axioms unavailable

```lean
theorem irrational_criterion (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → third L d ≤ 3
```

- `first_pos` · line 12860 · unverified · axioms unavailable

```lean
lemma first_pos {J : ℕ} (h : 3 ≤ J) : 2 ≤ first J
```

- `win_mode` · line 12864 · unverified · axioms unavailable

```lean
lemma win_mode {J : ℕ} (h : 3 ≤ J) :
    J ≤ modalHeight (first J)+1 ∧ modalHeight (first J-1)+2 ≤ J
```

- `ends` · line 12890 · unverified · axioms unavailable

```lean
lemma ends {s : ℝ} (hs : 0 < s) {J : ℕ} (h : 3 ≤ J) :
    s*r s J ≤ downR s (first J) ∧ up s (first J-1) ≤ s*(r s J+1)
```

- `forward_order` · line 12910 · unverified · axioms unavailable

```lean
lemma forward_order {L J : ℕ} (hl : 3 ≤ L) (hj : 3 ≤ J) (he : r (K^2) J+1 ≤ r (K^2) L) :
    10^2048 ≤ L ∧ L+Dual.D < J
```

- `lengths` · line 12949 · unverified · axioms unavailable

```lean
lemma lengths {J : ℕ} (h : 3 ≤ J) :
    (J:ℝ)^2 ≤ width (first J)*K^2 ∧ width (first J)*K^2 ≤ (J:ℝ)^2+10
```

- `right_positive` · line 12959 · unverified · axioms unavailable

```lean
lemma right_positive {J : ℕ} (h : 3 ≤ J) : 0 < r (K^2) J + 1
```

- `left_small` · line 12963 · unverified · axioms unavailable

```lean
lemma left_small {J : ℕ} (h : 3 ≤ J) : (J:ℝ)^2*r (K^2) J < 0.105
```

- `transport` · line 12973 · unverified · axioms unavailable

```lean
lemma transport {J L : ℕ} (h : 3 ≤ L) (hj : L ≤ J) {c : ℝ} (hc : Common (K^2) c) :
    (J:ℝ)^2*r (K^2) J ≤ c+eps L ∧ c-eps L ≤ (J:ℝ)^2*(r (K^2) J + 1)
```

- `convex` · line 13031 · unverified · axioms unavailable

```lean
lemma convex {A B D x y z c e : ℝ} (ha : 0 < A) (hb : A < B) (hd : B < D)
    (hx : c-e ≤ A*x) (hy : B*y ≤ c+e) (hz : c-e ≤ D*z)
    (he : (D-A)*y = (D-B)*x+(B-A)*z) :
    (c-e)*((B-A)*(D-B)) ≤ 2*e*(A*D)
```

- `huge_pos` · line 13047 · unverified · axioms unavailable

```lean
lemma huge_pos : 0 < huge
```

- `strong` · line 13049 · unverified · axioms unavailable

```lean
lemma strong {L d : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) :
    eps L < 0.01 ∧ 18*eps L*(L+d)^2 < 0.07*d^2
```

- `curved` · line 13067 · unverified · axioms unavailable

```lean
lemma curved {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ (L+d)^2*x) (hy : (L+2*d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+3*d)^2*z) :
    d*(4*y-3*x-z) - 2*(L+d)*(z-2*y+x) ≠ 0
```

- `integer_area` · line 13101 · unverified · axioms unavailable

```lean
lemma integer_area (s : ℝ) (L d : ℕ) :
    let a
```

- `identity` · line 13114 · unverified · axioms unavailable

```lean
lemma identity (s : ℝ) (L d : ℕ) :
    (third L d : ℝ) = r s L - 3*r s (L+d)+3*r s (L+2*d)-r s (L+3*d)
```

- `small_area` · line 13120 · unverified · axioms unavailable

```lean
lemma small_area {L d u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hd' : 32*d ≤ L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < 1
```

- `size` · line 13143 · unverified · axioms unavailable

```lean
lemma size {L d : ℕ} (h : 10^2048 ≤ L) (ht : L+Dual.D < L+3*d) :
    huge ≤ (L:ℝ) ∧ huge ≤ (d:ℝ)
```

- `ordered` · line 13163 · unverified · axioms unavailable

```lean
lemma ordered {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L d : ℕ} (hl : 3 ≤ L) (h : 4 ≤ third L d) :
    r (K^2) (L+3*d)+1 < r (K^2) L ∧
    3*(r (K^2) (L+d)+1)+(r (K^2) (L+3*d)+1) ≤ r (K^2) L+3*r (K^2) (L+2*d)
```

- `moderate` · line 13175 · unverified · axioms unavailable

```lean
theorem moderate (L d : ℕ) (hl : 3 ≤ L) (hd : 32*d ≤ L^2) :
    third L d ≤ 3
```

- `far_criterion` · line 13203 · unverified · axioms unavailable

```lean
theorem far_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 10^2048 ≤ L → L^2 < 32*d → third L d ≤ 3
```

- `area0` · line 13227 · unverified · axioms unavailable

```lean
lemma area0 (s : ℝ) (L d : ℕ) :
    let a
```

- `area0_bound` · line 13240 · unverified · axioms unavailable

```lean
lemma area0_bound {L d a b c : ℝ}
    (hl : 0 ≤ L) (hd : huge ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : (L+d)^2*(a+3*c) < 0.42) (hv : (L+d)^2*b < 0.105) :
    |d*(4*b-3*a-c) - 2*L*(c-2*b+a)| < 1
```

- `first_lower` · line 13263 · unverified · axioms unavailable

```lean
lemma first_lower {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) : 0.08 < ((L:ℝ)^2+10)*(r (K^2) L+1)
```

- `curved0` · line 13272 · unverified · axioms unavailable

```lean
lemma curved0 {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ L^2*x) (hy : (L+d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+2*d)^2*z) :
    d*(4*y-3*x-z) - 2*L*(z-2*y+x) ≠ 0
```

- `large_first` · line 13306 · unverified · axioms unavailable

```lean
lemma large_first {L d a : ℝ} (h : (10^128)^16 ≤ L+d) (hl : 0 ≤ L) (_ha : 0 < a)
    (h₁ : 0.08 < (L^2+10)*a) (h₂ : (L+d)^2*a < 0.42) : huge ≤ L
```

- `lower` · line 13316 · unverified · axioms unavailable

```lean
theorem lower (L d : ℕ) (hl : 3 ≤ L) : -3 ≤ third L d
```

- `upper` · line 13370 · unverified · axioms unavailable

```lean
theorem upper (L d : ℕ) (hl : 3 ≤ L) : third L d ≤ 4
```

- `width_bound` · line 13403 · unverified · axioms unavailable

```lean
lemma width_bound {J : ℕ} (h : 3 ≤ J) :
    |(first J:ℝ) - 1/K^2 * (J:ℝ)^2| ≤ 3
```

- `aligned_iff` · line 13419 · unverified · axioms unavailable

```lean
lemma aligned_iff {d : ℕ} :
    Aligned d ↔ ∃ z : ℤ, (d:ℝ)*(1/K^2) = z
```

- `integer_obstruction` · line 13452 · unverified · axioms unavailable

```lean
theorem integer_obstruction : H3 ↔ Avoid
```

- `integral_multiple` · line 13489 · unverified · axioms unavailable

```lean
lemma integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
    let a
```

- `multiple_bound` · line 13505 · unverified · axioms unavailable

```lean
lemma multiple_bound {L d g u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g) (hd' : 32*d ≤ g*L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < g
```

- `common_step` · line 13530 · unverified · axioms unavailable

```lean
theorem common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L) (hd : 32*d ≤ g*L^2) :
    third L d ≤ 3
```

- `cubic` · line 13562 · unverified · axioms unavailable

```lean
theorem cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32*t ≤ L^2) : third L (t*L) ≤ 3
```

- `jump_multiple` · line 13580 · unverified · axioms unavailable

```lean
lemma jump_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ third L (t*L) = 4
```

- `echo_multiple` · line 13620 · unverified · axioms unavailable

```lean
lemma echo_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ (∃ z : ℤ, (↑(t*L:ℕ):ℝ)*(1/K^2) = z) ∧ third L (t*L) = 1
```

- `last_test` · line 13655 · unverified · axioms unavailable

```lean
theorem last_test : H3 ↔ Multiples
```

- `continuous_shift` · line 13691 · unverified · axioms unavailable

```lean
lemma continuous_shift {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    ContinuousAt shiftQ u
```

- `hit` · line 13704 · unverified · axioms unavailable

```lean
lemma hit {u y : ℝ} {h n : ℕ} (hy : 0 < y) (hy' : y < 1)
    (he : (((h:ℝ)+2)^2-shiftQ u)/u = n+y/((h:ℝ)+2)^2) : grid u h = y
```

- `interval` · line 13727 · unverified · axioms unavailable

```lean
theorem interval {a b y : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ 3)
    (hy : 0 < y) (hy' : y < 1) :
    ∀ᶠ h : ℕ in atTop, ∃ u ∈ Set.Icc a b, grid u h = y
```

- `nearby` · line 13767 · unverified · axioms unavailable

```lean
theorem nearby {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∃ u : ℝ, K^2 < u ∧ u < K^2+ε ∧ grid u h < Threshold.cutoff (-2)
```
