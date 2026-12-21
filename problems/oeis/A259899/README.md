# oeis-a259899

A259899: a(n) is the minimal position at which the maximal value of row n appears in row n of triangle A080936.

[Left to Solve](https://lefttosolve.com/p/oeis-a259899) · [OEIS A259899](https://oeis.org/A259899)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T09:12:19Z
- Time spent · 119 min
- Outcome · released (gap)

**Approach.** Prove monotone adjacent column comparisons by unfolding Dyck paths. Use reflection and a uniform binomial expansion to force the rounded prediction with s = K², q = shiftQ s and r = −1. Use certified modular intervals on the initial range and reduce all remaining possible premature switches to a continued fraction test.

**Where it broke.** HeightSwitch.Records.convergent_criterion still requires Check (K^2) m j for all record convergent denominators m > 10^198 and eligible j. For X = (h+2)^2, x = (X−q)/s and n = ⌈x⌉−1, there is no proof that X(x−n) exceeds cutoff(−2) for every h+2 > 18·10^99 or that the previous row passes lateTest in the narrow transition interval. The congruence fixes one residue class for X per record but does not rule out a square.

**Salvage.** `HeightSwitch.left`, `HeightSwitch.right`, `HeightSwitch.step`, `HeightSwitch.terminal`, `HeightSwitch.diagonal`, `HeightSwitch.terminal_pos`, `HeightSwitch.cross`, `HeightSwitch.compare_space`, `HeightSwitch.compare_time`, `HeightSwitch.W_zero`, `HeightSwitch.W_out`, `HeightSwitch.W_init`, `HeightSwitch.W_step`, `HeightSwitch.J_first`, `HeightSwitch.C_zero`, `HeightSwitch.C_step`, `HeightSwitch.J_second`, `HeightSwitch.E_swap`, `HeightSwitch.unfold_walk`, `HeightSwitch.W_return`, `HeightSwitch.mem_P`, `HeightSwitch.trim`, `HeightSwitch.P_step`, `HeightSwitch.P_card`, `HeightSwitch.count_E`, `HeightSwitch.count_pos`, `HeightSwitch.middle_pos`, `HeightSwitch.chain_ratio`, `HeightSwitch.compare_next`, `HeightSwitch.compare_rows`, `HeightSwitch.higher_later`, `HeightSwitch.compare_columns`, `HeightSwitch.mode_spec`, `HeightSwitch.mode_strict`, `HeightSwitch.mode_mono`, `HeightSwitch.peak`, `HeightSwitch.win_iff`, `HeightSwitch.mode_of_switches`, `HeightSwitch.boundary_le`, `HeightSwitch.floor_boundary`, `HeightSwitch.boundary_above`, `HeightSwitch.boundary_incr`, `HeightSwitch.formula_of_switches`, `HeightSwitch.switches_of_formula`, `HeightSwitch.floor_criterion`, `HeightSwitch.sufficient`, `HeightSwitch.term_sum`, `HeightSwitch.term_deriv`, `HeightSwitch.G_deriv`, `HeightSwitch.theta_int`, `HeightSwitch.inversion`, `HeightSwitch.density_eq`, `HeightSwitch.G_sq`, `HeightSwitch.G_inv`, `HeightSwitch.inversion_one`, `HeightSwitch.density_dual`, `HeightSwitch.G_positive`, `HeightSwitch.G_grows`, `HeightSwitch.density_deriv`, `HeightSwitch.weighted_deriv`, `HeightSwitch.tail_negative`, `HeightSwitch.right_tail`, `HeightSwitch.dual_tail`, `HeightSwitch.left_tail`, `HeightSwitch.scale_exists`, `HeightSwitch.major_start`, `HeightSwitch.major_step`, `HeightSwitch.major_bound`, `HeightSwitch.summand_major`, `HeightSwitch.curvature_neg`, `HeightSwitch.density_second`, `HeightSwitch.slope_strict`, `HeightSwitch.scale_range`, `HeightSwitch.scale_unique`, `HeightSwitch.bin_vanish`, `HeightSwitch.bin_reflect`, `HeightSwitch.bin_pascal`, `HeightSwitch.per_sum`, `HeightSwitch.per_step`, `HeightSwitch.per_symm`, `HeightSwitch.per_shift`, `HeightSwitch.per_init`, `HeightSwitch.images`, `HeightSwitch.B_symm`, `HeightSwitch.paired`, `HeightSwitch.reflection`, `HeightSwitch.telescope_down`, `HeightSwitch.telescope_up`, `HeightSwitch.triangle`, `HeightSwitch.compare_sum`, `HeightSwitch.bin_raise`, `HeightSwitch.bin_raise'`, `HeightSwitch.delta_step`, `HeightSwitch.delta_one`, `HeightSwitch.delta_two`, `HeightSwitch.delta_three`, `HeightSwitch.delta_four`, `HeightSwitch.delta_diff`, `HeightSwitch.fourth`, `HeightSwitch.compare_weighted`, `HeightSwitch.width_pos`, `HeightSwitch.B_nonneg`, `HeightSwitch.B_pos`, `HeightSwitch.ratio_nonneg`, `HeightSwitch.ratio_zero`, `HeightSwitch.B_next`, `HeightSwitch.ratio_step`, `HeightSwitch.loss_step`, `HeightSwitch.ratio_exp`, `HeightSwitch.step_upper`, `HeightSwitch.step_lower`, `HeightSwitch.ratio_upper`, `HeightSwitch.fifth`, `HeightSwitch.ratio_lower`, `HeightSwitch.exp_upper`, `HeightSwitch.loss_bounds`, `HeightSwitch.bin_error_hi`, `HeightSwitch.bin_error_lo`, `HeightSwitch.bin_error`, `HeightSwitch.kernel_eq`, `HeightSwitch.pol_bound`, `HeightSwitch.ratio_le`, `HeightSwitch.ratio_scaled`, `HeightSwitch.kernel_bound`, `HeightSwitch.quad_der`, `HeightSwitch.lead_der1`, `HeightSwitch.lead_der2`, `HeightSwitch.lead_der3`, `HeightSwitch.lead_der4`, `HeightSwitch.corr_der1`, `HeightSwitch.corr_der2`, `HeightSwitch.lead_bounds`, `HeightSwitch.corr_bounds`, `HeightSwitch.center_bound`, `HeightSwitch.cubic_der`, `HeightSwitch.taylor_lead`, `HeightSwitch.linear_der`, `HeightSwitch.taylor_corr`, `HeightSwitch.kernel_taylor`, `HeightSwitch.avg_eq`, `HeightSwitch.avg_bound`, `HeightSwitch.Window.square`, `HeightSwitch.radius_ge`, `HeightSwitch.center_range`, `HeightSwitch.arg_range`, `HeightSwitch.geom_bounds`, `HeightSwitch.deviation`, `HeightSwitch.kernel_window`, `HeightSwitch.pair_estimate`, `HeightSwitch.offset_ge`, `HeightSwitch.offset_cast`, `HeightSwitch.block_sum`, `HeightSwitch.block_avg`, `HeightSwitch.sum_first`, `HeightSwitch.sum_square`, `HeightSwitch.moment`, `HeightSwitch.sum_local`, `HeightSwitch.block_estimate`, `HeightSwitch.error_pos`, `HeightSwitch.cost_sum`, `HeightSwitch.bias_sum`, `HeightSwitch.slope_sum`, `HeightSwitch.base_sum`, `HeightSwitch.model_sum`, `HeightSwitch.scale_bounds`, `HeightSwitch.scale_curv`, `HeightSwitch.shift_formula`, `HeightSwitch.comparison_expansion`, `HeightSwitch.comparison_sign`, `HeightSwitch.outside_error`, `HeightSwitch.exp_eight`, `HeightSwitch.exp_large`, `HeightSwitch.two_bound`, `HeightSwitch.tail_power`, `HeightSwitch.three_tail`, `HeightSwitch.base_general`, `HeightSwitch.base_small`, `HeightSwitch.scale_refined`, `HeightSwitch.test_eq`, `HeightSwitch.poly_bound`, `HeightSwitch.test_bounds`, `HeightSwitch.test_tail`, `HeightSwitch.shift_range`, `HeightSwitch.boundary_window`, `HeightSwitch.near_iff`, `HeightSwitch.reduction`, `HeightSwitch.from_close`, `HeightSwitch.wave_positive`, `HeightSwitch.wave_zero`, `HeightSwitch.wave_end`, `HeightSwitch.rate_pos`, `HeightSwitch.rate_lt`, `HeightSwitch.wave_step`, `HeightSwitch.W_reach`, `HeightSwitch.W_upper`, `HeightSwitch.W_lower`, `HeightSwitch.W_return_upper`, `HeightSwitch.W_growth`, `HeightSwitch.eventually_win`, `HeightSwitch.mode_unbounded`, `HeightSwitch.stable_sign`, `HeightSwitch.wide_boundary`, `HeightSwitch.straddle`, `HeightSwitch.stable_comparisons`, `HeightSwitch.mode_straddles`, `HeightSwitch.eventual_floor_bounds`, `HeightSwitch.formula_cross`, `HeightSwitch.mode_cross`, `HeightSwitch.formula_dist`, `HeightSwitch.forced_r`, `HeightSwitch.circle_return`, `HeightSwitch.square_return`, `HeightSwitch.tiny_square`, `HeightSwitch.square_grid`, `HeightSwitch.signed_grid`, `HeightSwitch.irrational_squares`, `HeightSwitch.gap_hits`, `HeightSwitch.forced_q`, `HeightSwitch.exact_criterion`, `HeightSwitch.loss2_step`, `HeightSwitch.log_step2`, `HeightSwitch.seventh`, `HeightSwitch.ratio_sandwich`, `HeightSwitch.loss2_cast`, `HeightSwitch.exp_small_limit`, `HeightSwitch.exp_ratio_limit`, `HeightSwitch.bin_second`, `HeightSwitch.kernel_second`, `HeightSwitch.remainder_point`, `HeightSwitch.fourth_remainder`, `HeightSwitch.second_remainder`, `HeightSwitch.tendsto_mid`, `HeightSwitch.point_limit`, `HeightSwitch.tilt_square_limit`, `HeightSwitch.tendsto_zero_sq`, `HeightSwitch.tilt_limit`, `HeightSwitch.drift_limit`, `HeightSwitch.offset_limit`, `HeightSwitch.extra_limit`, `HeightSwitch.pair_limit`, `HeightSwitch.block_limit`, `HeightSwitch.second_expansion`, `HeightSwitch.exp_eight_up`, `HeightSwitch.two_lower`, `HeightSwitch.base_tail`, `HeightSwitch.sharp_scale`, `HeightSwitch.sharp_tests`, `HeightSwitch.sharp_shift`, `HeightSwitch.coeff_plain`, `HeightSwitch.abs_monomial`, `HeightSwitch.plain_bound`, `HeightSwitch.block_plain`, `HeightSwitch.shifted_bound`, `HeightSwitch.eval_block_0`, `HeightSwitch.bound_block_0`, `HeightSwitch.eval_block_1`, `HeightSwitch.bound_block_1`, `HeightSwitch.eval_block_2`, `HeightSwitch.bound_block_2`, `HeightSwitch.correction_tail`, `HeightSwitch.tail_actual`, `HeightSwitch.correction_neg`, `HeightSwitch.tau_pos`, `HeightSwitch.focus_rows`, `HeightSwitch.width_top`, `HeightSwitch.focus_mem`, `HeightSwitch.focus_zero`, `HeightSwitch.focus_limit`, `HeightSwitch.normalized_sign`, `HeightSwitch.close_estimate`, `HeightSwitch.near_close`, `HeightSwitch.timely`, `HeightSwitch.grid_facts`, `HeightSwitch.previous_estimate`, `HeightSwitch.rational_spacing`, `HeightSwitch.rational_grid`, `HeightSwitch.required_grid_gap`, `HeightSwitch.eventual_switches`, `HeightSwitch.all_large_columns`, `HeightSwitch.eventually_unimodal`, `HeightSwitch.between_rows`, `HeightSwitch.guess_step`, `HeightSwitch.guess_mono`, `HeightSwitch.exceptions`, `HeightSwitch.density_one`, `HeightSwitch.fastB_cast`, `HeightSwitch.double_diff`, `HeightSwitch.unit_cast`, `HeightSwitch.fastSum_eq`, `HeightSwitch.strip_eq`, `HeightSwitch.sign_exact`, `HeightSwitch.exp_interval`, `HeightSwitch.exp_close_bounds`, `HeightSwitch.four_tail`, `HeightSwitch.rel_exp`, `HeightSwitch.base_tail3`, `HeightSwitch.precise_scale`, `HeightSwitch.tight_tests`, `HeightSwitch.test_tail3`, `HeightSwitch.precise_shift`, `HeightSwitch.segment_spec`, `HeightSwitch.checked_row`, `HeightSwitch.quartic_pos`, `HeightSwitch.descending_tail`, `HeightSwitch.win_of_check`, `HeightSwitch.tail_agrees`, `HeightSwitch.first_segment`, `HeightSwitch.second_segment`, `HeightSwitch.verified_prefix`, `HeightSwitch.prefix_comparison`, `HeightSwitch.prefix_formula`, `HeightSwitch.Bounds.S_pos`, `HeightSwitch.Bounds.Fits.whole`, `HeightSwitch.Bounds.Fits.add`, `HeightSwitch.Bounds.Fits.neg`, `HeightSwitch.Bounds.Fits.sub`, `HeightSwitch.Bounds.down_le`, `HeightSwitch.Bounds.le_up`, `HeightSwitch.Bounds.Fits.div`, `HeightSwitch.Bounds.mul_corners`, `HeightSwitch.Bounds.Fits.mul`, `HeightSwitch.Bounds.compute_fits`, `HeightSwitch.Bounds.valid_three`, `HeightSwitch.Bounds.bounds_three`, `HeightSwitch.Bounds.scale_fits`, `HeightSwitch.Bounds.x_fits`, `HeightSwitch.Bounds.w_fits`, `HeightSwitch.Bounds.rem_fits`, `HeightSwitch.Bounds.err_fits`, `HeightSwitch.Bounds.mult_fits`, `HeightSwitch.Bounds.valid.safe_at`, `HeightSwitch.Bounds.box_approx`, `HeightSwitch.jet_bound`, `HeightSwitch.exp_jet`, `HeightSwitch.cosh_jet`, `HeightSwitch.sinh_jet`, `HeightSwitch.expo_split`, `HeightSwitch.quart_split`, `HeightSwitch.mean_exp`, `HeightSwitch.cosh_expand`, `HeightSwitch.sinh_expand`, `HeightSwitch.exp_expand`, `HeightSwitch.inside_expand`, `HeightSwitch.outer_expand`, `HeightSwitch.localX_eq`, `HeightSwitch.sample_pair`, `HeightSwitch.small_log`, `HeightSwitch.seventh_tight`, `HeightSwitch.ratio_refined`, `HeightSwitch.ratio_pair`, `HeightSwitch.Sharp.arg`, `HeightSwitch.quart_nonneg`, `HeightSwitch.ratio_weight`, `HeightSwitch.real_pair_sandwich`, `HeightSwitch.fit_sandwich`, `HeightSwitch.scaled_sample`, `HeightSwitch.paired_box`, `HeightSwitch.piece_fits`, `HeightSwitch.measured_eq`, `HeightSwitch.head_fits`, `HeightSwitch.Sharp.weight`, `HeightSwitch.sharp_kernel_window`, `HeightSwitch.sharp_pair_estimate`, `HeightSwitch.sharp_block_estimate`, `HeightSwitch.sharpCost_eq`, `HeightSwitch.sharp_tail`, `HeightSwitch.measured_tail`, `HeightSwitch.measured_sum`, `HeightSwitch.effective_tail`, `HeightSwitch.slope_term_bound`, `HeightSwitch.slope_scale_bound`, `HeightSwitch.fit_bounds`, `HeightSwitch.adjustment_bounds`, `HeightSwitch.switch_estimates`, `HeightSwitch.sign_arithmetic`, `HeightSwitch.observed_sign`, `HeightSwitch.switch_signs`, `HeightSwitch.all_timely`, `HeightSwitch.extra_certificate`, `HeightSwitch.two_before`, `HeightSwitch.column_bounds`, `HeightSwitch.unimodal`, `HeightSwitch.all_rows`, `HeightSwitch.rational_repeat`, `HeightSwitch.exact_residual`, `HeightSwitch.forced_prediction`, `HeightSwitch.law_iff_switches`, `HeightSwitch.before_boundary`, `HeightSwitch.late_iff`, `HeightSwitch.late_bounds`, `HeightSwitch.law_iff_late`, `HeightSwitch.effective_reduction`, `HeightSwitch.of_grid_bound`, `HeightSwitch.Lattice.powers_ok`, `HeightSwitch.Lattice.series_ok`, `HeightSwitch.Lattice.series_accuracy`, `HeightSwitch.Lattice.ev_ok`, `HeightSwitch.Lattice.ev_power`, `HeightSwitch.Lattice.baseB_ok`, `HeightSwitch.Lattice.testB_ok`, `HeightSwitch.Lattice.first_ok`, `HeightSwitch.Lattice.sign_cert`, `HeightSwitch.Lattice.far_terms`, `HeightSwitch.Lattice.far_fit`, `HeightSwitch.Lattice.base_eval`, `HeightSwitch.Lattice.test_eval`, `HeightSwitch.Lattice.neg_of_cert`, `HeightSwitch.Lattice.pos_of_cert`, `HeightSwitch.Lattice.val_ok`, `HeightSwitch.Lattice.val_s`, `HeightSwitch.Lattice.val_q`, `HeightSwitch.Lattice.fine_bounds`, `HeightSwitch.Lattice.clearRun_spec`, `HeightSwitch.Lattice.excluded`, `HeightSwitch.Lattice.band_impossible`, `HeightSwitch.Lattice.mul_interval`, `HeightSwitch.Lattice.threat_impossible`, `HeightSwitch.Lattice.scan_safe`, `HeightSwitch.Lattice.threat_of_small`, `HeightSwitch.Lattice.grid_prefix`, `HeightSwitch.Lattice.known_prefix`, `HeightSwitch.Lattice.long_prefix`, `HeightSwitch.Lattice.covered`, `HeightSwitch.Lattice.certified_200`, `HeightSwitch.Lattice.unbounded_test`, `HeightSwitch.Threshold.tail13`, `HeightSwitch.Threshold.measured13`, `HeightSwitch.Threshold.effective13`, `HeightSwitch.Threshold.audit_ok`, `HeightSwitch.Threshold.tested_ok`, `HeightSwitch.Threshold.sumB_ok`, `HeightSwitch.Threshold.fine_power`, `HeightSwitch.Threshold.precise_piece`, `HeightSwitch.Threshold.double_eq`, `HeightSwitch.Threshold.total_fit`, `HeightSwitch.Threshold.slope_fit`, `HeightSwitch.Threshold.close_input`, `HeightSwitch.Threshold.cutoff_fit`, `HeightSwitch.Threshold.threshold_fit`, `HeightSwitch.Threshold.sign_cut`, `HeightSwitch.Threshold.edge_bounds`, `HeightSwitch.Threshold.sharp_late`, `HeightSwitch.Threshold.with_cutoff`, `HeightSwitch.Threshold.width_cutoff`, `HeightSwitch.Threshold.tight_cert`, `HeightSwitch.Threshold.exact_test`, `HeightSwitch.Threshold.sufficient_gap`, `HeightSwitch.Isolation.residual_small`, `HeightSwitch.Isolation.triangle`, `HeightSwitch.Isolation.rational_cert`, `HeightSwitch.Isolation.rational_est`, `HeightSwitch.Isolation.separated`, `HeightSwitch.Isolation.isolated`, `HeightSwitch.Isolation.irr_sep`, `HeightSwitch.Isolation.sparse_all`, `HeightSwitch.Isolation.miss_position`, `HeightSwitch.Isolation.sort_three`, `HeightSwitch.Isolation.sparse_card`, `HeightSwitch.Isolation.sparse_misses`, `HeightSwitch.Isolation.sparse_estimate`, `HeightSwitch.Isolation.uniform_exceptions`, `HeightSwitch.Isolation.negligible`, `HeightSwitch.Records.record_exists`, `HeightSwitch.Records.class_forced`, `HeightSwitch.Records.record_coprime`, `HeightSwitch.Records.unique_class`, `HeightSwitch.Records.check_star`, `HeightSwitch.Records.star_est`, `HeightSwitch.Records.record_large`, `HeightSwitch.Records.candidate_exists`, `HeightSwitch.Records.record_criterion`, `HeightSwitch.Records.record_opposite`, `HeightSwitch.Records.records_double`, `HeightSwitch.Records.determinant_ne`, `HeightSwitch.Records.candidate_span`, `HeightSwitch.Records.candidate_unique`, `HeightSwitch.Records.later_record`, `HeightSwitch.Records.finite_step`, `HeightSwitch.Records.sparse_criterion`, `HeightSwitch.Records.rootClass_spec`, `HeightSwitch.Records.candidate_mod`, `HeightSwitch.Records.candidate_index`, `HeightSwitch.Records.final_criterion`, `HeightSwitch.Records.by_records`, `HeightSwitch.Records.first_best`, `HeightSwitch.Records.best_step`, `HeightSwitch.Records.best_convergent`, `HeightSwitch.Records.record_convergent`, `HeightSwitch.Records.convergent_criterion`, `HeightSwitch.Records.sufficient_nonsquare`, `HeightSwitch.empirical_shift_fails`, `HeightSwitch.empirical_example`, `HeightSwitch.law_through_200`, `HeightSwitch.law_iff_test`

**Closeness (self-estimate).** 55/100

**Recorded Lean result.** The unfinished OMA.solution is rejected with lint: forbidden: 'sorry'. The checked reduction leaves a universal arithmetic goal. A sufficient hypothesis is ∀ h : ℕ, 18*10^99 < h+2 → HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K^2) h.

**Dead-end summary.**

DEAD END: The proposed constants q = 3.6 and r = −1 predict 861 at n = 277257. The actual mode is 860. The existential formula is still undecided.

The positive maximizer K exists and is unique. Put s = K², q = shiftQ s, and f(n) = ⌊√(sn+q)−1⌋. Numerically s ≈ 2.679969859528661319 and q ≈ 3.593414764068983412. The coefficients in shiftQ come from the first correction to the adjacent-height comparison. Any exact law must have r = −1 and must give the same predictions as f, even if s is rational.

The following results are proved in salvage.lean in namespace HeightSwitch.

* scale_unique, forced_r and forced_prediction establish the reduction to f.
* unimodal and all_rows prove unimodality and f(n) ≤ modalHeight n ≤ f(n+1) for every positive n.
* law_through_200 gives the existential statement through row 10^200. Lattice.certified_200 proves modalHeight n = f(n) for all 1 ≤ n ≤ 10^200. The proof bounds s and q by rational intervals and rules out small positive residuals using modular inverses and integer square roots.
* empirical_example verifies the two values at n = 277257. empirical_shift_fails rules out q = 3.6 for every r. At n = 277257, sn+q < 862² < sn+3.6 for the corrected q.
* Isolation.negligible bounds the number of discrepancies up to N by o(√N).
* law_iff_test, Threshold.exact_test and Records.convergent_criterion give necessary and sufficient conditions for the full existential formula.

For L = h+2 > 18·10^99 put X = L², x = (X−q)/s and n = ⌈x⌉−1. The question is whether column h+1 can already win strictly at row n. Write g = X(x−n). The exact criterion requires g > cutoff(−2) and, if g < cutoff(2), the adjacent count comparison favoring h weakly at n. The two cutoffs differ by 4·10^(−160) and are both between 0.10471295192345 and 0.10471295192346.

A possible failure requires a convergent p/m of α = 1/s with m > 10^198, m ≤ 3X, |mα−p| ≤ 1/(3X+1) and pX ≡ ⌊mq/s+2/3⌋ modulo m. The numerator is invertible modulo m. This leaves one residue class for X per relevant denominator. If M is a later record denominator, 3X+1 < m+M. The unresolved step is to control the square values in these classes for all such convergents. Sparsity of exceptions does not exclude a single early switch. Neither the finite verification nor the numerical continued fractions establish the required uniform bound.

**Logged details.**

- 2026-12-13T09:12:19Z · released · 119m

**Lean files.** [`CF.lean`](lean/unverified/CF.lean), [`CheckAll.lean`](lean/unverified/CheckAll.lean), [`Emp.lean`](lean/unverified/Emp.lean), [`Example.lean`](lean/unverified/Example.lean), [`Full.lean`](lean/Full.lean), [`Partial.lean`](lean/unverified/Partial.lean), [`Rd.lean`](lean/unverified/Rd.lean), [`Test.lean`](lean/Test.lean), [`TestBase.lean`](lean/TestBase.lean), [`coretest.lean`](lean/coretest.lean), [`defs.lean`](lean/defs.lean), [`probe2.lean`](lean/unverified/probe2.lean), [`probes.lean`](lean/unverified/probes.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`CF.lean`](lean/unverified/CF.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.Records.Best` has already been declared

- `first_best` · line 11 · unverified · axioms unavailable

```lean
lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n
```

- `best_step` · line 26 · unverified · axioms unavailable

```lean
lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ)
```

- `best_convergent` · line 92 · unverified · axioms unavailable

```lean
lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n
```

- `record_convergent` · line 109 · unverified · axioms unavailable

```lean
theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m
```

- `convergent_criterion` · line 122 · unverified · axioms unavailable

```lean
theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m
```

- `sufficient_nonsquare` · line 133 · unverified · axioms unavailable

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

### [`CheckAll.lean`](lean/unverified/CheckAll.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.empirical_shift_fails` has already been declared

- `empirical_shift_fails` · line 6 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

- `empirical_example` · line 32 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

- `law_through_200` · line 60 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 68 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

### [`Emp.lean`](lean/unverified/Emp.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.empirical_shift_fails` has already been declared

- `empirical_shift_fails` · line 6 · unverified · axioms unavailable

```lean
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r
```

### [`Example.lean`](lean/unverified/Example.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.empirical_example` has already been declared

- `empirical_example` · line 7 · unverified · axioms unavailable

```lean
theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861
```

### [`Full.lean`](lean/Full.lean)

**verified.**

- `HeightSwitch.left` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 51 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 54 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 81 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 134 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 137 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 141 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  #(HeightSwitch.P n h (t + 1) i) = #(HeightSwitch.P n h t (i - 1)) + #(HeightSwitch.P n h t (i + 1))
```

- `HeightSwitch.P_card` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : #(HeightSwitch.P n h t i) = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) : dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 379 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  dyckHeightCount (n + 1) h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  dyckHeightCount m h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) : dyckHeightCount m h < dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  dyckHeightCount m i * dyckHeightCount n j ≤ dyckHeightCount n i * dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ modalHeight n ∧
    modalHeight n ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_strict` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
  dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_mono` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) : modalHeight n ≤ modalHeight m
```

- `HeightSwitch.peak` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl : ∀ (i : ℕ), 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i + 1))
  (hr : ∀ (i : ℕ), k ≤ i → i < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : modalHeight n = k
```

- `HeightSwitch.win_iff` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.floor_boundary` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s * ↑n + q) :
  HeightSwitch.boundary s q h ≤ n ↔ ↑h < ⌊√(s * ↑n + q) - 1⌋
```

454 more declarations are in [`Full.lean`](lean/Full.lean).

### [`Partial.lean`](lean/unverified/Partial.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `HeightSwitch.law_through_200` has already been declared

- `law_through_200` · line 7 · unverified · axioms unavailable

```lean
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋
```

- `law_iff_test` · line 15 · unverified · axioms unavailable

```lean
theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h)
```

### [`Rd.lean`](lean/unverified/Rd.lean)

**unverified — fails.**

First error

> Unknown identifier `OMA.S_oeis_a259899.main`

- `scale_exists` · line 43 · unverified · axioms unavailable

```lean
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3
```

- `walk_comparison` · line 251 · unverified · axioms unavailable

```lean
lemma walk_comparison :
    let b (t : ℕ) (z : ℤ) : ℝ
```

- `mode_spec` · line 762 · unverified · axioms unavailable

```lean
lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `mode_strict` · line 772 · unverified · axioms unavailable

```lean
lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `peak` · line 781 · unverified · axioms unavailable

```lean
lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k
```

- `record_class` · line 798 · unverified · axioms unavailable

```lean
lemma record_class (α β : ℝ) (X : ℕ) (n : ℕ) (hx : 0 < X)
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) ≤ 0.10471295192345) :
    let e (j : ℕ)
```

- `recover` · line 844 · unverified · axioms unavailable

```lean
lemma recover {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (local_sign : ∀ n h : ℕ, 1 ≤ h → h < n →
      let d := (((h:ℝ)+2)^2-q)/s - n
      (-1:ℝ) < d → d ≤ 1 →
        (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ d ≤ 0)) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊√(s*n+q) + (-1)⌋
```

- `main` · line 958 · unverified · axioms unavailable

```lean
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259899.main
```

### [`Test.lean`](lean/Test.lean)

**verified (not standalone, imports `TestBase.lean`).**

- `HeightSwitch.Isolation.residual_small` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i h : ℕ}
  (hl : i ≤ h) (he : Isolation.possible (K ^ 2) h) :
  0 ≤ residual (K ^ 2) (previous (K ^ 2) h) h ∧ residual (K ^ 2) (previous (K ^ 2) h) h ≤ 1 / (↑i + 2) ^ 2
```

- `HeightSwitch.Isolation.triangle` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j k D : ℕ}
  (hij : i < j) (hjk : j < k) (hd : k - i ≤ D) (hi : Isolation.possible (K ^ 2) i) (hj : Isolation.possible (K ^ 2) j)
  (hk' : Isolation.possible (K ^ 2) k) : ∃ u, 1 ≤ u ∧ u ≤ D ^ 3 ∧ ∃ v, |↑u - K ^ 2 * ↑v| ≤ ↑D * (1 / (↑i + 2) ^ 2)
```

- `HeightSwitch.Isolation.rational_cert` · line 80 · verified · axioms `propext`

```lean
HeightSwitch.Isolation.rational_cert :
  10 ^ 147 < Isolation.P ∧
    Isolation.Q ≤ 2 * 10 ^ 149 ∧
      Isolation.P.Coprime Isolation.Q ∧
        -Bounds.S ≤ 10 ^ 149 * (↑Isolation.Q * Lattice.betweenS.lo - ↑Isolation.P * Bounds.S) ∧
          10 ^ 149 * (↑Isolation.Q * Lattice.betweenS.hi - ↑Isolation.P * Bounds.S) ≤ Bounds.S
```

- `HeightSwitch.Isolation.rational_est` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  |↑Isolation.Q * K ^ 2 - ↑Isolation.P| ≤ 1 / 10 ^ 149
```

- `HeightSwitch.Isolation.separated` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Isolation.Separation (K ^ 2) (10 ^ 49) (1 / 10 ^ 150)
```

- `HeightSwitch.Isolation.isolated` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Isolation.Sparse (K ^ 2) 0 (10 ^ 49)
```

- `HeightSwitch.Isolation.irr_sep` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
  ∃ δ, 0 < δ ∧ Isolation.Separation s D δ
```

- `HeightSwitch.Isolation.sparse_all` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (D : ℕ) :
  ∃ N, Isolation.Sparse (K ^ 2) N D
```

- `HeightSwitch.Isolation.miss_position` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : 1 ≤ n) (he : ↑(modalHeight n) ≠ guess (K ^ 2) n) :
  have h := modalHeight n - 1;
  Isolation.possible (K ^ 2) h ∧ n = previous (K ^ 2) h
```

- `HeightSwitch.Isolation.sort_three` · line 224 · verified · axioms none

```lean
HeightSwitch.Isolation.sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c) (hab : a ≠ b)
  (hac : a ≠ c) (hbc : b ≠ c) : ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `HeightSwitch.Isolation.sparse_card` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_card {s : ℝ} {N D : ℕ} (h : Isolation.Sparse s N D) (hd : 0 < D) (T : Finset ℕ) (H : ℕ)
  (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ Isolation.possible s i) : #T ≤ 2 * (H / D + 1)
```

- `HeightSwitch.Isolation.sparse_misses` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {B D : ℕ}
  (hb : Isolation.Sparse (K ^ 2) B D) (hd : 0 < D) (N : ℕ) :
  misses (K ^ 2) N ≤ 1 + B + 2 * ((guess (K ^ 2) N).toNat / D + 1)
```

- `HeightSwitch.Isolation.sparse_estimate` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {B D : ℕ}
  (hb : Isolation.Sparse (K ^ 2) B D) (hd : 0 < D) (N : ℕ) (hn : 1 ≤ N) :
  ↑(misses (K ^ 2) N) * ↑D ≤ (↑B + 3) * ↑D + 6 * √↑N
```

- `HeightSwitch.Isolation.uniform_exceptions` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (N : ℕ)
  (hn : 1 ≤ N) : ↑(misses (K ^ 2) N) ≤ 3 + 6 * √↑N / 10 ^ 49
```

- `HeightSwitch.Isolation.negligible` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Tendsto (fun N => ↑(misses (K ^ 2) N) / √↑N) atTop (𝓝 0)
```

- `HeightSwitch.Records.record_exists` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
  ∃ m, Records.Record α m ∧ m ≤ N ∧ Records.err α m ≤ 1 / (↑N + 1)
```

- `HeightSwitch.Records.class_forced` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X) (hm : m ≤ 3 * X)
  (he : Records.err α m ≤ 1 / (3 * ↑X + 1)) (hr : 0 < ↑X * α - ↑n - β) (hg : ↑X * (↑X * α - ↑n - β) < 0.11) :
  Records.num α m * ↑X - ↑m * ↑n = ⌊↑m * β + 2 / 3⌋
```

- `HeightSwitch.Records.record_coprime` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_coprime {α : ℝ} {m : ℕ} (h : Records.Record α m) : m.Coprime (Records.num α m).natAbs
```

- `HeightSwitch.Records.unique_class` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.unique_class {s : ℝ} {m : ℕ} (h : Records.Record (1 / s) m) {X Y : ℤ}
  (hx : Records.num (1 / s) m * X ≡ Records.classValue s m [ZMOD ↑m])
  (hy : Records.num (1 / s) m * Y ≡ Records.classValue s m [ZMOD ↑m]) : X ≡ Y [ZMOD ↑m]
```

- `HeightSwitch.Records.check_star` · line 432 · verified · axioms `propext`

```lean
HeightSwitch.Records.check_star :
  Records.mStar.Coprime Records.aStar ∧
    10 ^ 198 < Records.mStar ∧
      Records.mStar ≤ 10 ^ 199 ∧
        -Bounds.S ≤ 10 ^ 200 * (↑Records.aStar * Lattice.betweenS.lo - ↑Records.mStar * Bounds.S) ∧
          10 ^ 200 * (↑Records.aStar * Lattice.betweenS.hi - ↑Records.mStar * Bounds.S) ≤ Bounds.S
```

- `HeightSwitch.Records.star_est` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  |↑Records.aStar * K ^ 2 - ↑Records.mStar| ≤ 1 / 10 ^ 200
```

- `HeightSwitch.Records.record_large` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {m : ℕ}
  (h : Records.Record (1 / K ^ 2) m) (he : Records.err (1 / K ^ 2) m ≤ 1 / 10 ^ 200) : 10 ^ 198 < m
```

- `HeightSwitch.Records.candidate_exists` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : grid (K ^ 2) h < 0.11) :
  ∃ m, 10 ^ 198 < m ∧ Records.Record (1 / K ^ 2) m ∧ Records.Candidate (K ^ 2) m ((h + 2) ^ 2)
```

- `HeightSwitch.Records.record_criterion` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        Records.Record (1 / K ^ 2) m →
          ∀ (h : ℕ),
            18 * 10 ^ 99 < h + 2 →
              Records.Candidate (K ^ 2) m ((h + 2) ^ 2) →
                Threshold.cutoff (-2) < grid (K ^ 2) h ∧ (grid (K ^ 2) h < Threshold.cutoff 2 → lateTest (K ^ 2) h)
```

- `HeightSwitch.Records.record_opposite` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_opposite {α : ℝ} {m n : ℕ} (hm : Records.Record α m) (hn : Records.Record α n) (h : m < n)
  (hh : n < 2 * m) : Records.deviationAt α m * Records.deviationAt α n < 0
```

- `HeightSwitch.Records.records_double` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.records_double {α : ℝ} {i j k : ℕ} (hi : Records.Record α i) (hj : Records.Record α j)
  (hk : Records.Record α k) (hij : i < j) (hjk : j < k) : 2 * i ≤ k
```

- `HeightSwitch.Records.determinant_ne` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.determinant_ne {α : ℝ} {m n : ℕ} (hm : Records.Record α m) (hn : Records.Record α n) (h : m < n) :
  ↑m * Records.num α n - ↑n * Records.num α m ≠ 0
```

- `HeightSwitch.Records.candidate_span` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_span {s : ℝ} {m n X : ℕ} (hm : Records.Record (1 / s) m) (hn : Records.Record (1 / s) n)
  (h : m < n) (hc : Records.Candidate s m X) : 3 * X + 1 < m + n
```

- `HeightSwitch.Records.candidate_unique` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Records.Record (1 / s) m)
  (hn : Records.Record (1 / s) n) (h : m < n) (hd : n ≤ 3 * m) (hx : Records.Candidate s m X)
  (hy : Records.Candidate s m Y) : X = Y
```

- `HeightSwitch.Records.later_record` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Records.Record α m) :
  ∃ n, Records.Record α n ∧ m < n
```

- `HeightSwitch.Records.finite_step` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m : ℕ)
  (hr : Records.Record (1 / K ^ 2) m) : {h | Records.Required (K ^ 2) m h}.Finite
```

- `HeightSwitch.Records.sparse_criterion` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.sparse_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        Records.Record (1 / K ^ 2) m →
          ∀ (h : ℕ),
            Records.Required (K ^ 2) m h →
              Threshold.cutoff (-2) < grid (K ^ 2) h ∧ (grid (K ^ 2) h < Threshold.cutoff 2 → lateTest (K ^ 2) h)
```

- `HeightSwitch.Records.rootClass_spec` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.rootClass_spec {s : ℝ} {m : ℕ} (hr : Records.Record (1 / s) m) :
  Records.rootClass s m < m ∧ Records.num (1 / s) m * ↑(Records.rootClass s m) ≡ Records.classValue s m [ZMOD ↑m]
```

- `HeightSwitch.Records.candidate_mod` · line 700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_mod {s : ℝ} {m X : ℕ} (hr : Records.Record (1 / s) m) (hc : Records.Candidate s m X) :
  X % m = Records.rootClass s m
```

- `HeightSwitch.Records.candidate_index` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_index {s : ℝ} {m h : ℕ} (hr : Records.Record (1 / s) m)
  (hc : Records.Candidate s m ((h + 2) ^ 2)) :
  ∃ j, Records.indexSquare s m j = (h + 2) ^ 2 ∧ ∀ (n : ℕ), Records.Record (1 / s) n → m < n → 3 * m * j < m + n
```

- `HeightSwitch.Records.final_criterion` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.final_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        Records.Record (1 / K ^ 2) m →
          ∀ (j : ℕ), (∀ (n : ℕ), Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) → Records.Check (K ^ 2) m j
```

- `HeightSwitch.Records.by_records` · line 747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.by_records
  (H :
    ∀ (K : ℝ),
      0 < K →
        IsMaxOn heightDensity (Set.Ioi 0) K →
          ∀ (m : ℕ),
            10 ^ 198 < m →
              Records.Record (1 / K ^ 2) m →
                ∀ (j : ℕ),
                  (∀ (n : ℕ), Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) → Records.Check (K ^ 2) m j) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

### [`TestBase.lean`](lean/TestBase.lean)

**verified.**

- `HeightSwitch.left` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 51 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 54 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 81 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 134 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 137 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 141 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  #(HeightSwitch.P n h (t + 1) i) = #(HeightSwitch.P n h t (i - 1)) + #(HeightSwitch.P n h t (i + 1))
```

- `HeightSwitch.P_card` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : #(HeightSwitch.P n h t i) = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) : dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 379 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  dyckHeightCount (n + 1) h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  dyckHeightCount m h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) : dyckHeightCount m h < dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  dyckHeightCount m i * dyckHeightCount n j ≤ dyckHeightCount n i * dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ modalHeight n ∧
    modalHeight n ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_strict` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
  dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_mono` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) : modalHeight n ≤ modalHeight m
```

- `HeightSwitch.peak` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl : ∀ (i : ℕ), 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i + 1))
  (hr : ∀ (i : ℕ), k ≤ i → i < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : modalHeight n = k
```

- `HeightSwitch.win_iff` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.floor_boundary` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s * ↑n + q) :
  HeightSwitch.boundary s q h ≤ n ↔ ↑h < ⌊√(s * ↑n + q) - 1⌋
```

417 more declarations are in [`TestBase.lean`](lean/TestBase.lean).

### [`coretest.lean`](lean/coretest.lean)

**verified.**

- `HeightSwitch.left` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : J a b t 0 = 0
```

- `HeightSwitch.right` · line 51 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : J a b t i = 0
```

- `HeightSwitch.step` · line 54 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  J a b (t + 1) i = J a b t (i - 1) + if i = a + 1 then 0 else J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) : E a b (t + 2) = J a b t (a + b) + if b = 0 then 0 else E a b t
```

- `HeightSwitch.diagonal` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 81 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) : J a b (x + t) i * J (a + 1) b (y + t) (j + 1) ≤ J (a + 1) b (y + t) (i + 1) * J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  E a b (x + t + 2) * E (a + 1) b (y + t) ≤ E (a + 1) b (y + t + 2) * E a b (x + t)
```

- `HeightSwitch.W_zero` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : W a t 0 = 0
```

- `HeightSwitch.W_out` · line 134 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : W a t i = 0
```

- `HeightSwitch.W_init` · line 137 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 141 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) : W a (t + 1) i = W a t (i - 1) + W a t (i + 1)
```

- `HeightSwitch.J_first` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : J a b t i = W a t i
```

- `HeightSwitch.C_zero` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  C a b (t + 1) i = C a b t (i - 1) + C a b t (i + 1) + if i = 1 then W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : J a b t (a + 1 + i) = C a b t i
```

- `HeightSwitch.E_swap` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : E a b t = E b a t
```

- `HeightSwitch.unfold_walk` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) : W (h + 1) t i = W h t i + C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : W (h + 1) t 1 = W h t 1 + E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ P n h (t + 1) i ↔ p ∈ P n h t (i - 1) ∪ P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  #(P n h (t + 1) i) = #(P n h t (i - 1)) + #(P n h t (i + 1))
```

- `HeightSwitch.P_card` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i
```

- `HeightSwitch.count_E` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) : dyckHeightCount n (h + 1) = E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 379 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  dyckHeightCount (n + 1) h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  dyckHeightCount m h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) : dyckHeightCount m h < dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  dyckHeightCount m i * dyckHeightCount n j ≤ dyckHeightCount n i * dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ modalHeight n ∧
    modalHeight n ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_strict` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
  dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_mono` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) : modalHeight n ≤ modalHeight m
```

- `HeightSwitch.peak` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl : ∀ (i : ℕ), 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i + 1))
  (hr : ∀ (i : ℕ), k ≤ i → i < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : modalHeight n = k
```

- `HeightSwitch.win_iff` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.floor_boundary` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s * ↑n + q) :
  boundary s q h ≤ n ↔ ↑h < ⌊√(s * ↑n + q) - 1⌋
```

6 more declarations are in [`coretest.lean`](lean/coretest.lean).

### [`defs.lean`](lean/defs.lean)

**verified.**

No named theorems or lemmas found.

### [`probe2.lean`](lean/unverified/probe2.lean)

**unverified — fails.**

First error

> Unknown constant `AddCircle.coe_eq_coe_iff`

No named theorems or lemmas found.

### [`probes.lean`](lean/unverified/probes.lean)

**unverified — fails.**

First error

> Unknown constant `HasSum.pos_add_zero_add_neg`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `HeightSwitch.left` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left (a b t : ℕ) : HeightSwitch.J a b t 0 = 0
```

- `HeightSwitch.right` · line 53 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.right (a b t i : ℕ) (hi : a + b + 2 < i) : HeightSwitch.J a b t i = 0
```

- `HeightSwitch.step` · line 56 · verified · axioms none

```lean
HeightSwitch.step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + b + 2) :
  HeightSwitch.J a b (t + 1) i = HeightSwitch.J a b t (i - 1) + if i = a + 1 then 0 else HeightSwitch.J a b t (i + 1)
```

- `HeightSwitch.terminal` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal (a b t : ℕ) :
  HeightSwitch.E a b (t + 2) = HeightSwitch.J a b t (a + b) + if b = 0 then 0 else HeightSwitch.E a b t
```

- `HeightSwitch.diagonal` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.diagonal (a b i : ℕ) (hi : i < a + b + 2) : 0 < HeightSwitch.J a b i (i + 1)
```

- `HeightSwitch.terminal_pos` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < HeightSwitch.E a b (a + b + 1 + 2 * k)
```

- `HeightSwitch.cross` · line 83 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B] (h₁ : x * v ≤ y * u)
  (h₂ : x * s ≤ y * r) (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
  (x + if A then 0 else p) * (v + if B then 0 else s) ≤ (y + if A then 0 else q) * (u + if B then 0 else r)
```

- `HeightSwitch.compare_space` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0) (t i j : ℕ) (hij : i ≤ j)
  (hp : i % 2 = j % 2) :
  HeightSwitch.J a b (x + t) i * HeightSwitch.J (a + 1) b (y + t) (j + 1) ≤
    HeightSwitch.J (a + 1) b (y + t) (i + 1) * HeightSwitch.J a b (x + t) j
```

- `HeightSwitch.compare_time` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
  HeightSwitch.E a b (x + t + 2) * HeightSwitch.E (a + 1) b (y + t) ≤
    HeightSwitch.E (a + 1) b (y + t + 2) * HeightSwitch.E a b (x + t)
```

- `HeightSwitch.W_zero` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_zero (a t : ℕ) : HeightSwitch.W a t 0 = 0
```

- `HeightSwitch.W_out` · line 136 · verified · axioms `propext`

```lean
HeightSwitch.W_out (a t i : ℕ) (hi : a + 1 < i) : HeightSwitch.W a t i = 0
```

- `HeightSwitch.W_init` · line 139 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_init (a i : ℕ) : HeightSwitch.W a 0 i = if i = 1 then 1 else 0
```

- `HeightSwitch.W_step` · line 143 · verified · axioms `Quot.sound`, `propext`

```lean
HeightSwitch.W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a + 1) :
  HeightSwitch.W a (t + 1) i = HeightSwitch.W a t (i - 1) + HeightSwitch.W a t (i + 1)
```

- `HeightSwitch.J_first` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_first (a b t i : ℕ) (hi : i ≤ a + 1) : HeightSwitch.J a b t i = HeightSwitch.W a t i
```

- `HeightSwitch.C_zero` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_zero (a b t : ℕ) : HeightSwitch.C a b t 0 = 0
```

- `HeightSwitch.C_step` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b + 1) :
  HeightSwitch.C a b (t + 1) i =
    HeightSwitch.C a b t (i - 1) + HeightSwitch.C a b t (i + 1) + if i = 1 then HeightSwitch.W a t (a + 1) else 0
```

- `HeightSwitch.J_second` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.J_second (a b t i : ℕ) (hi : 0 < i) : HeightSwitch.J a b t (a + 1 + i) = HeightSwitch.C a b t i
```

- `HeightSwitch.E_swap` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.E_swap (a b t : ℕ) : HeightSwitch.E a b t = HeightSwitch.E b a t
```

- `HeightSwitch.unfold_walk` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unfold_walk (h t i : ℕ) (hi : i ≤ h + 2) :
  HeightSwitch.W (h + 1) t i = HeightSwitch.W h t i + HeightSwitch.C h (h + 1) t (h + 3 - i)
```

- `HeightSwitch.W_return` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return (h t : ℕ) : HeightSwitch.W (h + 1) t 1 = HeightSwitch.W h t 1 + HeightSwitch.E h (h + 1) t
```

- `HeightSwitch.mem_P` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mem_P {n h t i : ℕ} {p : Fin (t + 1) → Fin (n + 1)} :
  p ∈ HeightSwitch.P n h t i ↔
    ↑(p 0) = 0 ∧
      ↑(p (Fin.last t)) + 1 = i ∧
        (∀ (k : Fin t), ↑(p k.castSucc) + 1 = ↑(p k.succ) ∨ ↑(p k.succ) + 1 = ↑(p k.castSucc)) ∧
          ∀ (k : Fin (t + 1)), ↑(p k) ≤ h
```

- `HeightSwitch.trim` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.trim {n h t i : ℕ} (p : Fin (t + 1) → Fin (n + 1)) (q : Fin (t + 2) → Fin (n + 1))
  (hq : ∀ (k : Fin (t + 1)), q k.castSucc = p k) (he : ↑(q (Fin.last (t + 1))) + 1 = i) (hi : i ≤ h + 1) :
  q ∈ HeightSwitch.P n h (t + 1) i ↔ p ∈ HeightSwitch.P n h t (i - 1) ∪ HeightSwitch.P n h t (i + 1)
```

- `HeightSwitch.P_step` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h + 1) :
  #(HeightSwitch.P n h (t + 1) i) = #(HeightSwitch.P n h t (i - 1)) + #(HeightSwitch.P n h t (i + 1))
```

- `HeightSwitch.P_card` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.P_card (n h t i : ℕ) (hn : h ≤ n) : #(HeightSwitch.P n h t i) = HeightSwitch.W h t i
```

- `HeightSwitch.count_E` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_E (n h : ℕ) (hn : h + 1 ≤ n) : dyckHeightCount n (h + 1) = HeightSwitch.E h (h + 1) (2 * n)
```

- `HeightSwitch.count_pos` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h
```

- `HeightSwitch.middle_pos` · line 377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.middle_pos (n h : ℕ) (hn : h + 2 ≤ n) : 0 < HeightSwitch.E (h + 1) (h + 1) (2 * n - 1)
```

- `HeightSwitch.chain_ratio` · line 381 · verified · axioms `propext`

```lean
HeightSwitch.chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p) (hu : 0 < u) (hv : 0 < v) :
  x * q ≤ y * p
```

- `HeightSwitch.compare_next` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) :
  dyckHeightCount (n + 1) h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount (n + 1) (h + 1)
```

- `HeightSwitch.compare_rows` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m) :
  dyckHeightCount m h * dyckHeightCount n (h + 1) ≤ dyckHeightCount n h * dyckHeightCount m (h + 1)
```

- `HeightSwitch.higher_later` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h + 1 ≤ n) (hm : n ≤ m)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) : dyckHeightCount m h < dyckHeightCount m (h + 1)
```

- `HeightSwitch.compare_columns` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
  dyckHeightCount m i * dyckHeightCount n j ≤ dyckHeightCount n i * dyckHeightCount m j
```

- `HeightSwitch.mode_spec` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ modalHeight n ∧
    modalHeight n ≤ n ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_strict` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
  dyckHeightCount n k < dyckHeightCount n (modalHeight n)
```

- `HeightSwitch.mode_mono` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) : modalHeight n ≤ modalHeight m
```

- `HeightSwitch.peak` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl : ∀ (i : ℕ), 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i + 1))
  (hr : ∀ (i : ℕ), k ≤ i → i < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : modalHeight n = k
```

- `HeightSwitch.win_iff` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_iff {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ f h ≤ n
```

- `HeightSwitch.mode_of_switches` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_of_switches {f : ℕ → ℕ} (hs : HeightSwitch.Switches f) (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hf : ∀ (i : ℕ), 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) : modalHeight n = k
```

- `HeightSwitch.boundary_le` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) : HeightSwitch.boundary s q h ≤ n ↔ (↑h + 2) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.floor_boundary` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s * ↑n + q) :
  HeightSwitch.boundary s q h ≤ n ↔ ↑h < ⌊√(s * ↑n + q) - 1⌋
```

464 more declarations are in [`Salvage.lean`](lean/Salvage.lean).

## Related problems and steps

- [oeis-a259899.R1](R1/README.md)
- [oeis-a259899.R1.H2](R1.H2/README.md)
- [oeis-a259899.R1.H3](R1.H3/README.md)
- [oeis-a259899.R2.H1](R2.H1/README.md)
- [oeis-a259899.R2.H2](R2.H2/README.md)
- [oeis-a259899.R2.H2.R1](R2.H2.R1/README.md)

## Beaten and unfiled work

- [`oeis-a259899.lean`](unfiled/oeis-a259899.lean) · unfiled · Proof attempt for A259899: a(n) is the minimal position at which the maximal value of row n appears in row n of triangle A080936. · `type_of% @OMA.S_oeis_a259899.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
- [`oeis-a259899.R1.lean`](beaten/oeis-a259899.R1.lean) · beaten · Reduces oeis-a259899 via `H1 → H2 → type_of% @OMA.S_oeis_a259899.main` · **accepted** · axioms Classical.choice, Quot.sound, propext · Different file merged first · 7e8623cd100 github-actions[bot] Wed Dec 9 21:08:12 2026 +0000
