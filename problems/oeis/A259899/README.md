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

- `HeightSwitch.boundary_above` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) (hh : 1 ≤ h) :
  h < HeightSwitch.boundary s q h
```

- `HeightSwitch.boundary_incr` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
  HeightSwitch.boundary s q h < HeightSwitch.boundary s q (h + 1)
```

- `HeightSwitch.formula_of_switches` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
  (ht : HeightSwitch.Switches (HeightSwitch.boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
  0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋
```

- `HeightSwitch.switches_of_formula` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
  (hf : ∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) :
  HeightSwitch.Switches (HeightSwitch.boundary s q)
```

- `HeightSwitch.floor_criterion` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  (∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) ↔
    HeightSwitch.Switches (HeightSwitch.boundary s q)
```

- `HeightSwitch.sufficient` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hs : 2 ≤ K ^ 2)
  (hs' : K ^ 2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) (ht : HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) q)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.term_sum` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable fun n => HeightSwitch.term k n u
```

- `HeightSwitch.term_deriv` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.term_deriv (k n : ℕ) (u : ℝ) : HasDerivAt (HeightSwitch.term k n) (-HeightSwitch.term (k + 1) n u) u
```

- `HeightSwitch.G_deriv` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (HeightSwitch.G k) (-HeightSwitch.G (k + 1) u) u
```

- `HeightSwitch.theta_int` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.theta_int {u : ℝ} (hu : 0 < u) : ∑' (n : ℤ), Real.exp (-u * ↑n ^ 2) = 1 + 2 * HeightSwitch.G 0 u
```

- `HeightSwitch.inversion` · line 661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inversion {x : ℝ} (hx : 0 < x) :
  x * (1 + 2 * HeightSwitch.G 0 (x ^ 2)) = √Real.pi * (1 + 2 * HeightSwitch.G 0 ((Real.pi / x) ^ 2))
```

- `HeightSwitch.density_eq` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_eq {x : ℝ} (hx : 0 < x) :
  heightDensity x = 2 * x ^ 3 * HeightSwitch.G 2 (x ^ 2) - 3 * x * HeightSwitch.G 1 (x ^ 2)
```

- `HeightSwitch.G_sq` · line 683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => HeightSwitch.G k (z ^ 2)) (-2 * x * HeightSwitch.G (k + 1) (x ^ 2)) x
```

- `HeightSwitch.G_inv` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => HeightSwitch.G k ((Real.pi / z) ^ 2))
    (2 * Real.pi ^ 2 / x ^ 3 * HeightSwitch.G (k + 1) ((Real.pi / x) ^ 2)) x
```

- `HeightSwitch.inversion_one` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inversion_one {x : ℝ} (hx : 0 < x) :
  1 + 2 * HeightSwitch.G 0 (x ^ 2) - 4 * x ^ 2 * HeightSwitch.G 1 (x ^ 2) =
    4 * √Real.pi * Real.pi ^ 2 / x ^ 3 * HeightSwitch.G 1 ((Real.pi / x) ^ 2)
```

- `HeightSwitch.density_dual` · line 709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_dual {x : ℝ} (hx : 0 < x) :
  heightDensity x = √Real.pi / Real.pi ^ 2 * ((Real.pi / x) ^ 3 * heightDensity (Real.pi / x))
```

- `HeightSwitch.G_positive` · line 722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < HeightSwitch.G k u
```

- `HeightSwitch.G_grows` · line 727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : HeightSwitch.G k u ≤ HeightSwitch.G (k + 1) u
```

- `HeightSwitch.density_deriv` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt heightDensity
    (12 * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - 3 * HeightSwitch.G 1 (x ^ 2)) x
```

- `HeightSwitch.weighted_deriv` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.weighted_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun t => t ^ 3 * heightDensity t)
    (x ^ 3 *
      (18 * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - 12 * HeightSwitch.G 1 (x ^ 2)))
    x
```

- `HeightSwitch.tail_negative` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4 * x ^ 2) :
  a * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - c * HeightSwitch.G 1 (x ^ 2) < 0
```

- `HeightSwitch.right_tail` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.right_tail : StrictAntiOn heightDensity (Set.Ici √3)
```

- `HeightSwitch.dual_tail` · line 770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.dual_tail : StrictAntiOn (fun y => y ^ 3 * heightDensity y) (Set.Ici (Real.pi / √2))
```

- `HeightSwitch.left_tail` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity √2
```

- `HeightSwitch.scale_exists` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_exists : ∃ K, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
```

- `HeightSwitch.major_start` · line 812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_start {u : ℝ} (hu : 2 ≤ u) : HeightSwitch.major 2 u ≤ 6 * Real.exp (-u)
```

- `HeightSwitch.major_step` · line 833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
  HeightSwitch.major (a + 1) u ≤ HeightSwitch.major a u * (1 / 8)
```

- `HeightSwitch.major_bound` · line 860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : HeightSwitch.major (↑n + 2) u ≤ 6 * Real.exp (-u) * (1 / 8) ^ n
```

- `HeightSwitch.summand_major` · line 872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : HeightSwitch.summand u (n + 1) ≤ HeightSwitch.major (↑n + 2) u
```

- `HeightSwitch.curvature_neg` · line 883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : HeightSwitch.curvature u < 0
```

- `HeightSwitch.density_second` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_second {x : ℝ} (hx : 0 < x) :
  HasDerivAt (deriv heightDensity) (2 * x * HeightSwitch.curvature (x ^ 2)) x
```

- `HeightSwitch.slope_strict` · line 911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc √2 √3)
```

- `HeightSwitch.scale_range` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : K ∈ Set.Icc √2 √3
```

- `HeightSwitch.scale_unique` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_unique : ∃! K, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `HeightSwitch.bin_vanish` · line 942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ ↑t < z) : HeightSwitch.bin t z = 0
```

- `HeightSwitch.bin_reflect` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_reflect (t : ℕ) (z : ℤ) : HeightSwitch.bin t (↑t - z) = HeightSwitch.bin t z
```

- `HeightSwitch.bin_pascal` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_pascal (t : ℕ) (z : ℤ) : HeightSwitch.bin (t + 1) z = HeightSwitch.bin t (z - 1) + HeightSwitch.bin t z
```

- `HeightSwitch.per_sum` · line 965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) : Summable fun j => HeightSwitch.bin t (z + j * L)
```

- `HeightSwitch.per_step` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
  HeightSwitch.per (t + 1) L z = HeightSwitch.per t L (z - 1) + HeightSwitch.per t L z
```

- `HeightSwitch.per_symm` · line 985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_symm (t : ℕ) (L z : ℤ) : HeightSwitch.per t L (↑t - z) = HeightSwitch.per t L z
```

- `HeightSwitch.per_shift` · line 993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_shift (t : ℕ) (L z : ℤ) : HeightSwitch.per t L (z + L) = HeightSwitch.per t L z
```

- `HeightSwitch.per_init` · line 1001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) : HeightSwitch.per 0 L z = if z = 0 then 1 else 0
```

- `HeightSwitch.images` · line 1017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.images (a t i : ℕ) (z : ℤ) (hi : i ≤ a + 2) (hz : 2 * z = ↑t + ↑i - 1) :
  ↑(HeightSwitch.W a t i) = HeightSwitch.per t (↑a + 2) z - HeightSwitch.per t (↑a + 2) (z + 1)
```

- `HeightSwitch.B_symm` · line 1041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_symm (n : ℕ) (k : ℤ) : HeightSwitch.B n (-k) = HeightSwitch.B n k
```

- `HeightSwitch.paired` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.paired {f : ℤ → ℝ} (hf : Summable f) : HasSum (fun j => f (↑j + 1) + f (-(↑j + 1))) (∑' (k : ℤ), f k - f 0)
```

- `HeightSwitch.reflection` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.reflection (a n : ℕ) :
  HasSum (fun j => HeightSwitch.diff (HeightSwitch.B n) ((↑j + 1) * (↑a + 2)))
    (HeightSwitch.B n 0 - HeightSwitch.B n 1 - ↑(HeightSwitch.W a (2 * n) 1))
```

- `HeightSwitch.telescope_down` · line 1075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
  ∑ v ∈ range m, HeightSwitch.diff f (k - ↑v) = f (k + 1) - f k - (f (k - ↑m + 1) - f (k - ↑m))
```

- `HeightSwitch.telescope_up` · line 1084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) : ∑ u ∈ range m, (f (k + ↑u + 1) - f (k + ↑u)) = f (k + ↑m) - f k
```

- `HeightSwitch.triangle` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
  ∑ u ∈ range m, ∑ v ∈ range m, HeightSwitch.diff f (k + ↑u - ↑v) = f (k + ↑m) - 2 * f k + f (k - ↑m)
```

- `HeightSwitch.compare_sum` · line 1105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_sum (n h : ℕ) (hn : h + 2 ≤ n) :
  HasSum (HeightSwitch.triangleTerm n (h + 1)) (↑(dyckHeightCount n (h + 1)) - ↑(dyckHeightCount n (h + 2)))
```

- `HeightSwitch.bin_raise` · line 1119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_raise (t : ℕ) (z : ℤ) : HeightSwitch.bin t z * (↑t + 1) = HeightSwitch.bin (t + 1) z * (↑t + 1 - ↑z)
```

- `HeightSwitch.bin_raise'` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_raise' (t : ℕ) (z : ℤ) : HeightSwitch.bin t (z - 1) * (↑t + 1) = HeightSwitch.bin (t + 1) z * ↑z
```

- `HeightSwitch.delta_step` · line 1141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
  (h : ∀ (z : ℤ), HeightSwitch.delta t k z = HeightSwitch.bin (t + k) z * p (↑t + ↑k) (2 * ↑z - (↑t + ↑k))) (z : ℤ) :
  HeightSwitch.delta t (k + 1) z =
    HeightSwitch.bin (t + k + 1) z *
      ((↑t + ↑k + 1 - ↑z) * p (↑t + ↑k) (2 * ↑z - (↑t + ↑k)) - ↑z * p (↑t + ↑k) (2 * (↑z - 1) - (↑t + ↑k)))
```

- `HeightSwitch.delta_one` · line 1150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_one (t : ℕ) (z : ℤ) : HeightSwitch.delta t 1 z = HeightSwitch.bin (t + 1) z * -(2 * ↑z - (↑t + 1))
```

- `HeightSwitch.delta_two` · line 1155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_two (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 2 z = HeightSwitch.bin (t + 2) z * ((2 * ↑z - (↑t + 2)) ^ 2 - (↑t + 2))
```

- `HeightSwitch.delta_three` · line 1161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_three (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 3 z =
    HeightSwitch.bin (t + 3) z * (-(2 * ↑z - (↑t + 3)) ^ 3 + (3 * (↑t + 3) - 2) * (2 * ↑z - (↑t + 3)))
```

- `HeightSwitch.delta_four` · line 1168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_four (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 4 z =
    HeightSwitch.bin (t + 4) z *
      ((2 * ↑z - (↑t + 4)) ^ 4 - (6 * (↑t + 4) - 8) * (2 * ↑z - (↑t + 4)) ^ 2 + 3 * (↑t + 4) * (↑t + 2))
```

- `HeightSwitch.delta_diff` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_diff (n : ℕ) (k : ℤ) :
  HeightSwitch.delta (2 * n) 4 (↑n + k + 2) =
    HeightSwitch.normFactor n * HeightSwitch.diff (HeightSwitch.diff (HeightSwitch.B n)) k
```

- `HeightSwitch.fourth` · line 1186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fourth (n : ℕ) (k : ℤ) :
  HeightSwitch.normFactor n * HeightSwitch.diff (HeightSwitch.diff (HeightSwitch.B n)) k =
    HeightSwitch.B (n + 2) k * HeightSwitch.quartic n k
```

- `HeightSwitch.compare_weighted` · line 1198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_weighted (n h : ℕ) (hn : h + 2 ≤ n) :
  HasSum (HeightSwitch.weighted n (h + 1))
    (HeightSwitch.normFactor n * (↑(dyckHeightCount n (h + 1)) - ↑(dyckHeightCount n (h + 2))))
```

- `HeightSwitch.width_pos` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.width_pos (n : ℕ) : 0 < HeightSwitch.width n
```

- `HeightSwitch.B_nonneg` · line 1213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ HeightSwitch.B n k
```

- `HeightSwitch.B_pos` · line 1217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_pos (n : ℕ) : 0 < HeightSwitch.B n 0
```

- `HeightSwitch.ratio_nonneg` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_nonneg (n k : ℕ) : 0 ≤ HeightSwitch.ratio n k
```

- `HeightSwitch.ratio_zero` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_zero (n : ℕ) : HeightSwitch.ratio n 0 = 1
```

- `HeightSwitch.B_next` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_next (n k : ℕ) : HeightSwitch.B n (↑k + 1) * (↑n + 1 + ↑k) = HeightSwitch.B n ↑k * (↑n - ↑k)
```

- `HeightSwitch.ratio_step` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_step (n k : ℕ) :
  HeightSwitch.ratio n (k + 1) =
    HeightSwitch.ratio n k *
      ((1 - HeightSwitch.gap (HeightSwitch.width n) ↑k) / (1 + HeightSwitch.gap (HeightSwitch.width n) ↑k))
```

- `HeightSwitch.loss_step` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss_step (m k : ℝ) (hm : 0 < m) :
  HeightSwitch.loss m (k + 1) = HeightSwitch.loss m k + (2 * HeightSwitch.gap m k + 2 * HeightSwitch.gap m k ^ 3 / 3)
```

- `HeightSwitch.ratio_exp` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) : (1 - v) / (1 + v) = Real.exp (-Real.log ((1 + v) / (1 - v)))
```

- `HeightSwitch.step_upper` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) : (1 - v) / (1 + v) ≤ Real.exp (-(2 * v + 2 * v ^ 3 / 3))
```

- `HeightSwitch.step_lower` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3) - 3 * v ^ 5) ≤ (1 - v) / (1 + v)
```

- `HeightSwitch.ratio_upper` · line 1274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_upper (n k : ℕ) : HeightSwitch.ratio n k ≤ Real.exp (-HeightSwitch.loss (HeightSwitch.width n) ↑k)
```

- `HeightSwitch.fifth` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  3 * k ^ 6 / m ^ 5 + 3 * HeightSwitch.gap m k ^ 5 ≤ 3 * (k + 1) ^ 6 / m ^ 5
```

- `HeightSwitch.ratio_lower` · line 1296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_lower (n k : ℕ) (hk : 2 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss (HeightSwitch.width n) ↑k - 3 * ↑k ^ 6 / HeightSwitch.width n ^ 5) ≤
    HeightSwitch.ratio n k
```

- `HeightSwitch.exp_upper` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_upper {d : ℝ} (hd : 0 ≤ d) : Real.exp (-d) ≤ 1 - d + d ^ 2
```

- `HeightSwitch.loss_bounds` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
  0 ≤ HeightSwitch.loss m ↑k - HeightSwitch.qarg m ↑k ∧
    HeightSwitch.loss m ↑k - HeightSwitch.qarg m ↑k ≤ HeightSwitch.qarg m ↑k ^ 2 / (6 * m)
```

- `HeightSwitch.bin_error_hi` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.ratio n k ≤ Real.exp (-p) * (1 - p ^ 2 / (6 * m) + HeightSwitch.errorPoly p / m ^ 2)
```

- `HeightSwitch.bin_error_lo` · line 1351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  Real.exp (-p) * (1 - p ^ 2 / (6 * m) - HeightSwitch.errorPoly p / m ^ 2) ≤ HeightSwitch.ratio n k
```

- `HeightSwitch.bin_error` · line 1373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  |HeightSwitch.ratio n k - Real.exp (-p) * (1 - p ^ 2 / (6 * m))| ≤ Real.exp (-p) * (HeightSwitch.errorPoly p / m ^ 2)
```

- `HeightSwitch.kernel_eq` · line 1384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.kernel n k = HeightSwitch.ratio n k * (HeightSwitch.pol p + HeightSwitch.lin p / m + 9 / (4 * m ^ 2))
```

- `HeightSwitch.pol_bound` · line 1393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
  |HeightSwitch.pol p| ≤ 20 * A ^ 2 ∧ |HeightSwitch.lin p| ≤ 20 * A ∧ HeightSwitch.errorPoly p ≤ 20 * A ^ 4
```

- `HeightSwitch.ratio_le` · line 1404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_le (n k : ℕ) {m p : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.ratio n k ≤ Real.exp (-p)
```

- `HeightSwitch.ratio_scaled` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) :
  |m ^ 2 * (HeightSwitch.ratio n k - Real.exp (-p) * (1 - p ^ 2 / (6 * m)))| ≤ Real.exp (-p) * (20 * A ^ 4) ∧
    |m * (HeightSwitch.ratio n k - Real.exp (-p))| ≤ Real.exp (-p) * (21 * A ^ 4)
```

- `HeightSwitch.kernel_bound` · line 1433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) (hM : Real.exp (-p) ≤ M) :
  |HeightSwitch.kernel n k - (HeightSwitch.leading p + HeightSwitch.corr p / m)| ≤ 1000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.quad_der` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quad_der (a b c p : ℝ) :
  HasDerivAt (fun x => Real.exp (-x) * (a * x ^ 2 + b * x + c))
    (Real.exp (-p) * (-a * p ^ 2 + (2 * a - b) * p + (b - c))) p
```

- `HeightSwitch.lead_der1` · line 1479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der1 (p : ℝ) : HasDerivAt HeightSwitch.leading (HeightSwitch.lead1 p) p
```

- `HeightSwitch.lead_der2` · line 1484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der2 (p : ℝ) : HasDerivAt HeightSwitch.lead1 (HeightSwitch.lead2 p) p
```

- `HeightSwitch.lead_der3` · line 1488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der3 (p : ℝ) : HasDerivAt HeightSwitch.lead2 (HeightSwitch.lead3 p) p
```

- `HeightSwitch.lead_der4` · line 1493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der4 (p : ℝ) : HasDerivAt HeightSwitch.lead3 (HeightSwitch.lead4 p) p
```

- `HeightSwitch.corr_der1` · line 1497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_der1 (p : ℝ) : HasDerivAt HeightSwitch.corr (HeightSwitch.corr1 p) p
```

- `HeightSwitch.corr_der2` · line 1505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_der2 (p : ℝ) : HasDerivAt HeightSwitch.corr1 (HeightSwitch.corr2 p) p
```

- `HeightSwitch.lead_bounds` · line 1513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) (he : Real.exp (-p) ≤ M) :
  |HeightSwitch.lead2 p| ≤ 200 * A ^ 2 * M ∧
    |HeightSwitch.lead3 p| ≤ 200 * A ^ 2 * M ∧ |HeightSwitch.lead4 p| ≤ 200 * A ^ 2 * M
```

- `HeightSwitch.corr_bounds` · line 1526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) (he : Real.exp (-p) ≤ M) :
  |HeightSwitch.corr1 p| ≤ 100 * A ^ 4 * M ∧ |HeightSwitch.corr2 p| ≤ 100 * A ^ 4 * M
```

- `HeightSwitch.center_bound` · line 1540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p - x| ≤ |p - z|
```

- `HeightSwitch.cubic_der` · line 1551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cubic_der (p t : ℝ) :
  HasDerivAt (fun x => HeightSwitch.cubic x (p - x)) (HeightSwitch.lead4 t * (p - t) ^ 3 / 6) t
```

- `HeightSwitch.taylor_lead` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.taylor_lead {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |HeightSwitch.lead4 x| ≤ F) :
  |HeightSwitch.leading p - HeightSwitch.cubic z (p - z)| ≤ F * (p - z) ^ 4
```

- `HeightSwitch.linear_der` · line 1576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.linear_der (p t : ℝ) :
  HasDerivAt (fun x => HeightSwitch.corr x + HeightSwitch.corr1 x * (p - x)) (HeightSwitch.corr2 t * (p - t)) t
```

- `HeightSwitch.taylor_corr` · line 1581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |HeightSwitch.corr2 x| ≤ F) :
  |HeightSwitch.corr p - (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z))| ≤ F * (p - z) ^ 2
```

- `HeightSwitch.kernel_taylor` · line 1592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : Real.exp (-p) ≤ M) (hzM : Real.exp (-z) ≤ M)
  (hd : (p - z) ^ 2 ≤ 4 * A ^ 2 / m) :
  |HeightSwitch.kernel n k -
        (HeightSwitch.cubic z (p - z) + (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z)) / m)| ≤
    5000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.avg_eq` · line 1629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m ^ 2 * c ^ 2 = m * r + t) :
  (HeightSwitch.approx z m (b / m + c) + HeightSwitch.approx z m (b / m - c)) / 2 - HeightSwitch.localTerm z m b r =
    (HeightSwitch.lead2 z * (b ^ 2 + t) / 2 + HeightSwitch.lead3 z * b * (b ^ 2 / m + 3 * m * c ^ 2) / 6 +
        HeightSwitch.corr1 z * b) /
      m ^ 2
```

- `HeightSwitch.avg_bound` · line 1636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m ^ 2 * c ^ 2 = m * r + t) (ha : 1 ≤ A) (hz : 0 ≤ z)
  (hz' : z ≤ A) (hM : Real.exp (-z) ≤ M) (hb : |b| ≤ A) (hc : m * c ^ 2 ≤ A ^ 2) (ht : |t| ≤ A ^ 2) :
  |(HeightSwitch.approx z m (b / m + c) + HeightSwitch.approx z m (b / m - c)) / 2 - HeightSwitch.localTerm z m b r| ≤
    1000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.Window.sl` · line 1666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.sl {s m L : ℝ} (self : HeightSwitch.Window s m L) : 2 ≤ s
```

- `HeightSwitch.Window.sr` · line 1667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.sr {s m L : ℝ} (self : HeightSwitch.Window s m L) : s ≤ 3
```

- `HeightSwitch.Window.ml` · line 1668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.ml {s m L : ℝ} (self : HeightSwitch.Window s m L) : 25 ≤ m
```

- `HeightSwitch.Window.ll` · line 1669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.ll {s m L : ℝ} (self : HeightSwitch.Window s m L) : 0 ≤ L
```

- `HeightSwitch.Window.near` · line 1670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.near {s m L : ℝ} (self : HeightSwitch.Window s m L) : |L ^ 2 - s * m| ≤ 8
```

- `HeightSwitch.Window.square` · line 1679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.square {s m L : ℝ} (h : HeightSwitch.Window s m L) : 2 * m - 8 ≤ L ^ 2 ∧ L ^ 2 ≤ 4 * m ∧ 1 ≤ L
```

- `HeightSwitch.radius_ge` · line 1685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.radius_ge {a : ℝ} (ha : 1 ≤ a) : 1 ≤ HeightSwitch.radius a
```

- `HeightSwitch.center_range` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.center_range {s m L a : ℝ} (h : HeightSwitch.Window s m L) (_ha : 1 ≤ a) :
  0 ≤ a ^ 2 * s ∧ a ^ 2 * s ≤ HeightSwitch.radius a ∧ Real.exp (-(a ^ 2 * s)) ≤ HeightSwitch.weight a
```

- `HeightSwitch.arg_range` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.arg_range {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  a ^ 2 ≤ HeightSwitch.qarg m (a * L + r) ∧ HeightSwitch.qarg m (a * L + r) ≤ HeightSwitch.radius a
```

- `HeightSwitch.geom_bounds` · line 1713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.geom_bounds {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  |HeightSwitch.drift s m L a r| ≤ HeightSwitch.radius a ∧
    m * HeightSwitch.tilt m L a r ^ 2 ≤ HeightSwitch.radius a ^ 2 ∧
      |4 * a ^ 2 * (L ^ 2 - s * m) * r ^ 2| ≤ HeightSwitch.radius a ^ 2
```

- `HeightSwitch.deviation` · line 1733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.deviation {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r) ^ 2 ≤ 4 * HeightSwitch.radius a ^ 2 / m
```

- `HeightSwitch.kernel_window` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_window {s m L a r : ℝ} {n k : ℕ} (hm : m = HeightSwitch.width n) (h : HeightSwitch.Window s m L)
  (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) :
  |HeightSwitch.kernel n k -
        HeightSwitch.approx (a ^ 2 * s) m (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r)| ≤
    5000 * HeightSwitch.radius a ^ 6 * HeightSwitch.weight a / m ^ 2
```

- `HeightSwitch.pair_estimate` · line 1763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pair_estimate {s m L a r : ℝ} {n k l : ℕ} (hm : m = HeightSwitch.width n) (h : HeightSwitch.Window s m L)
  (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  |(HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 - HeightSwitch.localApprox s m L a r| ≤
    6000 * HeightSwitch.radius a ^ 6 * HeightSwitch.weight a / m ^ 2
```

- `HeightSwitch.offset_ge` · line 1786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_ge (h j u v : ℕ) (hv : v ∈ range (j + 1)) : v ≤ (j + 1) * (h + 2) + u
```

- `HeightSwitch.offset_cast` · line 1792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_cast (h j u v : ℕ) (hv : v ∈ range (j + 1)) :
  ↑(HeightSwitch.offset h j u v) = (↑j + 1) * (↑h + 2) + (↑u - ↑v)
```

- `HeightSwitch.block_sum` · line 1805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  HasSum (HeightSwitch.block n h) (HeightSwitch.comparison n h)
```

- `HeightSwitch.block_avg` · line 1822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_avg (n h j : ℕ) :
  HeightSwitch.block n h j =
    ∑ u ∈ range (j + 1),
      ∑ v ∈ range (j + 1),
        (HeightSwitch.kernel n (HeightSwitch.offset h j u v) + HeightSwitch.kernel n (HeightSwitch.offset h j v u)) / 2
```

- `HeightSwitch.sum_first` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_first (n : ℕ) : ∑ i ∈ range n, ↑i = ↑n * (↑n - 1) / 2
```

- `HeightSwitch.sum_square` · line 1836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_square (n : ℕ) : ∑ i ∈ range n, ↑i ^ 2 = ↑n * (↑n - 1) * (2 * ↑n - 1) / 6
```

- `HeightSwitch.moment` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.moment (n : ℕ) : ∑ u ∈ range n, ∑ v ∈ range n, (↑u - ↑v) ^ 2 = ↑n ^ 2 * (↑n ^ 2 - 1) / 6
```

- `HeightSwitch.sum_local` · line 1855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_local (s m L : ℝ) (j : ℕ) :
  ∑ u ∈ range j, ∑ v ∈ range j, HeightSwitch.localApprox s m L (↑j) (↑u - ↑v) = HeightSwitch.model s m L ↑j
```

- `HeightSwitch.block_estimate` · line 1870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_estimate {s : ℝ} {n h j : ℕ} (hw : HeightSwitch.Window s (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.block n h j - HeightSwitch.model s (HeightSwitch.width n) (↑h + 2) (↑j + 1)| ≤
    HeightSwitch.cost (↑j + 1) / HeightSwitch.width n ^ 2
```

- `HeightSwitch.error_pos` · line 1904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.error_pos : 0 < HeightSwitch.errorConstant
```

- `HeightSwitch.cost_sum` · line 1909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cost_sum : HasSum (fun j => HeightSwitch.cost (↑j + 1)) HeightSwitch.errorConstant
```

- `HeightSwitch.bias_sum` · line 1916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bias_sum {s : ℝ} (hs : 0 < s) :
  HasSum (fun j => HeightSwitch.constantTerm s (↑j + 1)) (HeightSwitch.bias s)
```

- `HeightSwitch.slope_sum` · line 1926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_sum {s : ℝ} (hs : 0 < s) :
  HasSum (fun j => HeightSwitch.slopeTerm s (↑j + 1)) (-HeightSwitch.curvature s)
```

- `HeightSwitch.base_sum` · line 1935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HasSum (fun j => HeightSwitch.baseTerm (K ^ 2) (↑j + 1)) 0
```

- `HeightSwitch.model_sum` · line 1949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
  HasSum (fun j => HeightSwitch.model (K ^ 2) m L (↑j + 1))
    ((-HeightSwitch.curvature (K ^ 2) * (L ^ 2 - K ^ 2 * m) + HeightSwitch.bias (K ^ 2)) / m)
```

- `HeightSwitch.scale_bounds` · line 1959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
```

- `HeightSwitch.scale_curv` · line 1964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.curvature (K ^ 2) < 0
```

- `HeightSwitch.shift_formula` · line 1968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) :
  -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) n h =
    -HeightSwitch.curvature (K ^ 2) * ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n) + HeightSwitch.bias (K ^ 2)
```

- `HeightSwitch.comparison_expansion` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.comparison n h -
        -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) n h / HeightSwitch.width n| ≤
    HeightSwitch.errorConstant / HeightSwitch.width n ^ 2
```

- `HeightSwitch.comparison_sign` · line 1991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.comparison_sign (n h : ℕ) :
  HeightSwitch.comparison n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.outside_error` · line 2001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2))
  (hsep :
    HeightSwitch.errorConstant <
      -HeightSwitch.curvature (K ^ 2) * |HeightSwitch.residual (K ^ 2) n h| * HeightSwitch.width n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.exp_eight` · line 2018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_eight : 2900 ≤ Real.exp 8
```

- `HeightSwitch.exp_large` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_large : 1200000000 ≤ Real.exp 21
```

- `HeightSwitch.two_bound` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_bound {s : ℝ} (hs : 8 / 3 ≤ s) : Real.exp (-(2 ^ 2 * s)) ≤ Real.exp (-s) / 2900
```

- `HeightSwitch.tail_power` · line 2036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_power {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  (↑j + 3) ^ 10 * Real.exp (-((↑j + 3) ^ 2 * s)) ≤ Real.exp (-s) / 20000 * (1 / 2) ^ j
```

- `HeightSwitch.three_tail` · line 2064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.three_tail {s c S : ℝ} (hs : 8 / 3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : HasSum (fun j => f (↑j + 1)) S)
  (hb : ∀ (a : ℝ), 3 ≤ a → |f a| ≤ c * (a ^ 10 * Real.exp (-(a ^ 2 * s)))) :
  |S - (f 1 + f 2)| ≤ c * Real.exp (-s) / 10000
```

- `HeightSwitch.base_general` · line 2088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_general {x : ℝ} (hx : 0 < x) :
  HasSum (fun j => HeightSwitch.baseTerm (x ^ 2) (↑j + 1)) (-deriv heightDensity x)
```

- `HeightSwitch.base_small` · line 2099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_small : 0 < deriv heightDensity √(8 / 3)
```

- `HeightSwitch.scale_refined` · line 2117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  8 / 3 ≤ K ^ 2 ∧ K ^ 2 ≤ 11 / 4
```

- `HeightSwitch.test_eq` · line 2146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_eq (s q a : ℝ) :
  HeightSwitch.correctionTest s q a = HeightSwitch.polyTest s q a * Real.exp (-(a ^ 2 * s))
```

- `HeightSwitch.poly_bound` · line 2151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.poly_bound {s q a : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
  |HeightSwitch.polyTest s q a| ≤ 1000 * a ^ 10
```

- `HeightSwitch.test_bounds` · line 2187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_bounds {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  4 ≤ HeightSwitch.polyTest s 3 1 ∧
    0 ≤ HeightSwitch.polyTest s 3 2 ∧ HeightSwitch.polyTest s 4 1 ≤ -4 ∧ HeightSwitch.polyTest s 4 2 ≤ 7000
```

- `HeightSwitch.test_tail` · line 2201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_tail {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  |-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q) -
        (HeightSwitch.polyTest s q 1 * Real.exp (-s) + HeightSwitch.polyTest s q 2 * Real.exp (-(2 ^ 2 * s)))| ≤
    1000 * Real.exp (-s) / 10000
```

- `HeightSwitch.shift_range` · line 2217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  3 ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ 4
```

- `HeightSwitch.boundary_window` · line 2244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn :
    n = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ∨
      n + 1 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h)
  (hn' : 25 ≤ HeightSwitch.width n) : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)
```

- `HeightSwitch.near_iff` · line 2260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.CloseChecks (K ^ 2) ↔ HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)))
```

- `HeightSwitch.reduction` · line 2281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.CloseChecks (K ^ 2) ↔
    ∀ (n : ℕ),
      1 ≤ n →
        0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧
          ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.from_close` · line 2289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.from_close
  (ht : ∀ (K : ℝ), 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K → HeightSwitch.CloseChecks (K ^ 2)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.wave_positive` · line 2302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h + 1) : 0 < HeightSwitch.wave h i
```

- `HeightSwitch.wave_zero` · line 2308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_zero (h : ℕ) : HeightSwitch.wave h 0 = 0
```

- `HeightSwitch.wave_end` · line 2310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_end (h : ℕ) : HeightSwitch.wave h (h + 2) = 0
```

- `HeightSwitch.rate_pos` · line 2316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < HeightSwitch.rate h
```

- `HeightSwitch.rate_lt` · line 2324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rate_lt (h : ℕ) : HeightSwitch.rate h < HeightSwitch.rate (h + 1)
```

- `HeightSwitch.wave_step` · line 2332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_step (h i : ℕ) (hi : 0 < i) :
  HeightSwitch.wave h (i - 1) + HeightSwitch.wave h (i + 1) = HeightSwitch.rate h * HeightSwitch.wave h i
```

- `HeightSwitch.W_reach` · line 2340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h + 1) (ht : i ≤ t + 1)
  (hp : i % 2 = (t + 1) % 2) : 0 < HeightSwitch.W h t i
```

- `HeightSwitch.W_upper` · line 2350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_upper (h t i : ℕ) (hi : i ≤ h + 2) :
  ↑(HeightSwitch.W h t i) * HeightSwitch.wave h 1 ≤ HeightSwitch.rate h ^ t * HeightSwitch.wave h i
```

- `HeightSwitch.W_lower` · line 2370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h + 2) (hp : i % 2 = (t + 1) % 2) :
  HeightSwitch.rate h ^ t * HeightSwitch.wave h i ≤ ↑(HeightSwitch.W h (2 * h + t) i)
```

- `HeightSwitch.W_return_upper` · line 2386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return_upper (h t : ℕ) : ↑(HeightSwitch.W h t 1) ≤ HeightSwitch.rate h ^ t
```

- `HeightSwitch.W_growth` · line 2389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_growth (h : ℕ) (hh : 1 ≤ h) :
  ∃ n, h < n ∧ HeightSwitch.W h (2 * n) 1 * 2 < HeightSwitch.W (h + 1) (2 * n) 1
```

- `HeightSwitch.eventually_win` · line 2405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventually_win (h : ℕ) (hh : 1 ≤ h) :
  ∀ᶠ (n : ℕ) in Filter.atTop, dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.mode_unbounded` · line 2416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_unbounded : Filter.Tendsto modalHeight Filter.atTop Filter.atTop
```

- `HeightSwitch.stable_sign` · line 2427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    ∀ (n : ℕ),
      h < n →
        ε ≤ |HeightSwitch.residual (K ^ 2) n h| →
          |HeightSwitch.residual (K ^ 2) n h| ≤ 3 →
            (dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.residual (K ^ 2) n h ≤ 0)
```

- `HeightSwitch.wide_boundary` · line 2458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5) {h : ℕ} (hh : 2 ≤ h) :
  h + 1 < HeightSwitch.boundary s q h
```

- `HeightSwitch.straddle` · line 2464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ HeightSwitch.boundary s q h) :
  s * (↑(HeightSwitch.boundary s q h) - 1) + q < (↑h + 2) ^ 2 ∧ (↑h + 2) ^ 2 ≤ s * ↑(HeightSwitch.boundary s q h) + q
```

- `HeightSwitch.stable_comparisons` · line 2471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.stable_comparisons {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε)
  (hε' : ε ≤ 1 / 4) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    ∀ (n : ℕ),
      h < n →
        (HeightSwitch.residual (K ^ 2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
          (ε < HeightSwitch.residual (K ^ 2) n h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.mode_straddles` · line 2521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_straddles {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (↑(modalHeight n) + 1) ^ 2 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) + ε ∧
      K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) - ε < (↑(modalHeight n) + 2) ^ 2
```

- `HeightSwitch.eventual_floor_bounds` · line 2550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventual_floor_bounds {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) - ε) - 1⌋ ≤ ↑(modalHeight n) ∧
      ↑(modalHeight n) ≤ ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) + ε) - 1⌋
```

- `HeightSwitch.formula_cross` · line 2569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_cross {s q r : ℝ} (hf : HeightSwitch.Formula s q r) {n h : ℕ} (hn : 1 ≤ n) (hh : r ≤ ↑h + 1) :
  h < modalHeight n ↔ (↑h + 1 - r) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.mode_cross` · line 2577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_cross {s q : ℝ} {n h : ℕ} (h₁ : (↑(modalHeight n) + 1) ^ 2 ≤ s * ↑n + q + 1)
  (h₂ : s * ↑n + q - 1 < (↑(modalHeight n) + 2) ^ 2) :
  ((↑h + 2) ^ 2 ≤ s * ↑n + q - 1 → h < modalHeight n) ∧ (h < modalHeight n → (↑h + 2) ^ 2 ≤ s * ↑n + q + 1)
```

- `HeightSwitch.formula_dist` · line 2592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_dist {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) :
  ∀ᶠ (h : ℕ) in Filter.atTop, |(↑h + 1 - r) ^ 2 - (↑h + 2) ^ 2 - (q - HeightSwitch.shiftQ (K ^ 2))| ≤ 4
```

- `HeightSwitch.forced_r` · line 2625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_r {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) : r = -1
```

- `HeightSwitch.circle_return` · line 2643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.circle_return (x : HeightSwitch.Circle) :
  ∃ f, Filter.Tendsto f Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun i => f i • x) Filter.atTop (nhds 0)
```

- `HeightSwitch.square_return` · line 2666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.square_return (x : HeightSwitch.Circle) (N : ℕ) : 0 ∈ closure {y | ∃ m, N ≤ m ∧ m ^ 2 • x = y}
```

- `HeightSwitch.tiny_square` · line 2697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) : ∃ m, N ≤ m ∧ ∃ z, |↑m ^ 2 * α - ↑z| < δ
```

- `HeightSwitch.square_grid` · line 2706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1) (hs' : d < δ ^ 2 / 8) (ht : 1 ≤ t)
  (ht' : t < 2) : ∃ k, 1 ≤ k ∧ |↑k ^ 2 * d - t| < δ
```

- `HeightSwitch.signed_grid` · line 2734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0) (hs : |d| < 1) (hs' : |d| < δ ^ 2 / 8) :
  ∃ k, 1 ≤ k ∧ ∃ j, |↑k ^ 2 * d - ↑j - β| < δ
```

- `HeightSwitch.irrational_squares` · line 2755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
  ∃ L, N ≤ L ∧ ∃ n, |↑L ^ 2 * α - ↑n - β| < δ
```

- `HeightSwitch.gap_hits` · line 2771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s) (huv : u < v) (N : ℕ) :
  ∃ n h, N ≤ n ∧ u < (↑h + 2) ^ 2 - s * ↑n ∧ (↑h + 2) ^ 2 - s * ↑n < v
```

- `HeightSwitch.forced_q` · line 2791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hi : Irrational (K ^ 2))
  (hf : HeightSwitch.Formula (K ^ 2) q r) : q = HeightSwitch.shiftQ (K ^ 2)
```

- `HeightSwitch.exact_criterion` · line 2817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hi : Irrational (K ^ 2)) :
  (∃ J q r, J ∈ Set.Ioi 0 ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧ HeightSwitch.Formula (J ^ 2) q r) ↔
    HeightSwitch.CloseChecks (K ^ 2)
```

- `HeightSwitch.loss2_step` · line 2836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss2_step (m k : ℝ) (hm : 0 < m) :
  HeightSwitch.loss2 m (k + 1) =
    HeightSwitch.loss2 m k +
      (2 * HeightSwitch.gap m k + 2 * HeightSwitch.gap m k ^ 3 / 3 + 2 * HeightSwitch.gap m k ^ 5 / 5)
```

- `HeightSwitch.log_step2` · line 2844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5) - 3 * v ^ 7) ≤ (1 - v) / (1 + v) ∧
    (1 - v) / (1 + v) ≤ Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5))
```

- `HeightSwitch.seventh` · line 2857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  3 * k ^ 8 / m ^ 7 + 3 * HeightSwitch.gap m k ^ 7 ≤ 3 * (k + 1) ^ 8 / m ^ 7
```

- `HeightSwitch.ratio_sandwich` · line 2866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_sandwich (n k : ℕ) (hk : 2 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k - 3 * ↑k ^ 8 / HeightSwitch.width n ^ 7) ≤
      HeightSwitch.ratio n k ∧
    HeightSwitch.ratio n k ≤ Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k)
```

- `HeightSwitch.loss2_cast` · line 2888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss2_cast (m k c : ℝ) (hm : 0 < m) :
  -HeightSwitch.loss2 m k - c * k ^ 8 / m ^ 7 =
    -HeightSwitch.qarg m k +
      (-HeightSwitch.qarg m k ^ 2 / 6 / m + HeightSwitch.logFix (HeightSwitch.qarg m k) m⁻¹ c / m ^ 2)
```

- `HeightSwitch.exp_small_limit` · line 2899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_small_limit {ι : Type} {l : Filter ι} {m u v : ι → ℝ} {U V : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hu : Filter.Tendsto u l (nhds U)) (hv : Filter.Tendsto v l (nhds V)) :
  Filter.Tendsto (fun i => m i ^ 2 * (Real.exp (u i / m i + v i / m i ^ 2) - (1 + u i / m i))) l (nhds (V + U ^ 2 / 2))
```

- `HeightSwitch.exp_ratio_limit` · line 2936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_ratio_limit {ι : Type} {l : Filter ι} {m p : ι → ℝ} {z : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hp : Filter.Tendsto p l (nhds z)) (c : ℝ) :
  Filter.Tendsto
    (fun i =>
      m i ^ 2 *
        (Real.exp (-p i + (-p i ^ 2 / 6 / m i + HeightSwitch.logFix (p i) (m i)⁻¹ c / m i ^ 2)) -
          Real.exp (-p i) * (1 - p i ^ 2 / (6 * m i))))
    l (nhds (Real.exp (-z) * HeightSwitch.bSecond z))
```

- `HeightSwitch.bin_second` · line 2957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_second {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z)) :
  Filter.Tendsto
    (fun i =>
      have w := HeightSwitch.width (n i);
      have t := HeightSwitch.qarg w ↑(k i);
      w ^ 2 * (HeightSwitch.ratio (n i) (k i) - Real.exp (-t) * (1 - t ^ 2 / (6 * w))))
    l (nhds (Real.exp (-z) * HeightSwitch.bSecond z))
```

- `HeightSwitch.kernel_second` · line 2981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_second {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z)) :
  Filter.Tendsto
    (fun i =>
      have w := HeightSwitch.width (n i);
      have t := HeightSwitch.qarg w ↑(k i);
      w ^ 2 * (HeightSwitch.kernel (n i) (k i) - (HeightSwitch.leading t + HeightSwitch.corr t / w)))
    l (nhds (HeightSwitch.kernel2 z))
```

- `HeightSwitch.remainder_point` · line 3020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ) (hf : ∀ (x : ℝ), HasDerivAt f (ψ x * G x) x)
  (hg : ∀ (x : ℝ), HasDerivAt g (G x) x) (hn : ∀ (x : ℝ), p ≠ x → G x ≠ 0) :
  ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `HeightSwitch.fourth_remainder` · line 3043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fourth_remainder (p z : ℝ) :
  ∃ c ∈ Set.uIcc z p, HeightSwitch.leading p - HeightSwitch.cubic z (p - z) = HeightSwitch.lead4 c * ((p - z) ^ 4 / 24)
```

- `HeightSwitch.second_remainder` · line 3059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.second_remainder (p z : ℝ) :
  ∃ c ∈ Set.uIcc z p,
    HeightSwitch.corr p - (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z)) =
      HeightSwitch.corr2 c * ((p - z) ^ 2 / 2)
```

- `HeightSwitch.tendsto_mid` · line 3068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tendsto_mid {ι : Type} {l : Filter ι} {p : ι → ℝ} {z : ℝ} {c : ι → ℝ} (hp : Filter.Tendsto p l (nhds z))
  (hc : ∀ (i : ι), c i ∈ Set.uIcc z (p i)) : Filter.Tendsto c l (nhds z)
```

- `HeightSwitch.point_limit` · line 3078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.point_limit {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ} {D : ℝ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z))
  (hd :
    Filter.Tendsto (fun i => HeightSwitch.width (n i) * (HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i) - z) ^ 2) l
      (nhds D)) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.kernel (n i) (k i) -
          HeightSwitch.approx z (HeightSwitch.width (n i)) (HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i) - z)))
    l (nhds (HeightSwitch.pointCorrection z D))
```

- `HeightSwitch.tilt_square_limit` · line 3100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tilt_square_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => m i * HeightSwitch.tilt (m i) (L i) a r ^ 2) l (nhds (4 * (a ^ 2 * s) * r ^ 2))
```

- `HeightSwitch.tendsto_zero_sq` · line 3111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tendsto_zero_sq {ι : Type} {l : Filter ι} {u : ι → ℝ} (hu : Filter.Tendsto (fun i => u i ^ 2) l (nhds 0)) :
  Filter.Tendsto u l (nhds 0)
```

- `HeightSwitch.tilt_limit` · line 3118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tilt_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => HeightSwitch.tilt (m i) (L i) a r) l (nhds 0)
```

- `HeightSwitch.drift_limit` · line 3126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.drift_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ}
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => HeightSwitch.drift s (m i) (L i) a r) l (nhds (a ^ 2 * w + r ^ 2))
```

- `HeightSwitch.offset_limit` · line 3130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_limit {ι : Type} {l : Filter ι} {n k : ι → ℕ} {L : ι → ℝ} {s w a r : ℝ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * HeightSwitch.width (n i)) l (nhds w))
  (hk : ∀ (i : ι), ↑(k i) = a * L i + r) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.kernel (n i) (k i) -
          HeightSwitch.approx (a ^ 2 * s) (HeightSwitch.width (n i))
            (HeightSwitch.drift s (HeightSwitch.width (n i)) (L i) a r / HeightSwitch.width (n i) +
              HeightSwitch.tilt (HeightSwitch.width (n i)) (L i) a r)))
    l (nhds (HeightSwitch.pointCorrection (a ^ 2 * s) (4 * (a ^ 2 * s) * r ^ 2)))
```

- `HeightSwitch.extra_limit` · line 3173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.extra_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hpos : ∀ (i : ι), 0 < m i)
  (hm : Filter.Tendsto m l Filter.atTop) (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto
    (fun i =>
      have b := HeightSwitch.drift s (m i) (L i) a r;
      have c := HeightSwitch.tilt (m i) (L i) a r;
      m i ^ 2 *
        ((HeightSwitch.approx (a ^ 2 * s) (m i) (b / m i + c) + HeightSwitch.approx (a ^ 2 * s) (m i) (b / m i - c)) /
            2 -
          HeightSwitch.localApprox s (m i) (L i) a r))
    l (nhds (HeightSwitch.extra (a ^ 2 * s) (a ^ 2 * w + r ^ 2) (4 * (a ^ 2 * s) * r ^ 2) (4 * a ^ 2 * w * r ^ 2)))
```

- `HeightSwitch.pair_limit` · line 3204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pair_limit {ι : Type} {l : Filter ι} {n k : ι → ℕ} {L : ι → ℝ} {s w a r : ℝ} {k' : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * HeightSwitch.width (n i)) l (nhds w))
  (hk : ∀ (i : ι), ↑(k i) = a * L i + r) (hk' : ∀ (i : ι), ↑(k' i) = a * L i - r) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        ((HeightSwitch.kernel (n i) (k i) + HeightSwitch.kernel (n i) (k' i)) / 2 -
          HeightSwitch.localApprox s (HeightSwitch.width (n i)) (L i) a r))
    l (nhds (HeightSwitch.coefficient s w a r))
```

- `HeightSwitch.block_limit` · line 3232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_limit {ι : Type} {l : Filter ι} {n : ι → ℕ} {s w : ℝ} {h : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => (↑(h i) + 2) ^ 2 - s * HeightSwitch.width (n i)) l (nhds w)) (j : ℕ) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.block (n i) (h i) j - HeightSwitch.model s (HeightSwitch.width (n i)) (↑(h i) + 2) (↑j + 1)))
    l (nhds (HeightSwitch.blockCorrection s w j))
```

- `HeightSwitch.second_expansion` · line 3250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.second_expansion {ι : Type} {l : Filter ι} {n : ι → ℕ} {w : ℝ} {h : ι → ℕ} {K : ℝ} (hk : 0 < K)
  (hK : IsMaxOn heightDensity (Set.Ioi 0) K) (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => (↑(h i) + 2) ^ 2 - K ^ 2 * HeightSwitch.width (n i)) l (nhds w))
  (hh : ∀ᶠ (i : ι) in l, 1 ≤ h i ∧ h i < n i ∧ HeightSwitch.Window (K ^ 2) (HeightSwitch.width (n i)) (↑(h i) + 2)) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.comparison (n i) (h i) -
          -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) (n i) (h i) / HeightSwitch.width (n i)))
    l (nhds (HeightSwitch.nextCoeff (K ^ 2) w))
```

- `HeightSwitch.exp_eight_up` · line 3273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_eight_up : Real.exp (8 + 7 / 100) ≤ 3400
```

- `HeightSwitch.two_lower` · line 3282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_lower {s : ℝ} (hs : s ≤ 269 / 100) : Real.exp (-s) / 3400 ≤ Real.exp (-(2 ^ 2 * s))
```

- `HeightSwitch.base_tail` · line 3288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_tail {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  |-deriv heightDensity √s -
        (HeightSwitch.pol s * Real.exp (-s) + 4 * HeightSwitch.pol (2 ^ 2 * s) * Real.exp (-(2 ^ 2 * s)))| ≤
    100 * Real.exp (-s) / 10000
```

- `HeightSwitch.sharp_scale` · line 3313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  267 / 100 ≤ K ^ 2 ∧ K ^ 2 ≤ 269 / 100
```

- `HeightSwitch.sharp_tests` · line 3336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_tests {s : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) :
  -102 / 100 ≤ HeightSwitch.polyTest s (354 / 100) 1 ∧
    3900 ≤ HeightSwitch.polyTest s (354 / 100) 2 ∧
      HeightSwitch.polyTest s (365 / 100) 1 ≤ -174 / 100 ∧ HeightSwitch.polyTest s (365 / 100) 2 ≤ 4600
```

- `HeightSwitch.sharp_shift` · line 3350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  354 / 100 ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ 365 / 100
```

- `HeightSwitch.coeff_plain` · line 3381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.coeff_plain (s w a r : ℝ) :
  HeightSwitch.coefficient s w a r = HeightSwitch.plain s w a r * Real.exp (-(a ^ 2 * s))
```

- `HeightSwitch.abs_monomial` · line 3386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a) (hr : |r| ≤ a) (i j k l : ℕ)
  (hk : k + l ≤ 12) :
  -(3 ^ i * 4 ^ j * a ^ 12) ≤ s ^ i * w ^ j * a ^ k * r ^ l ∧ s ^ i * w ^ j * a ^ k * r ^ l ≤ 3 ^ i * 4 ^ j * a ^ 12
```

- `HeightSwitch.plain_bound` · line 3398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  |HeightSwitch.plain s w a r| ≤ 20000 * a ^ 12
```

- `HeightSwitch.block_plain` · line 3437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_plain (s q : ℝ) (j : ℕ) :
  HeightSwitch.blockCorrection s (q - 5 * s / 2) j = HeightSwitch.plainBlock s q j * Real.exp (-((↑j + 1) ^ 2 * s))
```

- `HeightSwitch.shifted_bound` · line 3441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shifted_bound {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) (i j : ℕ) :
  -((1 / 100) ^ i * (6 / 100) ^ j) ≤ (s - 268 / 100) ^ i * (q - 36 / 10) ^ j ∧
    (s - 268 / 100) ^ i * (q - 36 / 10) ^ j ≤ (1 / 100) ^ i * (6 / 100) ^ j
```

- `HeightSwitch.eval_block_0` · line 3450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_0 (s q : ℝ) :
  HeightSwitch.plainBlock s q 0 =
    2 * s ^ 2 * q ^ 2 + -44 / 3 * s ^ 3 * q + 3001 / 120 * s ^ 4 + -14 * s * q ^ 2 + 153 / 2 * s ^ 2 * q +
                        -2119 / 20 * s ^ 3 +
                      35 / 2 * q ^ 2 +
                    -205 / 2 * s * q +
                  1175 / 8 * s ^ 2 +
                2 / 3 * s ^ 4 * q +
              -21 / 10 * s ^ 5 +
            20 * q +
          -199 / 4 * s +
        9 / 4 +
      1 / 18 * s ^ 6
```

- `HeightSwitch.bound_block_0` · line 3470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_0 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 0 ≤ 51 / 100
```

- `HeightSwitch.eval_block_1` · line 3477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_1 (s q : ℝ) :
  HeightSwitch.plainBlock s q 1 =
    2048 * s ^ 2 * q ^ 2 + -57344 / 3 * s ^ 3 * q + 30336 * s ^ 2 * q + 675968 / 15 * s ^ 4 + -323136 / 5 * s ^ 3 +
                        32680 * s ^ 2 +
                      -3584 * s * q ^ 2 +
                    -13280 * s * q +
                  -4696 * s +
                1120 * q ^ 2 +
              1160 * q +
            84 +
          8192 / 3 * s ^ 4 * q +
        -169984 / 15 * s ^ 5 +
      8192 / 9 * s ^ 6
```

- `HeightSwitch.bound_block_1` · line 3497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_1 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 1 ≤ -2600
```

- `HeightSwitch.eval_block_2` · line 3504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_2 (s q : ℝ) :
  HeightSwitch.plainBlock s q 2 =
    118098 * s ^ 2 * q ^ 2 + -1495908 * s ^ 3 * q + 2473497 / 2 * s ^ 2 * q + 195537483 / 40 * s ^ 4 +
                          -78229719 / 20 * s ^ 3 +
                        8690895 / 8 * s ^ 2 +
                      -91854 * s * q ^ 2 +
                    -557685 / 2 * s * q +
                  -347679 / 4 * s +
                25515 / 2 * q ^ 2 +
              12960 * q +
            3561 / 4 +
          354294 * s ^ 4 * q +
        -20608101 / 10 * s ^ 5 +
      531441 / 2 * s ^ 6
```

- `HeightSwitch.bound_block_2` · line 3524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_2 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 2 ≤ 0
```

- `HeightSwitch.correction_tail` · line 3531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.correction_tail {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  20000 * (↑j + 4) ^ 14 * Real.exp (-((↑j + 4) ^ 2 * s)) ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.tail_actual` · line 3560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_actual {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) (j : ℕ) :
  |HeightSwitch.blockCorrection s (q - 5 * s / 2) (j + 3)| ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.correction_neg` · line 3588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.nextCoeff (K ^ 2) (HeightSwitch.shiftQ (K ^ 2) - 5 * K ^ 2 / 2) < 0
```

- `HeightSwitch.tau_pos` · line 3624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 0 < HeightSwitch.tau (K ^ 2)
```

- `HeightSwitch.focus_rows` · line 3636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_rows (s : ℝ) : Filter.Tendsto Prod.fst (HeightSwitch.focus s) Filter.atTop
```

- `HeightSwitch.width_top` · line 3639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.width_top : Filter.Tendsto HeightSwitch.width Filter.atTop Filter.atTop
```

- `HeightSwitch.focus_mem` · line 3645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_mem (s : ℝ) : ∀ᶠ (p : ℕ × ℕ) in HeightSwitch.focus s, p ∈ HeightSwitch.closeSet s
```

- `HeightSwitch.focus_zero` · line 3649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun p => HeightSwitch.residual (K ^ 2) p.1 p.2) (HeightSwitch.focus (K ^ 2)) (nhds 0)
```

- `HeightSwitch.focus_limit` · line 3663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun p => HeightSwitch.normalized (K ^ 2) p.1 p.2 - HeightSwitch.scaled (K ^ 2) p.1 p.2)
    (HeightSwitch.focus (K ^ 2)) (nhds (-HeightSwitch.tau (K ^ 2)))
```

- `HeightSwitch.normalized_sign` · line 3684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) :
  HeightSwitch.normalized (K ^ 2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.close_estimate` · line 3690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (h : ℕ),
      (n, h) ∈ HeightSwitch.closeSet (K ^ 2) →
        (HeightSwitch.scaled (K ^ 2) n h < HeightSwitch.tau (K ^ 2) - ε →
            dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
          (HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.scaled (K ^ 2) n h →
            dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.near_close` · line 3706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)) (he : HeightSwitch.Near (K ^ 2) n h) :
  (n, h) ∈ HeightSwitch.closeSet (K ^ 2)
```

- `HeightSwitch.timely` · line 3717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
    dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.grid_facts` · line 3743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 2 ≤ h) :
  h < HeightSwitch.previous (K ^ 2) h ∧
    0 < HeightSwitch.remainder (K ^ 2) h ∧
      HeightSwitch.remainder (K ^ 2) h ≤ 1 ∧
        HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h = K ^ 2 * HeightSwitch.remainder (K ^ 2) h ∧
          HeightSwitch.grid (K ^ 2) h ≤ HeightSwitch.scaled (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ∧
            HeightSwitch.scaled (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ≤
              HeightSwitch.grid (K ^ 2) h + 8 * HeightSwitch.remainder (K ^ 2) h
```

- `HeightSwitch.previous_estimate` · line 3770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.previous (K ^ 2) h;
    (HeightSwitch.grid (K ^ 2) h < HeightSwitch.tau (K ^ 2) - ε → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
      (HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.grid (K ^ 2) h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.rational_spacing` · line 3813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_spacing {s : ℝ} (hr : ¬Irrational s) :
  ∃ d, 0 < d ∧ ∀ (n h : ℕ), 0 < HeightSwitch.residual s n h → d ≤ HeightSwitch.residual s n h
```

- `HeightSwitch.rational_grid` · line 3834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hr : ¬Irrational (K ^ 2)) :
  Filter.Tendsto (HeightSwitch.grid (K ^ 2)) Filter.atTop Filter.atTop
```

- `HeightSwitch.required_grid_gap` · line 3853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : ∃ J q r, J ∈ Set.Ioi 0 ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧ HeightSwitch.Formula (J ^ 2) q r) (ε : ℝ) :
  0 < ε → ∀ᶠ (h : ℕ) in Filter.atTop, HeightSwitch.tau (K ^ 2) - ε ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.eventual_switches` · line 3867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε)
  (hg : ∀ᶠ (h : ℕ) in Filter.atTop, HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.grid (K ^ 2) h) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
    dyckHeightCount n h < dyckHeightCount n (h + 1) ∧ dyckHeightCount (n - 1) (h + 1) ≤ dyckHeightCount (n - 1) h
```

- `HeightSwitch.all_large_columns` · line 3876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (h : ℕ),
      1 ≤ h →
        h < n →
          (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n →
              dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
            (n + 1 < HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h →
              dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.eventually_unimodal` · line 3901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (i j : ℕ),
      1 ≤ i →
        i < j →
          j < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i → dyckHeightCount n (j + 1) ≤ dyckHeightCount n j
```

- `HeightSwitch.between_rows` · line 3915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    HeightSwitch.guess (K ^ 2) n ≤ ↑(modalHeight n) ∧ ↑(modalHeight n) ≤ HeightSwitch.guess (K ^ 2) (n + 1)
```

- `HeightSwitch.guess_step` · line 3939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
  HeightSwitch.guess (K ^ 2) (n + 1) ≤ HeightSwitch.guess (K ^ 2) n + 1
```

- `HeightSwitch.guess_mono` · line 3958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (HeightSwitch.guess s)
```

- `HeightSwitch.exceptions` · line 3965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ H, ∀ (N : ℕ), ↑(HeightSwitch.misses (K ^ 2) N) ≤ ↑H + √(K ^ 2 * ↑N + HeightSwitch.shiftQ (K ^ 2))
```

- `HeightSwitch.density_one` · line 3995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun N => ↑(HeightSwitch.misses (K ^ 2) N) / ↑N) Filter.atTop (nhds 0)
```

- `HeightSwitch.fastB_cast` · line 4027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fastB_cast (n k : ℕ) : ↑(HeightSwitch.fastB n k) = HeightSwitch.B n ↑k
```

- `HeightSwitch.double_diff` · line 4033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.double_diff (n : ℕ) (k : ℤ) :
  (2 * ↑n + 1) * (2 * ↑n + 2) * HeightSwitch.diff (HeightSwitch.B n) k =
    (4 * ↑k ^ 2 - (2 * ↑n + 2)) * HeightSwitch.B (n + 1) k
```

- `HeightSwitch.unit_cast` · line 4044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unit_cast (n a j : ℕ) :
  ↑(HeightSwitch.unitTerm n (a + 2) (j + 1)) =
    (2 * ↑n + 1) * (2 * ↑n + 2) * HeightSwitch.diff (HeightSwitch.B n) ((↑j + 1) * (↑a + 2))
```

- `HeightSwitch.fastSum_eq` · line 4052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fastSum_eq (n L u : ℕ) :
  ↑(HeightSwitch.fastSum n L u) = ∑ j ∈ range u, ↑(HeightSwitch.unitTerm n L (j + 1))
```

- `HeightSwitch.strip_eq` · line 4058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.strip_eq (n a : ℕ) :
  ↑(HeightSwitch.strip n a) =
    (2 * ↑n + 1) * (2 * ↑n + 2) * (HeightSwitch.B n 0 - HeightSwitch.B n 1 - ↑(HeightSwitch.W a (2 * n) 1))
```

- `HeightSwitch.sign_exact` · line 4069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  HeightSwitch.signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.exp_interval` · line 4081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_interval {x : ℝ} (hx : |x| ≤ 1) :
  have S := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040;
  S - x ^ 8 / 30000 ≤ Real.exp x ∧ Real.exp x ≤ S + x ^ 8 / 30000
```

- `HeightSwitch.exp_close_bounds` · line 4095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_close_bounds {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  (31023325 / 10000 ≤ Real.exp (3 * s) ∧ Real.exp (3 * s) ≤ 31023328 / 10000) ∧
    2047000000 ≤ Real.exp (8 * s) ∧ Real.exp (8 * s) ≤ 2048000000
```

- `HeightSwitch.four_tail` · line 4128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.four_tail {s c S : ℝ} (hs : 8 / 3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : HasSum (fun j => f (↑j + 1)) S)
  (hb : ∀ (a : ℝ), 4 ≤ a → |f a| ≤ c * (a ^ 10 * Real.exp (-(a ^ 2 * s)))) :
  |S - (f 1 + f 2 + f 3)| ≤ c * Real.exp (-s) / 2500000000
```

- `HeightSwitch.rel_exp` · line 4159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rel_exp {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  Real.exp (-s) / 3102.3328 ≤ Real.exp (-(2 ^ 2 * s)) ∧
    Real.exp (-(2 ^ 2 * s)) ≤ Real.exp (-s) / 3102.3325 ∧
      Real.exp (-s) / 2048000000 ≤ Real.exp (-(3 ^ 2 * s)) ∧ Real.exp (-(3 ^ 2 * s)) ≤ Real.exp (-s) / 2047000000
```

- `HeightSwitch.base_tail3` · line 4167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_tail3 {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  |-deriv heightDensity √s -
        (HeightSwitch.pol s * Real.exp (-s) + 4 * HeightSwitch.pol (2 ^ 2 * s) * Real.exp (-(2 ^ 2 * s)) +
          9 * HeightSwitch.pol (3 ^ 2 * s) * Real.exp (-(3 ^ 2 * s)))| ≤
    100 * Real.exp (-s) / 2500000000
```

- `HeightSwitch.precise_scale` · line 4194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.sLo ≤ K ^ 2 ∧ K ^ 2 ≤ HeightSwitch.sHi
```

- `HeightSwitch.tight_tests` · line 4226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tight_tests {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  -1.37235 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 1 ∧
    4257.33 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 2 ∧
      355700 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 3 ∧
        HeightSwitch.polyTest s HeightSwitch.qHi 1 ≤ -1.37264 ∧
          HeightSwitch.polyTest s HeightSwitch.qHi 2 ≤ 4257.46 ∧ HeightSwitch.polyTest s HeightSwitch.qHi 3 ≤ 355800
```

- `HeightSwitch.test_tail3` · line 4242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_tail3 {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  |-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q) -
        (HeightSwitch.polyTest s q 1 * Real.exp (-s) + HeightSwitch.polyTest s q 2 * Real.exp (-(2 ^ 2 * s)) +
          HeightSwitch.polyTest s q 3 * Real.exp (-(3 ^ 2 * s)))| ≤
    1000 * Real.exp (-s) / 2500000000
```

- `HeightSwitch.precise_shift` · line 4260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.qLo ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ HeightSwitch.qHi
```

- `HeightSwitch.segment_spec` · line 4298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.segment_spec (a j : ℕ) (hs : HeightSwitch.segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a + j) :
  HeightSwitch.verify h = true
```

- `HeightSwitch.checked_row` · line 4308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 1 ≤ h)
  (hv : HeightSwitch.verify h = true) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h = HeightSwitch.firstRow h ∧
    h + 1 < HeightSwitch.firstRow h ∧
      dyckHeightCount (HeightSwitch.firstRow h) h < dyckHeightCount (HeightSwitch.firstRow h) (h + 1) ∧
        dyckHeightCount (HeightSwitch.firstRow h - 1) (h + 1) ≤ dyckHeightCount (HeightSwitch.firstRow h - 1) h
```

- `HeightSwitch.quartic_pos` · line 4340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quartic_pos {n : ℕ} {k : ℤ} (hk : 11 * (↑n + 2) ≤ 4 * ↑k ^ 2) : 0 < HeightSwitch.quartic n k
```

- `HeightSwitch.descending_tail` · line 4351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11 * (n + 2) ≤ 4 * (h + 2) ^ 2) :
  dyckHeightCount n (h + 1) ≤ dyckHeightCount n h
```

- `HeightSwitch.win_of_check` · line 4377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (hv : HeightSwitch.verify h = true) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.tail_agrees` · line 4388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (ht : 11 * (n + 2) ≤ 4 * (h + 2) ^ 2) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.first_segment` · line 4398 · verified · axioms `propext`

```lean
HeightSwitch.first_segment : HeightSwitch.segment 1 64 = true
```

- `HeightSwitch.second_segment` · line 4400 · verified · axioms `propext`

```lean
HeightSwitch.second_segment : HeightSwitch.segment 65 36 = true
```

- `HeightSwitch.verified_prefix` · line 4402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : HeightSwitch.verify h = true
```

- `HeightSwitch.prefix_comparison` · line 4407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (hu : n ≤ 3855) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.prefix_formula` · line 4416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : n ≤ 3855) : 0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Bounds.S_pos` · line 4450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.S_pos : 0 < ↑HeightSwitch.Bounds.S
```

- `HeightSwitch.Bounds.Fits.whole` · line 4461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.whole (a : ℕ) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.whole a) ↑a
```

- `HeightSwitch.Bounds.Fits.add` · line 4482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.add {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a + b) (x + y)
```

- `HeightSwitch.Bounds.Fits.neg` · line 4487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.neg {a : HeightSwitch.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Bounds.Fits a x) :
  HeightSwitch.Bounds.Fits (-a) (-x)
```

- `HeightSwitch.Bounds.Fits.sub` · line 4492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.sub {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a - b) (x - y)
```

- `HeightSwitch.Bounds.down_le` · line 4494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.down_le (a b : ℤ) (hb : 0 < ↑b) : ↑(HeightSwitch.Bounds.down a b) * ↑b ≤ ↑a
```

- `HeightSwitch.Bounds.le_up` · line 4498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.le_up (a b : ℤ) (hb : 0 < ↑b) : ↑a ≤ ↑(HeightSwitch.Bounds.up a b) * ↑b
```

- `HeightSwitch.Bounds.Fits.div` · line 4505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.div {a : HeightSwitch.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Bounds.Fits a x) (n : ℕ)
  (hn : 0 < n) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.shrink a n) (x / ↑n)
```

- `HeightSwitch.Bounds.mul_corners` · line 4514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.mul_corners {x y p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
  min (min (p * u) (p * v)) (min (q * u) (q * v)) ≤ x * y ∧ x * y ≤ max (max (p * u) (p * v)) (max (q * u) (q * v))
```

- `HeightSwitch.Bounds.Fits.mul` · line 4529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.mul {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a * b) (x * y)
```

- `HeightSwitch.Bounds.compute_fits` · line 4575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.compute_fits {z b D T x e i j k : ℝ} {z' b' D' T' x' e' i' j' k' : HeightSwitch.Bounds.Box}
  (hz : HeightSwitch.Bounds.Fits z' z) (hb : HeightSwitch.Bounds.Fits b' b) (hD : HeightSwitch.Bounds.Fits D' D)
  (hT : HeightSwitch.Bounds.Fits T' T) (hx : HeightSwitch.Bounds.Fits x' x) (he : HeightSwitch.Bounds.Fits e' e)
  (hi : HeightSwitch.Bounds.Fits i' i) (hj : HeightSwitch.Bounds.Fits j' j) (hk : HeightSwitch.Bounds.Fits k' k) :
  have c := HeightSwitch.Bounds.compute HeightSwitch.Bounds.whole HeightSwitch.Bounds.shrink z' b' D' T' x' e' i' j' k';
  have t := HeightSwitch.Bounds.compute Nat.cast HeightSwitch.Bounds.fdiv z b D T x e i j k;
  HeightSwitch.Bounds.Fits c.1 t.1 ∧ HeightSwitch.Bounds.Fits c.2.1 t.2.1 ∧ HeightSwitch.Bounds.Fits c.2.2 t.2.2
```

- `HeightSwitch.Bounds.valid_three` · line 4663 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.valid_three :
  HeightSwitch.Bounds.valid 10 ∧ HeightSwitch.Bounds.valid 1000 ∧ HeightSwitch.Bounds.valid 27000
```

- `HeightSwitch.Bounds.bounds_three` · line 4666 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.bounds_three :
  -14 * HeightSwitch.Bounds.S ≤ 10 * (HeightSwitch.Bounds.headBox 10).lo ∧
    10 * (HeightSwitch.Bounds.headBox 10).hi ≤ -4 * HeightSwitch.Bounds.S ∧
      -12 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 1000).lo ∧
        (HeightSwitch.Bounds.headBox 1000).hi ≤ 12 * HeightSwitch.Bounds.S ∧
          -400 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 27000).lo ∧
            (HeightSwitch.Bounds.headBox 27000).hi ≤ 400 * HeightSwitch.Bounds.S
```

- `HeightSwitch.Bounds.scale_fits` · line 4671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.scale_fits {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  HeightSwitch.Bounds.Fits HeightSwitch.Bounds.scaleBox s
```

- `HeightSwitch.Bounds.x_fits` · line 4675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 3800) :
  HeightSwitch.Bounds.Fits HeightSwitch.Bounds.xBox x
```

- `HeightSwitch.Bounds.w_fits` · line 4679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h t : ℕ)
  (ht : |HeightSwitch.residual (K ^ 2) n h| ≤ ↑t / 10000) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n)
```

- `HeightSwitch.Bounds.rem_fits` · line 4692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.rem_fits {y : ℝ} (hy : |y| ≤ 3) : HeightSwitch.Bounds.Fits HeightSwitch.Bounds.remBox y
```

- `HeightSwitch.Bounds.err_fits` · line 4697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.err_fits (a : ℕ) {e : ℝ} (he : -(3 * ↑a ^ 2) ^ 4 / 20 - 1 ≤ e) (he' : e ≤ (3 * ↑a ^ 2) ^ 2) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e
```

- `HeightSwitch.Bounds.mult_fits` · line 4702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.mult_fits {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) {a : ℕ} (ha : 1 ≤ a)
  (ha' : a ≤ 4) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.multBox a) (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s))
```

- `HeightSwitch.Bounds.valid.safe_at` · line 4721 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.valid.safe_at {t : ℕ} (hv : HeightSwitch.Bounds.valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
  HeightSwitch.Bounds.safe t a r
```

- `HeightSwitch.Bounds.box_approx` · line 4741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.box_approx {a r : ℕ} {sb wb xb : HeightSwitch.Bounds.Box}
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r)) {s w x e : ℝ}
  (hs : HeightSwitch.Bounds.Fits sb s) (hw : HeightSwitch.Bounds.Fits wb w) (hx : HeightSwitch.Bounds.Fits xb x)
  (he : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e) :
  HeightSwitch.Bounds.ApproxBox (HeightSwitch.Bounds.boxes sb wb xb a r).2.2 (↑a ^ 2 * s) (↑a ^ 2 * w + ↑r ^ 2)
    (4 * (↑a ^ 2 * s) * ↑r ^ 2) (4 * (↑a ^ 2 * w) * ↑r ^ 2) x e
```

- `HeightSwitch.jet_bound` · line 4770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) : |Real.exp c| ≤ 3
```

- `HeightSwitch.exp_jet` · line 4781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.exp p = 1 + p + p ^ 2 / 2 + p ^ 3 * u / 6
```

- `HeightSwitch.cosh_jet` · line 4804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cosh_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.cosh p = 1 + p ^ 2 / 2 + p ^ 4 / 24 + p ^ 6 * u / 720
```

- `HeightSwitch.sinh_jet` · line 4838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sinh_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.sinh p = p + p ^ 3 / 6 + p ^ 5 * u / 120
```

- `HeightSwitch.expo_split` · line 4873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.expo_split (x e z b d c : ℝ) (hc : c ^ 2 = x * d) :
  have v := z + b * x;
  have A0 := -b - z * z / 6;
  have A1 := -(b * (v + z) + d) / 6 + v / 12 - v * (v * v + 3 * x * d) / 15 + x * e;
  have B1 := -v / 3 + x * (1 / 12 - (3 * (v * v) + x * d) / 15);
  HeightSwitch.expo x e (v + c) = -z + x * (A0 + x * A1) + c * (-1 + x * B1)
```

- `HeightSwitch.quart_split` · line 4883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quart_split (x z b D T c : ℝ) (hc : c ^ 2 = x * (D + x * T)) :
  have P := 4 * (z * z) - 12 * z + 3;
  have E0 := (8 * z - 12) * b + 4 * D + 14 * z - 6;
  have E1 := 4 * (b * b) + 4 * T + 14 * b + 9 / 4;
  HeightSwitch.quart x (z + b * x + c) = P + x * (E0 + x * E1) + c * (8 * z - 12 + x * (8 * b + 14))
```

- `HeightSwitch.mean_exp` · line 4892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mean_exp (z y u V W : ℝ) :
  (Real.exp (-z + y + u) * (V + W) + Real.exp (-z + y + -u) * (V + -W)) / 2 =
    Real.exp (-z) * Real.exp y * (V * Real.cosh u + W * Real.sinh u)
```

- `HeightSwitch.cosh_expand` · line 4898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cosh_expand (x d D T B B1 i c : ℝ) (hc : c ^ 2 = x * d) (hd : d = D + x * T) (hb : B = -1 + x * B1)
  (hi : Real.cosh (c * B) = 1 + (c * B) ^ 2 / 2 + (c * B) ^ 4 / 24 + (c * B) ^ 6 * i / 720) :
  Real.cosh (c * B) =
    1 + x * D / 2 +
      x ^ 2 * ((T + d * B1 * (B - 1)) / 2 + d * d * (B * B * (B * B)) / 24 * (1 + x * d * (B * B) * i / 30))
```

- `HeightSwitch.sinh_expand` · line 4907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sinh_expand (x d B j c : ℝ) (hc : c ^ 2 = x * d)
  (hj : Real.sinh (c * B) = c * B + (c * B) ^ 3 / 6 + (c * B) ^ 5 * j / 120) :
  Real.sinh (c * B) = c * B * (1 + x * (d * (B * B) / 6 * (1 + x * d * (B * B) * j / 20)))
```

- `HeightSwitch.exp_expand` · line 4914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_expand (x A A0 A1 k : ℝ) (ha : A = A0 + x * A1)
  (hk : Real.exp (x * A) = 1 + x * A + (x * A) ^ 2 / 2 + (x * A) ^ 3 * k / 6) :
  Real.exp (x * A) = 1 + x * A0 + x ^ 2 * (A1 + A * A / 2 * (1 + x * A * k / 3))
```

- `HeightSwitch.inside_expand` · line 4920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c ^ 2 = x * d) (hd : d = D + x * T)
  (hb : B = -1 + x * B1) (he : E = E0 + x * E1) (ho : O = O0 + x * O1) :
  have M := E0 + P * D / 2 - D * O0;
  have N := E1 + E * D / 2 + (P + x * E) * F - T * O0 + d * (B1 * O - O1 + B * O * G);
  (P + x * E) * (1 + x * D / 2 + x ^ 2 * F) + c * O * (c * B * (1 + x * G)) = P + x * (M + x * N)
```

- `HeightSwitch.outer_expand` · line 4929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.outer_expand (x A0 H P M N : ℝ) :
  (1 + x * A0 + x ^ 2 * H) * (P + x * (M + x * N)) =
    P + x * (M + A0 * P) + x ^ 2 * (N + A0 * (M + x * N) + H * (P + x * (M + x * N)))
```

- `HeightSwitch.localX_eq` · line 4935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.localX_eq (z x b D : ℝ) :
  have P := 4 * (z * z) - 12 * z + 3;
  have M := (8 * z - 12) * b + 4 * D + 14 * z - 6 + P * D / 2 - D * (8 * z - 12);
  Real.exp (-z) * (P + x * (M + (-b - z * z / 6) * P)) = HeightSwitch.localX z x b D
```

- `HeightSwitch.sample_pair` · line 4946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sample_pair {bnd : HeightSwitch.Bounds.Box} {z b D T x e c : ℝ}
  (h : HeightSwitch.Bounds.ApproxBox bnd z b D T x e) (hc : c ^ 2 = x * (D + x * T)) :
  ∃ R,
    HeightSwitch.Bounds.Fits bnd R ∧
      (HeightSwitch.sample x e (z + b * x + c) + HeightSwitch.sample x e (z + b * x - c)) / 2 =
        HeightSwitch.localX z x b D + Real.exp (-z) * x ^ 2 * R
```

- `HeightSwitch.small_log` · line 5000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 6) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5) - 2 * v ^ 7 / 5) ≤ (1 - v) / (1 + v)
```

- `HeightSwitch.seventh_tight` · line 5011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  k ^ 8 / 20 / m ^ 7 + 2 * HeightSwitch.gap m k ^ 7 / 5 ≤ (k + 1) ^ 8 / 20 / m ^ 7
```

- `HeightSwitch.ratio_refined` · line 5019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_refined (n k : ℕ) (hk : 6 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k - ↑k ^ 8 / 20 / HeightSwitch.width n ^ 7) ≤
    HeightSwitch.ratio n k
```

- `HeightSwitch.ratio_pair` · line 5034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ HeightSwitch.width n) (hx : x = (HeightSwitch.width n)⁻¹)
  (hp : p = HeightSwitch.qarg (HeightSwitch.width n) ↑k) (hu : p ≤ U) (hu' : 36 * U ≤ HeightSwitch.width n) :
  Real.exp (HeightSwitch.expo x (-U ^ 4 / 20 - 1) p) ≤ HeightSwitch.ratio n k ∧
    HeightSwitch.ratio n k ≤ Real.exp (HeightSwitch.expo x (U ^ 2) p)
```

- `HeightSwitch.Sharp.toWindow` · line 5068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.toWindow {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : HeightSwitch.Window s m L
```

- `HeightSwitch.Sharp.smin` · line 5069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.smin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : HeightSwitch.sLo ≤ s
```

- `HeightSwitch.Sharp.smax` · line 5070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.smax {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : s ≤ HeightSwitch.sHi
```

- `HeightSwitch.Sharp.mmin` · line 5071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.mmin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : 3800 ≤ m
```

- `HeightSwitch.Sharp.Lmin` · line 5072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.Lmin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : 103 ≤ L
```

- `HeightSwitch.Sharp.arg` · line 5074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.arg {s m L a r : ℝ} (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  5 / 2 * a ^ 2 ≤ HeightSwitch.qarg m (a * L + r) ∧ HeightSwitch.qarg m (a * L + r) ≤ 3 * a ^ 2
```

- `HeightSwitch.quart_nonneg` · line 5098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ HeightSwitch.quart x p
```

- `HeightSwitch.ratio_weight` · line 5102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ HeightSwitch.width n) (hx : x = (HeightSwitch.width n)⁻¹)
  (hp : p = HeightSwitch.qarg (HeightSwitch.width n) ↑k) (hu : p ≤ U) (hu' : 36 * U ≤ HeightSwitch.width n) :
  (0 ≤ HeightSwitch.quart x p →
      HeightSwitch.sample x (-U ^ 4 / 20 - 1) p ≤ HeightSwitch.kernel n k ∧
        HeightSwitch.kernel n k ≤ HeightSwitch.sample x (U ^ 2) p) ∧
    (HeightSwitch.quart x p ≤ 0 →
      HeightSwitch.sample x (U ^ 2) p ≤ HeightSwitch.kernel n k ∧
        HeightSwitch.kernel n k ≤ HeightSwitch.sample x (-U ^ 4 / 20 - 1) p)
```

- `HeightSwitch.real_pair_sandwich` · line 5117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ} (h : HeightSwitch.Sharp s (HeightSwitch.width n) L)
  (hx : x = (HeightSwitch.width n)⁻¹) (ha : 1 ≤ a) (ha' : 36 * (3 * a ^ 2) ≤ HeightSwitch.width n) (hr : |r| ≤ a)
  (hr' : 2 ≤ a ∨ r = 0) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  have U := 3 * a ^ 2;
  have p := HeightSwitch.qarg (HeightSwitch.width n) ↑k;
  have q := HeightSwitch.qarg (HeightSwitch.width n) ↑l;
  have f := fun e => (HeightSwitch.sample x e p + HeightSwitch.sample x e q) / 2;
  have y := (HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2;
  f (-U ^ 4 / 20 - 1) ≤ y ∧ y ≤ f (U ^ 2) ∨ f (U ^ 2) ≤ y ∧ y ≤ f (-U ^ 4 / 20 - 1)
```

- `HeightSwitch.fit_sandwich` · line 5152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fit_sandwich {b : HeightSwitch.Bounds.Box} {u v y : ℝ} (hu : HeightSwitch.Bounds.Fits b u)
  (hv : HeightSwitch.Bounds.Fits b v) (h : u ≤ y ∧ y ≤ v) : HeightSwitch.Bounds.Fits b y
```

- `HeightSwitch.scaled_sample` · line 5159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : HeightSwitch.Bounds.Box} (h : HeightSwitch.Sharp s m L)
  (hs : HeightSwitch.Bounds.Fits sb s) (hw : HeightSwitch.Bounds.Fits wb (L ^ 2 - s * m))
  (hx : HeightSwitch.Bounds.Fits xb m⁻¹) (hmul : HeightSwitch.Bounds.Fits mb (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s)))
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r)) {e : ℝ}
  (he : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e) :
  HeightSwitch.Bounds.Fits (mb * (HeightSwitch.Bounds.boxes sb wb xb a r).2.2)
    (HeightSwitch.normalizeAt s m *
      ((HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (↑a * L + ↑r)) +
            HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (↑a * L - ↑r))) /
          2 -
        HeightSwitch.localApprox s m L ↑a ↑r))
```

- `HeightSwitch.paired_box` · line 5196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : HeightSwitch.Bounds.Box}
  (h : HeightSwitch.Sharp s (HeightSwitch.width n) L) (hsc : HeightSwitch.Bounds.Fits sb s)
  (hw : HeightSwitch.Bounds.Fits wb (L ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits xb (HeightSwitch.width n)⁻¹)
  (hmul : HeightSwitch.Bounds.Fits mb (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s)))
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r))
  (ha : 36 * (3 * ↑a ^ 2) ≤ HeightSwitch.width n) (hr : r < a) (hk : ↑k = ↑a * L + ↑r) (hl : ↑l = ↑a * L - ↑r) :
  HeightSwitch.Bounds.Fits (mb * (HeightSwitch.Bounds.boxes sb wb xb a r).2.2)
    (HeightSwitch.normalizeAt s (HeightSwitch.width n) *
      ((HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 -
        HeightSwitch.localApprox s (HeightSwitch.width n) L ↑a ↑r))
```

- `HeightSwitch.piece_fits` · line 5228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.piece_fits {s : ℝ} {t n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hb : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hv : HeightSwitch.Bounds.valid t) (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.unitBox t (j + 1) r) (HeightSwitch.piece s n h j r)
```

- `HeightSwitch.measured_eq` · line 5246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_eq (s : ℝ) (n h j : ℕ) :
  HeightSwitch.measured s n h j = ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1), HeightSwitch.piece s n h j (u - v + (v - u))
```

- `HeightSwitch.head_fits` · line 5275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.head_fits {s : ℝ} {t n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hb : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hv : HeightSwitch.Bounds.valid t) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.headBox t) (∑ j ∈ range 4, HeightSwitch.measured s n h j)
```

- `HeightSwitch.Sharp.weight` · line 5304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.weight {s m L a : ℝ} (h : HeightSwitch.Sharp s m L) :
  Real.exp (-(a ^ 2 * s)) ≤ HeightSwitch.sharpWeight a
```

- `HeightSwitch.sharp_kernel_window` · line 5313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_kernel_window {s m L a r : ℝ} {n k : ℕ} (hm : m = HeightSwitch.width n)
  (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) :
  |HeightSwitch.kernel n k -
        HeightSwitch.approx (a ^ 2 * s) m (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r)| ≤
    5000 * HeightSwitch.radius a ^ 6 * HeightSwitch.sharpWeight a / m ^ 2
```

- `HeightSwitch.sharp_pair_estimate` · line 5328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_pair_estimate {s m L a r : ℝ} {n k l : ℕ} (hm : m = HeightSwitch.width n)
  (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  |(HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 - HeightSwitch.localApprox s m L a r| ≤
    6000 * HeightSwitch.radius a ^ 6 * HeightSwitch.sharpWeight a / m ^ 2
```

- `HeightSwitch.sharp_block_estimate` · line 5350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_block_estimate {s : ℝ} {n h j : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.block n h j - HeightSwitch.model s (HeightSwitch.width n) (↑h + 2) (↑j + 1)| ≤
    HeightSwitch.sharpCost (↑j + 1) / HeightSwitch.width n ^ 2
```

- `HeightSwitch.sharpCost_eq` · line 5380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharpCost_eq (a : ℝ) : HeightSwitch.sharpCost a = 6000000000 * a ^ 14 * Real.exp (-(5 / 2 * a ^ 2))
```

- `HeightSwitch.sharp_tail` · line 5384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_tail {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  HeightSwitch.sharpCost (↑j + 5) ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.measured_tail` · line 5415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_tail {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)) (j : ℕ) :
  |HeightSwitch.measured s n h (j + 4)| ≤ 1 / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.measured_sum` · line 5432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) : HasSum (HeightSwitch.measured (K ^ 2) n h) (HeightSwitch.adjustment (K ^ 2) n h)
```

- `HeightSwitch.effective_tail` · line 5444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.adjustment (K ^ 2) n h - ∑ j ∈ range 4, HeightSwitch.measured (K ^ 2) n h j| ≤ 1 / 500
```

- `HeightSwitch.slope_term_bound` · line 5459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_term_bound {s a : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
  |HeightSwitch.slopeTerm s a| ≤ 200 * (a ^ 10 * Real.exp (-(a ^ 2 * s)))
```

- `HeightSwitch.slope_scale_bound` · line 5477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_scale_bound {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  8 ≤ HeightSwitch.slopeScale s ∧ HeightSwitch.slopeScale s ≤ 9
```

- `HeightSwitch.fit_bounds` · line 5499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fit_bounds {b : HeightSwitch.Bounds.Box} {v : ℝ} {l u p : ℤ} (h : HeightSwitch.Bounds.Fits b v)
  (hp : 0 < p) (hl : l * HeightSwitch.Bounds.S ≤ p * b.lo) (hu : p * b.hi ≤ u * HeightSwitch.Bounds.S) :
  ↑l ≤ ↑p * v ∧ ↑p * v ≤ ↑u
```

- `HeightSwitch.adjustment_bounds` · line 5513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  (|HeightSwitch.residual (K ^ 2) n h| ≤ 1e-3 →
      -1.41 ≤ HeightSwitch.adjustment (K ^ 2) n h ∧ HeightSwitch.adjustment (K ^ 2) n h ≤ -0.39) ∧
    (|HeightSwitch.residual (K ^ 2) n h| ≤ 0.1 → |HeightSwitch.adjustment (K ^ 2) n h| ≤ 13) ∧
      (|HeightSwitch.residual (K ^ 2) n h| ≤ 2.7 → |HeightSwitch.adjustment (K ^ 2) n h| ≤ 401)
```

- `HeightSwitch.switch_estimates` · line 5542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hb : HeightSwitch.SwitchRow (K ^ 2) n h) :
  HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2) ∧ |HeightSwitch.residual (K ^ 2) n h| ≤ 2.7
```

- `HeightSwitch.sign_arithmetic` · line 5563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
  (h₁ : |R| ≤ 1e-3 → -1.41 ≤ V - C * (m * R) ∧ V - C * (m * R) ≤ -0.39) (h₂ : |R| ≤ 0.1 → |V - C * (m * R)| ≤ 13)
  (h₃ : |V - C * (m * R)| ≤ 401) : (m * R ≤ 4e-2 → V < 0) ∧ (0.18 ≤ m * R → 0 < V)
```

- `HeightSwitch.observed_sign` · line 5593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.observed_sign (s : ℝ) (n h : ℕ) :
  HeightSwitch.observed s n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.switch_signs` · line 5598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hn : h < n) (hb : HeightSwitch.SwitchRow (K ^ 2) n h) :
  (HeightSwitch.scaled (K ^ 2) n h ≤ 4e-2 → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
    (0.18 ≤ HeightSwitch.scaled (K ^ 2) n h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.all_timely` · line 5609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 1 ≤ h) :
  have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
  dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.extra_certificate` · line 5625 · verified · axioms `propext`

```lean
HeightSwitch.extra_certificate :
  HeightSwitch.Bounds.valid 54000 ∧
    -1100 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 54000).lo ∧
      (HeightSwitch.Bounds.headBox 54000).hi ≤ 1100 * HeightSwitch.Bounds.S
```

- `HeightSwitch.two_before` · line 5628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hn : h < n) (hb : n + 2 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h) :
  dyckHeightCount n (h + 1) ≤ dyckHeightCount n h
```

- `HeightSwitch.column_bounds` · line 5665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) :
  (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n →
      dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
    (n + 1 < HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h →
      dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.unimodal` · line 5681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
  (h₄ : dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : dyckHeightCount n (j + 1) ≤ dyckHeightCount n j
```

- `HeightSwitch.all_rows` · line 5691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hp : 1 ≤ n) :
  HeightSwitch.guess (K ^ 2) n ≤ ↑(modalHeight n) ∧ ↑(modalHeight n) ≤ HeightSwitch.guess (K ^ 2) (n + 1)
```

- `HeightSwitch.rational_repeat` · line 5720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_repeat {s : ℝ} (hp : 0 < s) (hi : ¬Irrational s) (n h N : ℕ) :
  ∃ i j, N < i ∧ (↑j + 2) ^ 2 - s * ↑i = (↑h + 2) ^ 2 - s * ↑n
```

- `HeightSwitch.exact_residual` · line 5743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
  HeightSwitch.residual (K ^ 2) n h ≤ 0
```

- `HeightSwitch.forced_prediction` · line 5767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) (n : ℕ) (hn : 1 ≤ n) : ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.law_iff_switches` · line 5782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔ HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)))
```

- `HeightSwitch.before_boundary` · line 5795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  h < HeightSwitch.previous (K ^ 2) h ∧
    HeightSwitch.previous (K ^ 2) h + 1 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h
```

- `HeightSwitch.late_iff` · line 5804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  HeightSwitch.lateTest (K ^ 2) h ↔
    dyckHeightCount (HeightSwitch.previous (K ^ 2) h) (h + 1) ≤ dyckHeightCount (HeightSwitch.previous (K ^ 2) h) h
```

- `HeightSwitch.late_bounds` · line 5810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  (HeightSwitch.lateTest (K ^ 2) h → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h) ∧
    (0.18 ≤ HeightSwitch.grid (K ^ 2) h → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.law_iff_late` · line 5826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔ ∀ (h : ℕ), 100 < h → HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.effective_reduction` · line 5845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.effective_reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      100 < h →
        HeightSwitch.grid (K ^ 2) h < 0.18 → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h ∧ HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.of_grid_bound` · line 5857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hg : ∀ (h : ℕ), 100 < h → 0.18 ≤ HeightSwitch.grid (K ^ 2) h) : HeightSwitch.Law
```

- `HeightSwitch.Lattice.powers_ok` · line 5869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.powers_ok {x : HeightSwitch.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Bounds.Fits x v) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.powers x n) (v ^ n)
```

- `HeightSwitch.Lattice.series_ok` · line 5880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.series_ok {x : HeightSwitch.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Bounds.Fits x v) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.seriesBox x n).1 (∑ k ∈ range n, v ^ k / ↑k.factorial) ∧
    HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.seriesBox x n).2 (v ^ n / ↑n.factorial)
```

- `HeightSwitch.Lattice.series_accuracy` · line 5897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
  HeightSwitch.Bounds.Fits { lo := -1, hi := 1 } (Real.exp v - ∑ k ∈ range 280, v ^ k / ↑k.factorial)
```

- `HeightSwitch.Lattice.ev_ok` · line 5912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.ev_ok {b : HeightSwitch.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Bounds.Fits b s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) : HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.evBox b) (Real.exp (-s))
```

- `HeightSwitch.Lattice.ev_power` · line 5937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.ev_power {b : HeightSwitch.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Bounds.Fits b s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.powers (HeightSwitch.Lattice.evBox b) (a ^ 2))
    (Real.exp (-(↑a ^ 2 * s)))
```

- `HeightSwitch.Lattice.baseB_ok` · line 5942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.baseB_ok {x : HeightSwitch.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Bounds.Fits x s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) (a : ℕ) : HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.baseB x a) (HeightSwitch.baseTerm s ↑a)
```

- `HeightSwitch.Lattice.testB_ok` · line 5952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.testB_ok {x y : HeightSwitch.Bounds.Box} {s q : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hy : HeightSwitch.Bounds.Fits y q) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.testB x y a) (HeightSwitch.correctionTest s q ↑a)
```

- `HeightSwitch.Lattice.first_ok` · line 5976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.first_ok {f : ℕ → HeightSwitch.Bounds.Box} {g : ℝ → ℝ}
  (hf : ∀ (a : ℕ), HeightSwitch.Bounds.Fits (f a) (g ↑a)) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes f n) (∑ j ∈ range n, g (↑j + 1))
```

- `HeightSwitch.Lattice.sign_cert` · line 5992 · verified · axioms `propext`

```lean
HeightSwitch.Lattice.sign_cert :
  (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB HeightSwitch.Lattice.leftS) 20).hi < -10 ^ 15 ∧
    10 ^ 15 < (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB HeightSwitch.Lattice.rightS) 20).lo ∧
      10 ^ 15 <
          (HeightSwitch.Lattice.firstBoxes
              (HeightSwitch.Lattice.testB HeightSwitch.Lattice.betweenS HeightSwitch.Lattice.leftQ) 20).lo ∧
        (HeightSwitch.Lattice.firstBoxes
              (HeightSwitch.Lattice.testB HeightSwitch.Lattice.betweenS HeightSwitch.Lattice.rightQ) 20).hi <
          -10 ^ 15
```

- `HeightSwitch.Lattice.far_terms` · line 5998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.far_terms {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  1000 * ((↑j + 21) ^ 10 * Real.exp (-((↑j + 21) ^ 2 * s))) ≤ 1 / ↑HeightSwitch.Bounds.S * (1 / 2) ^ j
```

- `HeightSwitch.Lattice.far_fit` · line 6029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.far_fit {s v : ℝ} (hs : 8 / 3 ≤ s) (f : ℝ → ℝ) (g : ℕ → HeightSwitch.Bounds.Box)
  (hf : HasSum (fun j => f (↑j + 1)) v) (hb : ∀ (a : ℝ), 21 ≤ a → |f a| ≤ 1000 * (a ^ 10 * Real.exp (-(a ^ 2 * s))))
  (hg : ∀ (a : ℕ), HeightSwitch.Bounds.Fits (g a) (f ↑a)) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes g 20 + { lo := -2, hi := 2 }) v
```

- `HeightSwitch.Lattice.base_eval` · line 6061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.base_eval {x : HeightSwitch.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB x) 20 + { lo := -2, hi := 2 })
    (-deriv heightDensity √s)
```

- `HeightSwitch.Lattice.test_eval` · line 6083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.test_eval {x y : HeightSwitch.Bounds.Box} {s q : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hy : HeightSwitch.Bounds.Fits y q) (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.testB x y) 20 + { lo := -2, hi := 2 })
    (-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q))
```

- `HeightSwitch.Lattice.neg_of_cert` · line 6097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.neg_of_cert {x : HeightSwitch.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : x.hi < -10 ^ 15) : s < 0
```

- `HeightSwitch.Lattice.pos_of_cert` · line 6104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.pos_of_cert {x : HeightSwitch.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : 10 ^ 15 < x.lo) : 0 < s
```

- `HeightSwitch.Lattice.val_ok` · line 6113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_ok (b : HeightSwitch.Bounds.Box) (hb : b.lo = b.hi) :
  HeightSwitch.Bounds.Fits b (HeightSwitch.Lattice.val b.lo)
```

- `HeightSwitch.Lattice.val_s` · line 6117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_s {z : ℤ} (h : 8 * HeightSwitch.Bounds.S ≤ 3 * z ∧ 4 * z ≤ 11 * HeightSwitch.Bounds.S) :
  8 / 3 ≤ HeightSwitch.Lattice.val z ∧ HeightSwitch.Lattice.val z ≤ 11 / 4
```

- `HeightSwitch.Lattice.val_q` · line 6124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_q {z : ℤ} (h : 3 * HeightSwitch.Bounds.S ≤ z ∧ z ≤ 4 * HeightSwitch.Bounds.S) :
  3 ≤ HeightSwitch.Lattice.val z ∧ HeightSwitch.Lattice.val z ≤ 4
```

- `HeightSwitch.Lattice.fine_bounds` · line 6129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS (K ^ 2) ∧
    HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi }
      (HeightSwitch.shiftQ (K ^ 2))
```

- `HeightSwitch.Lattice.clearRun_spec` · line 6225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : HeightSwitch.Lattice.clearRun A B M v d j = true)
  (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) : HeightSwitch.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Lattice.excluded` · line 6235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B ^ 2 < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Lattice.band_impossible` · line 6260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
  (ht : HeightSwitch.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Bounds.S)
  (h₂ :
    2 * ↑A ^ 2 * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Bounds.S) ≤
      2 * ↑A ^ 2 * HeightSwitch.Lattice.upper p M B + ↑p * HeightSwitch.Bounds.S) :
  False
```

- `HeightSwitch.Lattice.mul_interval` · line 6283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Lattice.threat_impossible` · line 6291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.threat_impossible {s q : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hq : HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B) (ht : HeightSwitch.Lattice.band A B p M v = true)
  (he : HeightSwitch.Lattice.Threat s q L) : False
```

- `HeightSwitch.Lattice.scan_safe` · line 6316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hq : HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L)
  (hr : L < HeightSwitch.Lattice.scan c A fuel) : ¬HeightSwitch.Lattice.Threat s q L
```

- `HeightSwitch.Lattice.threat_of_small` · line 6332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Lattice.grid_prefix` · line 6354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 100 < h)
  (hu : h + 2 < HeightSwitch.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Lattice.known_prefix` · line 6362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 1 ≤ h)
  (hu : h + 2 < HeightSwitch.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Lattice.long_prefix` · line 6374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Lattice.covered` · line 6407 · verified · axioms `propext`

```lean
HeightSwitch.Lattice.covered : 18 * 10 ^ 99 < HeightSwitch.Lattice.limit
```

- `HeightSwitch.Lattice.certified_200` · line 6409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : n ≤ 10 ^ 200) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.Lattice.unbounded_test` · line 6425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.grid (K ^ 2) h < 0.18 → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h ∧ HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.Threshold.tail13` · line 6476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.tail13 {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  HeightSwitch.sharpCost (↑j + 14) ≤ Real.exp (-s) / (2 * 10 ^ 180) * (1 / 2) ^ j
```

- `HeightSwitch.Threshold.measured13` · line 6507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.measured13 {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (j : ℕ) : |HeightSwitch.measured s n h (j + 13)| ≤ 1 / (2 * 10 ^ 180) * (1 / 2) ^ j
```

- `HeightSwitch.Threshold.effective13` · line 6520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ}
  (hh : 1 ≤ h) (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.adjustment (K ^ 2) n h - ∑ j ∈ range 13, HeightSwitch.measured (K ^ 2) n h j| ≤ 1 / 10 ^ 180
```

- `HeightSwitch.Threshold.audit_ok` · line 6536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.audit_ok (a b : ℕ) (h : HeightSwitch.Threshold.audit a b = true) (r : ℕ) (hr : r < b) :
  HeightSwitch.Bounds.passes
    (HeightSwitch.Bounds.boxes HeightSwitch.Lattice.betweenS HeightSwitch.Threshold.narrowW HeightSwitch.Threshold.tinyX
      a r)
```

- `HeightSwitch.Threshold.tested_ok` · line 6546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.tested_ok (n : ℕ) (h : HeightSwitch.Threshold.tested n = true) (j r : ℕ) (hj : j < n)
  (hr : r ≤ j) :
  HeightSwitch.Bounds.passes
    (HeightSwitch.Bounds.boxes HeightSwitch.Lattice.betweenS HeightSwitch.Threshold.narrowW HeightSwitch.Threshold.tinyX
      (j + 1) r)
```

- `HeightSwitch.Threshold.sumB_ok` · line 6556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sumB_ok {f : ℕ → HeightSwitch.Bounds.Box} {g : ℕ → ℝ} (n : ℕ)
  (h : ∀ j < n, HeightSwitch.Bounds.Fits (f j) (g j)) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.sumB f n) (∑ j ∈ range n, g j)
```

- `HeightSwitch.Threshold.fine_power` · line 6564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.fine_power {s : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s) (hl : 2 ≤ s)
  (hu : s ≤ 3) {a : ℕ} (ha : 1 ≤ a) :
  HeightSwitch.Bounds.Fits
    (HeightSwitch.Lattice.powers (HeightSwitch.Lattice.evBox HeightSwitch.Lattice.betweenS) (a ^ 2 - 1))
    (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s))
```

- `HeightSwitch.Threshold.precise_piece` · line 6572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.precise_piece {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hb : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹)
  (hm : 10 ^ 199 ≤ HeightSwitch.width n) (hv : HeightSwitch.Threshold.tested 13 = true) (j r : ℕ) (hj : j < 13)
  (hr : r ≤ j) : HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.fineUnit (j + 1) r) (HeightSwitch.piece s n h j r)
```

- `HeightSwitch.Threshold.double_eq` · line 6590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.double_eq (f : ℕ → ℝ) (n : ℕ) :
  ∑ u ∈ range n, ∑ v ∈ range n, f (u - v + (v - u)) = ∑ u ∈ range n, (f 0 + 2 * ∑ v ∈ range u, f (v + 1))
```

- `HeightSwitch.Threshold.total_fit` · line 6607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.total_fit {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hb : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹)
  (hm : 10 ^ 199 ≤ HeightSwitch.width n) (hv : HeightSwitch.Threshold.tested 13 = true) :
  HeightSwitch.Bounds.Fits HeightSwitch.Threshold.total (∑ j ∈ range 13, HeightSwitch.measured s n h j)
```

- `HeightSwitch.Threshold.slope_fit` · line 6623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Bounds.Fits HeightSwitch.Threshold.slopeBox (-HeightSwitch.curvature (K ^ 2))
```

- `HeightSwitch.Threshold.close_input` · line 6633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  have n := HeightSwitch.previous (K ^ 2) h;
  10 ^ 199 ≤ HeightSwitch.width n ∧
    HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹ ∧
      HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n) ∧
        HeightSwitch.scaled (K ^ 2) n h ≤ HeightSwitch.grid (K ^ 2) h + 1 / 10 ^ 190
```

- `HeightSwitch.Threshold.cutoff_fit` · line 6681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.cutoff_fit (i : ℤ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.edge i) (HeightSwitch.Threshold.cutoff i)
```

- `HeightSwitch.Threshold.threshold_fit` · line 6685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) (hv : HeightSwitch.Threshold.tested 13 = true)
  (i : ℤ) :
  have n := HeightSwitch.previous (K ^ 2) h;
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.thresholdBox i)
    (-HeightSwitch.curvature (K ^ 2) * HeightSwitch.Threshold.cutoff i +
      Real.exp (-K ^ 2) * HeightSwitch.adjustment (K ^ 2) n h)
```

- `HeightSwitch.Threshold.sign_cut` · line 6709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) (hc : HeightSwitch.Threshold.Certificate) :
  have n := HeightSwitch.previous (K ^ 2) h;
  (HeightSwitch.scaled (K ^ 2) n h ≤ HeightSwitch.Threshold.cutoff (-1) → HeightSwitch.observed (K ^ 2) n h < 0) ∧
    (HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.scaled (K ^ 2) n h → 0 < HeightSwitch.observed (K ^ 2) n h)
```

- `HeightSwitch.Threshold.edge_bounds` · line 6737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.edge_bounds :
  HeightSwitch.Threshold.cutoff 2 < 0.18 ∧
    HeightSwitch.Threshold.cutoff (-2) + 1 / 10 ^ 190 ≤ HeightSwitch.Threshold.cutoff (-1) ∧
      0.10471295192345 < HeightSwitch.Threshold.cutoff (-2) ∧ HeightSwitch.Threshold.cutoff 2 < 0.10471295192346
```

- `HeightSwitch.Threshold.sharp_late` · line 6742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hc : HeightSwitch.Threshold.Certificate) :
  (HeightSwitch.lateTest (K ^ 2) h → HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h) ∧
    (HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K ^ 2) h → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.with_cutoff` · line 6758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.Threshold.Certificate) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.width_cutoff` · line 6775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.width_cutoff :
  HeightSwitch.Threshold.cutoff 2 - HeightSwitch.Threshold.cutoff (-2) = 4 / 10 ^ 160
```

- `HeightSwitch.Threshold.tight_cert` · line 6781 · verified · axioms `propext`

```lean
HeightSwitch.Threshold.tight_cert :
  HeightSwitch.Threshold.tested 13 = true ∧
    (HeightSwitch.Threshold.thresholdBox (-1)).hi < 0 ∧ 0 < (HeightSwitch.Threshold.thresholdBox 2).lo
```

- `HeightSwitch.Threshold.exact_test` · line 6784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.sufficient_gap` · line 6789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hg : ∀ (h : ℕ), 18 * 10 ^ 99 < h + 2 → HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K ^ 2) h) :
  HeightSwitch.Law
```

- `HeightSwitch.Isolation.residual_small` · line 6804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i h : ℕ}
  (hl : i ≤ h) (he : HeightSwitch.Isolation.possible (K ^ 2) h) :
  0 ≤ HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ∧
    HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ≤ 1 / (↑i + 2) ^ 2
```

- `HeightSwitch.Isolation.triangle` · line 6827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j k D : ℕ}
  (hij : i < j) (hjk : j < k) (hd : k - i ≤ D) (hi : HeightSwitch.Isolation.possible (K ^ 2) i)
  (hj : HeightSwitch.Isolation.possible (K ^ 2) j) (hk' : HeightSwitch.Isolation.possible (K ^ 2) k) :
  ∃ u, 1 ≤ u ∧ u ≤ D ^ 3 ∧ ∃ v, |↑u - K ^ 2 * ↑v| ≤ ↑D * (1 / (↑i + 2) ^ 2)
```

- `HeightSwitch.Isolation.rational_cert` · line 6871 · verified · axioms `propext`

```lean
HeightSwitch.Isolation.rational_cert :
  10 ^ 147 < HeightSwitch.Isolation.P ∧
    HeightSwitch.Isolation.Q ≤ 2 * 10 ^ 149 ∧
      HeightSwitch.Isolation.P.Coprime HeightSwitch.Isolation.Q ∧
        -HeightSwitch.Bounds.S ≤
            10 ^ 149 *
              (↑HeightSwitch.Isolation.Q * HeightSwitch.Lattice.betweenS.lo -
                ↑HeightSwitch.Isolation.P * HeightSwitch.Bounds.S) ∧
          10 ^ 149 *
              (↑HeightSwitch.Isolation.Q * HeightSwitch.Lattice.betweenS.hi -
                ↑HeightSwitch.Isolation.P * HeightSwitch.Bounds.S) ≤
            HeightSwitch.Bounds.S
```

- `HeightSwitch.Isolation.rational_est` · line 6875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  |↑HeightSwitch.Isolation.Q * K ^ 2 - ↑HeightSwitch.Isolation.P| ≤ 1 / 10 ^ 149
```

- `HeightSwitch.Isolation.separated` · line 6889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Isolation.Separation (K ^ 2) (10 ^ 49) (1 / 10 ^ 150)
```

- `HeightSwitch.Isolation.isolated` · line 6921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Isolation.Sparse (K ^ 2) 0 (10 ^ 49)
```

- `HeightSwitch.Isolation.irr_sep` · line 6932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
  ∃ δ, 0 < δ ∧ HeightSwitch.Isolation.Separation s D δ
```

- `HeightSwitch.Isolation.sparse_all` · line 6958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (D : ℕ) :
  ∃ N, HeightSwitch.Isolation.Sparse (K ^ 2) N D
```

- `HeightSwitch.Isolation.miss_position` · line 6976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : 1 ≤ n) (he : ↑(modalHeight n) ≠ HeightSwitch.guess (K ^ 2) n) :
  have h := modalHeight n - 1;
  HeightSwitch.Isolation.possible (K ^ 2) h ∧ n = HeightSwitch.previous (K ^ 2) h
```

- `HeightSwitch.Isolation.sort_three` · line 7015 · verified · axioms none

```lean
HeightSwitch.Isolation.sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c) (hab : a ≠ b)
  (hac : a ≠ c) (hbc : b ≠ c) : ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `HeightSwitch.Isolation.sparse_card` · line 7030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_card {s : ℝ} {N D : ℕ} (h : HeightSwitch.Isolation.Sparse s N D) (hd : 0 < D)
  (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ HeightSwitch.Isolation.possible s i) : #T ≤ 2 * (H / D + 1)
```

- `HeightSwitch.Isolation.sparse_misses` · line 7049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {B D : ℕ}
  (hb : HeightSwitch.Isolation.Sparse (K ^ 2) B D) (hd : 0 < D) (N : ℕ) :
  HeightSwitch.misses (K ^ 2) N ≤ 1 + B + 2 * ((HeightSwitch.guess (K ^ 2) N).toNat / D + 1)
```

- `HeightSwitch.Isolation.sparse_estimate` · line 7086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {B D : ℕ}
  (hb : HeightSwitch.Isolation.Sparse (K ^ 2) B D) (hd : 0 < D) (N : ℕ) (hn : 1 ≤ N) :
  ↑(HeightSwitch.misses (K ^ 2) N) * ↑D ≤ (↑B + 3) * ↑D + 6 * √↑N
```

- `HeightSwitch.Isolation.uniform_exceptions` · line 7112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (N : ℕ)
  (hn : 1 ≤ N) : ↑(HeightSwitch.misses (K ^ 2) N) ≤ 3 + 6 * √↑N / 10 ^ 49
```

- `HeightSwitch.Isolation.negligible` · line 7118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun N => ↑(HeightSwitch.misses (K ^ 2) N) / √↑N) Filter.atTop (nhds 0)
```

- `HeightSwitch.Records.record_exists` · line 7149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
  ∃ m, HeightSwitch.Records.Record α m ∧ m ≤ N ∧ HeightSwitch.Records.err α m ≤ 1 / (↑N + 1)
```

- `HeightSwitch.Records.class_forced` · line 7171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X) (hm : m ≤ 3 * X)
  (he : HeightSwitch.Records.err α m ≤ 1 / (3 * ↑X + 1)) (hr : 0 < ↑X * α - ↑n - β)
  (hg : ↑X * (↑X * α - ↑n - β) < 0.11) : HeightSwitch.Records.num α m * ↑X - ↑m * ↑n = ⌊↑m * β + 2 / 3⌋
```

- `HeightSwitch.Records.record_coprime` · line 7194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_coprime {α : ℝ} {m : ℕ} (h : HeightSwitch.Records.Record α m) :
  m.Coprime (HeightSwitch.Records.num α m).natAbs
```

- `HeightSwitch.Records.unique_class` · line 7212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.unique_class {s : ℝ} {m : ℕ} (h : HeightSwitch.Records.Record (1 / s) m) {X Y : ℤ}
  (hx : HeightSwitch.Records.num (1 / s) m * X ≡ HeightSwitch.Records.classValue s m [ZMOD ↑m])
  (hy : HeightSwitch.Records.num (1 / s) m * Y ≡ HeightSwitch.Records.classValue s m [ZMOD ↑m]) : X ≡ Y [ZMOD ↑m]
```

- `HeightSwitch.Records.check_star` · line 7223 · verified · axioms `propext`

```lean
HeightSwitch.Records.check_star :
  HeightSwitch.Records.mStar.Coprime HeightSwitch.Records.aStar ∧
    10 ^ 198 < HeightSwitch.Records.mStar ∧
      HeightSwitch.Records.mStar ≤ 10 ^ 199 ∧
        -HeightSwitch.Bounds.S ≤
            10 ^ 200 *
              (↑HeightSwitch.Records.aStar * HeightSwitch.Lattice.betweenS.lo -
                ↑HeightSwitch.Records.mStar * HeightSwitch.Bounds.S) ∧
          10 ^ 200 *
              (↑HeightSwitch.Records.aStar * HeightSwitch.Lattice.betweenS.hi -
                ↑HeightSwitch.Records.mStar * HeightSwitch.Bounds.S) ≤
            HeightSwitch.Bounds.S
```

- `HeightSwitch.Records.star_est` · line 7227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  |↑HeightSwitch.Records.aStar * K ^ 2 - ↑HeightSwitch.Records.mStar| ≤ 1 / 10 ^ 200
```

- `HeightSwitch.Records.record_large` · line 7241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {m : ℕ}
  (h : HeightSwitch.Records.Record (1 / K ^ 2) m) (he : HeightSwitch.Records.err (1 / K ^ 2) m ≤ 1 / 10 ^ 200) :
  10 ^ 198 < m
```

- `HeightSwitch.Records.candidate_exists` · line 7271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.11) :
  ∃ m, 10 ^ 198 < m ∧ HeightSwitch.Records.Record (1 / K ^ 2) m ∧ HeightSwitch.Records.Candidate (K ^ 2) m ((h + 2) ^ 2)
```

- `HeightSwitch.Records.record_criterion` · line 7305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (h : ℕ),
            18 * 10 ^ 99 < h + 2 →
              HeightSwitch.Records.Candidate (K ^ 2) m ((h + 2) ^ 2) →
                HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
                  (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Records.record_opposite` · line 7323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_opposite {α : ℝ} {m n : ℕ} (hm : HeightSwitch.Records.Record α m)
  (hn : HeightSwitch.Records.Record α n) (h : m < n) (hh : n < 2 * m) :
  HeightSwitch.Records.deviationAt α m * HeightSwitch.Records.deviationAt α n < 0
```

- `HeightSwitch.Records.records_double` · line 7350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.records_double {α : ℝ} {i j k : ℕ} (hi : HeightSwitch.Records.Record α i)
  (hj : HeightSwitch.Records.Record α j) (hk : HeightSwitch.Records.Record α k) (hij : i < j) (hjk : j < k) : 2 * i ≤ k
```

- `HeightSwitch.Records.determinant_ne` · line 7360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.determinant_ne {α : ℝ} {m n : ℕ} (hm : HeightSwitch.Records.Record α m)
  (hn : HeightSwitch.Records.Record α n) (h : m < n) :
  ↑m * HeightSwitch.Records.num α n - ↑n * HeightSwitch.Records.num α m ≠ 0
```

- `HeightSwitch.Records.candidate_span` · line 7378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_span {s : ℝ} {m n X : ℕ} (hm : HeightSwitch.Records.Record (1 / s) m)
  (hn : HeightSwitch.Records.Record (1 / s) n) (h : m < n) (hc : HeightSwitch.Records.Candidate s m X) :
  3 * X + 1 < m + n
```

- `HeightSwitch.Records.candidate_unique` · line 7399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : HeightSwitch.Records.Record (1 / s) m)
  (hn : HeightSwitch.Records.Record (1 / s) n) (h : m < n) (hd : n ≤ 3 * m) (hx : HeightSwitch.Records.Candidate s m X)
  (hy : HeightSwitch.Records.Candidate s m Y) : X = Y
```

- `HeightSwitch.Records.later_record` · line 7415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : HeightSwitch.Records.Record α m) :
  ∃ n, HeightSwitch.Records.Record α n ∧ m < n
```

- `HeightSwitch.Records.finite_step` · line 7434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m : ℕ)
  (hr : HeightSwitch.Records.Record (1 / K ^ 2) m) : {h | HeightSwitch.Records.Required (K ^ 2) m h}.Finite
```

- `HeightSwitch.Records.sparse_criterion` · line 7449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.sparse_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (h : ℕ),
            HeightSwitch.Records.Required (K ^ 2) m h →
              HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
                (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Records.rootClass_spec` · line 7466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.rootClass_spec {s : ℝ} {m : ℕ} (hr : HeightSwitch.Records.Record (1 / s) m) :
  HeightSwitch.Records.rootClass s m < m ∧
    HeightSwitch.Records.num (1 / s) m * ↑(HeightSwitch.Records.rootClass s m) ≡
      HeightSwitch.Records.classValue s m [ZMOD ↑m]
```

- `HeightSwitch.Records.candidate_mod` · line 7491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_mod {s : ℝ} {m X : ℕ} (hr : HeightSwitch.Records.Record (1 / s) m)
  (hc : HeightSwitch.Records.Candidate s m X) : X % m = HeightSwitch.Records.rootClass s m
```

- `HeightSwitch.Records.candidate_index` · line 7502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_index {s : ℝ} {m h : ℕ} (hr : HeightSwitch.Records.Record (1 / s) m)
  (hc : HeightSwitch.Records.Candidate s m ((h + 2) ^ 2)) :
  ∃ j,
    HeightSwitch.Records.indexSquare s m j = (h + 2) ^ 2 ∧
      ∀ (n : ℕ), HeightSwitch.Records.Record (1 / s) n → m < n → 3 * m * j < m + n
```

- `HeightSwitch.Records.final_criterion` · line 7523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.final_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (j : ℕ),
            (∀ (n : ℕ), HeightSwitch.Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) →
              HeightSwitch.Records.Check (K ^ 2) m j
```

- `HeightSwitch.Records.by_records` · line 7538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.by_records
  (H :
    ∀ (K : ℝ),
      0 < K →
        IsMaxOn heightDensity (Set.Ioi 0) K →
          ∀ (m : ℕ),
            10 ^ 198 < m →
              HeightSwitch.Records.Record (1 / K ^ 2) m →
                ∀ (j : ℕ),
                  (∀ (n : ℕ), HeightSwitch.Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) →
                    HeightSwitch.Records.Check (K ^ 2) m j) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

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

- `HeightSwitch.boundary_above` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) (hh : 1 ≤ h) :
  h < HeightSwitch.boundary s q h
```

- `HeightSwitch.boundary_incr` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
  HeightSwitch.boundary s q h < HeightSwitch.boundary s q (h + 1)
```

- `HeightSwitch.formula_of_switches` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
  (ht : HeightSwitch.Switches (HeightSwitch.boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
  0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋
```

- `HeightSwitch.switches_of_formula` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
  (hf : ∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) :
  HeightSwitch.Switches (HeightSwitch.boundary s q)
```

- `HeightSwitch.floor_criterion` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  (∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) ↔
    HeightSwitch.Switches (HeightSwitch.boundary s q)
```

- `HeightSwitch.sufficient` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hs : 2 ≤ K ^ 2)
  (hs' : K ^ 2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) (ht : HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) q)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.term_sum` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable fun n => HeightSwitch.term k n u
```

- `HeightSwitch.term_deriv` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.term_deriv (k n : ℕ) (u : ℝ) : HasDerivAt (HeightSwitch.term k n) (-HeightSwitch.term (k + 1) n u) u
```

- `HeightSwitch.G_deriv` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (HeightSwitch.G k) (-HeightSwitch.G (k + 1) u) u
```

- `HeightSwitch.theta_int` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.theta_int {u : ℝ} (hu : 0 < u) : ∑' (n : ℤ), Real.exp (-u * ↑n ^ 2) = 1 + 2 * HeightSwitch.G 0 u
```

- `HeightSwitch.inversion` · line 661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inversion {x : ℝ} (hx : 0 < x) :
  x * (1 + 2 * HeightSwitch.G 0 (x ^ 2)) = √Real.pi * (1 + 2 * HeightSwitch.G 0 ((Real.pi / x) ^ 2))
```

- `HeightSwitch.density_eq` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_eq {x : ℝ} (hx : 0 < x) :
  heightDensity x = 2 * x ^ 3 * HeightSwitch.G 2 (x ^ 2) - 3 * x * HeightSwitch.G 1 (x ^ 2)
```

- `HeightSwitch.G_sq` · line 683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => HeightSwitch.G k (z ^ 2)) (-2 * x * HeightSwitch.G (k + 1) (x ^ 2)) x
```

- `HeightSwitch.G_inv` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => HeightSwitch.G k ((Real.pi / z) ^ 2))
    (2 * Real.pi ^ 2 / x ^ 3 * HeightSwitch.G (k + 1) ((Real.pi / x) ^ 2)) x
```

- `HeightSwitch.inversion_one` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inversion_one {x : ℝ} (hx : 0 < x) :
  1 + 2 * HeightSwitch.G 0 (x ^ 2) - 4 * x ^ 2 * HeightSwitch.G 1 (x ^ 2) =
    4 * √Real.pi * Real.pi ^ 2 / x ^ 3 * HeightSwitch.G 1 ((Real.pi / x) ^ 2)
```

- `HeightSwitch.density_dual` · line 709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_dual {x : ℝ} (hx : 0 < x) :
  heightDensity x = √Real.pi / Real.pi ^ 2 * ((Real.pi / x) ^ 3 * heightDensity (Real.pi / x))
```

- `HeightSwitch.G_positive` · line 722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < HeightSwitch.G k u
```

- `HeightSwitch.G_grows` · line 727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : HeightSwitch.G k u ≤ HeightSwitch.G (k + 1) u
```

- `HeightSwitch.density_deriv` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt heightDensity
    (12 * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - 3 * HeightSwitch.G 1 (x ^ 2)) x
```

- `HeightSwitch.weighted_deriv` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.weighted_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun t => t ^ 3 * heightDensity t)
    (x ^ 3 *
      (18 * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - 12 * HeightSwitch.G 1 (x ^ 2)))
    x
```

- `HeightSwitch.tail_negative` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4 * x ^ 2) :
  a * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - c * HeightSwitch.G 1 (x ^ 2) < 0
```

- `HeightSwitch.right_tail` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.right_tail : StrictAntiOn heightDensity (Set.Ici √3)
```

- `HeightSwitch.dual_tail` · line 770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.dual_tail : StrictAntiOn (fun y => y ^ 3 * heightDensity y) (Set.Ici (Real.pi / √2))
```

- `HeightSwitch.left_tail` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity √2
```

- `HeightSwitch.scale_exists` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_exists : ∃ K, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
```

- `HeightSwitch.major_start` · line 812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_start {u : ℝ} (hu : 2 ≤ u) : HeightSwitch.major 2 u ≤ 6 * Real.exp (-u)
```

- `HeightSwitch.major_step` · line 833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
  HeightSwitch.major (a + 1) u ≤ HeightSwitch.major a u * (1 / 8)
```

- `HeightSwitch.major_bound` · line 860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : HeightSwitch.major (↑n + 2) u ≤ 6 * Real.exp (-u) * (1 / 8) ^ n
```

- `HeightSwitch.summand_major` · line 872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : HeightSwitch.summand u (n + 1) ≤ HeightSwitch.major (↑n + 2) u
```

- `HeightSwitch.curvature_neg` · line 883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : HeightSwitch.curvature u < 0
```

- `HeightSwitch.density_second` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_second {x : ℝ} (hx : 0 < x) :
  HasDerivAt (deriv heightDensity) (2 * x * HeightSwitch.curvature (x ^ 2)) x
```

- `HeightSwitch.slope_strict` · line 911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc √2 √3)
```

- `HeightSwitch.scale_range` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : K ∈ Set.Icc √2 √3
```

- `HeightSwitch.scale_unique` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_unique : ∃! K, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `HeightSwitch.bin_vanish` · line 942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ ↑t < z) : HeightSwitch.bin t z = 0
```

- `HeightSwitch.bin_reflect` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_reflect (t : ℕ) (z : ℤ) : HeightSwitch.bin t (↑t - z) = HeightSwitch.bin t z
```

- `HeightSwitch.bin_pascal` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_pascal (t : ℕ) (z : ℤ) : HeightSwitch.bin (t + 1) z = HeightSwitch.bin t (z - 1) + HeightSwitch.bin t z
```

- `HeightSwitch.per_sum` · line 965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) : Summable fun j => HeightSwitch.bin t (z + j * L)
```

- `HeightSwitch.per_step` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
  HeightSwitch.per (t + 1) L z = HeightSwitch.per t L (z - 1) + HeightSwitch.per t L z
```

- `HeightSwitch.per_symm` · line 985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_symm (t : ℕ) (L z : ℤ) : HeightSwitch.per t L (↑t - z) = HeightSwitch.per t L z
```

- `HeightSwitch.per_shift` · line 993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_shift (t : ℕ) (L z : ℤ) : HeightSwitch.per t L (z + L) = HeightSwitch.per t L z
```

- `HeightSwitch.per_init` · line 1001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) : HeightSwitch.per 0 L z = if z = 0 then 1 else 0
```

- `HeightSwitch.images` · line 1017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.images (a t i : ℕ) (z : ℤ) (hi : i ≤ a + 2) (hz : 2 * z = ↑t + ↑i - 1) :
  ↑(HeightSwitch.W a t i) = HeightSwitch.per t (↑a + 2) z - HeightSwitch.per t (↑a + 2) (z + 1)
```

- `HeightSwitch.B_symm` · line 1041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_symm (n : ℕ) (k : ℤ) : HeightSwitch.B n (-k) = HeightSwitch.B n k
```

- `HeightSwitch.paired` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.paired {f : ℤ → ℝ} (hf : Summable f) : HasSum (fun j => f (↑j + 1) + f (-(↑j + 1))) (∑' (k : ℤ), f k - f 0)
```

- `HeightSwitch.reflection` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.reflection (a n : ℕ) :
  HasSum (fun j => HeightSwitch.diff (HeightSwitch.B n) ((↑j + 1) * (↑a + 2)))
    (HeightSwitch.B n 0 - HeightSwitch.B n 1 - ↑(HeightSwitch.W a (2 * n) 1))
```

- `HeightSwitch.telescope_down` · line 1075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
  ∑ v ∈ range m, HeightSwitch.diff f (k - ↑v) = f (k + 1) - f k - (f (k - ↑m + 1) - f (k - ↑m))
```

- `HeightSwitch.telescope_up` · line 1084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) : ∑ u ∈ range m, (f (k + ↑u + 1) - f (k + ↑u)) = f (k + ↑m) - f k
```

- `HeightSwitch.triangle` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
  ∑ u ∈ range m, ∑ v ∈ range m, HeightSwitch.diff f (k + ↑u - ↑v) = f (k + ↑m) - 2 * f k + f (k - ↑m)
```

- `HeightSwitch.compare_sum` · line 1105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_sum (n h : ℕ) (hn : h + 2 ≤ n) :
  HasSum (HeightSwitch.triangleTerm n (h + 1)) (↑(dyckHeightCount n (h + 1)) - ↑(dyckHeightCount n (h + 2)))
```

- `HeightSwitch.bin_raise` · line 1119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_raise (t : ℕ) (z : ℤ) : HeightSwitch.bin t z * (↑t + 1) = HeightSwitch.bin (t + 1) z * (↑t + 1 - ↑z)
```

- `HeightSwitch.bin_raise'` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_raise' (t : ℕ) (z : ℤ) : HeightSwitch.bin t (z - 1) * (↑t + 1) = HeightSwitch.bin (t + 1) z * ↑z
```

- `HeightSwitch.delta_step` · line 1141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
  (h : ∀ (z : ℤ), HeightSwitch.delta t k z = HeightSwitch.bin (t + k) z * p (↑t + ↑k) (2 * ↑z - (↑t + ↑k))) (z : ℤ) :
  HeightSwitch.delta t (k + 1) z =
    HeightSwitch.bin (t + k + 1) z *
      ((↑t + ↑k + 1 - ↑z) * p (↑t + ↑k) (2 * ↑z - (↑t + ↑k)) - ↑z * p (↑t + ↑k) (2 * (↑z - 1) - (↑t + ↑k)))
```

- `HeightSwitch.delta_one` · line 1150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_one (t : ℕ) (z : ℤ) : HeightSwitch.delta t 1 z = HeightSwitch.bin (t + 1) z * -(2 * ↑z - (↑t + 1))
```

- `HeightSwitch.delta_two` · line 1155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_two (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 2 z = HeightSwitch.bin (t + 2) z * ((2 * ↑z - (↑t + 2)) ^ 2 - (↑t + 2))
```

- `HeightSwitch.delta_three` · line 1161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_three (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 3 z =
    HeightSwitch.bin (t + 3) z * (-(2 * ↑z - (↑t + 3)) ^ 3 + (3 * (↑t + 3) - 2) * (2 * ↑z - (↑t + 3)))
```

- `HeightSwitch.delta_four` · line 1168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_four (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 4 z =
    HeightSwitch.bin (t + 4) z *
      ((2 * ↑z - (↑t + 4)) ^ 4 - (6 * (↑t + 4) - 8) * (2 * ↑z - (↑t + 4)) ^ 2 + 3 * (↑t + 4) * (↑t + 2))
```

- `HeightSwitch.delta_diff` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_diff (n : ℕ) (k : ℤ) :
  HeightSwitch.delta (2 * n) 4 (↑n + k + 2) =
    HeightSwitch.normFactor n * HeightSwitch.diff (HeightSwitch.diff (HeightSwitch.B n)) k
```

- `HeightSwitch.fourth` · line 1186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fourth (n : ℕ) (k : ℤ) :
  HeightSwitch.normFactor n * HeightSwitch.diff (HeightSwitch.diff (HeightSwitch.B n)) k =
    HeightSwitch.B (n + 2) k * HeightSwitch.quartic n k
```

- `HeightSwitch.compare_weighted` · line 1198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_weighted (n h : ℕ) (hn : h + 2 ≤ n) :
  HasSum (HeightSwitch.weighted n (h + 1))
    (HeightSwitch.normFactor n * (↑(dyckHeightCount n (h + 1)) - ↑(dyckHeightCount n (h + 2))))
```

- `HeightSwitch.width_pos` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.width_pos (n : ℕ) : 0 < HeightSwitch.width n
```

- `HeightSwitch.B_nonneg` · line 1213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ HeightSwitch.B n k
```

- `HeightSwitch.B_pos` · line 1217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_pos (n : ℕ) : 0 < HeightSwitch.B n 0
```

- `HeightSwitch.ratio_nonneg` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_nonneg (n k : ℕ) : 0 ≤ HeightSwitch.ratio n k
```

- `HeightSwitch.ratio_zero` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_zero (n : ℕ) : HeightSwitch.ratio n 0 = 1
```

- `HeightSwitch.B_next` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_next (n k : ℕ) : HeightSwitch.B n (↑k + 1) * (↑n + 1 + ↑k) = HeightSwitch.B n ↑k * (↑n - ↑k)
```

- `HeightSwitch.ratio_step` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_step (n k : ℕ) :
  HeightSwitch.ratio n (k + 1) =
    HeightSwitch.ratio n k *
      ((1 - HeightSwitch.gap (HeightSwitch.width n) ↑k) / (1 + HeightSwitch.gap (HeightSwitch.width n) ↑k))
```

- `HeightSwitch.loss_step` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss_step (m k : ℝ) (hm : 0 < m) :
  HeightSwitch.loss m (k + 1) = HeightSwitch.loss m k + (2 * HeightSwitch.gap m k + 2 * HeightSwitch.gap m k ^ 3 / 3)
```

- `HeightSwitch.ratio_exp` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) : (1 - v) / (1 + v) = Real.exp (-Real.log ((1 + v) / (1 - v)))
```

- `HeightSwitch.step_upper` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) : (1 - v) / (1 + v) ≤ Real.exp (-(2 * v + 2 * v ^ 3 / 3))
```

- `HeightSwitch.step_lower` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3) - 3 * v ^ 5) ≤ (1 - v) / (1 + v)
```

- `HeightSwitch.ratio_upper` · line 1274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_upper (n k : ℕ) : HeightSwitch.ratio n k ≤ Real.exp (-HeightSwitch.loss (HeightSwitch.width n) ↑k)
```

- `HeightSwitch.fifth` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  3 * k ^ 6 / m ^ 5 + 3 * HeightSwitch.gap m k ^ 5 ≤ 3 * (k + 1) ^ 6 / m ^ 5
```

- `HeightSwitch.ratio_lower` · line 1296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_lower (n k : ℕ) (hk : 2 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss (HeightSwitch.width n) ↑k - 3 * ↑k ^ 6 / HeightSwitch.width n ^ 5) ≤
    HeightSwitch.ratio n k
```

- `HeightSwitch.exp_upper` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_upper {d : ℝ} (hd : 0 ≤ d) : Real.exp (-d) ≤ 1 - d + d ^ 2
```

- `HeightSwitch.loss_bounds` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
  0 ≤ HeightSwitch.loss m ↑k - HeightSwitch.qarg m ↑k ∧
    HeightSwitch.loss m ↑k - HeightSwitch.qarg m ↑k ≤ HeightSwitch.qarg m ↑k ^ 2 / (6 * m)
```

- `HeightSwitch.bin_error_hi` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.ratio n k ≤ Real.exp (-p) * (1 - p ^ 2 / (6 * m) + HeightSwitch.errorPoly p / m ^ 2)
```

- `HeightSwitch.bin_error_lo` · line 1351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  Real.exp (-p) * (1 - p ^ 2 / (6 * m) - HeightSwitch.errorPoly p / m ^ 2) ≤ HeightSwitch.ratio n k
```

- `HeightSwitch.bin_error` · line 1373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  |HeightSwitch.ratio n k - Real.exp (-p) * (1 - p ^ 2 / (6 * m))| ≤ Real.exp (-p) * (HeightSwitch.errorPoly p / m ^ 2)
```

- `HeightSwitch.kernel_eq` · line 1384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.kernel n k = HeightSwitch.ratio n k * (HeightSwitch.pol p + HeightSwitch.lin p / m + 9 / (4 * m ^ 2))
```

- `HeightSwitch.pol_bound` · line 1393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
  |HeightSwitch.pol p| ≤ 20 * A ^ 2 ∧ |HeightSwitch.lin p| ≤ 20 * A ∧ HeightSwitch.errorPoly p ≤ 20 * A ^ 4
```

- `HeightSwitch.ratio_le` · line 1404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_le (n k : ℕ) {m p : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.ratio n k ≤ Real.exp (-p)
```

- `HeightSwitch.ratio_scaled` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) :
  |m ^ 2 * (HeightSwitch.ratio n k - Real.exp (-p) * (1 - p ^ 2 / (6 * m)))| ≤ Real.exp (-p) * (20 * A ^ 4) ∧
    |m * (HeightSwitch.ratio n k - Real.exp (-p))| ≤ Real.exp (-p) * (21 * A ^ 4)
```

- `HeightSwitch.kernel_bound` · line 1433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) (hM : Real.exp (-p) ≤ M) :
  |HeightSwitch.kernel n k - (HeightSwitch.leading p + HeightSwitch.corr p / m)| ≤ 1000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.quad_der` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quad_der (a b c p : ℝ) :
  HasDerivAt (fun x => Real.exp (-x) * (a * x ^ 2 + b * x + c))
    (Real.exp (-p) * (-a * p ^ 2 + (2 * a - b) * p + (b - c))) p
```

- `HeightSwitch.lead_der1` · line 1479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der1 (p : ℝ) : HasDerivAt HeightSwitch.leading (HeightSwitch.lead1 p) p
```

- `HeightSwitch.lead_der2` · line 1484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der2 (p : ℝ) : HasDerivAt HeightSwitch.lead1 (HeightSwitch.lead2 p) p
```

- `HeightSwitch.lead_der3` · line 1488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der3 (p : ℝ) : HasDerivAt HeightSwitch.lead2 (HeightSwitch.lead3 p) p
```

- `HeightSwitch.lead_der4` · line 1493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der4 (p : ℝ) : HasDerivAt HeightSwitch.lead3 (HeightSwitch.lead4 p) p
```

- `HeightSwitch.corr_der1` · line 1497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_der1 (p : ℝ) : HasDerivAt HeightSwitch.corr (HeightSwitch.corr1 p) p
```

- `HeightSwitch.corr_der2` · line 1505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_der2 (p : ℝ) : HasDerivAt HeightSwitch.corr1 (HeightSwitch.corr2 p) p
```

- `HeightSwitch.lead_bounds` · line 1513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) (he : Real.exp (-p) ≤ M) :
  |HeightSwitch.lead2 p| ≤ 200 * A ^ 2 * M ∧
    |HeightSwitch.lead3 p| ≤ 200 * A ^ 2 * M ∧ |HeightSwitch.lead4 p| ≤ 200 * A ^ 2 * M
```

- `HeightSwitch.corr_bounds` · line 1526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) (he : Real.exp (-p) ≤ M) :
  |HeightSwitch.corr1 p| ≤ 100 * A ^ 4 * M ∧ |HeightSwitch.corr2 p| ≤ 100 * A ^ 4 * M
```

- `HeightSwitch.center_bound` · line 1540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p - x| ≤ |p - z|
```

- `HeightSwitch.cubic_der` · line 1551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cubic_der (p t : ℝ) :
  HasDerivAt (fun x => HeightSwitch.cubic x (p - x)) (HeightSwitch.lead4 t * (p - t) ^ 3 / 6) t
```

- `HeightSwitch.taylor_lead` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.taylor_lead {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |HeightSwitch.lead4 x| ≤ F) :
  |HeightSwitch.leading p - HeightSwitch.cubic z (p - z)| ≤ F * (p - z) ^ 4
```

- `HeightSwitch.linear_der` · line 1576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.linear_der (p t : ℝ) :
  HasDerivAt (fun x => HeightSwitch.corr x + HeightSwitch.corr1 x * (p - x)) (HeightSwitch.corr2 t * (p - t)) t
```

- `HeightSwitch.taylor_corr` · line 1581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |HeightSwitch.corr2 x| ≤ F) :
  |HeightSwitch.corr p - (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z))| ≤ F * (p - z) ^ 2
```

- `HeightSwitch.kernel_taylor` · line 1592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : Real.exp (-p) ≤ M) (hzM : Real.exp (-z) ≤ M)
  (hd : (p - z) ^ 2 ≤ 4 * A ^ 2 / m) :
  |HeightSwitch.kernel n k -
        (HeightSwitch.cubic z (p - z) + (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z)) / m)| ≤
    5000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.avg_eq` · line 1629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m ^ 2 * c ^ 2 = m * r + t) :
  (HeightSwitch.approx z m (b / m + c) + HeightSwitch.approx z m (b / m - c)) / 2 - HeightSwitch.localTerm z m b r =
    (HeightSwitch.lead2 z * (b ^ 2 + t) / 2 + HeightSwitch.lead3 z * b * (b ^ 2 / m + 3 * m * c ^ 2) / 6 +
        HeightSwitch.corr1 z * b) /
      m ^ 2
```

- `HeightSwitch.avg_bound` · line 1636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m ^ 2 * c ^ 2 = m * r + t) (ha : 1 ≤ A) (hz : 0 ≤ z)
  (hz' : z ≤ A) (hM : Real.exp (-z) ≤ M) (hb : |b| ≤ A) (hc : m * c ^ 2 ≤ A ^ 2) (ht : |t| ≤ A ^ 2) :
  |(HeightSwitch.approx z m (b / m + c) + HeightSwitch.approx z m (b / m - c)) / 2 - HeightSwitch.localTerm z m b r| ≤
    1000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.Window.sl` · line 1666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.sl {s m L : ℝ} (self : HeightSwitch.Window s m L) : 2 ≤ s
```

- `HeightSwitch.Window.sr` · line 1667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.sr {s m L : ℝ} (self : HeightSwitch.Window s m L) : s ≤ 3
```

- `HeightSwitch.Window.ml` · line 1668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.ml {s m L : ℝ} (self : HeightSwitch.Window s m L) : 25 ≤ m
```

- `HeightSwitch.Window.ll` · line 1669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.ll {s m L : ℝ} (self : HeightSwitch.Window s m L) : 0 ≤ L
```

- `HeightSwitch.Window.near` · line 1670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.near {s m L : ℝ} (self : HeightSwitch.Window s m L) : |L ^ 2 - s * m| ≤ 8
```

- `HeightSwitch.Window.square` · line 1679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.square {s m L : ℝ} (h : HeightSwitch.Window s m L) : 2 * m - 8 ≤ L ^ 2 ∧ L ^ 2 ≤ 4 * m ∧ 1 ≤ L
```

- `HeightSwitch.radius_ge` · line 1685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.radius_ge {a : ℝ} (ha : 1 ≤ a) : 1 ≤ HeightSwitch.radius a
```

- `HeightSwitch.center_range` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.center_range {s m L a : ℝ} (h : HeightSwitch.Window s m L) (_ha : 1 ≤ a) :
  0 ≤ a ^ 2 * s ∧ a ^ 2 * s ≤ HeightSwitch.radius a ∧ Real.exp (-(a ^ 2 * s)) ≤ HeightSwitch.weight a
```

- `HeightSwitch.arg_range` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.arg_range {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  a ^ 2 ≤ HeightSwitch.qarg m (a * L + r) ∧ HeightSwitch.qarg m (a * L + r) ≤ HeightSwitch.radius a
```

- `HeightSwitch.geom_bounds` · line 1713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.geom_bounds {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  |HeightSwitch.drift s m L a r| ≤ HeightSwitch.radius a ∧
    m * HeightSwitch.tilt m L a r ^ 2 ≤ HeightSwitch.radius a ^ 2 ∧
      |4 * a ^ 2 * (L ^ 2 - s * m) * r ^ 2| ≤ HeightSwitch.radius a ^ 2
```

- `HeightSwitch.deviation` · line 1733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.deviation {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r) ^ 2 ≤ 4 * HeightSwitch.radius a ^ 2 / m
```

- `HeightSwitch.kernel_window` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_window {s m L a r : ℝ} {n k : ℕ} (hm : m = HeightSwitch.width n) (h : HeightSwitch.Window s m L)
  (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) :
  |HeightSwitch.kernel n k -
        HeightSwitch.approx (a ^ 2 * s) m (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r)| ≤
    5000 * HeightSwitch.radius a ^ 6 * HeightSwitch.weight a / m ^ 2
```

- `HeightSwitch.pair_estimate` · line 1763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pair_estimate {s m L a r : ℝ} {n k l : ℕ} (hm : m = HeightSwitch.width n) (h : HeightSwitch.Window s m L)
  (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  |(HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 - HeightSwitch.localApprox s m L a r| ≤
    6000 * HeightSwitch.radius a ^ 6 * HeightSwitch.weight a / m ^ 2
```

- `HeightSwitch.offset_ge` · line 1786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_ge (h j u v : ℕ) (hv : v ∈ range (j + 1)) : v ≤ (j + 1) * (h + 2) + u
```

- `HeightSwitch.offset_cast` · line 1792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_cast (h j u v : ℕ) (hv : v ∈ range (j + 1)) :
  ↑(HeightSwitch.offset h j u v) = (↑j + 1) * (↑h + 2) + (↑u - ↑v)
```

- `HeightSwitch.block_sum` · line 1805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  HasSum (HeightSwitch.block n h) (HeightSwitch.comparison n h)
```

- `HeightSwitch.block_avg` · line 1822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_avg (n h j : ℕ) :
  HeightSwitch.block n h j =
    ∑ u ∈ range (j + 1),
      ∑ v ∈ range (j + 1),
        (HeightSwitch.kernel n (HeightSwitch.offset h j u v) + HeightSwitch.kernel n (HeightSwitch.offset h j v u)) / 2
```

- `HeightSwitch.sum_first` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_first (n : ℕ) : ∑ i ∈ range n, ↑i = ↑n * (↑n - 1) / 2
```

- `HeightSwitch.sum_square` · line 1836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_square (n : ℕ) : ∑ i ∈ range n, ↑i ^ 2 = ↑n * (↑n - 1) * (2 * ↑n - 1) / 6
```

- `HeightSwitch.moment` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.moment (n : ℕ) : ∑ u ∈ range n, ∑ v ∈ range n, (↑u - ↑v) ^ 2 = ↑n ^ 2 * (↑n ^ 2 - 1) / 6
```

- `HeightSwitch.sum_local` · line 1855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_local (s m L : ℝ) (j : ℕ) :
  ∑ u ∈ range j, ∑ v ∈ range j, HeightSwitch.localApprox s m L (↑j) (↑u - ↑v) = HeightSwitch.model s m L ↑j
```

- `HeightSwitch.block_estimate` · line 1870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_estimate {s : ℝ} {n h j : ℕ} (hw : HeightSwitch.Window s (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.block n h j - HeightSwitch.model s (HeightSwitch.width n) (↑h + 2) (↑j + 1)| ≤
    HeightSwitch.cost (↑j + 1) / HeightSwitch.width n ^ 2
```

- `HeightSwitch.error_pos` · line 1904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.error_pos : 0 < HeightSwitch.errorConstant
```

- `HeightSwitch.cost_sum` · line 1909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cost_sum : HasSum (fun j => HeightSwitch.cost (↑j + 1)) HeightSwitch.errorConstant
```

- `HeightSwitch.bias_sum` · line 1916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bias_sum {s : ℝ} (hs : 0 < s) :
  HasSum (fun j => HeightSwitch.constantTerm s (↑j + 1)) (HeightSwitch.bias s)
```

- `HeightSwitch.slope_sum` · line 1926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_sum {s : ℝ} (hs : 0 < s) :
  HasSum (fun j => HeightSwitch.slopeTerm s (↑j + 1)) (-HeightSwitch.curvature s)
```

- `HeightSwitch.base_sum` · line 1935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HasSum (fun j => HeightSwitch.baseTerm (K ^ 2) (↑j + 1)) 0
```

- `HeightSwitch.model_sum` · line 1949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
  HasSum (fun j => HeightSwitch.model (K ^ 2) m L (↑j + 1))
    ((-HeightSwitch.curvature (K ^ 2) * (L ^ 2 - K ^ 2 * m) + HeightSwitch.bias (K ^ 2)) / m)
```

- `HeightSwitch.scale_bounds` · line 1959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
```

- `HeightSwitch.scale_curv` · line 1964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.curvature (K ^ 2) < 0
```

- `HeightSwitch.shift_formula` · line 1968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) :
  -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) n h =
    -HeightSwitch.curvature (K ^ 2) * ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n) + HeightSwitch.bias (K ^ 2)
```

- `HeightSwitch.comparison_expansion` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.comparison n h -
        -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) n h / HeightSwitch.width n| ≤
    HeightSwitch.errorConstant / HeightSwitch.width n ^ 2
```

- `HeightSwitch.comparison_sign` · line 1991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.comparison_sign (n h : ℕ) :
  HeightSwitch.comparison n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.outside_error` · line 2001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2))
  (hsep :
    HeightSwitch.errorConstant <
      -HeightSwitch.curvature (K ^ 2) * |HeightSwitch.residual (K ^ 2) n h| * HeightSwitch.width n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.exp_eight` · line 2018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_eight : 2900 ≤ Real.exp 8
```

- `HeightSwitch.exp_large` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_large : 1200000000 ≤ Real.exp 21
```

- `HeightSwitch.two_bound` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_bound {s : ℝ} (hs : 8 / 3 ≤ s) : Real.exp (-(2 ^ 2 * s)) ≤ Real.exp (-s) / 2900
```

- `HeightSwitch.tail_power` · line 2036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_power {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  (↑j + 3) ^ 10 * Real.exp (-((↑j + 3) ^ 2 * s)) ≤ Real.exp (-s) / 20000 * (1 / 2) ^ j
```

- `HeightSwitch.three_tail` · line 2064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.three_tail {s c S : ℝ} (hs : 8 / 3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : HasSum (fun j => f (↑j + 1)) S)
  (hb : ∀ (a : ℝ), 3 ≤ a → |f a| ≤ c * (a ^ 10 * Real.exp (-(a ^ 2 * s)))) :
  |S - (f 1 + f 2)| ≤ c * Real.exp (-s) / 10000
```

- `HeightSwitch.base_general` · line 2088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_general {x : ℝ} (hx : 0 < x) :
  HasSum (fun j => HeightSwitch.baseTerm (x ^ 2) (↑j + 1)) (-deriv heightDensity x)
```

- `HeightSwitch.base_small` · line 2099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_small : 0 < deriv heightDensity √(8 / 3)
```

- `HeightSwitch.scale_refined` · line 2117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  8 / 3 ≤ K ^ 2 ∧ K ^ 2 ≤ 11 / 4
```

- `HeightSwitch.test_eq` · line 2146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_eq (s q a : ℝ) :
  HeightSwitch.correctionTest s q a = HeightSwitch.polyTest s q a * Real.exp (-(a ^ 2 * s))
```

- `HeightSwitch.poly_bound` · line 2151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.poly_bound {s q a : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
  |HeightSwitch.polyTest s q a| ≤ 1000 * a ^ 10
```

- `HeightSwitch.test_bounds` · line 2187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_bounds {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  4 ≤ HeightSwitch.polyTest s 3 1 ∧
    0 ≤ HeightSwitch.polyTest s 3 2 ∧ HeightSwitch.polyTest s 4 1 ≤ -4 ∧ HeightSwitch.polyTest s 4 2 ≤ 7000
```

- `HeightSwitch.test_tail` · line 2201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_tail {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  |-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q) -
        (HeightSwitch.polyTest s q 1 * Real.exp (-s) + HeightSwitch.polyTest s q 2 * Real.exp (-(2 ^ 2 * s)))| ≤
    1000 * Real.exp (-s) / 10000
```

- `HeightSwitch.shift_range` · line 2217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  3 ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ 4
```

- `HeightSwitch.boundary_window` · line 2244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn :
    n = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ∨
      n + 1 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h)
  (hn' : 25 ≤ HeightSwitch.width n) : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)
```

- `HeightSwitch.near_iff` · line 2260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.CloseChecks (K ^ 2) ↔ HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)))
```

- `HeightSwitch.reduction` · line 2281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.CloseChecks (K ^ 2) ↔
    ∀ (n : ℕ),
      1 ≤ n →
        0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧
          ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.from_close` · line 2289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.from_close
  (ht : ∀ (K : ℝ), 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K → HeightSwitch.CloseChecks (K ^ 2)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.wave_positive` · line 2302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h + 1) : 0 < HeightSwitch.wave h i
```

- `HeightSwitch.wave_zero` · line 2308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_zero (h : ℕ) : HeightSwitch.wave h 0 = 0
```

- `HeightSwitch.wave_end` · line 2310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_end (h : ℕ) : HeightSwitch.wave h (h + 2) = 0
```

- `HeightSwitch.rate_pos` · line 2316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < HeightSwitch.rate h
```

- `HeightSwitch.rate_lt` · line 2324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rate_lt (h : ℕ) : HeightSwitch.rate h < HeightSwitch.rate (h + 1)
```

- `HeightSwitch.wave_step` · line 2332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_step (h i : ℕ) (hi : 0 < i) :
  HeightSwitch.wave h (i - 1) + HeightSwitch.wave h (i + 1) = HeightSwitch.rate h * HeightSwitch.wave h i
```

- `HeightSwitch.W_reach` · line 2340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h + 1) (ht : i ≤ t + 1)
  (hp : i % 2 = (t + 1) % 2) : 0 < HeightSwitch.W h t i
```

- `HeightSwitch.W_upper` · line 2350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_upper (h t i : ℕ) (hi : i ≤ h + 2) :
  ↑(HeightSwitch.W h t i) * HeightSwitch.wave h 1 ≤ HeightSwitch.rate h ^ t * HeightSwitch.wave h i
```

- `HeightSwitch.W_lower` · line 2370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h + 2) (hp : i % 2 = (t + 1) % 2) :
  HeightSwitch.rate h ^ t * HeightSwitch.wave h i ≤ ↑(HeightSwitch.W h (2 * h + t) i)
```

- `HeightSwitch.W_return_upper` · line 2386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return_upper (h t : ℕ) : ↑(HeightSwitch.W h t 1) ≤ HeightSwitch.rate h ^ t
```

- `HeightSwitch.W_growth` · line 2389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_growth (h : ℕ) (hh : 1 ≤ h) :
  ∃ n, h < n ∧ HeightSwitch.W h (2 * n) 1 * 2 < HeightSwitch.W (h + 1) (2 * n) 1
```

- `HeightSwitch.eventually_win` · line 2405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventually_win (h : ℕ) (hh : 1 ≤ h) :
  ∀ᶠ (n : ℕ) in Filter.atTop, dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.mode_unbounded` · line 2416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_unbounded : Filter.Tendsto modalHeight Filter.atTop Filter.atTop
```

- `HeightSwitch.stable_sign` · line 2427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    ∀ (n : ℕ),
      h < n →
        ε ≤ |HeightSwitch.residual (K ^ 2) n h| →
          |HeightSwitch.residual (K ^ 2) n h| ≤ 3 →
            (dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.residual (K ^ 2) n h ≤ 0)
```

- `HeightSwitch.wide_boundary` · line 2458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5) {h : ℕ} (hh : 2 ≤ h) :
  h + 1 < HeightSwitch.boundary s q h
```

- `HeightSwitch.straddle` · line 2464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ HeightSwitch.boundary s q h) :
  s * (↑(HeightSwitch.boundary s q h) - 1) + q < (↑h + 2) ^ 2 ∧ (↑h + 2) ^ 2 ≤ s * ↑(HeightSwitch.boundary s q h) + q
```

- `HeightSwitch.stable_comparisons` · line 2471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.stable_comparisons {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε)
  (hε' : ε ≤ 1 / 4) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    ∀ (n : ℕ),
      h < n →
        (HeightSwitch.residual (K ^ 2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
          (ε < HeightSwitch.residual (K ^ 2) n h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.mode_straddles` · line 2521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_straddles {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (↑(modalHeight n) + 1) ^ 2 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) + ε ∧
      K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) - ε < (↑(modalHeight n) + 2) ^ 2
```

- `HeightSwitch.eventual_floor_bounds` · line 2550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventual_floor_bounds {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) - ε) - 1⌋ ≤ ↑(modalHeight n) ∧
      ↑(modalHeight n) ≤ ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) + ε) - 1⌋
```

- `HeightSwitch.formula_cross` · line 2569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_cross {s q r : ℝ} (hf : HeightSwitch.Formula s q r) {n h : ℕ} (hn : 1 ≤ n) (hh : r ≤ ↑h + 1) :
  h < modalHeight n ↔ (↑h + 1 - r) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.mode_cross` · line 2577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_cross {s q : ℝ} {n h : ℕ} (h₁ : (↑(modalHeight n) + 1) ^ 2 ≤ s * ↑n + q + 1)
  (h₂ : s * ↑n + q - 1 < (↑(modalHeight n) + 2) ^ 2) :
  ((↑h + 2) ^ 2 ≤ s * ↑n + q - 1 → h < modalHeight n) ∧ (h < modalHeight n → (↑h + 2) ^ 2 ≤ s * ↑n + q + 1)
```

- `HeightSwitch.formula_dist` · line 2592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_dist {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) :
  ∀ᶠ (h : ℕ) in Filter.atTop, |(↑h + 1 - r) ^ 2 - (↑h + 2) ^ 2 - (q - HeightSwitch.shiftQ (K ^ 2))| ≤ 4
```

- `HeightSwitch.forced_r` · line 2625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_r {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) : r = -1
```

- `HeightSwitch.circle_return` · line 2643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.circle_return (x : HeightSwitch.Circle) :
  ∃ f, Filter.Tendsto f Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun i => f i • x) Filter.atTop (nhds 0)
```

- `HeightSwitch.square_return` · line 2666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.square_return (x : HeightSwitch.Circle) (N : ℕ) : 0 ∈ closure {y | ∃ m, N ≤ m ∧ m ^ 2 • x = y}
```

- `HeightSwitch.tiny_square` · line 2697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) : ∃ m, N ≤ m ∧ ∃ z, |↑m ^ 2 * α - ↑z| < δ
```

- `HeightSwitch.square_grid` · line 2706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1) (hs' : d < δ ^ 2 / 8) (ht : 1 ≤ t)
  (ht' : t < 2) : ∃ k, 1 ≤ k ∧ |↑k ^ 2 * d - t| < δ
```

- `HeightSwitch.signed_grid` · line 2734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0) (hs : |d| < 1) (hs' : |d| < δ ^ 2 / 8) :
  ∃ k, 1 ≤ k ∧ ∃ j, |↑k ^ 2 * d - ↑j - β| < δ
```

- `HeightSwitch.irrational_squares` · line 2755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
  ∃ L, N ≤ L ∧ ∃ n, |↑L ^ 2 * α - ↑n - β| < δ
```

- `HeightSwitch.gap_hits` · line 2771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s) (huv : u < v) (N : ℕ) :
  ∃ n h, N ≤ n ∧ u < (↑h + 2) ^ 2 - s * ↑n ∧ (↑h + 2) ^ 2 - s * ↑n < v
```

- `HeightSwitch.forced_q` · line 2791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hi : Irrational (K ^ 2))
  (hf : HeightSwitch.Formula (K ^ 2) q r) : q = HeightSwitch.shiftQ (K ^ 2)
```

- `HeightSwitch.exact_criterion` · line 2817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hi : Irrational (K ^ 2)) :
  (∃ J q r, J ∈ Set.Ioi 0 ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧ HeightSwitch.Formula (J ^ 2) q r) ↔
    HeightSwitch.CloseChecks (K ^ 2)
```

- `HeightSwitch.loss2_step` · line 2836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss2_step (m k : ℝ) (hm : 0 < m) :
  HeightSwitch.loss2 m (k + 1) =
    HeightSwitch.loss2 m k +
      (2 * HeightSwitch.gap m k + 2 * HeightSwitch.gap m k ^ 3 / 3 + 2 * HeightSwitch.gap m k ^ 5 / 5)
```

- `HeightSwitch.log_step2` · line 2844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5) - 3 * v ^ 7) ≤ (1 - v) / (1 + v) ∧
    (1 - v) / (1 + v) ≤ Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5))
```

- `HeightSwitch.seventh` · line 2857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  3 * k ^ 8 / m ^ 7 + 3 * HeightSwitch.gap m k ^ 7 ≤ 3 * (k + 1) ^ 8 / m ^ 7
```

- `HeightSwitch.ratio_sandwich` · line 2866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_sandwich (n k : ℕ) (hk : 2 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k - 3 * ↑k ^ 8 / HeightSwitch.width n ^ 7) ≤
      HeightSwitch.ratio n k ∧
    HeightSwitch.ratio n k ≤ Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k)
```

- `HeightSwitch.loss2_cast` · line 2888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss2_cast (m k c : ℝ) (hm : 0 < m) :
  -HeightSwitch.loss2 m k - c * k ^ 8 / m ^ 7 =
    -HeightSwitch.qarg m k +
      (-HeightSwitch.qarg m k ^ 2 / 6 / m + HeightSwitch.logFix (HeightSwitch.qarg m k) m⁻¹ c / m ^ 2)
```

- `HeightSwitch.exp_small_limit` · line 2899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_small_limit {ι : Type} {l : Filter ι} {m u v : ι → ℝ} {U V : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hu : Filter.Tendsto u l (nhds U)) (hv : Filter.Tendsto v l (nhds V)) :
  Filter.Tendsto (fun i => m i ^ 2 * (Real.exp (u i / m i + v i / m i ^ 2) - (1 + u i / m i))) l (nhds (V + U ^ 2 / 2))
```

- `HeightSwitch.exp_ratio_limit` · line 2936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_ratio_limit {ι : Type} {l : Filter ι} {m p : ι → ℝ} {z : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hp : Filter.Tendsto p l (nhds z)) (c : ℝ) :
  Filter.Tendsto
    (fun i =>
      m i ^ 2 *
        (Real.exp (-p i + (-p i ^ 2 / 6 / m i + HeightSwitch.logFix (p i) (m i)⁻¹ c / m i ^ 2)) -
          Real.exp (-p i) * (1 - p i ^ 2 / (6 * m i))))
    l (nhds (Real.exp (-z) * HeightSwitch.bSecond z))
```

- `HeightSwitch.bin_second` · line 2957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_second {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z)) :
  Filter.Tendsto
    (fun i =>
      have w := HeightSwitch.width (n i);
      have t := HeightSwitch.qarg w ↑(k i);
      w ^ 2 * (HeightSwitch.ratio (n i) (k i) - Real.exp (-t) * (1 - t ^ 2 / (6 * w))))
    l (nhds (Real.exp (-z) * HeightSwitch.bSecond z))
```

- `HeightSwitch.kernel_second` · line 2981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_second {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z)) :
  Filter.Tendsto
    (fun i =>
      have w := HeightSwitch.width (n i);
      have t := HeightSwitch.qarg w ↑(k i);
      w ^ 2 * (HeightSwitch.kernel (n i) (k i) - (HeightSwitch.leading t + HeightSwitch.corr t / w)))
    l (nhds (HeightSwitch.kernel2 z))
```

- `HeightSwitch.remainder_point` · line 3020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ) (hf : ∀ (x : ℝ), HasDerivAt f (ψ x * G x) x)
  (hg : ∀ (x : ℝ), HasDerivAt g (G x) x) (hn : ∀ (x : ℝ), p ≠ x → G x ≠ 0) :
  ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `HeightSwitch.fourth_remainder` · line 3043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fourth_remainder (p z : ℝ) :
  ∃ c ∈ Set.uIcc z p, HeightSwitch.leading p - HeightSwitch.cubic z (p - z) = HeightSwitch.lead4 c * ((p - z) ^ 4 / 24)
```

- `HeightSwitch.second_remainder` · line 3059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.second_remainder (p z : ℝ) :
  ∃ c ∈ Set.uIcc z p,
    HeightSwitch.corr p - (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z)) =
      HeightSwitch.corr2 c * ((p - z) ^ 2 / 2)
```

- `HeightSwitch.tendsto_mid` · line 3068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tendsto_mid {ι : Type} {l : Filter ι} {p : ι → ℝ} {z : ℝ} {c : ι → ℝ} (hp : Filter.Tendsto p l (nhds z))
  (hc : ∀ (i : ι), c i ∈ Set.uIcc z (p i)) : Filter.Tendsto c l (nhds z)
```

- `HeightSwitch.point_limit` · line 3078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.point_limit {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ} {D : ℝ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z))
  (hd :
    Filter.Tendsto (fun i => HeightSwitch.width (n i) * (HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i) - z) ^ 2) l
      (nhds D)) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.kernel (n i) (k i) -
          HeightSwitch.approx z (HeightSwitch.width (n i)) (HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i) - z)))
    l (nhds (HeightSwitch.pointCorrection z D))
```

- `HeightSwitch.tilt_square_limit` · line 3100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tilt_square_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => m i * HeightSwitch.tilt (m i) (L i) a r ^ 2) l (nhds (4 * (a ^ 2 * s) * r ^ 2))
```

- `HeightSwitch.tendsto_zero_sq` · line 3111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tendsto_zero_sq {ι : Type} {l : Filter ι} {u : ι → ℝ} (hu : Filter.Tendsto (fun i => u i ^ 2) l (nhds 0)) :
  Filter.Tendsto u l (nhds 0)
```

- `HeightSwitch.tilt_limit` · line 3118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tilt_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => HeightSwitch.tilt (m i) (L i) a r) l (nhds 0)
```

- `HeightSwitch.drift_limit` · line 3126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.drift_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ}
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => HeightSwitch.drift s (m i) (L i) a r) l (nhds (a ^ 2 * w + r ^ 2))
```

- `HeightSwitch.offset_limit` · line 3130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_limit {ι : Type} {l : Filter ι} {n k : ι → ℕ} {L : ι → ℝ} {s w a r : ℝ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * HeightSwitch.width (n i)) l (nhds w))
  (hk : ∀ (i : ι), ↑(k i) = a * L i + r) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.kernel (n i) (k i) -
          HeightSwitch.approx (a ^ 2 * s) (HeightSwitch.width (n i))
            (HeightSwitch.drift s (HeightSwitch.width (n i)) (L i) a r / HeightSwitch.width (n i) +
              HeightSwitch.tilt (HeightSwitch.width (n i)) (L i) a r)))
    l (nhds (HeightSwitch.pointCorrection (a ^ 2 * s) (4 * (a ^ 2 * s) * r ^ 2)))
```

- `HeightSwitch.extra_limit` · line 3173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.extra_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hpos : ∀ (i : ι), 0 < m i)
  (hm : Filter.Tendsto m l Filter.atTop) (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto
    (fun i =>
      have b := HeightSwitch.drift s (m i) (L i) a r;
      have c := HeightSwitch.tilt (m i) (L i) a r;
      m i ^ 2 *
        ((HeightSwitch.approx (a ^ 2 * s) (m i) (b / m i + c) + HeightSwitch.approx (a ^ 2 * s) (m i) (b / m i - c)) /
            2 -
          HeightSwitch.localApprox s (m i) (L i) a r))
    l (nhds (HeightSwitch.extra (a ^ 2 * s) (a ^ 2 * w + r ^ 2) (4 * (a ^ 2 * s) * r ^ 2) (4 * a ^ 2 * w * r ^ 2)))
```

- `HeightSwitch.pair_limit` · line 3204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pair_limit {ι : Type} {l : Filter ι} {n k : ι → ℕ} {L : ι → ℝ} {s w a r : ℝ} {k' : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * HeightSwitch.width (n i)) l (nhds w))
  (hk : ∀ (i : ι), ↑(k i) = a * L i + r) (hk' : ∀ (i : ι), ↑(k' i) = a * L i - r) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        ((HeightSwitch.kernel (n i) (k i) + HeightSwitch.kernel (n i) (k' i)) / 2 -
          HeightSwitch.localApprox s (HeightSwitch.width (n i)) (L i) a r))
    l (nhds (HeightSwitch.coefficient s w a r))
```

- `HeightSwitch.block_limit` · line 3232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_limit {ι : Type} {l : Filter ι} {n : ι → ℕ} {s w : ℝ} {h : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => (↑(h i) + 2) ^ 2 - s * HeightSwitch.width (n i)) l (nhds w)) (j : ℕ) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.block (n i) (h i) j - HeightSwitch.model s (HeightSwitch.width (n i)) (↑(h i) + 2) (↑j + 1)))
    l (nhds (HeightSwitch.blockCorrection s w j))
```

- `HeightSwitch.second_expansion` · line 3250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.second_expansion {ι : Type} {l : Filter ι} {n : ι → ℕ} {w : ℝ} {h : ι → ℕ} {K : ℝ} (hk : 0 < K)
  (hK : IsMaxOn heightDensity (Set.Ioi 0) K) (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => (↑(h i) + 2) ^ 2 - K ^ 2 * HeightSwitch.width (n i)) l (nhds w))
  (hh : ∀ᶠ (i : ι) in l, 1 ≤ h i ∧ h i < n i ∧ HeightSwitch.Window (K ^ 2) (HeightSwitch.width (n i)) (↑(h i) + 2)) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.comparison (n i) (h i) -
          -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) (n i) (h i) / HeightSwitch.width (n i)))
    l (nhds (HeightSwitch.nextCoeff (K ^ 2) w))
```

- `HeightSwitch.exp_eight_up` · line 3273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_eight_up : Real.exp (8 + 7 / 100) ≤ 3400
```

- `HeightSwitch.two_lower` · line 3282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_lower {s : ℝ} (hs : s ≤ 269 / 100) : Real.exp (-s) / 3400 ≤ Real.exp (-(2 ^ 2 * s))
```

- `HeightSwitch.base_tail` · line 3288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_tail {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  |-deriv heightDensity √s -
        (HeightSwitch.pol s * Real.exp (-s) + 4 * HeightSwitch.pol (2 ^ 2 * s) * Real.exp (-(2 ^ 2 * s)))| ≤
    100 * Real.exp (-s) / 10000
```

- `HeightSwitch.sharp_scale` · line 3313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  267 / 100 ≤ K ^ 2 ∧ K ^ 2 ≤ 269 / 100
```

- `HeightSwitch.sharp_tests` · line 3336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_tests {s : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) :
  -102 / 100 ≤ HeightSwitch.polyTest s (354 / 100) 1 ∧
    3900 ≤ HeightSwitch.polyTest s (354 / 100) 2 ∧
      HeightSwitch.polyTest s (365 / 100) 1 ≤ -174 / 100 ∧ HeightSwitch.polyTest s (365 / 100) 2 ≤ 4600
```

- `HeightSwitch.sharp_shift` · line 3350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  354 / 100 ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ 365 / 100
```

- `HeightSwitch.coeff_plain` · line 3381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.coeff_plain (s w a r : ℝ) :
  HeightSwitch.coefficient s w a r = HeightSwitch.plain s w a r * Real.exp (-(a ^ 2 * s))
```

- `HeightSwitch.abs_monomial` · line 3386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a) (hr : |r| ≤ a) (i j k l : ℕ)
  (hk : k + l ≤ 12) :
  -(3 ^ i * 4 ^ j * a ^ 12) ≤ s ^ i * w ^ j * a ^ k * r ^ l ∧ s ^ i * w ^ j * a ^ k * r ^ l ≤ 3 ^ i * 4 ^ j * a ^ 12
```

- `HeightSwitch.plain_bound` · line 3398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  |HeightSwitch.plain s w a r| ≤ 20000 * a ^ 12
```

- `HeightSwitch.block_plain` · line 3437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_plain (s q : ℝ) (j : ℕ) :
  HeightSwitch.blockCorrection s (q - 5 * s / 2) j = HeightSwitch.plainBlock s q j * Real.exp (-((↑j + 1) ^ 2 * s))
```

- `HeightSwitch.shifted_bound` · line 3441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shifted_bound {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) (i j : ℕ) :
  -((1 / 100) ^ i * (6 / 100) ^ j) ≤ (s - 268 / 100) ^ i * (q - 36 / 10) ^ j ∧
    (s - 268 / 100) ^ i * (q - 36 / 10) ^ j ≤ (1 / 100) ^ i * (6 / 100) ^ j
```

- `HeightSwitch.eval_block_0` · line 3450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_0 (s q : ℝ) :
  HeightSwitch.plainBlock s q 0 =
    2 * s ^ 2 * q ^ 2 + -44 / 3 * s ^ 3 * q + 3001 / 120 * s ^ 4 + -14 * s * q ^ 2 + 153 / 2 * s ^ 2 * q +
                        -2119 / 20 * s ^ 3 +
                      35 / 2 * q ^ 2 +
                    -205 / 2 * s * q +
                  1175 / 8 * s ^ 2 +
                2 / 3 * s ^ 4 * q +
              -21 / 10 * s ^ 5 +
            20 * q +
          -199 / 4 * s +
        9 / 4 +
      1 / 18 * s ^ 6
```

- `HeightSwitch.bound_block_0` · line 3470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_0 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 0 ≤ 51 / 100
```

- `HeightSwitch.eval_block_1` · line 3477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_1 (s q : ℝ) :
  HeightSwitch.plainBlock s q 1 =
    2048 * s ^ 2 * q ^ 2 + -57344 / 3 * s ^ 3 * q + 30336 * s ^ 2 * q + 675968 / 15 * s ^ 4 + -323136 / 5 * s ^ 3 +
                        32680 * s ^ 2 +
                      -3584 * s * q ^ 2 +
                    -13280 * s * q +
                  -4696 * s +
                1120 * q ^ 2 +
              1160 * q +
            84 +
          8192 / 3 * s ^ 4 * q +
        -169984 / 15 * s ^ 5 +
      8192 / 9 * s ^ 6
```

- `HeightSwitch.bound_block_1` · line 3497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_1 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 1 ≤ -2600
```

- `HeightSwitch.eval_block_2` · line 3504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_2 (s q : ℝ) :
  HeightSwitch.plainBlock s q 2 =
    118098 * s ^ 2 * q ^ 2 + -1495908 * s ^ 3 * q + 2473497 / 2 * s ^ 2 * q + 195537483 / 40 * s ^ 4 +
                          -78229719 / 20 * s ^ 3 +
                        8690895 / 8 * s ^ 2 +
                      -91854 * s * q ^ 2 +
                    -557685 / 2 * s * q +
                  -347679 / 4 * s +
                25515 / 2 * q ^ 2 +
              12960 * q +
            3561 / 4 +
          354294 * s ^ 4 * q +
        -20608101 / 10 * s ^ 5 +
      531441 / 2 * s ^ 6
```

- `HeightSwitch.bound_block_2` · line 3524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_2 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 2 ≤ 0
```

- `HeightSwitch.correction_tail` · line 3531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.correction_tail {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  20000 * (↑j + 4) ^ 14 * Real.exp (-((↑j + 4) ^ 2 * s)) ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.tail_actual` · line 3560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_actual {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) (j : ℕ) :
  |HeightSwitch.blockCorrection s (q - 5 * s / 2) (j + 3)| ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.correction_neg` · line 3588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.nextCoeff (K ^ 2) (HeightSwitch.shiftQ (K ^ 2) - 5 * K ^ 2 / 2) < 0
```

- `HeightSwitch.tau_pos` · line 3624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 0 < HeightSwitch.tau (K ^ 2)
```

- `HeightSwitch.focus_rows` · line 3636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_rows (s : ℝ) : Filter.Tendsto Prod.fst (HeightSwitch.focus s) Filter.atTop
```

- `HeightSwitch.width_top` · line 3639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.width_top : Filter.Tendsto HeightSwitch.width Filter.atTop Filter.atTop
```

- `HeightSwitch.focus_mem` · line 3645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_mem (s : ℝ) : ∀ᶠ (p : ℕ × ℕ) in HeightSwitch.focus s, p ∈ HeightSwitch.closeSet s
```

- `HeightSwitch.focus_zero` · line 3649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun p => HeightSwitch.residual (K ^ 2) p.1 p.2) (HeightSwitch.focus (K ^ 2)) (nhds 0)
```

- `HeightSwitch.focus_limit` · line 3663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun p => HeightSwitch.normalized (K ^ 2) p.1 p.2 - HeightSwitch.scaled (K ^ 2) p.1 p.2)
    (HeightSwitch.focus (K ^ 2)) (nhds (-HeightSwitch.tau (K ^ 2)))
```

- `HeightSwitch.normalized_sign` · line 3684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) :
  HeightSwitch.normalized (K ^ 2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.close_estimate` · line 3690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (h : ℕ),
      (n, h) ∈ HeightSwitch.closeSet (K ^ 2) →
        (HeightSwitch.scaled (K ^ 2) n h < HeightSwitch.tau (K ^ 2) - ε →
            dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
          (HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.scaled (K ^ 2) n h →
            dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.near_close` · line 3706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)) (he : HeightSwitch.Near (K ^ 2) n h) :
  (n, h) ∈ HeightSwitch.closeSet (K ^ 2)
```

- `HeightSwitch.timely` · line 3717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
    dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.grid_facts` · line 3743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 2 ≤ h) :
  h < HeightSwitch.previous (K ^ 2) h ∧
    0 < HeightSwitch.remainder (K ^ 2) h ∧
      HeightSwitch.remainder (K ^ 2) h ≤ 1 ∧
        HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h = K ^ 2 * HeightSwitch.remainder (K ^ 2) h ∧
          HeightSwitch.grid (K ^ 2) h ≤ HeightSwitch.scaled (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ∧
            HeightSwitch.scaled (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ≤
              HeightSwitch.grid (K ^ 2) h + 8 * HeightSwitch.remainder (K ^ 2) h
```

- `HeightSwitch.previous_estimate` · line 3770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.previous (K ^ 2) h;
    (HeightSwitch.grid (K ^ 2) h < HeightSwitch.tau (K ^ 2) - ε → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
      (HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.grid (K ^ 2) h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.rational_spacing` · line 3813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_spacing {s : ℝ} (hr : ¬Irrational s) :
  ∃ d, 0 < d ∧ ∀ (n h : ℕ), 0 < HeightSwitch.residual s n h → d ≤ HeightSwitch.residual s n h
```

- `HeightSwitch.rational_grid` · line 3834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hr : ¬Irrational (K ^ 2)) :
  Filter.Tendsto (HeightSwitch.grid (K ^ 2)) Filter.atTop Filter.atTop
```

- `HeightSwitch.required_grid_gap` · line 3853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : ∃ J q r, J ∈ Set.Ioi 0 ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧ HeightSwitch.Formula (J ^ 2) q r) (ε : ℝ) :
  0 < ε → ∀ᶠ (h : ℕ) in Filter.atTop, HeightSwitch.tau (K ^ 2) - ε ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.eventual_switches` · line 3867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε)
  (hg : ∀ᶠ (h : ℕ) in Filter.atTop, HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.grid (K ^ 2) h) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
    dyckHeightCount n h < dyckHeightCount n (h + 1) ∧ dyckHeightCount (n - 1) (h + 1) ≤ dyckHeightCount (n - 1) h
```

- `HeightSwitch.all_large_columns` · line 3876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (h : ℕ),
      1 ≤ h →
        h < n →
          (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n →
              dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
            (n + 1 < HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h →
              dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.eventually_unimodal` · line 3901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (i j : ℕ),
      1 ≤ i →
        i < j →
          j < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i → dyckHeightCount n (j + 1) ≤ dyckHeightCount n j
```

- `HeightSwitch.between_rows` · line 3915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    HeightSwitch.guess (K ^ 2) n ≤ ↑(modalHeight n) ∧ ↑(modalHeight n) ≤ HeightSwitch.guess (K ^ 2) (n + 1)
```

- `HeightSwitch.guess_step` · line 3939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
  HeightSwitch.guess (K ^ 2) (n + 1) ≤ HeightSwitch.guess (K ^ 2) n + 1
```

- `HeightSwitch.guess_mono` · line 3958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (HeightSwitch.guess s)
```

- `HeightSwitch.exceptions` · line 3965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ H, ∀ (N : ℕ), ↑(HeightSwitch.misses (K ^ 2) N) ≤ ↑H + √(K ^ 2 * ↑N + HeightSwitch.shiftQ (K ^ 2))
```

- `HeightSwitch.density_one` · line 3995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun N => ↑(HeightSwitch.misses (K ^ 2) N) / ↑N) Filter.atTop (nhds 0)
```

- `HeightSwitch.fastB_cast` · line 4027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fastB_cast (n k : ℕ) : ↑(HeightSwitch.fastB n k) = HeightSwitch.B n ↑k
```

- `HeightSwitch.double_diff` · line 4033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.double_diff (n : ℕ) (k : ℤ) :
  (2 * ↑n + 1) * (2 * ↑n + 2) * HeightSwitch.diff (HeightSwitch.B n) k =
    (4 * ↑k ^ 2 - (2 * ↑n + 2)) * HeightSwitch.B (n + 1) k
```

- `HeightSwitch.unit_cast` · line 4044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unit_cast (n a j : ℕ) :
  ↑(HeightSwitch.unitTerm n (a + 2) (j + 1)) =
    (2 * ↑n + 1) * (2 * ↑n + 2) * HeightSwitch.diff (HeightSwitch.B n) ((↑j + 1) * (↑a + 2))
```

- `HeightSwitch.fastSum_eq` · line 4052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fastSum_eq (n L u : ℕ) :
  ↑(HeightSwitch.fastSum n L u) = ∑ j ∈ range u, ↑(HeightSwitch.unitTerm n L (j + 1))
```

- `HeightSwitch.strip_eq` · line 4058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.strip_eq (n a : ℕ) :
  ↑(HeightSwitch.strip n a) =
    (2 * ↑n + 1) * (2 * ↑n + 2) * (HeightSwitch.B n 0 - HeightSwitch.B n 1 - ↑(HeightSwitch.W a (2 * n) 1))
```

- `HeightSwitch.sign_exact` · line 4069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  HeightSwitch.signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.exp_interval` · line 4081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_interval {x : ℝ} (hx : |x| ≤ 1) :
  have S := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040;
  S - x ^ 8 / 30000 ≤ Real.exp x ∧ Real.exp x ≤ S + x ^ 8 / 30000
```

- `HeightSwitch.exp_close_bounds` · line 4095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_close_bounds {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  (31023325 / 10000 ≤ Real.exp (3 * s) ∧ Real.exp (3 * s) ≤ 31023328 / 10000) ∧
    2047000000 ≤ Real.exp (8 * s) ∧ Real.exp (8 * s) ≤ 2048000000
```

- `HeightSwitch.four_tail` · line 4128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.four_tail {s c S : ℝ} (hs : 8 / 3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : HasSum (fun j => f (↑j + 1)) S)
  (hb : ∀ (a : ℝ), 4 ≤ a → |f a| ≤ c * (a ^ 10 * Real.exp (-(a ^ 2 * s)))) :
  |S - (f 1 + f 2 + f 3)| ≤ c * Real.exp (-s) / 2500000000
```

- `HeightSwitch.rel_exp` · line 4159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rel_exp {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  Real.exp (-s) / 3102.3328 ≤ Real.exp (-(2 ^ 2 * s)) ∧
    Real.exp (-(2 ^ 2 * s)) ≤ Real.exp (-s) / 3102.3325 ∧
      Real.exp (-s) / 2048000000 ≤ Real.exp (-(3 ^ 2 * s)) ∧ Real.exp (-(3 ^ 2 * s)) ≤ Real.exp (-s) / 2047000000
```

- `HeightSwitch.base_tail3` · line 4167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_tail3 {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  |-deriv heightDensity √s -
        (HeightSwitch.pol s * Real.exp (-s) + 4 * HeightSwitch.pol (2 ^ 2 * s) * Real.exp (-(2 ^ 2 * s)) +
          9 * HeightSwitch.pol (3 ^ 2 * s) * Real.exp (-(3 ^ 2 * s)))| ≤
    100 * Real.exp (-s) / 2500000000
```

- `HeightSwitch.precise_scale` · line 4194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.sLo ≤ K ^ 2 ∧ K ^ 2 ≤ HeightSwitch.sHi
```

- `HeightSwitch.tight_tests` · line 4226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tight_tests {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  -1.37235 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 1 ∧
    4257.33 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 2 ∧
      355700 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 3 ∧
        HeightSwitch.polyTest s HeightSwitch.qHi 1 ≤ -1.37264 ∧
          HeightSwitch.polyTest s HeightSwitch.qHi 2 ≤ 4257.46 ∧ HeightSwitch.polyTest s HeightSwitch.qHi 3 ≤ 355800
```

- `HeightSwitch.test_tail3` · line 4242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_tail3 {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  |-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q) -
        (HeightSwitch.polyTest s q 1 * Real.exp (-s) + HeightSwitch.polyTest s q 2 * Real.exp (-(2 ^ 2 * s)) +
          HeightSwitch.polyTest s q 3 * Real.exp (-(3 ^ 2 * s)))| ≤
    1000 * Real.exp (-s) / 2500000000
```

- `HeightSwitch.precise_shift` · line 4260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.qLo ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ HeightSwitch.qHi
```

- `HeightSwitch.segment_spec` · line 4298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.segment_spec (a j : ℕ) (hs : HeightSwitch.segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a + j) :
  HeightSwitch.verify h = true
```

- `HeightSwitch.checked_row` · line 4308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 1 ≤ h)
  (hv : HeightSwitch.verify h = true) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h = HeightSwitch.firstRow h ∧
    h + 1 < HeightSwitch.firstRow h ∧
      dyckHeightCount (HeightSwitch.firstRow h) h < dyckHeightCount (HeightSwitch.firstRow h) (h + 1) ∧
        dyckHeightCount (HeightSwitch.firstRow h - 1) (h + 1) ≤ dyckHeightCount (HeightSwitch.firstRow h - 1) h
```

- `HeightSwitch.quartic_pos` · line 4340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quartic_pos {n : ℕ} {k : ℤ} (hk : 11 * (↑n + 2) ≤ 4 * ↑k ^ 2) : 0 < HeightSwitch.quartic n k
```

- `HeightSwitch.descending_tail` · line 4351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11 * (n + 2) ≤ 4 * (h + 2) ^ 2) :
  dyckHeightCount n (h + 1) ≤ dyckHeightCount n h
```

- `HeightSwitch.win_of_check` · line 4377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (hv : HeightSwitch.verify h = true) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.tail_agrees` · line 4388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (ht : 11 * (n + 2) ≤ 4 * (h + 2) ^ 2) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.first_segment` · line 4398 · verified · axioms `propext`

```lean
HeightSwitch.first_segment : HeightSwitch.segment 1 64 = true
```

- `HeightSwitch.second_segment` · line 4400 · verified · axioms `propext`

```lean
HeightSwitch.second_segment : HeightSwitch.segment 65 36 = true
```

- `HeightSwitch.verified_prefix` · line 4402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : HeightSwitch.verify h = true
```

- `HeightSwitch.prefix_comparison` · line 4407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (hu : n ≤ 3855) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.prefix_formula` · line 4416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : n ≤ 3855) : 0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Bounds.S_pos` · line 4450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.S_pos : 0 < ↑HeightSwitch.Bounds.S
```

- `HeightSwitch.Bounds.Fits.whole` · line 4461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.whole (a : ℕ) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.whole a) ↑a
```

- `HeightSwitch.Bounds.Fits.add` · line 4482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.add {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a + b) (x + y)
```

- `HeightSwitch.Bounds.Fits.neg` · line 4487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.neg {a : HeightSwitch.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Bounds.Fits a x) :
  HeightSwitch.Bounds.Fits (-a) (-x)
```

- `HeightSwitch.Bounds.Fits.sub` · line 4492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.sub {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a - b) (x - y)
```

- `HeightSwitch.Bounds.down_le` · line 4494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.down_le (a b : ℤ) (hb : 0 < ↑b) : ↑(HeightSwitch.Bounds.down a b) * ↑b ≤ ↑a
```

- `HeightSwitch.Bounds.le_up` · line 4498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.le_up (a b : ℤ) (hb : 0 < ↑b) : ↑a ≤ ↑(HeightSwitch.Bounds.up a b) * ↑b
```

- `HeightSwitch.Bounds.Fits.div` · line 4505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.div {a : HeightSwitch.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Bounds.Fits a x) (n : ℕ)
  (hn : 0 < n) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.shrink a n) (x / ↑n)
```

- `HeightSwitch.Bounds.mul_corners` · line 4514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.mul_corners {x y p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
  min (min (p * u) (p * v)) (min (q * u) (q * v)) ≤ x * y ∧ x * y ≤ max (max (p * u) (p * v)) (max (q * u) (q * v))
```

- `HeightSwitch.Bounds.Fits.mul` · line 4529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.mul {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a * b) (x * y)
```

- `HeightSwitch.Bounds.compute_fits` · line 4575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.compute_fits {z b D T x e i j k : ℝ} {z' b' D' T' x' e' i' j' k' : HeightSwitch.Bounds.Box}
  (hz : HeightSwitch.Bounds.Fits z' z) (hb : HeightSwitch.Bounds.Fits b' b) (hD : HeightSwitch.Bounds.Fits D' D)
  (hT : HeightSwitch.Bounds.Fits T' T) (hx : HeightSwitch.Bounds.Fits x' x) (he : HeightSwitch.Bounds.Fits e' e)
  (hi : HeightSwitch.Bounds.Fits i' i) (hj : HeightSwitch.Bounds.Fits j' j) (hk : HeightSwitch.Bounds.Fits k' k) :
  have c := HeightSwitch.Bounds.compute HeightSwitch.Bounds.whole HeightSwitch.Bounds.shrink z' b' D' T' x' e' i' j' k';
  have t := HeightSwitch.Bounds.compute Nat.cast HeightSwitch.Bounds.fdiv z b D T x e i j k;
  HeightSwitch.Bounds.Fits c.1 t.1 ∧ HeightSwitch.Bounds.Fits c.2.1 t.2.1 ∧ HeightSwitch.Bounds.Fits c.2.2 t.2.2
```

- `HeightSwitch.Bounds.valid_three` · line 4663 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.valid_three :
  HeightSwitch.Bounds.valid 10 ∧ HeightSwitch.Bounds.valid 1000 ∧ HeightSwitch.Bounds.valid 27000
```

- `HeightSwitch.Bounds.bounds_three` · line 4666 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.bounds_three :
  -14 * HeightSwitch.Bounds.S ≤ 10 * (HeightSwitch.Bounds.headBox 10).lo ∧
    10 * (HeightSwitch.Bounds.headBox 10).hi ≤ -4 * HeightSwitch.Bounds.S ∧
      -12 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 1000).lo ∧
        (HeightSwitch.Bounds.headBox 1000).hi ≤ 12 * HeightSwitch.Bounds.S ∧
          -400 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 27000).lo ∧
            (HeightSwitch.Bounds.headBox 27000).hi ≤ 400 * HeightSwitch.Bounds.S
```

- `HeightSwitch.Bounds.scale_fits` · line 4671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.scale_fits {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  HeightSwitch.Bounds.Fits HeightSwitch.Bounds.scaleBox s
```

- `HeightSwitch.Bounds.x_fits` · line 4675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 3800) :
  HeightSwitch.Bounds.Fits HeightSwitch.Bounds.xBox x
```

- `HeightSwitch.Bounds.w_fits` · line 4679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h t : ℕ)
  (ht : |HeightSwitch.residual (K ^ 2) n h| ≤ ↑t / 10000) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n)
```

- `HeightSwitch.Bounds.rem_fits` · line 4692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.rem_fits {y : ℝ} (hy : |y| ≤ 3) : HeightSwitch.Bounds.Fits HeightSwitch.Bounds.remBox y
```

- `HeightSwitch.Bounds.err_fits` · line 4697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.err_fits (a : ℕ) {e : ℝ} (he : -(3 * ↑a ^ 2) ^ 4 / 20 - 1 ≤ e) (he' : e ≤ (3 * ↑a ^ 2) ^ 2) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e
```

- `HeightSwitch.Bounds.mult_fits` · line 4702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.mult_fits {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) {a : ℕ} (ha : 1 ≤ a)
  (ha' : a ≤ 4) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.multBox a) (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s))
```

- `HeightSwitch.Bounds.valid.safe_at` · line 4721 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.valid.safe_at {t : ℕ} (hv : HeightSwitch.Bounds.valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
  HeightSwitch.Bounds.safe t a r
```

- `HeightSwitch.Bounds.box_approx` · line 4741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.box_approx {a r : ℕ} {sb wb xb : HeightSwitch.Bounds.Box}
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r)) {s w x e : ℝ}
  (hs : HeightSwitch.Bounds.Fits sb s) (hw : HeightSwitch.Bounds.Fits wb w) (hx : HeightSwitch.Bounds.Fits xb x)
  (he : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e) :
  HeightSwitch.Bounds.ApproxBox (HeightSwitch.Bounds.boxes sb wb xb a r).2.2 (↑a ^ 2 * s) (↑a ^ 2 * w + ↑r ^ 2)
    (4 * (↑a ^ 2 * s) * ↑r ^ 2) (4 * (↑a ^ 2 * w) * ↑r ^ 2) x e
```

- `HeightSwitch.jet_bound` · line 4770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) : |Real.exp c| ≤ 3
```

- `HeightSwitch.exp_jet` · line 4781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.exp p = 1 + p + p ^ 2 / 2 + p ^ 3 * u / 6
```

- `HeightSwitch.cosh_jet` · line 4804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cosh_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.cosh p = 1 + p ^ 2 / 2 + p ^ 4 / 24 + p ^ 6 * u / 720
```

- `HeightSwitch.sinh_jet` · line 4838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sinh_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.sinh p = p + p ^ 3 / 6 + p ^ 5 * u / 120
```

- `HeightSwitch.expo_split` · line 4873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.expo_split (x e z b d c : ℝ) (hc : c ^ 2 = x * d) :
  have v := z + b * x;
  have A0 := -b - z * z / 6;
  have A1 := -(b * (v + z) + d) / 6 + v / 12 - v * (v * v + 3 * x * d) / 15 + x * e;
  have B1 := -v / 3 + x * (1 / 12 - (3 * (v * v) + x * d) / 15);
  HeightSwitch.expo x e (v + c) = -z + x * (A0 + x * A1) + c * (-1 + x * B1)
```

- `HeightSwitch.quart_split` · line 4883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quart_split (x z b D T c : ℝ) (hc : c ^ 2 = x * (D + x * T)) :
  have P := 4 * (z * z) - 12 * z + 3;
  have E0 := (8 * z - 12) * b + 4 * D + 14 * z - 6;
  have E1 := 4 * (b * b) + 4 * T + 14 * b + 9 / 4;
  HeightSwitch.quart x (z + b * x + c) = P + x * (E0 + x * E1) + c * (8 * z - 12 + x * (8 * b + 14))
```

- `HeightSwitch.mean_exp` · line 4892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mean_exp (z y u V W : ℝ) :
  (Real.exp (-z + y + u) * (V + W) + Real.exp (-z + y + -u) * (V + -W)) / 2 =
    Real.exp (-z) * Real.exp y * (V * Real.cosh u + W * Real.sinh u)
```

- `HeightSwitch.cosh_expand` · line 4898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cosh_expand (x d D T B B1 i c : ℝ) (hc : c ^ 2 = x * d) (hd : d = D + x * T) (hb : B = -1 + x * B1)
  (hi : Real.cosh (c * B) = 1 + (c * B) ^ 2 / 2 + (c * B) ^ 4 / 24 + (c * B) ^ 6 * i / 720) :
  Real.cosh (c * B) =
    1 + x * D / 2 +
      x ^ 2 * ((T + d * B1 * (B - 1)) / 2 + d * d * (B * B * (B * B)) / 24 * (1 + x * d * (B * B) * i / 30))
```

- `HeightSwitch.sinh_expand` · line 4907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sinh_expand (x d B j c : ℝ) (hc : c ^ 2 = x * d)
  (hj : Real.sinh (c * B) = c * B + (c * B) ^ 3 / 6 + (c * B) ^ 5 * j / 120) :
  Real.sinh (c * B) = c * B * (1 + x * (d * (B * B) / 6 * (1 + x * d * (B * B) * j / 20)))
```

- `HeightSwitch.exp_expand` · line 4914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_expand (x A A0 A1 k : ℝ) (ha : A = A0 + x * A1)
  (hk : Real.exp (x * A) = 1 + x * A + (x * A) ^ 2 / 2 + (x * A) ^ 3 * k / 6) :
  Real.exp (x * A) = 1 + x * A0 + x ^ 2 * (A1 + A * A / 2 * (1 + x * A * k / 3))
```

- `HeightSwitch.inside_expand` · line 4920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c ^ 2 = x * d) (hd : d = D + x * T)
  (hb : B = -1 + x * B1) (he : E = E0 + x * E1) (ho : O = O0 + x * O1) :
  have M := E0 + P * D / 2 - D * O0;
  have N := E1 + E * D / 2 + (P + x * E) * F - T * O0 + d * (B1 * O - O1 + B * O * G);
  (P + x * E) * (1 + x * D / 2 + x ^ 2 * F) + c * O * (c * B * (1 + x * G)) = P + x * (M + x * N)
```

- `HeightSwitch.outer_expand` · line 4929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.outer_expand (x A0 H P M N : ℝ) :
  (1 + x * A0 + x ^ 2 * H) * (P + x * (M + x * N)) =
    P + x * (M + A0 * P) + x ^ 2 * (N + A0 * (M + x * N) + H * (P + x * (M + x * N)))
```

- `HeightSwitch.localX_eq` · line 4935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.localX_eq (z x b D : ℝ) :
  have P := 4 * (z * z) - 12 * z + 3;
  have M := (8 * z - 12) * b + 4 * D + 14 * z - 6 + P * D / 2 - D * (8 * z - 12);
  Real.exp (-z) * (P + x * (M + (-b - z * z / 6) * P)) = HeightSwitch.localX z x b D
```

- `HeightSwitch.sample_pair` · line 4946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sample_pair {bnd : HeightSwitch.Bounds.Box} {z b D T x e c : ℝ}
  (h : HeightSwitch.Bounds.ApproxBox bnd z b D T x e) (hc : c ^ 2 = x * (D + x * T)) :
  ∃ R,
    HeightSwitch.Bounds.Fits bnd R ∧
      (HeightSwitch.sample x e (z + b * x + c) + HeightSwitch.sample x e (z + b * x - c)) / 2 =
        HeightSwitch.localX z x b D + Real.exp (-z) * x ^ 2 * R
```

- `HeightSwitch.small_log` · line 5000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 6) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5) - 2 * v ^ 7 / 5) ≤ (1 - v) / (1 + v)
```

- `HeightSwitch.seventh_tight` · line 5011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  k ^ 8 / 20 / m ^ 7 + 2 * HeightSwitch.gap m k ^ 7 / 5 ≤ (k + 1) ^ 8 / 20 / m ^ 7
```

- `HeightSwitch.ratio_refined` · line 5019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_refined (n k : ℕ) (hk : 6 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k - ↑k ^ 8 / 20 / HeightSwitch.width n ^ 7) ≤
    HeightSwitch.ratio n k
```

- `HeightSwitch.ratio_pair` · line 5034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ HeightSwitch.width n) (hx : x = (HeightSwitch.width n)⁻¹)
  (hp : p = HeightSwitch.qarg (HeightSwitch.width n) ↑k) (hu : p ≤ U) (hu' : 36 * U ≤ HeightSwitch.width n) :
  Real.exp (HeightSwitch.expo x (-U ^ 4 / 20 - 1) p) ≤ HeightSwitch.ratio n k ∧
    HeightSwitch.ratio n k ≤ Real.exp (HeightSwitch.expo x (U ^ 2) p)
```

- `HeightSwitch.Sharp.toWindow` · line 5068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.toWindow {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : HeightSwitch.Window s m L
```

- `HeightSwitch.Sharp.smin` · line 5069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.smin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : HeightSwitch.sLo ≤ s
```

- `HeightSwitch.Sharp.smax` · line 5070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.smax {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : s ≤ HeightSwitch.sHi
```

- `HeightSwitch.Sharp.mmin` · line 5071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.mmin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : 3800 ≤ m
```

- `HeightSwitch.Sharp.Lmin` · line 5072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.Lmin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : 103 ≤ L
```

- `HeightSwitch.Sharp.arg` · line 5074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.arg {s m L a r : ℝ} (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  5 / 2 * a ^ 2 ≤ HeightSwitch.qarg m (a * L + r) ∧ HeightSwitch.qarg m (a * L + r) ≤ 3 * a ^ 2
```

- `HeightSwitch.quart_nonneg` · line 5098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ HeightSwitch.quart x p
```

- `HeightSwitch.ratio_weight` · line 5102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ HeightSwitch.width n) (hx : x = (HeightSwitch.width n)⁻¹)
  (hp : p = HeightSwitch.qarg (HeightSwitch.width n) ↑k) (hu : p ≤ U) (hu' : 36 * U ≤ HeightSwitch.width n) :
  (0 ≤ HeightSwitch.quart x p →
      HeightSwitch.sample x (-U ^ 4 / 20 - 1) p ≤ HeightSwitch.kernel n k ∧
        HeightSwitch.kernel n k ≤ HeightSwitch.sample x (U ^ 2) p) ∧
    (HeightSwitch.quart x p ≤ 0 →
      HeightSwitch.sample x (U ^ 2) p ≤ HeightSwitch.kernel n k ∧
        HeightSwitch.kernel n k ≤ HeightSwitch.sample x (-U ^ 4 / 20 - 1) p)
```

- `HeightSwitch.real_pair_sandwich` · line 5117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ} (h : HeightSwitch.Sharp s (HeightSwitch.width n) L)
  (hx : x = (HeightSwitch.width n)⁻¹) (ha : 1 ≤ a) (ha' : 36 * (3 * a ^ 2) ≤ HeightSwitch.width n) (hr : |r| ≤ a)
  (hr' : 2 ≤ a ∨ r = 0) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  have U := 3 * a ^ 2;
  have p := HeightSwitch.qarg (HeightSwitch.width n) ↑k;
  have q := HeightSwitch.qarg (HeightSwitch.width n) ↑l;
  have f := fun e => (HeightSwitch.sample x e p + HeightSwitch.sample x e q) / 2;
  have y := (HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2;
  f (-U ^ 4 / 20 - 1) ≤ y ∧ y ≤ f (U ^ 2) ∨ f (U ^ 2) ≤ y ∧ y ≤ f (-U ^ 4 / 20 - 1)
```

- `HeightSwitch.fit_sandwich` · line 5152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fit_sandwich {b : HeightSwitch.Bounds.Box} {u v y : ℝ} (hu : HeightSwitch.Bounds.Fits b u)
  (hv : HeightSwitch.Bounds.Fits b v) (h : u ≤ y ∧ y ≤ v) : HeightSwitch.Bounds.Fits b y
```

- `HeightSwitch.scaled_sample` · line 5159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : HeightSwitch.Bounds.Box} (h : HeightSwitch.Sharp s m L)
  (hs : HeightSwitch.Bounds.Fits sb s) (hw : HeightSwitch.Bounds.Fits wb (L ^ 2 - s * m))
  (hx : HeightSwitch.Bounds.Fits xb m⁻¹) (hmul : HeightSwitch.Bounds.Fits mb (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s)))
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r)) {e : ℝ}
  (he : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e) :
  HeightSwitch.Bounds.Fits (mb * (HeightSwitch.Bounds.boxes sb wb xb a r).2.2)
    (HeightSwitch.normalizeAt s m *
      ((HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (↑a * L + ↑r)) +
            HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (↑a * L - ↑r))) /
          2 -
        HeightSwitch.localApprox s m L ↑a ↑r))
```

- `HeightSwitch.paired_box` · line 5196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : HeightSwitch.Bounds.Box}
  (h : HeightSwitch.Sharp s (HeightSwitch.width n) L) (hsc : HeightSwitch.Bounds.Fits sb s)
  (hw : HeightSwitch.Bounds.Fits wb (L ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits xb (HeightSwitch.width n)⁻¹)
  (hmul : HeightSwitch.Bounds.Fits mb (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s)))
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r))
  (ha : 36 * (3 * ↑a ^ 2) ≤ HeightSwitch.width n) (hr : r < a) (hk : ↑k = ↑a * L + ↑r) (hl : ↑l = ↑a * L - ↑r) :
  HeightSwitch.Bounds.Fits (mb * (HeightSwitch.Bounds.boxes sb wb xb a r).2.2)
    (HeightSwitch.normalizeAt s (HeightSwitch.width n) *
      ((HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 -
        HeightSwitch.localApprox s (HeightSwitch.width n) L ↑a ↑r))
```

- `HeightSwitch.piece_fits` · line 5228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.piece_fits {s : ℝ} {t n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hb : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hv : HeightSwitch.Bounds.valid t) (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.unitBox t (j + 1) r) (HeightSwitch.piece s n h j r)
```

- `HeightSwitch.measured_eq` · line 5246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_eq (s : ℝ) (n h j : ℕ) :
  HeightSwitch.measured s n h j = ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1), HeightSwitch.piece s n h j (u - v + (v - u))
```

- `HeightSwitch.head_fits` · line 5275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.head_fits {s : ℝ} {t n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hb : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hv : HeightSwitch.Bounds.valid t) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.headBox t) (∑ j ∈ range 4, HeightSwitch.measured s n h j)
```

- `HeightSwitch.Sharp.weight` · line 5304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.weight {s m L a : ℝ} (h : HeightSwitch.Sharp s m L) :
  Real.exp (-(a ^ 2 * s)) ≤ HeightSwitch.sharpWeight a
```

- `HeightSwitch.sharp_kernel_window` · line 5313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_kernel_window {s m L a r : ℝ} {n k : ℕ} (hm : m = HeightSwitch.width n)
  (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) :
  |HeightSwitch.kernel n k -
        HeightSwitch.approx (a ^ 2 * s) m (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r)| ≤
    5000 * HeightSwitch.radius a ^ 6 * HeightSwitch.sharpWeight a / m ^ 2
```

- `HeightSwitch.sharp_pair_estimate` · line 5328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_pair_estimate {s m L a r : ℝ} {n k l : ℕ} (hm : m = HeightSwitch.width n)
  (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  |(HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 - HeightSwitch.localApprox s m L a r| ≤
    6000 * HeightSwitch.radius a ^ 6 * HeightSwitch.sharpWeight a / m ^ 2
```

- `HeightSwitch.sharp_block_estimate` · line 5350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_block_estimate {s : ℝ} {n h j : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.block n h j - HeightSwitch.model s (HeightSwitch.width n) (↑h + 2) (↑j + 1)| ≤
    HeightSwitch.sharpCost (↑j + 1) / HeightSwitch.width n ^ 2
```

- `HeightSwitch.sharpCost_eq` · line 5380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharpCost_eq (a : ℝ) : HeightSwitch.sharpCost a = 6000000000 * a ^ 14 * Real.exp (-(5 / 2 * a ^ 2))
```

- `HeightSwitch.sharp_tail` · line 5384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_tail {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  HeightSwitch.sharpCost (↑j + 5) ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.measured_tail` · line 5415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_tail {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)) (j : ℕ) :
  |HeightSwitch.measured s n h (j + 4)| ≤ 1 / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.measured_sum` · line 5432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) : HasSum (HeightSwitch.measured (K ^ 2) n h) (HeightSwitch.adjustment (K ^ 2) n h)
```

- `HeightSwitch.effective_tail` · line 5444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.adjustment (K ^ 2) n h - ∑ j ∈ range 4, HeightSwitch.measured (K ^ 2) n h j| ≤ 1 / 500
```

- `HeightSwitch.slope_term_bound` · line 5459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_term_bound {s a : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
  |HeightSwitch.slopeTerm s a| ≤ 200 * (a ^ 10 * Real.exp (-(a ^ 2 * s)))
```

- `HeightSwitch.slope_scale_bound` · line 5477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_scale_bound {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  8 ≤ HeightSwitch.slopeScale s ∧ HeightSwitch.slopeScale s ≤ 9
```

- `HeightSwitch.fit_bounds` · line 5499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fit_bounds {b : HeightSwitch.Bounds.Box} {v : ℝ} {l u p : ℤ} (h : HeightSwitch.Bounds.Fits b v)
  (hp : 0 < p) (hl : l * HeightSwitch.Bounds.S ≤ p * b.lo) (hu : p * b.hi ≤ u * HeightSwitch.Bounds.S) :
  ↑l ≤ ↑p * v ∧ ↑p * v ≤ ↑u
```

- `HeightSwitch.adjustment_bounds` · line 5513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  (|HeightSwitch.residual (K ^ 2) n h| ≤ 1e-3 →
      -1.41 ≤ HeightSwitch.adjustment (K ^ 2) n h ∧ HeightSwitch.adjustment (K ^ 2) n h ≤ -0.39) ∧
    (|HeightSwitch.residual (K ^ 2) n h| ≤ 0.1 → |HeightSwitch.adjustment (K ^ 2) n h| ≤ 13) ∧
      (|HeightSwitch.residual (K ^ 2) n h| ≤ 2.7 → |HeightSwitch.adjustment (K ^ 2) n h| ≤ 401)
```

- `HeightSwitch.switch_estimates` · line 5542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hb : HeightSwitch.SwitchRow (K ^ 2) n h) :
  HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2) ∧ |HeightSwitch.residual (K ^ 2) n h| ≤ 2.7
```

- `HeightSwitch.sign_arithmetic` · line 5563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
  (h₁ : |R| ≤ 1e-3 → -1.41 ≤ V - C * (m * R) ∧ V - C * (m * R) ≤ -0.39) (h₂ : |R| ≤ 0.1 → |V - C * (m * R)| ≤ 13)
  (h₃ : |V - C * (m * R)| ≤ 401) : (m * R ≤ 4e-2 → V < 0) ∧ (0.18 ≤ m * R → 0 < V)
```

- `HeightSwitch.observed_sign` · line 5593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.observed_sign (s : ℝ) (n h : ℕ) :
  HeightSwitch.observed s n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.switch_signs` · line 5598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hn : h < n) (hb : HeightSwitch.SwitchRow (K ^ 2) n h) :
  (HeightSwitch.scaled (K ^ 2) n h ≤ 4e-2 → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
    (0.18 ≤ HeightSwitch.scaled (K ^ 2) n h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.all_timely` · line 5609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 1 ≤ h) :
  have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
  dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.extra_certificate` · line 5625 · verified · axioms `propext`

```lean
HeightSwitch.extra_certificate :
  HeightSwitch.Bounds.valid 54000 ∧
    -1100 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 54000).lo ∧
      (HeightSwitch.Bounds.headBox 54000).hi ≤ 1100 * HeightSwitch.Bounds.S
```

- `HeightSwitch.two_before` · line 5628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hn : h < n) (hb : n + 2 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h) :
  dyckHeightCount n (h + 1) ≤ dyckHeightCount n h
```

- `HeightSwitch.column_bounds` · line 5665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) :
  (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n →
      dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
    (n + 1 < HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h →
      dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.unimodal` · line 5681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
  (h₄ : dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : dyckHeightCount n (j + 1) ≤ dyckHeightCount n j
```

- `HeightSwitch.all_rows` · line 5691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hp : 1 ≤ n) :
  HeightSwitch.guess (K ^ 2) n ≤ ↑(modalHeight n) ∧ ↑(modalHeight n) ≤ HeightSwitch.guess (K ^ 2) (n + 1)
```

- `HeightSwitch.rational_repeat` · line 5720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_repeat {s : ℝ} (hp : 0 < s) (hi : ¬Irrational s) (n h N : ℕ) :
  ∃ i j, N < i ∧ (↑j + 2) ^ 2 - s * ↑i = (↑h + 2) ^ 2 - s * ↑n
```

- `HeightSwitch.exact_residual` · line 5743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
  HeightSwitch.residual (K ^ 2) n h ≤ 0
```

- `HeightSwitch.forced_prediction` · line 5767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) (n : ℕ) (hn : 1 ≤ n) : ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.law_iff_switches` · line 5782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔ HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)))
```

- `HeightSwitch.before_boundary` · line 5795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  h < HeightSwitch.previous (K ^ 2) h ∧
    HeightSwitch.previous (K ^ 2) h + 1 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h
```

- `HeightSwitch.late_iff` · line 5804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  HeightSwitch.lateTest (K ^ 2) h ↔
    dyckHeightCount (HeightSwitch.previous (K ^ 2) h) (h + 1) ≤ dyckHeightCount (HeightSwitch.previous (K ^ 2) h) h
```

- `HeightSwitch.late_bounds` · line 5810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  (HeightSwitch.lateTest (K ^ 2) h → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h) ∧
    (0.18 ≤ HeightSwitch.grid (K ^ 2) h → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.law_iff_late` · line 5826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔ ∀ (h : ℕ), 100 < h → HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.effective_reduction` · line 5845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.effective_reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      100 < h →
        HeightSwitch.grid (K ^ 2) h < 0.18 → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h ∧ HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.of_grid_bound` · line 5857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hg : ∀ (h : ℕ), 100 < h → 0.18 ≤ HeightSwitch.grid (K ^ 2) h) : HeightSwitch.Law
```

- `HeightSwitch.Lattice.powers_ok` · line 5869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.powers_ok {x : HeightSwitch.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Bounds.Fits x v) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.powers x n) (v ^ n)
```

- `HeightSwitch.Lattice.series_ok` · line 5880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.series_ok {x : HeightSwitch.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Bounds.Fits x v) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.seriesBox x n).1 (∑ k ∈ range n, v ^ k / ↑k.factorial) ∧
    HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.seriesBox x n).2 (v ^ n / ↑n.factorial)
```

- `HeightSwitch.Lattice.series_accuracy` · line 5897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
  HeightSwitch.Bounds.Fits { lo := -1, hi := 1 } (Real.exp v - ∑ k ∈ range 280, v ^ k / ↑k.factorial)
```

- `HeightSwitch.Lattice.ev_ok` · line 5912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.ev_ok {b : HeightSwitch.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Bounds.Fits b s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) : HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.evBox b) (Real.exp (-s))
```

- `HeightSwitch.Lattice.ev_power` · line 5937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.ev_power {b : HeightSwitch.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Bounds.Fits b s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.powers (HeightSwitch.Lattice.evBox b) (a ^ 2))
    (Real.exp (-(↑a ^ 2 * s)))
```

- `HeightSwitch.Lattice.baseB_ok` · line 5942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.baseB_ok {x : HeightSwitch.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Bounds.Fits x s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) (a : ℕ) : HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.baseB x a) (HeightSwitch.baseTerm s ↑a)
```

- `HeightSwitch.Lattice.testB_ok` · line 5952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.testB_ok {x y : HeightSwitch.Bounds.Box} {s q : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hy : HeightSwitch.Bounds.Fits y q) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.testB x y a) (HeightSwitch.correctionTest s q ↑a)
```

- `HeightSwitch.Lattice.first_ok` · line 5976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.first_ok {f : ℕ → HeightSwitch.Bounds.Box} {g : ℝ → ℝ}
  (hf : ∀ (a : ℕ), HeightSwitch.Bounds.Fits (f a) (g ↑a)) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes f n) (∑ j ∈ range n, g (↑j + 1))
```

- `HeightSwitch.Lattice.sign_cert` · line 5992 · verified · axioms `propext`

```lean
HeightSwitch.Lattice.sign_cert :
  (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB HeightSwitch.Lattice.leftS) 20).hi < -10 ^ 15 ∧
    10 ^ 15 < (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB HeightSwitch.Lattice.rightS) 20).lo ∧
      10 ^ 15 <
          (HeightSwitch.Lattice.firstBoxes
              (HeightSwitch.Lattice.testB HeightSwitch.Lattice.betweenS HeightSwitch.Lattice.leftQ) 20).lo ∧
        (HeightSwitch.Lattice.firstBoxes
              (HeightSwitch.Lattice.testB HeightSwitch.Lattice.betweenS HeightSwitch.Lattice.rightQ) 20).hi <
          -10 ^ 15
```

- `HeightSwitch.Lattice.far_terms` · line 5998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.far_terms {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  1000 * ((↑j + 21) ^ 10 * Real.exp (-((↑j + 21) ^ 2 * s))) ≤ 1 / ↑HeightSwitch.Bounds.S * (1 / 2) ^ j
```

- `HeightSwitch.Lattice.far_fit` · line 6029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.far_fit {s v : ℝ} (hs : 8 / 3 ≤ s) (f : ℝ → ℝ) (g : ℕ → HeightSwitch.Bounds.Box)
  (hf : HasSum (fun j => f (↑j + 1)) v) (hb : ∀ (a : ℝ), 21 ≤ a → |f a| ≤ 1000 * (a ^ 10 * Real.exp (-(a ^ 2 * s))))
  (hg : ∀ (a : ℕ), HeightSwitch.Bounds.Fits (g a) (f ↑a)) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes g 20 + { lo := -2, hi := 2 }) v
```

- `HeightSwitch.Lattice.base_eval` · line 6061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.base_eval {x : HeightSwitch.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB x) 20 + { lo := -2, hi := 2 })
    (-deriv heightDensity √s)
```

- `HeightSwitch.Lattice.test_eval` · line 6083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.test_eval {x y : HeightSwitch.Bounds.Box} {s q : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hy : HeightSwitch.Bounds.Fits y q) (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.testB x y) 20 + { lo := -2, hi := 2 })
    (-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q))
```

- `HeightSwitch.Lattice.neg_of_cert` · line 6097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.neg_of_cert {x : HeightSwitch.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : x.hi < -10 ^ 15) : s < 0
```

- `HeightSwitch.Lattice.pos_of_cert` · line 6104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.pos_of_cert {x : HeightSwitch.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : 10 ^ 15 < x.lo) : 0 < s
```

- `HeightSwitch.Lattice.val_ok` · line 6113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_ok (b : HeightSwitch.Bounds.Box) (hb : b.lo = b.hi) :
  HeightSwitch.Bounds.Fits b (HeightSwitch.Lattice.val b.lo)
```

- `HeightSwitch.Lattice.val_s` · line 6117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_s {z : ℤ} (h : 8 * HeightSwitch.Bounds.S ≤ 3 * z ∧ 4 * z ≤ 11 * HeightSwitch.Bounds.S) :
  8 / 3 ≤ HeightSwitch.Lattice.val z ∧ HeightSwitch.Lattice.val z ≤ 11 / 4
```

- `HeightSwitch.Lattice.val_q` · line 6124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_q {z : ℤ} (h : 3 * HeightSwitch.Bounds.S ≤ z ∧ z ≤ 4 * HeightSwitch.Bounds.S) :
  3 ≤ HeightSwitch.Lattice.val z ∧ HeightSwitch.Lattice.val z ≤ 4
```

- `HeightSwitch.Lattice.fine_bounds` · line 6129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS (K ^ 2) ∧
    HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi }
      (HeightSwitch.shiftQ (K ^ 2))
```

- `HeightSwitch.Lattice.clearRun_spec` · line 6225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : HeightSwitch.Lattice.clearRun A B M v d j = true)
  (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) : HeightSwitch.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Lattice.excluded` · line 6235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B ^ 2 < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Lattice.band_impossible` · line 6260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
  (ht : HeightSwitch.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Bounds.S)
  (h₂ :
    2 * ↑A ^ 2 * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Bounds.S) ≤
      2 * ↑A ^ 2 * HeightSwitch.Lattice.upper p M B + ↑p * HeightSwitch.Bounds.S) :
  False
```

- `HeightSwitch.Lattice.mul_interval` · line 6283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Lattice.threat_impossible` · line 6291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.threat_impossible {s q : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hq : HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B) (ht : HeightSwitch.Lattice.band A B p M v = true)
  (he : HeightSwitch.Lattice.Threat s q L) : False
```

- `HeightSwitch.Lattice.scan_safe` · line 6316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hq : HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L)
  (hr : L < HeightSwitch.Lattice.scan c A fuel) : ¬HeightSwitch.Lattice.Threat s q L
```

- `HeightSwitch.Lattice.threat_of_small` · line 6332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Lattice.grid_prefix` · line 6354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 100 < h)
  (hu : h + 2 < HeightSwitch.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Lattice.known_prefix` · line 6362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 1 ≤ h)
  (hu : h + 2 < HeightSwitch.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Lattice.long_prefix` · line 6374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Lattice.covered` · line 6407 · verified · axioms `propext`

```lean
HeightSwitch.Lattice.covered : 18 * 10 ^ 99 < HeightSwitch.Lattice.limit
```

- `HeightSwitch.Lattice.certified_200` · line 6409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : n ≤ 10 ^ 200) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.Lattice.unbounded_test` · line 6425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.grid (K ^ 2) h < 0.18 → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h ∧ HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.Threshold.tail13` · line 6476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.tail13 {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  HeightSwitch.sharpCost (↑j + 14) ≤ Real.exp (-s) / (2 * 10 ^ 180) * (1 / 2) ^ j
```

- `HeightSwitch.Threshold.measured13` · line 6507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.measured13 {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (j : ℕ) : |HeightSwitch.measured s n h (j + 13)| ≤ 1 / (2 * 10 ^ 180) * (1 / 2) ^ j
```

- `HeightSwitch.Threshold.effective13` · line 6520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ}
  (hh : 1 ≤ h) (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.adjustment (K ^ 2) n h - ∑ j ∈ range 13, HeightSwitch.measured (K ^ 2) n h j| ≤ 1 / 10 ^ 180
```

- `HeightSwitch.Threshold.audit_ok` · line 6536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.audit_ok (a b : ℕ) (h : HeightSwitch.Threshold.audit a b = true) (r : ℕ) (hr : r < b) :
  HeightSwitch.Bounds.passes
    (HeightSwitch.Bounds.boxes HeightSwitch.Lattice.betweenS HeightSwitch.Threshold.narrowW HeightSwitch.Threshold.tinyX
      a r)
```

- `HeightSwitch.Threshold.tested_ok` · line 6546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.tested_ok (n : ℕ) (h : HeightSwitch.Threshold.tested n = true) (j r : ℕ) (hj : j < n)
  (hr : r ≤ j) :
  HeightSwitch.Bounds.passes
    (HeightSwitch.Bounds.boxes HeightSwitch.Lattice.betweenS HeightSwitch.Threshold.narrowW HeightSwitch.Threshold.tinyX
      (j + 1) r)
```

- `HeightSwitch.Threshold.sumB_ok` · line 6556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sumB_ok {f : ℕ → HeightSwitch.Bounds.Box} {g : ℕ → ℝ} (n : ℕ)
  (h : ∀ j < n, HeightSwitch.Bounds.Fits (f j) (g j)) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.sumB f n) (∑ j ∈ range n, g j)
```

- `HeightSwitch.Threshold.fine_power` · line 6564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.fine_power {s : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s) (hl : 2 ≤ s)
  (hu : s ≤ 3) {a : ℕ} (ha : 1 ≤ a) :
  HeightSwitch.Bounds.Fits
    (HeightSwitch.Lattice.powers (HeightSwitch.Lattice.evBox HeightSwitch.Lattice.betweenS) (a ^ 2 - 1))
    (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s))
```

- `HeightSwitch.Threshold.precise_piece` · line 6572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.precise_piece {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hb : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹)
  (hm : 10 ^ 199 ≤ HeightSwitch.width n) (hv : HeightSwitch.Threshold.tested 13 = true) (j r : ℕ) (hj : j < 13)
  (hr : r ≤ j) : HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.fineUnit (j + 1) r) (HeightSwitch.piece s n h j r)
```

- `HeightSwitch.Threshold.double_eq` · line 6590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.double_eq (f : ℕ → ℝ) (n : ℕ) :
  ∑ u ∈ range n, ∑ v ∈ range n, f (u - v + (v - u)) = ∑ u ∈ range n, (f 0 + 2 * ∑ v ∈ range u, f (v + 1))
```

- `HeightSwitch.Threshold.total_fit` · line 6607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.total_fit {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hb : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹)
  (hm : 10 ^ 199 ≤ HeightSwitch.width n) (hv : HeightSwitch.Threshold.tested 13 = true) :
  HeightSwitch.Bounds.Fits HeightSwitch.Threshold.total (∑ j ∈ range 13, HeightSwitch.measured s n h j)
```

- `HeightSwitch.Threshold.slope_fit` · line 6623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Bounds.Fits HeightSwitch.Threshold.slopeBox (-HeightSwitch.curvature (K ^ 2))
```

- `HeightSwitch.Threshold.close_input` · line 6633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  have n := HeightSwitch.previous (K ^ 2) h;
  10 ^ 199 ≤ HeightSwitch.width n ∧
    HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹ ∧
      HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n) ∧
        HeightSwitch.scaled (K ^ 2) n h ≤ HeightSwitch.grid (K ^ 2) h + 1 / 10 ^ 190
```

- `HeightSwitch.Threshold.cutoff_fit` · line 6681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.cutoff_fit (i : ℤ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.edge i) (HeightSwitch.Threshold.cutoff i)
```

- `HeightSwitch.Threshold.threshold_fit` · line 6685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) (hv : HeightSwitch.Threshold.tested 13 = true)
  (i : ℤ) :
  have n := HeightSwitch.previous (K ^ 2) h;
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.thresholdBox i)
    (-HeightSwitch.curvature (K ^ 2) * HeightSwitch.Threshold.cutoff i +
      Real.exp (-K ^ 2) * HeightSwitch.adjustment (K ^ 2) n h)
```

- `HeightSwitch.Threshold.sign_cut` · line 6709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) (hc : HeightSwitch.Threshold.Certificate) :
  have n := HeightSwitch.previous (K ^ 2) h;
  (HeightSwitch.scaled (K ^ 2) n h ≤ HeightSwitch.Threshold.cutoff (-1) → HeightSwitch.observed (K ^ 2) n h < 0) ∧
    (HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.scaled (K ^ 2) n h → 0 < HeightSwitch.observed (K ^ 2) n h)
```

- `HeightSwitch.Threshold.edge_bounds` · line 6737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.edge_bounds :
  HeightSwitch.Threshold.cutoff 2 < 0.18 ∧
    HeightSwitch.Threshold.cutoff (-2) + 1 / 10 ^ 190 ≤ HeightSwitch.Threshold.cutoff (-1) ∧
      0.10471295192345 < HeightSwitch.Threshold.cutoff (-2) ∧ HeightSwitch.Threshold.cutoff 2 < 0.10471295192346
```

- `HeightSwitch.Threshold.sharp_late` · line 6742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hc : HeightSwitch.Threshold.Certificate) :
  (HeightSwitch.lateTest (K ^ 2) h → HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h) ∧
    (HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K ^ 2) h → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.with_cutoff` · line 6758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.Threshold.Certificate) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.width_cutoff` · line 6775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.width_cutoff :
  HeightSwitch.Threshold.cutoff 2 - HeightSwitch.Threshold.cutoff (-2) = 4 / 10 ^ 160
```

- `HeightSwitch.Threshold.tight_cert` · line 6781 · verified · axioms `propext`

```lean
HeightSwitch.Threshold.tight_cert :
  HeightSwitch.Threshold.tested 13 = true ∧
    (HeightSwitch.Threshold.thresholdBox (-1)).hi < 0 ∧ 0 < (HeightSwitch.Threshold.thresholdBox 2).lo
```

- `HeightSwitch.Threshold.exact_test` · line 6784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.sufficient_gap` · line 6789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hg : ∀ (h : ℕ), 18 * 10 ^ 99 < h + 2 → HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K ^ 2) h) :
  HeightSwitch.Law
```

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

- `HeightSwitch.boundary_above` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h
```

- `HeightSwitch.boundary_incr` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
  boundary s q h < boundary s q (h + 1)
```

- `HeightSwitch.formula_of_switches` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
  (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) : 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋
```

- `HeightSwitch.switches_of_formula` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
  (hf : ∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) : Switches (boundary s q)
```

- `HeightSwitch.floor_criterion` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  (∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) ↔ Switches (boundary s q)
```

- `HeightSwitch.sufficient` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hs : 2 ≤ K ^ 2)
  (hs' : K ^ 2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) (ht : Switches (boundary (K ^ 2) q)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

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

- `HeightSwitch.boundary_above` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) (hh : 1 ≤ h) :
  h < HeightSwitch.boundary s q h
```

- `HeightSwitch.boundary_incr` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
  HeightSwitch.boundary s q h < HeightSwitch.boundary s q (h + 1)
```

- `HeightSwitch.formula_of_switches` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
  (ht : HeightSwitch.Switches (HeightSwitch.boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
  0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋
```

- `HeightSwitch.switches_of_formula` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
  (hf : ∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) :
  HeightSwitch.Switches (HeightSwitch.boundary s q)
```

- `HeightSwitch.floor_criterion` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  (∀ (n : ℕ), 1 ≤ n → 0 ≤ s * ↑n + q ∧ ↑(modalHeight n) = ⌊√(s * ↑n + q) - 1⌋) ↔
    HeightSwitch.Switches (HeightSwitch.boundary s q)
```

- `HeightSwitch.sufficient` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hs : 2 ≤ K ^ 2)
  (hs' : K ^ 2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) (ht : HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) q)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.term_sum` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable fun n => HeightSwitch.term k n u
```

- `HeightSwitch.term_deriv` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.term_deriv (k n : ℕ) (u : ℝ) : HasDerivAt (HeightSwitch.term k n) (-HeightSwitch.term (k + 1) n u) u
```

- `HeightSwitch.G_deriv` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (HeightSwitch.G k) (-HeightSwitch.G (k + 1) u) u
```

- `HeightSwitch.theta_int` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.theta_int {u : ℝ} (hu : 0 < u) : ∑' (n : ℤ), Real.exp (-u * ↑n ^ 2) = 1 + 2 * HeightSwitch.G 0 u
```

- `HeightSwitch.inversion` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inversion {x : ℝ} (hx : 0 < x) :
  x * (1 + 2 * HeightSwitch.G 0 (x ^ 2)) = √Real.pi * (1 + 2 * HeightSwitch.G 0 ((Real.pi / x) ^ 2))
```

- `HeightSwitch.density_eq` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_eq {x : ℝ} (hx : 0 < x) :
  heightDensity x = 2 * x ^ 3 * HeightSwitch.G 2 (x ^ 2) - 3 * x * HeightSwitch.G 1 (x ^ 2)
```

- `HeightSwitch.G_sq` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => HeightSwitch.G k (z ^ 2)) (-2 * x * HeightSwitch.G (k + 1) (x ^ 2)) x
```

- `HeightSwitch.G_inv` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => HeightSwitch.G k ((Real.pi / z) ^ 2))
    (2 * Real.pi ^ 2 / x ^ 3 * HeightSwitch.G (k + 1) ((Real.pi / x) ^ 2)) x
```

- `HeightSwitch.inversion_one` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inversion_one {x : ℝ} (hx : 0 < x) :
  1 + 2 * HeightSwitch.G 0 (x ^ 2) - 4 * x ^ 2 * HeightSwitch.G 1 (x ^ 2) =
    4 * √Real.pi * Real.pi ^ 2 / x ^ 3 * HeightSwitch.G 1 ((Real.pi / x) ^ 2)
```

- `HeightSwitch.density_dual` · line 715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_dual {x : ℝ} (hx : 0 < x) :
  heightDensity x = √Real.pi / Real.pi ^ 2 * ((Real.pi / x) ^ 3 * heightDensity (Real.pi / x))
```

- `HeightSwitch.G_positive` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < HeightSwitch.G k u
```

- `HeightSwitch.G_grows` · line 733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : HeightSwitch.G k u ≤ HeightSwitch.G (k + 1) u
```

- `HeightSwitch.density_deriv` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt heightDensity
    (12 * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - 3 * HeightSwitch.G 1 (x ^ 2)) x
```

- `HeightSwitch.weighted_deriv` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.weighted_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun t => t ^ 3 * heightDensity t)
    (x ^ 3 *
      (18 * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - 12 * HeightSwitch.G 1 (x ^ 2)))
    x
```

- `HeightSwitch.tail_negative` · line 758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4 * x ^ 2) :
  a * x ^ 2 * HeightSwitch.G 2 (x ^ 2) - 4 * x ^ 4 * HeightSwitch.G 3 (x ^ 2) - c * HeightSwitch.G 1 (x ^ 2) < 0
```

- `HeightSwitch.right_tail` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.right_tail : StrictAntiOn heightDensity (Set.Ici √3)
```

- `HeightSwitch.dual_tail` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.dual_tail : StrictAntiOn (fun y => y ^ 3 * heightDensity y) (Set.Ici (Real.pi / √2))
```

- `HeightSwitch.left_tail` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity √2
```

- `HeightSwitch.scale_exists` · line 796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_exists : ∃ K, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
```

- `HeightSwitch.major_start` · line 818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_start {u : ℝ} (hu : 2 ≤ u) : HeightSwitch.major 2 u ≤ 6 * Real.exp (-u)
```

- `HeightSwitch.major_step` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
  HeightSwitch.major (a + 1) u ≤ HeightSwitch.major a u * (1 / 8)
```

- `HeightSwitch.major_bound` · line 866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : HeightSwitch.major (↑n + 2) u ≤ 6 * Real.exp (-u) * (1 / 8) ^ n
```

- `HeightSwitch.summand_major` · line 878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) : HeightSwitch.summand u (n + 1) ≤ HeightSwitch.major (↑n + 2) u
```

- `HeightSwitch.curvature_neg` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : HeightSwitch.curvature u < 0
```

- `HeightSwitch.density_second` · line 906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_second {x : ℝ} (hx : 0 < x) :
  HasDerivAt (deriv heightDensity) (2 * x * HeightSwitch.curvature (x ^ 2)) x
```

- `HeightSwitch.slope_strict` · line 917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc √2 √3)
```

- `HeightSwitch.scale_range` · line 929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : K ∈ Set.Icc √2 √3
```

- `HeightSwitch.scale_unique` · line 938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_unique : ∃! K, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K
```

- `HeightSwitch.bin_vanish` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ ↑t < z) : HeightSwitch.bin t z = 0
```

- `HeightSwitch.bin_reflect` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_reflect (t : ℕ) (z : ℤ) : HeightSwitch.bin t (↑t - z) = HeightSwitch.bin t z
```

- `HeightSwitch.bin_pascal` · line 961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_pascal (t : ℕ) (z : ℤ) : HeightSwitch.bin (t + 1) z = HeightSwitch.bin t (z - 1) + HeightSwitch.bin t z
```

- `HeightSwitch.per_sum` · line 971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) : Summable fun j => HeightSwitch.bin t (z + j * L)
```

- `HeightSwitch.per_step` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
  HeightSwitch.per (t + 1) L z = HeightSwitch.per t L (z - 1) + HeightSwitch.per t L z
```

- `HeightSwitch.per_symm` · line 991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_symm (t : ℕ) (L z : ℤ) : HeightSwitch.per t L (↑t - z) = HeightSwitch.per t L z
```

- `HeightSwitch.per_shift` · line 999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_shift (t : ℕ) (L z : ℤ) : HeightSwitch.per t L (z + L) = HeightSwitch.per t L z
```

- `HeightSwitch.per_init` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) : HeightSwitch.per 0 L z = if z = 0 then 1 else 0
```

- `HeightSwitch.images` · line 1023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.images (a t i : ℕ) (z : ℤ) (hi : i ≤ a + 2) (hz : 2 * z = ↑t + ↑i - 1) :
  ↑(HeightSwitch.W a t i) = HeightSwitch.per t (↑a + 2) z - HeightSwitch.per t (↑a + 2) (z + 1)
```

- `HeightSwitch.B_symm` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_symm (n : ℕ) (k : ℤ) : HeightSwitch.B n (-k) = HeightSwitch.B n k
```

- `HeightSwitch.paired` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.paired {f : ℤ → ℝ} (hf : Summable f) : HasSum (fun j => f (↑j + 1) + f (-(↑j + 1))) (∑' (k : ℤ), f k - f 0)
```

- `HeightSwitch.reflection` · line 1063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.reflection (a n : ℕ) :
  HasSum (fun j => HeightSwitch.diff (HeightSwitch.B n) ((↑j + 1) * (↑a + 2)))
    (HeightSwitch.B n 0 - HeightSwitch.B n 1 - ↑(HeightSwitch.W a (2 * n) 1))
```

- `HeightSwitch.telescope_down` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
  ∑ v ∈ range m, HeightSwitch.diff f (k - ↑v) = f (k + 1) - f k - (f (k - ↑m + 1) - f (k - ↑m))
```

- `HeightSwitch.telescope_up` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) : ∑ u ∈ range m, (f (k + ↑u + 1) - f (k + ↑u)) = f (k + ↑m) - f k
```

- `HeightSwitch.triangle` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
  ∑ u ∈ range m, ∑ v ∈ range m, HeightSwitch.diff f (k + ↑u - ↑v) = f (k + ↑m) - 2 * f k + f (k - ↑m)
```

- `HeightSwitch.compare_sum` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_sum (n h : ℕ) (hn : h + 2 ≤ n) :
  HasSum (HeightSwitch.triangleTerm n (h + 1)) (↑(dyckHeightCount n (h + 1)) - ↑(dyckHeightCount n (h + 2)))
```

- `HeightSwitch.bin_raise` · line 1127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_raise (t : ℕ) (z : ℤ) : HeightSwitch.bin t z * (↑t + 1) = HeightSwitch.bin (t + 1) z * (↑t + 1 - ↑z)
```

- `HeightSwitch.bin_raise'` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_raise' (t : ℕ) (z : ℤ) : HeightSwitch.bin t (z - 1) * (↑t + 1) = HeightSwitch.bin (t + 1) z * ↑z
```

- `HeightSwitch.delta_step` · line 1149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
  (h : ∀ (z : ℤ), HeightSwitch.delta t k z = HeightSwitch.bin (t + k) z * p (↑t + ↑k) (2 * ↑z - (↑t + ↑k))) (z : ℤ) :
  HeightSwitch.delta t (k + 1) z =
    HeightSwitch.bin (t + k + 1) z *
      ((↑t + ↑k + 1 - ↑z) * p (↑t + ↑k) (2 * ↑z - (↑t + ↑k)) - ↑z * p (↑t + ↑k) (2 * (↑z - 1) - (↑t + ↑k)))
```

- `HeightSwitch.delta_one` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_one (t : ℕ) (z : ℤ) : HeightSwitch.delta t 1 z = HeightSwitch.bin (t + 1) z * -(2 * ↑z - (↑t + 1))
```

- `HeightSwitch.delta_two` · line 1163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_two (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 2 z = HeightSwitch.bin (t + 2) z * ((2 * ↑z - (↑t + 2)) ^ 2 - (↑t + 2))
```

- `HeightSwitch.delta_three` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_three (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 3 z =
    HeightSwitch.bin (t + 3) z * (-(2 * ↑z - (↑t + 3)) ^ 3 + (3 * (↑t + 3) - 2) * (2 * ↑z - (↑t + 3)))
```

- `HeightSwitch.delta_four` · line 1176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_four (t : ℕ) (z : ℤ) :
  HeightSwitch.delta t 4 z =
    HeightSwitch.bin (t + 4) z *
      ((2 * ↑z - (↑t + 4)) ^ 4 - (6 * (↑t + 4) - 8) * (2 * ↑z - (↑t + 4)) ^ 2 + 3 * (↑t + 4) * (↑t + 2))
```

- `HeightSwitch.delta_diff` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.delta_diff (n : ℕ) (k : ℤ) :
  HeightSwitch.delta (2 * n) 4 (↑n + k + 2) =
    HeightSwitch.normFactor n * HeightSwitch.diff (HeightSwitch.diff (HeightSwitch.B n)) k
```

- `HeightSwitch.fourth` · line 1194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fourth (n : ℕ) (k : ℤ) :
  HeightSwitch.normFactor n * HeightSwitch.diff (HeightSwitch.diff (HeightSwitch.B n)) k =
    HeightSwitch.B (n + 2) k * HeightSwitch.quartic n k
```

- `HeightSwitch.compare_weighted` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.compare_weighted (n h : ℕ) (hn : h + 2 ≤ n) :
  HasSum (HeightSwitch.weighted n (h + 1))
    (HeightSwitch.normFactor n * (↑(dyckHeightCount n (h + 1)) - ↑(dyckHeightCount n (h + 2))))
```

- `HeightSwitch.width_pos` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.width_pos (n : ℕ) : 0 < HeightSwitch.width n
```

- `HeightSwitch.B_nonneg` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ HeightSwitch.B n k
```

- `HeightSwitch.B_pos` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_pos (n : ℕ) : 0 < HeightSwitch.B n 0
```

- `HeightSwitch.ratio_nonneg` · line 1231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_nonneg (n k : ℕ) : 0 ≤ HeightSwitch.ratio n k
```

- `HeightSwitch.ratio_zero` · line 1234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_zero (n : ℕ) : HeightSwitch.ratio n 0 = 1
```

- `HeightSwitch.B_next` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.B_next (n k : ℕ) : HeightSwitch.B n (↑k + 1) * (↑n + 1 + ↑k) = HeightSwitch.B n ↑k * (↑n - ↑k)
```

- `HeightSwitch.ratio_step` · line 1247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_step (n k : ℕ) :
  HeightSwitch.ratio n (k + 1) =
    HeightSwitch.ratio n k *
      ((1 - HeightSwitch.gap (HeightSwitch.width n) ↑k) / (1 + HeightSwitch.gap (HeightSwitch.width n) ↑k))
```

- `HeightSwitch.loss_step` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss_step (m k : ℝ) (hm : 0 < m) :
  HeightSwitch.loss m (k + 1) = HeightSwitch.loss m k + (2 * HeightSwitch.gap m k + 2 * HeightSwitch.gap m k ^ 3 / 3)
```

- `HeightSwitch.ratio_exp` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) : (1 - v) / (1 + v) = Real.exp (-Real.log ((1 + v) / (1 - v)))
```

- `HeightSwitch.step_upper` · line 1266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) : (1 - v) / (1 + v) ≤ Real.exp (-(2 * v + 2 * v ^ 3 / 3))
```

- `HeightSwitch.step_lower` · line 1273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3) - 3 * v ^ 5) ≤ (1 - v) / (1 + v)
```

- `HeightSwitch.ratio_upper` · line 1284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_upper (n k : ℕ) : HeightSwitch.ratio n k ≤ Real.exp (-HeightSwitch.loss (HeightSwitch.width n) ↑k)
```

- `HeightSwitch.fifth` · line 1297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  3 * k ^ 6 / m ^ 5 + 3 * HeightSwitch.gap m k ^ 5 ≤ 3 * (k + 1) ^ 6 / m ^ 5
```

- `HeightSwitch.ratio_lower` · line 1306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_lower (n k : ℕ) (hk : 2 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss (HeightSwitch.width n) ↑k - 3 * ↑k ^ 6 / HeightSwitch.width n ^ 5) ≤
    HeightSwitch.ratio n k
```

- `HeightSwitch.exp_upper` · line 1322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_upper {d : ℝ} (hd : 0 ≤ d) : Real.exp (-d) ≤ 1 - d + d ^ 2
```

- `HeightSwitch.loss_bounds` · line 1329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
  0 ≤ HeightSwitch.loss m ↑k - HeightSwitch.qarg m ↑k ∧
    HeightSwitch.loss m ↑k - HeightSwitch.qarg m ↑k ≤ HeightSwitch.qarg m ↑k ^ 2 / (6 * m)
```

- `HeightSwitch.bin_error_hi` · line 1345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.ratio n k ≤ Real.exp (-p) * (1 - p ^ 2 / (6 * m) + HeightSwitch.errorPoly p / m ^ 2)
```

- `HeightSwitch.bin_error_lo` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  Real.exp (-p) * (1 - p ^ 2 / (6 * m) - HeightSwitch.errorPoly p / m ^ 2) ≤ HeightSwitch.ratio n k
```

- `HeightSwitch.bin_error` · line 1383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_error (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  |HeightSwitch.ratio n k - Real.exp (-p) * (1 - p ^ 2 / (6 * m))| ≤ Real.exp (-p) * (HeightSwitch.errorPoly p / m ^ 2)
```

- `HeightSwitch.kernel_eq` · line 1394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.kernel n k = HeightSwitch.ratio n k * (HeightSwitch.pol p + HeightSwitch.lin p / m + 9 / (4 * m ^ 2))
```

- `HeightSwitch.pol_bound` · line 1403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
  |HeightSwitch.pol p| ≤ 20 * A ^ 2 ∧ |HeightSwitch.lin p| ≤ 20 * A ∧ HeightSwitch.errorPoly p ≤ 20 * A ^ 4
```

- `HeightSwitch.ratio_le` · line 1414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_le (n k : ℕ) {m p : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k) :
  HeightSwitch.ratio n k ≤ Real.exp (-p)
```

- `HeightSwitch.ratio_scaled` · line 1420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) :
  |m ^ 2 * (HeightSwitch.ratio n k - Real.exp (-p) * (1 - p ^ 2 / (6 * m)))| ≤ Real.exp (-p) * (20 * A ^ 4) ∧
    |m * (HeightSwitch.ratio n k - Real.exp (-p))| ≤ Real.exp (-p) * (21 * A ^ 4)
```

- `HeightSwitch.kernel_bound` · line 1443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) (hM : Real.exp (-p) ≤ M) :
  |HeightSwitch.kernel n k - (HeightSwitch.leading p + HeightSwitch.corr p / m)| ≤ 1000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.quad_der` · line 1480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quad_der (a b c p : ℝ) :
  HasDerivAt (fun x => Real.exp (-x) * (a * x ^ 2 + b * x + c))
    (Real.exp (-p) * (-a * p ^ 2 + (2 * a - b) * p + (b - c))) p
```

- `HeightSwitch.lead_der1` · line 1489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der1 (p : ℝ) : HasDerivAt HeightSwitch.leading (HeightSwitch.lead1 p) p
```

- `HeightSwitch.lead_der2` · line 1494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der2 (p : ℝ) : HasDerivAt HeightSwitch.lead1 (HeightSwitch.lead2 p) p
```

- `HeightSwitch.lead_der3` · line 1498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der3 (p : ℝ) : HasDerivAt HeightSwitch.lead2 (HeightSwitch.lead3 p) p
```

- `HeightSwitch.lead_der4` · line 1503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_der4 (p : ℝ) : HasDerivAt HeightSwitch.lead3 (HeightSwitch.lead4 p) p
```

- `HeightSwitch.corr_der1` · line 1507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_der1 (p : ℝ) : HasDerivAt HeightSwitch.corr (HeightSwitch.corr1 p) p
```

- `HeightSwitch.corr_der2` · line 1515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_der2 (p : ℝ) : HasDerivAt HeightSwitch.corr1 (HeightSwitch.corr2 p) p
```

- `HeightSwitch.lead_bounds` · line 1523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) (he : Real.exp (-p) ≤ M) :
  |HeightSwitch.lead2 p| ≤ 200 * A ^ 2 * M ∧
    |HeightSwitch.lead3 p| ≤ 200 * A ^ 2 * M ∧ |HeightSwitch.lead4 p| ≤ 200 * A ^ 2 * M
```

- `HeightSwitch.corr_bounds` · line 1536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) (he : Real.exp (-p) ≤ M) :
  |HeightSwitch.corr1 p| ≤ 100 * A ^ 4 * M ∧ |HeightSwitch.corr2 p| ≤ 100 * A ^ 4 * M
```

- `HeightSwitch.center_bound` · line 1550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p - x| ≤ |p - z|
```

- `HeightSwitch.cubic_der` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cubic_der (p t : ℝ) :
  HasDerivAt (fun x => HeightSwitch.cubic x (p - x)) (HeightSwitch.lead4 t * (p - t) ^ 3 / 6) t
```

- `HeightSwitch.taylor_lead` · line 1571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.taylor_lead {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |HeightSwitch.lead4 x| ≤ F) :
  |HeightSwitch.leading p - HeightSwitch.cubic z (p - z)| ≤ F * (p - z) ^ 4
```

- `HeightSwitch.linear_der` · line 1586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.linear_der (p t : ℝ) :
  HasDerivAt (fun x => HeightSwitch.corr x + HeightSwitch.corr1 x * (p - x)) (HeightSwitch.corr2 t * (p - t)) t
```

- `HeightSwitch.taylor_corr` · line 1591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |HeightSwitch.corr2 x| ≤ F) :
  |HeightSwitch.corr p - (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z))| ≤ F * (p - z) ^ 2
```

- `HeightSwitch.kernel_taylor` · line 1602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = HeightSwitch.width n) (hp : p = HeightSwitch.qarg m ↑k)
  (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : Real.exp (-p) ≤ M) (hzM : Real.exp (-z) ≤ M)
  (hd : (p - z) ^ 2 ≤ 4 * A ^ 2 / m) :
  |HeightSwitch.kernel n k -
        (HeightSwitch.cubic z (p - z) + (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z)) / m)| ≤
    5000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.avg_eq` · line 1639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m ^ 2 * c ^ 2 = m * r + t) :
  (HeightSwitch.approx z m (b / m + c) + HeightSwitch.approx z m (b / m - c)) / 2 - HeightSwitch.localTerm z m b r =
    (HeightSwitch.lead2 z * (b ^ 2 + t) / 2 + HeightSwitch.lead3 z * b * (b ^ 2 / m + 3 * m * c ^ 2) / 6 +
        HeightSwitch.corr1 z * b) /
      m ^ 2
```

- `HeightSwitch.avg_bound` · line 1646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m ^ 2 * c ^ 2 = m * r + t) (ha : 1 ≤ A) (hz : 0 ≤ z)
  (hz' : z ≤ A) (hM : Real.exp (-z) ≤ M) (hb : |b| ≤ A) (hc : m * c ^ 2 ≤ A ^ 2) (ht : |t| ≤ A ^ 2) :
  |(HeightSwitch.approx z m (b / m + c) + HeightSwitch.approx z m (b / m - c)) / 2 - HeightSwitch.localTerm z m b r| ≤
    1000 * A ^ 6 * M / m ^ 2
```

- `HeightSwitch.Window.sl` · line 1676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.sl {s m L : ℝ} (self : HeightSwitch.Window s m L) : 2 ≤ s
```

- `HeightSwitch.Window.sr` · line 1677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.sr {s m L : ℝ} (self : HeightSwitch.Window s m L) : s ≤ 3
```

- `HeightSwitch.Window.ml` · line 1678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.ml {s m L : ℝ} (self : HeightSwitch.Window s m L) : 25 ≤ m
```

- `HeightSwitch.Window.ll` · line 1679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.ll {s m L : ℝ} (self : HeightSwitch.Window s m L) : 0 ≤ L
```

- `HeightSwitch.Window.near` · line 1680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.near {s m L : ℝ} (self : HeightSwitch.Window s m L) : |L ^ 2 - s * m| ≤ 8
```

- `HeightSwitch.Window.square` · line 1689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Window.square {s m L : ℝ} (h : HeightSwitch.Window s m L) : 2 * m - 8 ≤ L ^ 2 ∧ L ^ 2 ≤ 4 * m ∧ 1 ≤ L
```

- `HeightSwitch.radius_ge` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.radius_ge {a : ℝ} (ha : 1 ≤ a) : 1 ≤ HeightSwitch.radius a
```

- `HeightSwitch.center_range` · line 1697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.center_range {s m L a : ℝ} (h : HeightSwitch.Window s m L) (_ha : 1 ≤ a) :
  0 ≤ a ^ 2 * s ∧ a ^ 2 * s ≤ HeightSwitch.radius a ∧ Real.exp (-(a ^ 2 * s)) ≤ HeightSwitch.weight a
```

- `HeightSwitch.arg_range` · line 1705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.arg_range {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  a ^ 2 ≤ HeightSwitch.qarg m (a * L + r) ∧ HeightSwitch.qarg m (a * L + r) ≤ HeightSwitch.radius a
```

- `HeightSwitch.geom_bounds` · line 1723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.geom_bounds {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  |HeightSwitch.drift s m L a r| ≤ HeightSwitch.radius a ∧
    m * HeightSwitch.tilt m L a r ^ 2 ≤ HeightSwitch.radius a ^ 2 ∧
      |4 * a ^ 2 * (L ^ 2 - s * m) * r ^ 2| ≤ HeightSwitch.radius a ^ 2
```

- `HeightSwitch.deviation` · line 1743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.deviation {s m L a r : ℝ} (h : HeightSwitch.Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r) ^ 2 ≤ 4 * HeightSwitch.radius a ^ 2 / m
```

- `HeightSwitch.kernel_window` · line 1756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_window {s m L a r : ℝ} {n k : ℕ} (hm : m = HeightSwitch.width n) (h : HeightSwitch.Window s m L)
  (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) :
  |HeightSwitch.kernel n k -
        HeightSwitch.approx (a ^ 2 * s) m (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r)| ≤
    5000 * HeightSwitch.radius a ^ 6 * HeightSwitch.weight a / m ^ 2
```

- `HeightSwitch.pair_estimate` · line 1773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pair_estimate {s m L a r : ℝ} {n k l : ℕ} (hm : m = HeightSwitch.width n) (h : HeightSwitch.Window s m L)
  (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  |(HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 - HeightSwitch.localApprox s m L a r| ≤
    6000 * HeightSwitch.radius a ^ 6 * HeightSwitch.weight a / m ^ 2
```

- `HeightSwitch.offset_ge` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_ge (h j u v : ℕ) (hv : v ∈ range (j + 1)) : v ≤ (j + 1) * (h + 2) + u
```

- `HeightSwitch.offset_cast` · line 1802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_cast (h j u v : ℕ) (hv : v ∈ range (j + 1)) :
  ↑(HeightSwitch.offset h j u v) = (↑j + 1) * (↑h + 2) + (↑u - ↑v)
```

- `HeightSwitch.block_sum` · line 1815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  HasSum (HeightSwitch.block n h) (HeightSwitch.comparison n h)
```

- `HeightSwitch.block_avg` · line 1832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_avg (n h j : ℕ) :
  HeightSwitch.block n h j =
    ∑ u ∈ range (j + 1),
      ∑ v ∈ range (j + 1),
        (HeightSwitch.kernel n (HeightSwitch.offset h j u v) + HeightSwitch.kernel n (HeightSwitch.offset h j v u)) / 2
```

- `HeightSwitch.sum_first` · line 1841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_first (n : ℕ) : ∑ i ∈ range n, ↑i = ↑n * (↑n - 1) / 2
```

- `HeightSwitch.sum_square` · line 1846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_square (n : ℕ) : ∑ i ∈ range n, ↑i ^ 2 = ↑n * (↑n - 1) * (2 * ↑n - 1) / 6
```

- `HeightSwitch.moment` · line 1852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.moment (n : ℕ) : ∑ u ∈ range n, ∑ v ∈ range n, (↑u - ↑v) ^ 2 = ↑n ^ 2 * (↑n ^ 2 - 1) / 6
```

- `HeightSwitch.sum_local` · line 1865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sum_local (s m L : ℝ) (j : ℕ) :
  ∑ u ∈ range j, ∑ v ∈ range j, HeightSwitch.localApprox s m L (↑j) (↑u - ↑v) = HeightSwitch.model s m L ↑j
```

- `HeightSwitch.block_estimate` · line 1880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_estimate {s : ℝ} {n h j : ℕ} (hw : HeightSwitch.Window s (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.block n h j - HeightSwitch.model s (HeightSwitch.width n) (↑h + 2) (↑j + 1)| ≤
    HeightSwitch.cost (↑j + 1) / HeightSwitch.width n ^ 2
```

- `HeightSwitch.error_pos` · line 1916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.error_pos : 0 < HeightSwitch.errorConstant
```

- `HeightSwitch.cost_sum` · line 1921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cost_sum : HasSum (fun j => HeightSwitch.cost (↑j + 1)) HeightSwitch.errorConstant
```

- `HeightSwitch.bias_sum` · line 1928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bias_sum {s : ℝ} (hs : 0 < s) :
  HasSum (fun j => HeightSwitch.constantTerm s (↑j + 1)) (HeightSwitch.bias s)
```

- `HeightSwitch.slope_sum` · line 1938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_sum {s : ℝ} (hs : 0 < s) :
  HasSum (fun j => HeightSwitch.slopeTerm s (↑j + 1)) (-HeightSwitch.curvature s)
```

- `HeightSwitch.base_sum` · line 1947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HasSum (fun j => HeightSwitch.baseTerm (K ^ 2) (↑j + 1)) 0
```

- `HeightSwitch.model_sum` · line 1961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
  HasSum (fun j => HeightSwitch.model (K ^ 2) m L (↑j + 1))
    ((-HeightSwitch.curvature (K ^ 2) * (L ^ 2 - K ^ 2 * m) + HeightSwitch.bias (K ^ 2)) / m)
```

- `HeightSwitch.scale_bounds` · line 1971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 2 ≤ K ^ 2 ∧ K ^ 2 ≤ 3
```

- `HeightSwitch.scale_curv` · line 1976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.curvature (K ^ 2) < 0
```

- `HeightSwitch.shift_formula` · line 1980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) :
  -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) n h =
    -HeightSwitch.curvature (K ^ 2) * ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n) + HeightSwitch.bias (K ^ 2)
```

- `HeightSwitch.comparison_expansion` · line 1989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.comparison n h -
        -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) n h / HeightSwitch.width n| ≤
    HeightSwitch.errorConstant / HeightSwitch.width n ^ 2
```

- `HeightSwitch.comparison_sign` · line 2003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.comparison_sign (n h : ℕ) :
  HeightSwitch.comparison n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.outside_error` · line 2013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2))
  (hsep :
    HeightSwitch.errorConstant <
      -HeightSwitch.curvature (K ^ 2) * |HeightSwitch.residual (K ^ 2) n h| * HeightSwitch.width n) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.exp_eight` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_eight : 2900 ≤ Real.exp 8
```

- `HeightSwitch.exp_large` · line 2036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_large : 1200000000 ≤ Real.exp 21
```

- `HeightSwitch.two_bound` · line 2042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_bound {s : ℝ} (hs : 8 / 3 ≤ s) : Real.exp (-(2 ^ 2 * s)) ≤ Real.exp (-s) / 2900
```

- `HeightSwitch.tail_power` · line 2048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_power {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  (↑j + 3) ^ 10 * Real.exp (-((↑j + 3) ^ 2 * s)) ≤ Real.exp (-s) / 20000 * (1 / 2) ^ j
```

- `HeightSwitch.three_tail` · line 2076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.three_tail {s c S : ℝ} (hs : 8 / 3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : HasSum (fun j => f (↑j + 1)) S)
  (hb : ∀ (a : ℝ), 3 ≤ a → |f a| ≤ c * (a ^ 10 * Real.exp (-(a ^ 2 * s)))) :
  |S - (f 1 + f 2)| ≤ c * Real.exp (-s) / 10000
```

- `HeightSwitch.base_general` · line 2100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_general {x : ℝ} (hx : 0 < x) :
  HasSum (fun j => HeightSwitch.baseTerm (x ^ 2) (↑j + 1)) (-deriv heightDensity x)
```

- `HeightSwitch.base_small` · line 2111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_small : 0 < deriv heightDensity √(8 / 3)
```

- `HeightSwitch.scale_refined` · line 2129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  8 / 3 ≤ K ^ 2 ∧ K ^ 2 ≤ 11 / 4
```

- `HeightSwitch.test_eq` · line 2158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_eq (s q a : ℝ) :
  HeightSwitch.correctionTest s q a = HeightSwitch.polyTest s q a * Real.exp (-(a ^ 2 * s))
```

- `HeightSwitch.poly_bound` · line 2163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.poly_bound {s q a : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
  |HeightSwitch.polyTest s q a| ≤ 1000 * a ^ 10
```

- `HeightSwitch.test_bounds` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_bounds {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  4 ≤ HeightSwitch.polyTest s 3 1 ∧
    0 ≤ HeightSwitch.polyTest s 3 2 ∧ HeightSwitch.polyTest s 4 1 ≤ -4 ∧ HeightSwitch.polyTest s 4 2 ≤ 7000
```

- `HeightSwitch.test_tail` · line 2213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_tail {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  |-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q) -
        (HeightSwitch.polyTest s q 1 * Real.exp (-s) + HeightSwitch.polyTest s q 2 * Real.exp (-(2 ^ 2 * s)))| ≤
    1000 * Real.exp (-s) / 10000
```

- `HeightSwitch.shift_range` · line 2229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  3 ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ 4
```

- `HeightSwitch.boundary_window` · line 2256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn :
    n = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ∨
      n + 1 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h)
  (hn' : 25 ≤ HeightSwitch.width n) : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)
```

- `HeightSwitch.near_iff` · line 2272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.CloseChecks (K ^ 2) ↔ HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)))
```

- `HeightSwitch.reduction` · line 2293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.CloseChecks (K ^ 2) ↔
    ∀ (n : ℕ),
      1 ≤ n →
        0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧
          ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.from_close` · line 2301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.from_close
  (ht : ∀ (K : ℝ), 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K → HeightSwitch.CloseChecks (K ^ 2)) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.wave_positive` · line 2314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h + 1) : 0 < HeightSwitch.wave h i
```

- `HeightSwitch.wave_zero` · line 2320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_zero (h : ℕ) : HeightSwitch.wave h 0 = 0
```

- `HeightSwitch.wave_end` · line 2322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_end (h : ℕ) : HeightSwitch.wave h (h + 2) = 0
```

- `HeightSwitch.rate_pos` · line 2328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < HeightSwitch.rate h
```

- `HeightSwitch.rate_lt` · line 2336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rate_lt (h : ℕ) : HeightSwitch.rate h < HeightSwitch.rate (h + 1)
```

- `HeightSwitch.wave_step` · line 2344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wave_step (h i : ℕ) (hi : 0 < i) :
  HeightSwitch.wave h (i - 1) + HeightSwitch.wave h (i + 1) = HeightSwitch.rate h * HeightSwitch.wave h i
```

- `HeightSwitch.W_reach` · line 2352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h + 1) (ht : i ≤ t + 1)
  (hp : i % 2 = (t + 1) % 2) : 0 < HeightSwitch.W h t i
```

- `HeightSwitch.W_upper` · line 2362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_upper (h t i : ℕ) (hi : i ≤ h + 2) :
  ↑(HeightSwitch.W h t i) * HeightSwitch.wave h 1 ≤ HeightSwitch.rate h ^ t * HeightSwitch.wave h i
```

- `HeightSwitch.W_lower` · line 2382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h + 2) (hp : i % 2 = (t + 1) % 2) :
  HeightSwitch.rate h ^ t * HeightSwitch.wave h i ≤ ↑(HeightSwitch.W h (2 * h + t) i)
```

- `HeightSwitch.W_return_upper` · line 2398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_return_upper (h t : ℕ) : ↑(HeightSwitch.W h t 1) ≤ HeightSwitch.rate h ^ t
```

- `HeightSwitch.W_growth` · line 2401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.W_growth (h : ℕ) (hh : 1 ≤ h) :
  ∃ n, h < n ∧ HeightSwitch.W h (2 * n) 1 * 2 < HeightSwitch.W (h + 1) (2 * n) 1
```

- `HeightSwitch.eventually_win` · line 2417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventually_win (h : ℕ) (hh : 1 ≤ h) :
  ∀ᶠ (n : ℕ) in Filter.atTop, dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.mode_unbounded` · line 2428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_unbounded : Filter.Tendsto modalHeight Filter.atTop Filter.atTop
```

- `HeightSwitch.stable_sign` · line 2439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    ∀ (n : ℕ),
      h < n →
        ε ≤ |HeightSwitch.residual (K ^ 2) n h| →
          |HeightSwitch.residual (K ^ 2) n h| ≤ 3 →
            (dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.residual (K ^ 2) n h ≤ 0)
```

- `HeightSwitch.wide_boundary` · line 2470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5) {h : ℕ} (hh : 2 ≤ h) :
  h + 1 < HeightSwitch.boundary s q h
```

- `HeightSwitch.straddle` · line 2476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ HeightSwitch.boundary s q h) :
  s * (↑(HeightSwitch.boundary s q h) - 1) + q < (↑h + 2) ^ 2 ∧ (↑h + 2) ^ 2 ≤ s * ↑(HeightSwitch.boundary s q h) + q
```

- `HeightSwitch.stable_comparisons` · line 2483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.stable_comparisons {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε)
  (hε' : ε ≤ 1 / 4) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    ∀ (n : ℕ),
      h < n →
        (HeightSwitch.residual (K ^ 2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
          (ε < HeightSwitch.residual (K ^ 2) n h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.mode_straddles` · line 2533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_straddles {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (↑(modalHeight n) + 1) ^ 2 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) + ε ∧
      K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) - ε < (↑(modalHeight n) + 2) ^ 2
```

- `HeightSwitch.eventual_floor_bounds` · line 2562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventual_floor_bounds {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) - ε) - 1⌋ ≤ ↑(modalHeight n) ∧
      ↑(modalHeight n) ≤ ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) + ε) - 1⌋
```

- `HeightSwitch.formula_cross` · line 2583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_cross {s q r : ℝ} (hf : HeightSwitch.Formula s q r) {n h : ℕ} (hn : 1 ≤ n) (hh : r ≤ ↑h + 1) :
  h < modalHeight n ↔ (↑h + 1 - r) ^ 2 ≤ s * ↑n + q
```

- `HeightSwitch.mode_cross` · line 2591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mode_cross {s q : ℝ} {n h : ℕ} (h₁ : (↑(modalHeight n) + 1) ^ 2 ≤ s * ↑n + q + 1)
  (h₂ : s * ↑n + q - 1 < (↑(modalHeight n) + 2) ^ 2) :
  ((↑h + 2) ^ 2 ≤ s * ↑n + q - 1 → h < modalHeight n) ∧ (h < modalHeight n → (↑h + 2) ^ 2 ≤ s * ↑n + q + 1)
```

- `HeightSwitch.formula_dist` · line 2606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.formula_dist {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) :
  ∀ᶠ (h : ℕ) in Filter.atTop, |(↑h + 1 - r) ^ 2 - (↑h + 2) ^ 2 - (q - HeightSwitch.shiftQ (K ^ 2))| ≤ 4
```

- `HeightSwitch.forced_r` · line 2639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_r {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) : r = -1
```

- `HeightSwitch.circle_return` · line 2657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.circle_return (x : HeightSwitch.Circle) :
  ∃ f, Filter.Tendsto f Filter.atTop Filter.atTop ∧ Filter.Tendsto (fun i => f i • x) Filter.atTop (nhds 0)
```

- `HeightSwitch.square_return` · line 2680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.square_return (x : HeightSwitch.Circle) (N : ℕ) : 0 ∈ closure {y | ∃ m, N ≤ m ∧ m ^ 2 • x = y}
```

- `HeightSwitch.tiny_square` · line 2711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) : ∃ m, N ≤ m ∧ ∃ z, |↑m ^ 2 * α - ↑z| < δ
```

- `HeightSwitch.square_grid` · line 2720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1) (hs' : d < δ ^ 2 / 8) (ht : 1 ≤ t)
  (ht' : t < 2) : ∃ k, 1 ≤ k ∧ |↑k ^ 2 * d - t| < δ
```

- `HeightSwitch.signed_grid` · line 2748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0) (hs : |d| < 1) (hs' : |d| < δ ^ 2 / 8) :
  ∃ k, 1 ≤ k ∧ ∃ j, |↑k ^ 2 * d - ↑j - β| < δ
```

- `HeightSwitch.irrational_squares` · line 2769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
  ∃ L, N ≤ L ∧ ∃ n, |↑L ^ 2 * α - ↑n - β| < δ
```

- `HeightSwitch.gap_hits` · line 2785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s) (huv : u < v) (N : ℕ) :
  ∃ n h, N ≤ n ∧ u < (↑h + 2) ^ 2 - s * ↑n ∧ (↑h + 2) ^ 2 - s * ↑n < v
```

- `HeightSwitch.forced_q` · line 2805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hi : Irrational (K ^ 2))
  (hf : HeightSwitch.Formula (K ^ 2) q r) : q = HeightSwitch.shiftQ (K ^ 2)
```

- `HeightSwitch.exact_criterion` · line 2831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hi : Irrational (K ^ 2)) :
  (∃ J q r, J ∈ Set.Ioi 0 ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧ HeightSwitch.Formula (J ^ 2) q r) ↔
    HeightSwitch.CloseChecks (K ^ 2)
```

- `HeightSwitch.loss2_step` · line 2852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss2_step (m k : ℝ) (hm : 0 < m) :
  HeightSwitch.loss2 m (k + 1) =
    HeightSwitch.loss2 m k +
      (2 * HeightSwitch.gap m k + 2 * HeightSwitch.gap m k ^ 3 / 3 + 2 * HeightSwitch.gap m k ^ 5 / 5)
```

- `HeightSwitch.log_step2` · line 2860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5) - 3 * v ^ 7) ≤ (1 - v) / (1 + v) ∧
    (1 - v) / (1 + v) ≤ Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5))
```

- `HeightSwitch.seventh` · line 2873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  3 * k ^ 8 / m ^ 7 + 3 * HeightSwitch.gap m k ^ 7 ≤ 3 * (k + 1) ^ 8 / m ^ 7
```

- `HeightSwitch.ratio_sandwich` · line 2882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_sandwich (n k : ℕ) (hk : 2 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k - 3 * ↑k ^ 8 / HeightSwitch.width n ^ 7) ≤
      HeightSwitch.ratio n k ∧
    HeightSwitch.ratio n k ≤ Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k)
```

- `HeightSwitch.loss2_cast` · line 2904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.loss2_cast (m k c : ℝ) (hm : 0 < m) :
  -HeightSwitch.loss2 m k - c * k ^ 8 / m ^ 7 =
    -HeightSwitch.qarg m k +
      (-HeightSwitch.qarg m k ^ 2 / 6 / m + HeightSwitch.logFix (HeightSwitch.qarg m k) m⁻¹ c / m ^ 2)
```

- `HeightSwitch.exp_small_limit` · line 2915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_small_limit {ι : Type} {l : Filter ι} {m u v : ι → ℝ} {U V : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hu : Filter.Tendsto u l (nhds U)) (hv : Filter.Tendsto v l (nhds V)) :
  Filter.Tendsto (fun i => m i ^ 2 * (Real.exp (u i / m i + v i / m i ^ 2) - (1 + u i / m i))) l (nhds (V + U ^ 2 / 2))
```

- `HeightSwitch.exp_ratio_limit` · line 2952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_ratio_limit {ι : Type} {l : Filter ι} {m p : ι → ℝ} {z : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hp : Filter.Tendsto p l (nhds z)) (c : ℝ) :
  Filter.Tendsto
    (fun i =>
      m i ^ 2 *
        (Real.exp (-p i + (-p i ^ 2 / 6 / m i + HeightSwitch.logFix (p i) (m i)⁻¹ c / m i ^ 2)) -
          Real.exp (-p i) * (1 - p i ^ 2 / (6 * m i))))
    l (nhds (Real.exp (-z) * HeightSwitch.bSecond z))
```

- `HeightSwitch.bin_second` · line 2973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bin_second {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z)) :
  Filter.Tendsto
    (fun i =>
      have w := HeightSwitch.width (n i);
      have t := HeightSwitch.qarg w ↑(k i);
      w ^ 2 * (HeightSwitch.ratio (n i) (k i) - Real.exp (-t) * (1 - t ^ 2 / (6 * w))))
    l (nhds (Real.exp (-z) * HeightSwitch.bSecond z))
```

- `HeightSwitch.kernel_second` · line 2997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.kernel_second {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z)) :
  Filter.Tendsto
    (fun i =>
      have w := HeightSwitch.width (n i);
      have t := HeightSwitch.qarg w ↑(k i);
      w ^ 2 * (HeightSwitch.kernel (n i) (k i) - (HeightSwitch.leading t + HeightSwitch.corr t / w)))
    l (nhds (HeightSwitch.kernel2 z))
```

- `HeightSwitch.remainder_point` · line 3036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ) (hf : ∀ (x : ℝ), HasDerivAt f (ψ x * G x) x)
  (hg : ∀ (x : ℝ), HasDerivAt g (G x) x) (hn : ∀ (x : ℝ), p ≠ x → G x ≠ 0) :
  ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z)
```

- `HeightSwitch.fourth_remainder` · line 3059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fourth_remainder (p z : ℝ) :
  ∃ c ∈ Set.uIcc z p, HeightSwitch.leading p - HeightSwitch.cubic z (p - z) = HeightSwitch.lead4 c * ((p - z) ^ 4 / 24)
```

- `HeightSwitch.second_remainder` · line 3075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.second_remainder (p z : ℝ) :
  ∃ c ∈ Set.uIcc z p,
    HeightSwitch.corr p - (HeightSwitch.corr z + HeightSwitch.corr1 z * (p - z)) =
      HeightSwitch.corr2 c * ((p - z) ^ 2 / 2)
```

- `HeightSwitch.tendsto_mid` · line 3084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tendsto_mid {ι : Type} {l : Filter ι} {p : ι → ℝ} {z : ℝ} {c : ι → ℝ} (hp : Filter.Tendsto p l (nhds z))
  (hc : ∀ (i : ι), c i ∈ Set.uIcc z (p i)) : Filter.Tendsto c l (nhds z)
```

- `HeightSwitch.point_limit` · line 3094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.point_limit {ι : Type} {l : Filter ι} {z : ℝ} {n k : ι → ℕ} {D : ℝ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hp : Filter.Tendsto (fun i => HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i)) l (nhds z))
  (hd :
    Filter.Tendsto (fun i => HeightSwitch.width (n i) * (HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i) - z) ^ 2) l
      (nhds D)) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.kernel (n i) (k i) -
          HeightSwitch.approx z (HeightSwitch.width (n i)) (HeightSwitch.qarg (HeightSwitch.width (n i)) ↑(k i) - z)))
    l (nhds (HeightSwitch.pointCorrection z D))
```

- `HeightSwitch.tilt_square_limit` · line 3116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tilt_square_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => m i * HeightSwitch.tilt (m i) (L i) a r ^ 2) l (nhds (4 * (a ^ 2 * s) * r ^ 2))
```

- `HeightSwitch.tendsto_zero_sq` · line 3127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tendsto_zero_sq {ι : Type} {l : Filter ι} {u : ι → ℝ} (hu : Filter.Tendsto (fun i => u i ^ 2) l (nhds 0)) :
  Filter.Tendsto u l (nhds 0)
```

- `HeightSwitch.tilt_limit` · line 3134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tilt_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hm : Filter.Tendsto m l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => HeightSwitch.tilt (m i) (L i) a r) l (nhds 0)
```

- `HeightSwitch.drift_limit` · line 3142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.drift_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ}
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto (fun i => HeightSwitch.drift s (m i) (L i) a r) l (nhds (a ^ 2 * w + r ^ 2))
```

- `HeightSwitch.offset_limit` · line 3146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.offset_limit {ι : Type} {l : Filter ι} {n k : ι → ℕ} {L : ι → ℝ} {s w a r : ℝ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * HeightSwitch.width (n i)) l (nhds w))
  (hk : ∀ (i : ι), ↑(k i) = a * L i + r) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.kernel (n i) (k i) -
          HeightSwitch.approx (a ^ 2 * s) (HeightSwitch.width (n i))
            (HeightSwitch.drift s (HeightSwitch.width (n i)) (L i) a r / HeightSwitch.width (n i) +
              HeightSwitch.tilt (HeightSwitch.width (n i)) (L i) a r)))
    l (nhds (HeightSwitch.pointCorrection (a ^ 2 * s) (4 * (a ^ 2 * s) * r ^ 2)))
```

- `HeightSwitch.extra_limit` · line 3189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.extra_limit {ι : Type} {l : Filter ι} {m L : ι → ℝ} {s w : ℝ} (hpos : ∀ (i : ι), 0 < m i)
  (hm : Filter.Tendsto m l Filter.atTop) (hw : Filter.Tendsto (fun i => L i ^ 2 - s * m i) l (nhds w)) (a r : ℝ) :
  Filter.Tendsto
    (fun i =>
      have b := HeightSwitch.drift s (m i) (L i) a r;
      have c := HeightSwitch.tilt (m i) (L i) a r;
      m i ^ 2 *
        ((HeightSwitch.approx (a ^ 2 * s) (m i) (b / m i + c) + HeightSwitch.approx (a ^ 2 * s) (m i) (b / m i - c)) /
            2 -
          HeightSwitch.localApprox s (m i) (L i) a r))
    l (nhds (HeightSwitch.extra (a ^ 2 * s) (a ^ 2 * w + r ^ 2) (4 * (a ^ 2 * s) * r ^ 2) (4 * a ^ 2 * w * r ^ 2)))
```

- `HeightSwitch.pair_limit` · line 3220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.pair_limit {ι : Type} {l : Filter ι} {n k : ι → ℕ} {L : ι → ℝ} {s w a r : ℝ} {k' : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => L i ^ 2 - s * HeightSwitch.width (n i)) l (nhds w))
  (hk : ∀ (i : ι), ↑(k i) = a * L i + r) (hk' : ∀ (i : ι), ↑(k' i) = a * L i - r) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        ((HeightSwitch.kernel (n i) (k i) + HeightSwitch.kernel (n i) (k' i)) / 2 -
          HeightSwitch.localApprox s (HeightSwitch.width (n i)) (L i) a r))
    l (nhds (HeightSwitch.coefficient s w a r))
```

- `HeightSwitch.block_limit` · line 3248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_limit {ι : Type} {l : Filter ι} {n : ι → ℕ} {s w : ℝ} {h : ι → ℕ}
  (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => (↑(h i) + 2) ^ 2 - s * HeightSwitch.width (n i)) l (nhds w)) (j : ℕ) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.block (n i) (h i) j - HeightSwitch.model s (HeightSwitch.width (n i)) (↑(h i) + 2) (↑j + 1)))
    l (nhds (HeightSwitch.blockCorrection s w j))
```

- `HeightSwitch.second_expansion` · line 3266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.second_expansion {ι : Type} {l : Filter ι} {n : ι → ℕ} {w : ℝ} {h : ι → ℕ} {K : ℝ} (hk : 0 < K)
  (hK : IsMaxOn heightDensity (Set.Ioi 0) K) (hm : Filter.Tendsto (fun i => HeightSwitch.width (n i)) l Filter.atTop)
  (hw : Filter.Tendsto (fun i => (↑(h i) + 2) ^ 2 - K ^ 2 * HeightSwitch.width (n i)) l (nhds w))
  (hh : ∀ᶠ (i : ι) in l, 1 ≤ h i ∧ h i < n i ∧ HeightSwitch.Window (K ^ 2) (HeightSwitch.width (n i)) (↑(h i) + 2)) :
  Filter.Tendsto
    (fun i =>
      HeightSwitch.width (n i) ^ 2 *
        (HeightSwitch.comparison (n i) (h i) -
          -HeightSwitch.curvature (K ^ 2) * HeightSwitch.residual (K ^ 2) (n i) (h i) / HeightSwitch.width (n i)))
    l (nhds (HeightSwitch.nextCoeff (K ^ 2) w))
```

- `HeightSwitch.exp_eight_up` · line 3289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_eight_up : Real.exp (8 + 7 / 100) ≤ 3400
```

- `HeightSwitch.two_lower` · line 3298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_lower {s : ℝ} (hs : s ≤ 269 / 100) : Real.exp (-s) / 3400 ≤ Real.exp (-(2 ^ 2 * s))
```

- `HeightSwitch.base_tail` · line 3304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_tail {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  |-deriv heightDensity √s -
        (HeightSwitch.pol s * Real.exp (-s) + 4 * HeightSwitch.pol (2 ^ 2 * s) * Real.exp (-(2 ^ 2 * s)))| ≤
    100 * Real.exp (-s) / 10000
```

- `HeightSwitch.sharp_scale` · line 3329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  267 / 100 ≤ K ^ 2 ∧ K ^ 2 ≤ 269 / 100
```

- `HeightSwitch.sharp_tests` · line 3352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_tests {s : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) :
  -102 / 100 ≤ HeightSwitch.polyTest s (354 / 100) 1 ∧
    3900 ≤ HeightSwitch.polyTest s (354 / 100) 2 ∧
      HeightSwitch.polyTest s (365 / 100) 1 ≤ -174 / 100 ∧ HeightSwitch.polyTest s (365 / 100) 2 ≤ 4600
```

- `HeightSwitch.sharp_shift` · line 3366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  354 / 100 ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ 365 / 100
```

- `HeightSwitch.coeff_plain` · line 3397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.coeff_plain (s w a r : ℝ) :
  HeightSwitch.coefficient s w a r = HeightSwitch.plain s w a r * Real.exp (-(a ^ 2 * s))
```

- `HeightSwitch.abs_monomial` · line 3402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a) (hr : |r| ≤ a) (i j k l : ℕ)
  (hk : k + l ≤ 12) :
  -(3 ^ i * 4 ^ j * a ^ 12) ≤ s ^ i * w ^ j * a ^ k * r ^ l ∧ s ^ i * w ^ j * a ^ k * r ^ l ≤ 3 ^ i * 4 ^ j * a ^ 12
```

- `HeightSwitch.plain_bound` · line 3414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  |HeightSwitch.plain s w a r| ≤ 20000 * a ^ 12
```

- `HeightSwitch.block_plain` · line 3453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.block_plain (s q : ℝ) (j : ℕ) :
  HeightSwitch.blockCorrection s (q - 5 * s / 2) j = HeightSwitch.plainBlock s q j * Real.exp (-((↑j + 1) ^ 2 * s))
```

- `HeightSwitch.shifted_bound` · line 3457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.shifted_bound {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) (i j : ℕ) :
  -((1 / 100) ^ i * (6 / 100) ^ j) ≤ (s - 268 / 100) ^ i * (q - 36 / 10) ^ j ∧
    (s - 268 / 100) ^ i * (q - 36 / 10) ^ j ≤ (1 / 100) ^ i * (6 / 100) ^ j
```

- `HeightSwitch.eval_block_0` · line 3466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_0 (s q : ℝ) :
  HeightSwitch.plainBlock s q 0 =
    2 * s ^ 2 * q ^ 2 + -44 / 3 * s ^ 3 * q + 3001 / 120 * s ^ 4 + -14 * s * q ^ 2 + 153 / 2 * s ^ 2 * q +
                        -2119 / 20 * s ^ 3 +
                      35 / 2 * q ^ 2 +
                    -205 / 2 * s * q +
                  1175 / 8 * s ^ 2 +
                2 / 3 * s ^ 4 * q +
              -21 / 10 * s ^ 5 +
            20 * q +
          -199 / 4 * s +
        9 / 4 +
      1 / 18 * s ^ 6
```

- `HeightSwitch.bound_block_0` · line 3486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_0 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 0 ≤ 51 / 100
```

- `HeightSwitch.eval_block_1` · line 3493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_1 (s q : ℝ) :
  HeightSwitch.plainBlock s q 1 =
    2048 * s ^ 2 * q ^ 2 + -57344 / 3 * s ^ 3 * q + 30336 * s ^ 2 * q + 675968 / 15 * s ^ 4 + -323136 / 5 * s ^ 3 +
                        32680 * s ^ 2 +
                      -3584 * s * q ^ 2 +
                    -13280 * s * q +
                  -4696 * s +
                1120 * q ^ 2 +
              1160 * q +
            84 +
          8192 / 3 * s ^ 4 * q +
        -169984 / 15 * s ^ 5 +
      8192 / 9 * s ^ 6
```

- `HeightSwitch.bound_block_1` · line 3513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_1 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 1 ≤ -2600
```

- `HeightSwitch.eval_block_2` · line 3520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eval_block_2 (s q : ℝ) :
  HeightSwitch.plainBlock s q 2 =
    118098 * s ^ 2 * q ^ 2 + -1495908 * s ^ 3 * q + 2473497 / 2 * s ^ 2 * q + 195537483 / 40 * s ^ 4 +
                          -78229719 / 20 * s ^ 3 +
                        8690895 / 8 * s ^ 2 +
                      -91854 * s * q ^ 2 +
                    -557685 / 2 * s * q +
                  -347679 / 4 * s +
                25515 / 2 * q ^ 2 +
              12960 * q +
            3561 / 4 +
          354294 * s ^ 4 * q +
        -20608101 / 10 * s ^ 5 +
      531441 / 2 * s ^ 6
```

- `HeightSwitch.bound_block_2` · line 3540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.bound_block_2 {s q : ℝ} (hs : 267 / 100 ≤ s) (hs' : s ≤ 269 / 100) (hq : 354 / 100 ≤ q)
  (hq' : q ≤ 365 / 100) : HeightSwitch.plainBlock s q 2 ≤ 0
```

- `HeightSwitch.correction_tail` · line 3547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.correction_tail {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  20000 * (↑j + 4) ^ 14 * Real.exp (-((↑j + 4) ^ 2 * s)) ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.tail_actual` · line 3576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_actual {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) (j : ℕ) :
  |HeightSwitch.blockCorrection s (q - 5 * s / 2) (j + 3)| ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.correction_neg` · line 3604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.nextCoeff (K ^ 2) (HeightSwitch.shiftQ (K ^ 2) - 5 * K ^ 2 / 2) < 0
```

- `HeightSwitch.tau_pos` · line 3642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 0 < HeightSwitch.tau (K ^ 2)
```

- `HeightSwitch.focus_rows` · line 3654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_rows (s : ℝ) : Filter.Tendsto Prod.fst (HeightSwitch.focus s) Filter.atTop
```

- `HeightSwitch.width_top` · line 3657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.width_top : Filter.Tendsto HeightSwitch.width Filter.atTop Filter.atTop
```

- `HeightSwitch.focus_mem` · line 3663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_mem (s : ℝ) : ∀ᶠ (p : ℕ × ℕ) in HeightSwitch.focus s, p ∈ HeightSwitch.closeSet s
```

- `HeightSwitch.focus_zero` · line 3667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun p => HeightSwitch.residual (K ^ 2) p.1 p.2) (HeightSwitch.focus (K ^ 2)) (nhds 0)
```

- `HeightSwitch.focus_limit` · line 3681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun p => HeightSwitch.normalized (K ^ 2) p.1 p.2 - HeightSwitch.scaled (K ^ 2) p.1 p.2)
    (HeightSwitch.focus (K ^ 2)) (nhds (-HeightSwitch.tau (K ^ 2)))
```

- `HeightSwitch.normalized_sign` · line 3702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) :
  HeightSwitch.normalized (K ^ 2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.close_estimate` · line 3708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (h : ℕ),
      (n, h) ∈ HeightSwitch.closeSet (K ^ 2) →
        (HeightSwitch.scaled (K ^ 2) n h < HeightSwitch.tau (K ^ 2) - ε →
            dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
          (HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.scaled (K ^ 2) n h →
            dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.near_close` · line 3724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Window (K ^ 2) (HeightSwitch.width n) (↑h + 2)) (he : HeightSwitch.Near (K ^ 2) n h) :
  (n, h) ∈ HeightSwitch.closeSet (K ^ 2)
```

- `HeightSwitch.timely` · line 3735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
    dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.grid_facts` · line 3761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 2 ≤ h) :
  h < HeightSwitch.previous (K ^ 2) h ∧
    0 < HeightSwitch.remainder (K ^ 2) h ∧
      HeightSwitch.remainder (K ^ 2) h ≤ 1 ∧
        HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h = K ^ 2 * HeightSwitch.remainder (K ^ 2) h ∧
          HeightSwitch.grid (K ^ 2) h ≤ HeightSwitch.scaled (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ∧
            HeightSwitch.scaled (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ≤
              HeightSwitch.grid (K ^ 2) h + 8 * HeightSwitch.remainder (K ^ 2) h
```

- `HeightSwitch.previous_estimate` · line 3788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.previous (K ^ 2) h;
    (HeightSwitch.grid (K ^ 2) h < HeightSwitch.tau (K ^ 2) - ε → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
      (HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.grid (K ^ 2) h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.rational_spacing` · line 3831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_spacing {s : ℝ} (hr : ¬Irrational s) :
  ∃ d, 0 < d ∧ ∀ (n h : ℕ), 0 < HeightSwitch.residual s n h → d ≤ HeightSwitch.residual s n h
```

- `HeightSwitch.rational_grid` · line 3852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hr : ¬Irrational (K ^ 2)) :
  Filter.Tendsto (HeightSwitch.grid (K ^ 2)) Filter.atTop Filter.atTop
```

- `HeightSwitch.required_grid_gap` · line 3871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : ∃ J q r, J ∈ Set.Ioi 0 ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧ HeightSwitch.Formula (J ^ 2) q r) (ε : ℝ) :
  0 < ε → ∀ᶠ (h : ℕ) in Filter.atTop, HeightSwitch.tau (K ^ 2) - ε ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.eventual_switches` · line 3885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε)
  (hg : ∀ᶠ (h : ℕ) in Filter.atTop, HeightSwitch.tau (K ^ 2) + ε < HeightSwitch.grid (K ^ 2) h) :
  ∀ᶠ (h : ℕ) in Filter.atTop,
    have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
    dyckHeightCount n h < dyckHeightCount n (h + 1) ∧ dyckHeightCount (n - 1) (h + 1) ≤ dyckHeightCount (n - 1) h
```

- `HeightSwitch.all_large_columns` · line 3894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (h : ℕ),
      1 ≤ h →
        h < n →
          (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n →
              dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
            (n + 1 < HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h →
              dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.eventually_unimodal` · line 3919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (i j : ℕ),
      1 ≤ i →
        i < j →
          j < n → dyckHeightCount n (i + 1) ≤ dyckHeightCount n i → dyckHeightCount n (j + 1) ≤ dyckHeightCount n j
```

- `HeightSwitch.between_rows` · line 3933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    HeightSwitch.guess (K ^ 2) n ≤ ↑(modalHeight n) ∧ ↑(modalHeight n) ≤ HeightSwitch.guess (K ^ 2) (n + 1)
```

- `HeightSwitch.guess_step` · line 3957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
  HeightSwitch.guess (K ^ 2) (n + 1) ≤ HeightSwitch.guess (K ^ 2) n + 1
```

- `HeightSwitch.guess_mono` · line 3976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (HeightSwitch.guess s)
```

- `HeightSwitch.exceptions` · line 3983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ∃ H, ∀ (N : ℕ), ↑(HeightSwitch.misses (K ^ 2) N) ≤ ↑H + √(K ^ 2 * ↑N + HeightSwitch.shiftQ (K ^ 2))
```

- `HeightSwitch.density_one` · line 4013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun N => ↑(HeightSwitch.misses (K ^ 2) N) / ↑N) Filter.atTop (nhds 0)
```

- `HeightSwitch.fastB_cast` · line 4047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fastB_cast (n k : ℕ) : ↑(HeightSwitch.fastB n k) = HeightSwitch.B n ↑k
```

- `HeightSwitch.double_diff` · line 4053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.double_diff (n : ℕ) (k : ℤ) :
  (2 * ↑n + 1) * (2 * ↑n + 2) * HeightSwitch.diff (HeightSwitch.B n) k =
    (4 * ↑k ^ 2 - (2 * ↑n + 2)) * HeightSwitch.B (n + 1) k
```

- `HeightSwitch.unit_cast` · line 4064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unit_cast (n a j : ℕ) :
  ↑(HeightSwitch.unitTerm n (a + 2) (j + 1)) =
    (2 * ↑n + 1) * (2 * ↑n + 2) * HeightSwitch.diff (HeightSwitch.B n) ((↑j + 1) * (↑a + 2))
```

- `HeightSwitch.fastSum_eq` · line 4072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fastSum_eq (n L u : ℕ) :
  ↑(HeightSwitch.fastSum n L u) = ∑ j ∈ range u, ↑(HeightSwitch.unitTerm n L (j + 1))
```

- `HeightSwitch.strip_eq` · line 4078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.strip_eq (n a : ℕ) :
  ↑(HeightSwitch.strip n a) =
    (2 * ↑n + 1) * (2 * ↑n + 2) * (HeightSwitch.B n 0 - HeightSwitch.B n 1 - ↑(HeightSwitch.W a (2 * n) 1))
```

- `HeightSwitch.sign_exact` · line 4089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
  HeightSwitch.signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.exp_interval` · line 4101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_interval {x : ℝ} (hx : |x| ≤ 1) :
  have S := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040;
  S - x ^ 8 / 30000 ≤ Real.exp x ∧ Real.exp x ≤ S + x ^ 8 / 30000
```

- `HeightSwitch.exp_close_bounds` · line 4115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_close_bounds {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  (31023325 / 10000 ≤ Real.exp (3 * s) ∧ Real.exp (3 * s) ≤ 31023328 / 10000) ∧
    2047000000 ≤ Real.exp (8 * s) ∧ Real.exp (8 * s) ≤ 2048000000
```

- `HeightSwitch.four_tail` · line 4148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.four_tail {s c S : ℝ} (hs : 8 / 3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : HasSum (fun j => f (↑j + 1)) S)
  (hb : ∀ (a : ℝ), 4 ≤ a → |f a| ≤ c * (a ^ 10 * Real.exp (-(a ^ 2 * s)))) :
  |S - (f 1 + f 2 + f 3)| ≤ c * Real.exp (-s) / 2500000000
```

- `HeightSwitch.rel_exp` · line 4179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rel_exp {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  Real.exp (-s) / 3102.3328 ≤ Real.exp (-(2 ^ 2 * s)) ∧
    Real.exp (-(2 ^ 2 * s)) ≤ Real.exp (-s) / 3102.3325 ∧
      Real.exp (-s) / 2048000000 ≤ Real.exp (-(3 ^ 2 * s)) ∧ Real.exp (-(3 ^ 2 * s)) ≤ Real.exp (-s) / 2047000000
```

- `HeightSwitch.base_tail3` · line 4187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.base_tail3 {s : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  |-deriv heightDensity √s -
        (HeightSwitch.pol s * Real.exp (-s) + 4 * HeightSwitch.pol (2 ^ 2 * s) * Real.exp (-(2 ^ 2 * s)) +
          9 * HeightSwitch.pol (3 ^ 2 * s) * Real.exp (-(3 ^ 2 * s)))| ≤
    100 * Real.exp (-s) / 2500000000
```

- `HeightSwitch.precise_scale` · line 4212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.sLo ≤ K ^ 2 ∧ K ^ 2 ≤ HeightSwitch.sHi
```

- `HeightSwitch.tight_tests` · line 4244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tight_tests {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  -1.37235 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 1 ∧
    4257.33 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 2 ∧
      355700 ≤ HeightSwitch.polyTest s HeightSwitch.qLo 3 ∧
        HeightSwitch.polyTest s HeightSwitch.qHi 1 ≤ -1.37264 ∧
          HeightSwitch.polyTest s HeightSwitch.qHi 2 ≤ 4257.46 ∧ HeightSwitch.polyTest s HeightSwitch.qHi 3 ≤ 355800
```

- `HeightSwitch.test_tail3` · line 4260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.test_tail3 {s q : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  |-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q) -
        (HeightSwitch.polyTest s q 1 * Real.exp (-s) + HeightSwitch.polyTest s q 2 * Real.exp (-(2 ^ 2 * s)) +
          HeightSwitch.polyTest s q 3 * Real.exp (-(3 ^ 2 * s)))| ≤
    1000 * Real.exp (-s) / 2500000000
```

- `HeightSwitch.precise_shift` · line 4276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.qLo ≤ HeightSwitch.shiftQ (K ^ 2) ∧ HeightSwitch.shiftQ (K ^ 2) ≤ HeightSwitch.qHi
```

- `HeightSwitch.segment_spec` · line 4314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.segment_spec (a j : ℕ) (hs : HeightSwitch.segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a + j) :
  HeightSwitch.verify h = true
```

- `HeightSwitch.checked_row` · line 4324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 1 ≤ h)
  (hv : HeightSwitch.verify h = true) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h = HeightSwitch.firstRow h ∧
    h + 1 < HeightSwitch.firstRow h ∧
      dyckHeightCount (HeightSwitch.firstRow h) h < dyckHeightCount (HeightSwitch.firstRow h) (h + 1) ∧
        dyckHeightCount (HeightSwitch.firstRow h - 1) (h + 1) ≤ dyckHeightCount (HeightSwitch.firstRow h - 1) h
```

- `HeightSwitch.quartic_pos` · line 4356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quartic_pos {n : ℕ} {k : ℤ} (hk : 11 * (↑n + 2) ≤ 4 * ↑k ^ 2) : 0 < HeightSwitch.quartic n k
```

- `HeightSwitch.descending_tail` · line 4367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11 * (n + 2) ≤ 4 * (h + 2) ^ 2) :
  dyckHeightCount n (h + 1) ≤ dyckHeightCount n h
```

- `HeightSwitch.win_of_check` · line 4393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (hv : HeightSwitch.verify h = true) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.tail_agrees` · line 4404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (ht : 11 * (n + 2) ≤ 4 * (h + 2) ^ 2) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.first_segment` · line 4414 · verified · axioms `propext`

```lean
HeightSwitch.first_segment : HeightSwitch.segment 1 64 = true
```

- `HeightSwitch.second_segment` · line 4416 · verified · axioms `propext`

```lean
HeightSwitch.second_segment : HeightSwitch.segment 65 36 = true
```

- `HeightSwitch.verified_prefix` · line 4418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : HeightSwitch.verify h = true
```

- `HeightSwitch.prefix_comparison` · line 4423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) (hu : n ≤ 3855) :
  dyckHeightCount n h < dyckHeightCount n (h + 1) ↔ HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.prefix_formula` · line 4432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : n ≤ 3855) : 0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Bounds.S_pos` · line 4468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.S_pos : 0 < ↑HeightSwitch.Bounds.S
```

- `HeightSwitch.Bounds.Fits.whole` · line 4479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.whole (a : ℕ) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.whole a) ↑a
```

- `HeightSwitch.Bounds.Fits.add` · line 4500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.add {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a + b) (x + y)
```

- `HeightSwitch.Bounds.Fits.neg` · line 4505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.neg {a : HeightSwitch.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Bounds.Fits a x) :
  HeightSwitch.Bounds.Fits (-a) (-x)
```

- `HeightSwitch.Bounds.Fits.sub` · line 4510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.sub {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a - b) (x - y)
```

- `HeightSwitch.Bounds.down_le` · line 4512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.down_le (a b : ℤ) (hb : 0 < ↑b) : ↑(HeightSwitch.Bounds.down a b) * ↑b ≤ ↑a
```

- `HeightSwitch.Bounds.le_up` · line 4516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.le_up (a b : ℤ) (hb : 0 < ↑b) : ↑a ≤ ↑(HeightSwitch.Bounds.up a b) * ↑b
```

- `HeightSwitch.Bounds.Fits.div` · line 4523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.div {a : HeightSwitch.Bounds.Box} {x : ℝ} (ha : HeightSwitch.Bounds.Fits a x) (n : ℕ)
  (hn : 0 < n) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.shrink a n) (x / ↑n)
```

- `HeightSwitch.Bounds.mul_corners` · line 4532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.mul_corners {x y p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
  min (min (p * u) (p * v)) (min (q * u) (q * v)) ≤ x * y ∧ x * y ≤ max (max (p * u) (p * v)) (max (q * u) (q * v))
```

- `HeightSwitch.Bounds.Fits.mul` · line 4547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.Fits.mul {a b : HeightSwitch.Bounds.Box} {x y : ℝ} (ha : HeightSwitch.Bounds.Fits a x)
  (hb : HeightSwitch.Bounds.Fits b y) : HeightSwitch.Bounds.Fits (a * b) (x * y)
```

- `HeightSwitch.Bounds.compute_fits` · line 4593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.compute_fits {z b D T x e i j k : ℝ} {z' b' D' T' x' e' i' j' k' : HeightSwitch.Bounds.Box}
  (hz : HeightSwitch.Bounds.Fits z' z) (hb : HeightSwitch.Bounds.Fits b' b) (hD : HeightSwitch.Bounds.Fits D' D)
  (hT : HeightSwitch.Bounds.Fits T' T) (hx : HeightSwitch.Bounds.Fits x' x) (he : HeightSwitch.Bounds.Fits e' e)
  (hi : HeightSwitch.Bounds.Fits i' i) (hj : HeightSwitch.Bounds.Fits j' j) (hk : HeightSwitch.Bounds.Fits k' k) :
  have c := HeightSwitch.Bounds.compute HeightSwitch.Bounds.whole HeightSwitch.Bounds.shrink z' b' D' T' x' e' i' j' k';
  have t := HeightSwitch.Bounds.compute Nat.cast HeightSwitch.Bounds.fdiv z b D T x e i j k;
  HeightSwitch.Bounds.Fits c.1 t.1 ∧ HeightSwitch.Bounds.Fits c.2.1 t.2.1 ∧ HeightSwitch.Bounds.Fits c.2.2 t.2.2
```

- `HeightSwitch.Bounds.valid_three` · line 4681 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.valid_three :
  HeightSwitch.Bounds.valid 10 ∧ HeightSwitch.Bounds.valid 1000 ∧ HeightSwitch.Bounds.valid 27000
```

- `HeightSwitch.Bounds.bounds_three` · line 4684 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.bounds_three :
  -14 * HeightSwitch.Bounds.S ≤ 10 * (HeightSwitch.Bounds.headBox 10).lo ∧
    10 * (HeightSwitch.Bounds.headBox 10).hi ≤ -4 * HeightSwitch.Bounds.S ∧
      -12 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 1000).lo ∧
        (HeightSwitch.Bounds.headBox 1000).hi ≤ 12 * HeightSwitch.Bounds.S ∧
          -400 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 27000).lo ∧
            (HeightSwitch.Bounds.headBox 27000).hi ≤ 400 * HeightSwitch.Bounds.S
```

- `HeightSwitch.Bounds.scale_fits` · line 4689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.scale_fits {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  HeightSwitch.Bounds.Fits HeightSwitch.Bounds.scaleBox s
```

- `HeightSwitch.Bounds.x_fits` · line 4693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 3800) :
  HeightSwitch.Bounds.Fits HeightSwitch.Bounds.xBox x
```

- `HeightSwitch.Bounds.w_fits` · line 4697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h t : ℕ)
  (ht : |HeightSwitch.residual (K ^ 2) n h| ≤ ↑t / 10000) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n)
```

- `HeightSwitch.Bounds.rem_fits` · line 4710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.rem_fits {y : ℝ} (hy : |y| ≤ 3) : HeightSwitch.Bounds.Fits HeightSwitch.Bounds.remBox y
```

- `HeightSwitch.Bounds.err_fits` · line 4715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.err_fits (a : ℕ) {e : ℝ} (he : -(3 * ↑a ^ 2) ^ 4 / 20 - 1 ≤ e) (he' : e ≤ (3 * ↑a ^ 2) ^ 2) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e
```

- `HeightSwitch.Bounds.mult_fits` · line 4720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.mult_fits {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) {a : ℕ} (ha : 1 ≤ a)
  (ha' : a ≤ 4) : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.multBox a) (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s))
```

- `HeightSwitch.Bounds.valid.safe_at` · line 4739 · verified · axioms `propext`

```lean
HeightSwitch.Bounds.valid.safe_at {t : ℕ} (hv : HeightSwitch.Bounds.valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
  HeightSwitch.Bounds.safe t a r
```

- `HeightSwitch.Bounds.box_approx` · line 4759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Bounds.box_approx {a r : ℕ} {sb wb xb : HeightSwitch.Bounds.Box}
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r)) {s w x e : ℝ}
  (hs : HeightSwitch.Bounds.Fits sb s) (hw : HeightSwitch.Bounds.Fits wb w) (hx : HeightSwitch.Bounds.Fits xb x)
  (he : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e) :
  HeightSwitch.Bounds.ApproxBox (HeightSwitch.Bounds.boxes sb wb xb a r).2.2 (↑a ^ 2 * s) (↑a ^ 2 * w + ↑r ^ 2)
    (4 * (↑a ^ 2 * s) * ↑r ^ 2) (4 * (↑a ^ 2 * w) * ↑r ^ 2) x e
```

- `HeightSwitch.jet_bound` · line 4788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) : |Real.exp c| ≤ 3
```

- `HeightSwitch.exp_jet` · line 4799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.exp p = 1 + p + p ^ 2 / 2 + p ^ 3 * u / 6
```

- `HeightSwitch.cosh_jet` · line 4822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cosh_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.cosh p = 1 + p ^ 2 / 2 + p ^ 4 / 24 + p ^ 6 * u / 720
```

- `HeightSwitch.sinh_jet` · line 4856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sinh_jet (p : ℝ) (hp : |p| ≤ 1) : ∃ u, |u| ≤ 3 ∧ Real.sinh p = p + p ^ 3 / 6 + p ^ 5 * u / 120
```

- `HeightSwitch.expo_split` · line 4893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.expo_split (x e z b d c : ℝ) (hc : c ^ 2 = x * d) :
  have v := z + b * x;
  have A0 := -b - z * z / 6;
  have A1 := -(b * (v + z) + d) / 6 + v / 12 - v * (v * v + 3 * x * d) / 15 + x * e;
  have B1 := -v / 3 + x * (1 / 12 - (3 * (v * v) + x * d) / 15);
  HeightSwitch.expo x e (v + c) = -z + x * (A0 + x * A1) + c * (-1 + x * B1)
```

- `HeightSwitch.quart_split` · line 4903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quart_split (x z b D T c : ℝ) (hc : c ^ 2 = x * (D + x * T)) :
  have P := 4 * (z * z) - 12 * z + 3;
  have E0 := (8 * z - 12) * b + 4 * D + 14 * z - 6;
  have E1 := 4 * (b * b) + 4 * T + 14 * b + 9 / 4;
  HeightSwitch.quart x (z + b * x + c) = P + x * (E0 + x * E1) + c * (8 * z - 12 + x * (8 * b + 14))
```

- `HeightSwitch.mean_exp` · line 4912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.mean_exp (z y u V W : ℝ) :
  (Real.exp (-z + y + u) * (V + W) + Real.exp (-z + y + -u) * (V + -W)) / 2 =
    Real.exp (-z) * Real.exp y * (V * Real.cosh u + W * Real.sinh u)
```

- `HeightSwitch.cosh_expand` · line 4918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.cosh_expand (x d D T B B1 i c : ℝ) (hc : c ^ 2 = x * d) (hd : d = D + x * T) (hb : B = -1 + x * B1)
  (hi : Real.cosh (c * B) = 1 + (c * B) ^ 2 / 2 + (c * B) ^ 4 / 24 + (c * B) ^ 6 * i / 720) :
  Real.cosh (c * B) =
    1 + x * D / 2 +
      x ^ 2 * ((T + d * B1 * (B - 1)) / 2 + d * d * (B * B * (B * B)) / 24 * (1 + x * d * (B * B) * i / 30))
```

- `HeightSwitch.sinh_expand` · line 4927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sinh_expand (x d B j c : ℝ) (hc : c ^ 2 = x * d)
  (hj : Real.sinh (c * B) = c * B + (c * B) ^ 3 / 6 + (c * B) ^ 5 * j / 120) :
  Real.sinh (c * B) = c * B * (1 + x * (d * (B * B) / 6 * (1 + x * d * (B * B) * j / 20)))
```

- `HeightSwitch.exp_expand` · line 4934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exp_expand (x A A0 A1 k : ℝ) (ha : A = A0 + x * A1)
  (hk : Real.exp (x * A) = 1 + x * A + (x * A) ^ 2 / 2 + (x * A) ^ 3 * k / 6) :
  Real.exp (x * A) = 1 + x * A0 + x ^ 2 * (A1 + A * A / 2 * (1 + x * A * k / 3))
```

- `HeightSwitch.inside_expand` · line 4940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c ^ 2 = x * d) (hd : d = D + x * T)
  (hb : B = -1 + x * B1) (he : E = E0 + x * E1) (ho : O = O0 + x * O1) :
  have M := E0 + P * D / 2 - D * O0;
  have N := E1 + E * D / 2 + (P + x * E) * F - T * O0 + d * (B1 * O - O1 + B * O * G);
  (P + x * E) * (1 + x * D / 2 + x ^ 2 * F) + c * O * (c * B * (1 + x * G)) = P + x * (M + x * N)
```

- `HeightSwitch.outer_expand` · line 4949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.outer_expand (x A0 H P M N : ℝ) :
  (1 + x * A0 + x ^ 2 * H) * (P + x * (M + x * N)) =
    P + x * (M + A0 * P) + x ^ 2 * (N + A0 * (M + x * N) + H * (P + x * (M + x * N)))
```

- `HeightSwitch.localX_eq` · line 4955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.localX_eq (z x b D : ℝ) :
  have P := 4 * (z * z) - 12 * z + 3;
  have M := (8 * z - 12) * b + 4 * D + 14 * z - 6 + P * D / 2 - D * (8 * z - 12);
  Real.exp (-z) * (P + x * (M + (-b - z * z / 6) * P)) = HeightSwitch.localX z x b D
```

- `HeightSwitch.sample_pair` · line 4966 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sample_pair {bnd : HeightSwitch.Bounds.Box} {z b D T x e c : ℝ}
  (h : HeightSwitch.Bounds.ApproxBox bnd z b D T x e) (hc : c ^ 2 = x * (D + x * T)) :
  ∃ R,
    HeightSwitch.Bounds.Fits bnd R ∧
      (HeightSwitch.sample x e (z + b * x + c) + HeightSwitch.sample x e (z + b * x - c)) / 2 =
        HeightSwitch.localX z x b D + Real.exp (-z) * x ^ 2 * R
```

- `HeightSwitch.small_log` · line 5020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1 / 6) :
  Real.exp (-(2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / 5) - 2 * v ^ 7 / 5) ≤ (1 - v) / (1 + v)
```

- `HeightSwitch.seventh_tight` · line 5031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
  k ^ 8 / 20 / m ^ 7 + 2 * HeightSwitch.gap m k ^ 7 / 5 ≤ (k + 1) ^ 8 / 20 / m ^ 7
```

- `HeightSwitch.ratio_refined` · line 5039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_refined (n k : ℕ) (hk : 6 * ↑k ≤ HeightSwitch.width n) :
  Real.exp (-HeightSwitch.loss2 (HeightSwitch.width n) ↑k - ↑k ^ 8 / 20 / HeightSwitch.width n ^ 7) ≤
    HeightSwitch.ratio n k
```

- `HeightSwitch.ratio_pair` · line 5054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ HeightSwitch.width n) (hx : x = (HeightSwitch.width n)⁻¹)
  (hp : p = HeightSwitch.qarg (HeightSwitch.width n) ↑k) (hu : p ≤ U) (hu' : 36 * U ≤ HeightSwitch.width n) :
  Real.exp (HeightSwitch.expo x (-U ^ 4 / 20 - 1) p) ≤ HeightSwitch.ratio n k ∧
    HeightSwitch.ratio n k ≤ Real.exp (HeightSwitch.expo x (U ^ 2) p)
```

- `HeightSwitch.Sharp.toWindow` · line 5088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.toWindow {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : HeightSwitch.Window s m L
```

- `HeightSwitch.Sharp.smin` · line 5089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.smin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : HeightSwitch.sLo ≤ s
```

- `HeightSwitch.Sharp.smax` · line 5090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.smax {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : s ≤ HeightSwitch.sHi
```

- `HeightSwitch.Sharp.mmin` · line 5091 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.mmin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : 3800 ≤ m
```

- `HeightSwitch.Sharp.Lmin` · line 5092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.Lmin {s m L : ℝ} (self : HeightSwitch.Sharp s m L) : 103 ≤ L
```

- `HeightSwitch.Sharp.arg` · line 5094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.arg {s m L a r : ℝ} (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
  5 / 2 * a ^ 2 ≤ HeightSwitch.qarg m (a * L + r) ∧ HeightSwitch.qarg m (a * L + r) ≤ 3 * a ^ 2
```

- `HeightSwitch.quart_nonneg` · line 5118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ HeightSwitch.quart x p
```

- `HeightSwitch.ratio_weight` · line 5122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ HeightSwitch.width n) (hx : x = (HeightSwitch.width n)⁻¹)
  (hp : p = HeightSwitch.qarg (HeightSwitch.width n) ↑k) (hu : p ≤ U) (hu' : 36 * U ≤ HeightSwitch.width n) :
  (0 ≤ HeightSwitch.quart x p →
      HeightSwitch.sample x (-U ^ 4 / 20 - 1) p ≤ HeightSwitch.kernel n k ∧
        HeightSwitch.kernel n k ≤ HeightSwitch.sample x (U ^ 2) p) ∧
    (HeightSwitch.quart x p ≤ 0 →
      HeightSwitch.sample x (U ^ 2) p ≤ HeightSwitch.kernel n k ∧
        HeightSwitch.kernel n k ≤ HeightSwitch.sample x (-U ^ 4 / 20 - 1) p)
```

- `HeightSwitch.real_pair_sandwich` · line 5137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ} (h : HeightSwitch.Sharp s (HeightSwitch.width n) L)
  (hx : x = (HeightSwitch.width n)⁻¹) (ha : 1 ≤ a) (ha' : 36 * (3 * a ^ 2) ≤ HeightSwitch.width n) (hr : |r| ≤ a)
  (hr' : 2 ≤ a ∨ r = 0) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  have U := 3 * a ^ 2;
  have p := HeightSwitch.qarg (HeightSwitch.width n) ↑k;
  have q := HeightSwitch.qarg (HeightSwitch.width n) ↑l;
  have f := fun e => (HeightSwitch.sample x e p + HeightSwitch.sample x e q) / 2;
  have y := (HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2;
  f (-U ^ 4 / 20 - 1) ≤ y ∧ y ≤ f (U ^ 2) ∨ f (U ^ 2) ≤ y ∧ y ≤ f (-U ^ 4 / 20 - 1)
```

- `HeightSwitch.fit_sandwich` · line 5172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fit_sandwich {b : HeightSwitch.Bounds.Box} {u v y : ℝ} (hu : HeightSwitch.Bounds.Fits b u)
  (hv : HeightSwitch.Bounds.Fits b v) (h : u ≤ y ∧ y ≤ v) : HeightSwitch.Bounds.Fits b y
```

- `HeightSwitch.scaled_sample` · line 5179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : HeightSwitch.Bounds.Box} (h : HeightSwitch.Sharp s m L)
  (hs : HeightSwitch.Bounds.Fits sb s) (hw : HeightSwitch.Bounds.Fits wb (L ^ 2 - s * m))
  (hx : HeightSwitch.Bounds.Fits xb m⁻¹) (hmul : HeightSwitch.Bounds.Fits mb (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s)))
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r)) {e : ℝ}
  (he : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.errBox a) e) :
  HeightSwitch.Bounds.Fits (mb * (HeightSwitch.Bounds.boxes sb wb xb a r).2.2)
    (HeightSwitch.normalizeAt s m *
      ((HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (↑a * L + ↑r)) +
            HeightSwitch.sample m⁻¹ e (HeightSwitch.qarg m (↑a * L - ↑r))) /
          2 -
        HeightSwitch.localApprox s m L ↑a ↑r))
```

- `HeightSwitch.paired_box` · line 5216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : HeightSwitch.Bounds.Box}
  (h : HeightSwitch.Sharp s (HeightSwitch.width n) L) (hsc : HeightSwitch.Bounds.Fits sb s)
  (hw : HeightSwitch.Bounds.Fits wb (L ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits xb (HeightSwitch.width n)⁻¹)
  (hmul : HeightSwitch.Bounds.Fits mb (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s)))
  (hsa : HeightSwitch.Bounds.passes (HeightSwitch.Bounds.boxes sb wb xb a r))
  (ha : 36 * (3 * ↑a ^ 2) ≤ HeightSwitch.width n) (hr : r < a) (hk : ↑k = ↑a * L + ↑r) (hl : ↑l = ↑a * L - ↑r) :
  HeightSwitch.Bounds.Fits (mb * (HeightSwitch.Bounds.boxes sb wb xb a r).2.2)
    (HeightSwitch.normalizeAt s (HeightSwitch.width n) *
      ((HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 -
        HeightSwitch.localApprox s (HeightSwitch.width n) L ↑a ↑r))
```

- `HeightSwitch.piece_fits` · line 5248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.piece_fits {s : ℝ} {t n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hb : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hv : HeightSwitch.Bounds.valid t) (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.unitBox t (j + 1) r) (HeightSwitch.piece s n h j r)
```

- `HeightSwitch.measured_eq` · line 5266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_eq (s : ℝ) (n h j : ℕ) :
  HeightSwitch.measured s n h j = ∑ u ∈ range (j + 1), ∑ v ∈ range (j + 1), HeightSwitch.piece s n h j (u - v + (v - u))
```

- `HeightSwitch.head_fits` · line 5295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.head_fits {s : ℝ} {t n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hb : HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.wBox t) ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hv : HeightSwitch.Bounds.valid t) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Bounds.headBox t) (∑ j ∈ range 4, HeightSwitch.measured s n h j)
```

- `HeightSwitch.Sharp.weight` · line 5326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Sharp.weight {s m L a : ℝ} (h : HeightSwitch.Sharp s m L) :
  Real.exp (-(a ^ 2 * s)) ≤ HeightSwitch.sharpWeight a
```

- `HeightSwitch.sharp_kernel_window` · line 5335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_kernel_window {s m L a r : ℝ} {n k : ℕ} (hm : m = HeightSwitch.width n)
  (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) :
  |HeightSwitch.kernel n k -
        HeightSwitch.approx (a ^ 2 * s) m (HeightSwitch.drift s m L a r / m + HeightSwitch.tilt m L a r)| ≤
    5000 * HeightSwitch.radius a ^ 6 * HeightSwitch.sharpWeight a / m ^ 2
```

- `HeightSwitch.sharp_pair_estimate` · line 5349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_pair_estimate {s m L a r : ℝ} {n k l : ℕ} (hm : m = HeightSwitch.width n)
  (h : HeightSwitch.Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : ↑k = a * L + r) (hl : ↑l = a * L - r) :
  |(HeightSwitch.kernel n k + HeightSwitch.kernel n l) / 2 - HeightSwitch.localApprox s m L a r| ≤
    6000 * HeightSwitch.radius a ^ 6 * HeightSwitch.sharpWeight a / m ^ 2
```

- `HeightSwitch.sharp_block_estimate` · line 5370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_block_estimate {s : ℝ} {n h j : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.block n h j - HeightSwitch.model s (HeightSwitch.width n) (↑h + 2) (↑j + 1)| ≤
    HeightSwitch.sharpCost (↑j + 1) / HeightSwitch.width n ^ 2
```

- `HeightSwitch.sharpCost_eq` · line 5398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharpCost_eq (a : ℝ) : HeightSwitch.sharpCost a = 6000000000 * a ^ 14 * Real.exp (-(5 / 2 * a ^ 2))
```

- `HeightSwitch.sharp_tail` · line 5402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sharp_tail {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  HeightSwitch.sharpCost (↑j + 5) ≤ Real.exp (-s) / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.measured_tail` · line 5433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_tail {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2)) (j : ℕ) :
  |HeightSwitch.measured s n h (j + 4)| ≤ 1 / 1000 * (1 / 2) ^ j
```

- `HeightSwitch.measured_sum` · line 5450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) : HasSum (HeightSwitch.measured (K ^ 2) n h) (HeightSwitch.adjustment (K ^ 2) n h)
```

- `HeightSwitch.effective_tail` · line 5462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.adjustment (K ^ 2) n h - ∑ j ∈ range 4, HeightSwitch.measured (K ^ 2) n h j| ≤ 1 / 500
```

- `HeightSwitch.slope_term_bound` · line 5477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_term_bound {s a : ℝ} (hs : 8 / 3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
  |HeightSwitch.slopeTerm s a| ≤ 200 * (a ^ 10 * Real.exp (-(a ^ 2 * s)))
```

- `HeightSwitch.slope_scale_bound` · line 5495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.slope_scale_bound {s : ℝ} (hs : HeightSwitch.sLo ≤ s) (hs' : s ≤ HeightSwitch.sHi) :
  8 ≤ HeightSwitch.slopeScale s ∧ HeightSwitch.slopeScale s ≤ 9
```

- `HeightSwitch.fit_bounds` · line 5517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.fit_bounds {b : HeightSwitch.Bounds.Box} {v : ℝ} {l u p : ℤ} (h : HeightSwitch.Bounds.Fits b v)
  (hp : 0 < p) (hl : l * HeightSwitch.Bounds.S ≤ p * b.lo) (hu : p * b.hi ≤ u * HeightSwitch.Bounds.S) :
  ↑l ≤ ↑p * v ∧ ↑p * v ≤ ↑u
```

- `HeightSwitch.adjustment_bounds` · line 5531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 1 ≤ h)
  (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  (|HeightSwitch.residual (K ^ 2) n h| ≤ 1e-3 →
      -1.41 ≤ HeightSwitch.adjustment (K ^ 2) n h ∧ HeightSwitch.adjustment (K ^ 2) n h ≤ -0.39) ∧
    (|HeightSwitch.residual (K ^ 2) n h| ≤ 0.1 → |HeightSwitch.adjustment (K ^ 2) n h| ≤ 13) ∧
      (|HeightSwitch.residual (K ^ 2) n h| ≤ 2.7 → |HeightSwitch.adjustment (K ^ 2) n h| ≤ 401)
```

- `HeightSwitch.switch_estimates` · line 5560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hb : HeightSwitch.SwitchRow (K ^ 2) n h) :
  HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2) ∧ |HeightSwitch.residual (K ^ 2) n h| ≤ 2.7
```

- `HeightSwitch.sign_arithmetic` · line 5581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
  (h₁ : |R| ≤ 1e-3 → -1.41 ≤ V - C * (m * R) ∧ V - C * (m * R) ≤ -0.39) (h₂ : |R| ≤ 0.1 → |V - C * (m * R)| ≤ 13)
  (h₃ : |V - C * (m * R)| ≤ 401) : (m * R ≤ 4e-2 → V < 0) ∧ (0.18 ≤ m * R → 0 < V)
```

- `HeightSwitch.observed_sign` · line 5611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.observed_sign (s : ℝ) (n h : ℕ) :
  HeightSwitch.observed s n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.switch_signs` · line 5616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hn : h < n) (hb : HeightSwitch.SwitchRow (K ^ 2) n h) :
  (HeightSwitch.scaled (K ^ 2) n h ≤ 4e-2 → dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
    (0.18 ≤ HeightSwitch.scaled (K ^ 2) n h → dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.all_timely` · line 5627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 1 ≤ h) :
  have n := HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h;
  dyckHeightCount n h < dyckHeightCount n (h + 1)
```

- `HeightSwitch.extra_certificate` · line 5643 · verified · axioms `propext`

```lean
HeightSwitch.extra_certificate :
  HeightSwitch.Bounds.valid 54000 ∧
    -1100 * HeightSwitch.Bounds.S ≤ (HeightSwitch.Bounds.headBox 54000).lo ∧
      (HeightSwitch.Bounds.headBox 54000).hi ≤ 1100 * HeightSwitch.Bounds.S
```

- `HeightSwitch.two_before` · line 5646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ} (hh : 100 < h)
  (hn : h < n) (hb : n + 2 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h) :
  dyckHeightCount n (h + 1) ≤ dyckHeightCount n h
```

- `HeightSwitch.column_bounds` · line 5683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n h : ℕ) (hh : 1 ≤ h)
  (hn : h < n) :
  (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n →
      dyckHeightCount n h < dyckHeightCount n (h + 1)) ∧
    (n + 1 < HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h →
      dyckHeightCount n (h + 1) ≤ dyckHeightCount n h)
```

- `HeightSwitch.unimodal` · line 5699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
  (h₄ : dyckHeightCount n (i + 1) ≤ dyckHeightCount n i) : dyckHeightCount n (j + 1) ≤ dyckHeightCount n j
```

- `HeightSwitch.all_rows` · line 5709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hp : 1 ≤ n) :
  HeightSwitch.guess (K ^ 2) n ≤ ↑(modalHeight n) ∧ ↑(modalHeight n) ≤ HeightSwitch.guess (K ^ 2) (n + 1)
```

- `HeightSwitch.rational_repeat` · line 5738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.rational_repeat {s : ℝ} (hp : 0 < s) (hi : ¬Irrational s) (n h N : ℕ) :
  ∃ i j, N < i ∧ (↑j + 2) ^ 2 - s * ↑i = (↑h + 2) ^ 2 - s * ↑n
```

- `HeightSwitch.exact_residual` · line 5761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
  HeightSwitch.residual (K ^ 2) n h ≤ 0
```

- `HeightSwitch.forced_prediction` · line 5785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hf : HeightSwitch.Formula (K ^ 2) q r) (n : ℕ) (hn : 1 ≤ n) : ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.law_iff_switches` · line 5802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔ HeightSwitch.Switches (HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)))
```

- `HeightSwitch.before_boundary` · line 5815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  h < HeightSwitch.previous (K ^ 2) h ∧
    HeightSwitch.previous (K ^ 2) h + 1 = HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h
```

- `HeightSwitch.late_iff` · line 5824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  HeightSwitch.lateTest (K ^ 2) h ↔
    dyckHeightCount (HeightSwitch.previous (K ^ 2) h) (h + 1) ≤ dyckHeightCount (HeightSwitch.previous (K ^ 2) h) h
```

- `HeightSwitch.late_bounds` · line 5830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 100 < h) :
  (HeightSwitch.lateTest (K ^ 2) h → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h) ∧
    (0.18 ≤ HeightSwitch.grid (K ^ 2) h → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.law_iff_late` · line 5846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔ ∀ (h : ℕ), 100 < h → HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.effective_reduction` · line 5865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.effective_reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      100 < h →
        HeightSwitch.grid (K ^ 2) h < 0.18 → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h ∧ HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.of_grid_bound` · line 5877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hg : ∀ (h : ℕ), 100 < h → 0.18 ≤ HeightSwitch.grid (K ^ 2) h) : HeightSwitch.Law
```

- `HeightSwitch.Lattice.powers_ok` · line 5891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.powers_ok {x : HeightSwitch.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Bounds.Fits x v) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.powers x n) (v ^ n)
```

- `HeightSwitch.Lattice.series_ok` · line 5902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.series_ok {x : HeightSwitch.Bounds.Box} {v : ℝ} (hx : HeightSwitch.Bounds.Fits x v) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.seriesBox x n).1 (∑ k ∈ range n, v ^ k / ↑k.factorial) ∧
    HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.seriesBox x n).2 (v ^ n / ↑n.factorial)
```

- `HeightSwitch.Lattice.series_accuracy` · line 5919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
  HeightSwitch.Bounds.Fits { lo := -1, hi := 1 } (Real.exp v - ∑ k ∈ range 280, v ^ k / ↑k.factorial)
```

- `HeightSwitch.Lattice.ev_ok` · line 5934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.ev_ok {b : HeightSwitch.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Bounds.Fits b s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) : HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.evBox b) (Real.exp (-s))
```

- `HeightSwitch.Lattice.ev_power` · line 5959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.ev_power {b : HeightSwitch.Bounds.Box} {s : ℝ} (hb : HeightSwitch.Bounds.Fits b s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.powers (HeightSwitch.Lattice.evBox b) (a ^ 2))
    (Real.exp (-(↑a ^ 2 * s)))
```

- `HeightSwitch.Lattice.baseB_ok` · line 5964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.baseB_ok {x : HeightSwitch.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Bounds.Fits x s) (hs : 2 ≤ s)
  (hs' : s ≤ 3) (a : ℕ) : HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.baseB x a) (HeightSwitch.baseTerm s ↑a)
```

- `HeightSwitch.Lattice.testB_ok` · line 5974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.testB_ok {x y : HeightSwitch.Bounds.Box} {s q : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hy : HeightSwitch.Bounds.Fits y q) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.testB x y a) (HeightSwitch.correctionTest s q ↑a)
```

- `HeightSwitch.Lattice.first_ok` · line 5998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.first_ok {f : ℕ → HeightSwitch.Bounds.Box} {g : ℝ → ℝ}
  (hf : ∀ (a : ℕ), HeightSwitch.Bounds.Fits (f a) (g ↑a)) (n : ℕ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes f n) (∑ j ∈ range n, g (↑j + 1))
```

- `HeightSwitch.Lattice.sign_cert` · line 6014 · verified · axioms `propext`

```lean
HeightSwitch.Lattice.sign_cert :
  (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB HeightSwitch.Lattice.leftS) 20).hi < -10 ^ 15 ∧
    10 ^ 15 < (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB HeightSwitch.Lattice.rightS) 20).lo ∧
      10 ^ 15 <
          (HeightSwitch.Lattice.firstBoxes
              (HeightSwitch.Lattice.testB HeightSwitch.Lattice.betweenS HeightSwitch.Lattice.leftQ) 20).lo ∧
        (HeightSwitch.Lattice.firstBoxes
              (HeightSwitch.Lattice.testB HeightSwitch.Lattice.betweenS HeightSwitch.Lattice.rightQ) 20).hi <
          -10 ^ 15
```

- `HeightSwitch.Lattice.far_terms` · line 6020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.far_terms {s : ℝ} (hs : 8 / 3 ≤ s) (j : ℕ) :
  1000 * ((↑j + 21) ^ 10 * Real.exp (-((↑j + 21) ^ 2 * s))) ≤ 1 / ↑HeightSwitch.Bounds.S * (1 / 2) ^ j
```

- `HeightSwitch.Lattice.far_fit` · line 6051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.far_fit {s v : ℝ} (hs : 8 / 3 ≤ s) (f : ℝ → ℝ) (g : ℕ → HeightSwitch.Bounds.Box)
  (hf : HasSum (fun j => f (↑j + 1)) v) (hb : ∀ (a : ℝ), 21 ≤ a → |f a| ≤ 1000 * (a ^ 10 * Real.exp (-(a ^ 2 * s))))
  (hg : ∀ (a : ℕ), HeightSwitch.Bounds.Fits (g a) (f ↑a)) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes g 20 + { lo := -2, hi := 2 }) v
```

- `HeightSwitch.Lattice.base_eval` · line 6083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.base_eval {x : HeightSwitch.Bounds.Box} {s : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.baseB x) 20 + { lo := -2, hi := 2 })
    (-deriv heightDensity √s)
```

- `HeightSwitch.Lattice.test_eval` · line 6105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.test_eval {x y : HeightSwitch.Bounds.Box} {s q : ℝ} (hx : HeightSwitch.Bounds.Fits x s)
  (hy : HeightSwitch.Bounds.Fits y q) (hs : 8 / 3 ≤ s) (hs' : s ≤ 11 / 4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Lattice.firstBoxes (HeightSwitch.Lattice.testB x y) 20 + { lo := -2, hi := 2 })
    (-HeightSwitch.curvature s * (HeightSwitch.shiftQ s - q))
```

- `HeightSwitch.Lattice.neg_of_cert` · line 6119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.neg_of_cert {x : HeightSwitch.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : x.hi < -10 ^ 15) : s < 0
```

- `HeightSwitch.Lattice.pos_of_cert` · line 6126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.pos_of_cert {x : HeightSwitch.Bounds.Box} {s : ℝ}
  (h : HeightSwitch.Bounds.Fits (x + { lo := -2, hi := 2 }) s) (hu : 10 ^ 15 < x.lo) : 0 < s
```

- `HeightSwitch.Lattice.val_ok` · line 6135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_ok (b : HeightSwitch.Bounds.Box) (hb : b.lo = b.hi) :
  HeightSwitch.Bounds.Fits b (HeightSwitch.Lattice.val b.lo)
```

- `HeightSwitch.Lattice.val_s` · line 6139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_s {z : ℤ} (h : 8 * HeightSwitch.Bounds.S ≤ 3 * z ∧ 4 * z ≤ 11 * HeightSwitch.Bounds.S) :
  8 / 3 ≤ HeightSwitch.Lattice.val z ∧ HeightSwitch.Lattice.val z ≤ 11 / 4
```

- `HeightSwitch.Lattice.val_q` · line 6146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.val_q {z : ℤ} (h : 3 * HeightSwitch.Bounds.S ≤ z ∧ z ≤ 4 * HeightSwitch.Bounds.S) :
  3 ≤ HeightSwitch.Lattice.val z ∧ HeightSwitch.Lattice.val z ≤ 4
```

- `HeightSwitch.Lattice.fine_bounds` · line 6151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS (K ^ 2) ∧
    HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi }
      (HeightSwitch.shiftQ (K ^ 2))
```

- `HeightSwitch.Lattice.clearRun_spec` · line 6248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : HeightSwitch.Lattice.clearRun A B M v d j = true)
  (u : ℤ) (hl : d ≤ u) (hu : u < d + ↑j) : HeightSwitch.Lattice.clearAt A B M v u = true
```

- `HeightSwitch.Lattice.excluded` · line 6258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B ^ 2 < M)
  (hv : v * ↑p % ↑M = 1 % ↑M) (he : HeightSwitch.Lattice.clearAt A B M v (↑p * ↑L ^ 2 - ↑M * ↑n) = true) : False
```

- `HeightSwitch.Lattice.band_impossible` · line 6283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
  (ht : HeightSwitch.Lattice.band A B p M v = true)
  (h₁ : HeightSwitch.Lattice.lower p M B ≤ (↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Bounds.S)
  (h₂ :
    2 * ↑A ^ 2 * ((↑p * ↑L ^ 2 - ↑M * ↑n) * HeightSwitch.Bounds.S) ≤
      2 * ↑A ^ 2 * HeightSwitch.Lattice.upper p M B + ↑p * HeightSwitch.Bounds.S) :
  False
```

- `HeightSwitch.Lattice.mul_interval` · line 6306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
  min a 0 * N ≤ x * y ∧ x * y ≤ max b 0 * N
```

- `HeightSwitch.Lattice.threat_impossible` · line 6314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.threat_impossible {s q : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hq : HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi } q)
  {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B) (ht : HeightSwitch.Lattice.band A B p M v = true)
  (he : HeightSwitch.Lattice.Threat s q L) : False
```

- `HeightSwitch.Lattice.scan_safe` · line 6339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.scan_safe {s q : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hq : HeightSwitch.Bounds.Fits { lo := HeightSwitch.Lattice.leftQ.lo, hi := HeightSwitch.Lattice.rightQ.hi } q)
  (c : HeightSwitch.Lattice.Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L)
  (hr : L < HeightSwitch.Lattice.scan c A fuel) : ¬HeightSwitch.Lattice.Threat s q L
```

- `HeightSwitch.Lattice.threat_of_small` · line 6355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ)
  (hh : 100 < h) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  HeightSwitch.Lattice.Threat (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) (h + 2)
```

- `HeightSwitch.Lattice.grid_prefix` · line 6377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (h : ℕ) (hh : 100 < h)
  (hu : h + 2 < HeightSwitch.Lattice.limit) : 0.18 ≤ HeightSwitch.grid (K ^ 2) h
```

- `HeightSwitch.Lattice.known_prefix` · line 6385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ} (hh : 1 ≤ h)
  (hu : h + 2 < HeightSwitch.Lattice.limit) {n : ℕ} (hn : h < n)
  (hwin : dyckHeightCount n h < dyckHeightCount n (h + 1)) :
  HeightSwitch.boundary (K ^ 2) (HeightSwitch.shiftQ (K ^ 2)) h ≤ n
```

- `HeightSwitch.Lattice.long_prefix` · line 6397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : K ^ 2 * ↑(n + 1) + HeightSwitch.shiftQ (K ^ 2) < ↑HeightSwitch.Lattice.limit ^ 2) :
  ↑(modalHeight n) = HeightSwitch.guess (K ^ 2) n
```

- `HeightSwitch.Lattice.covered` · line 6430 · verified · axioms `propext`

```lean
HeightSwitch.Lattice.covered : 18 * 10 ^ 99 < HeightSwitch.Lattice.limit
```

- `HeightSwitch.Lattice.certified_200` · line 6432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) (hn : 1 ≤ n)
  (hu : n ≤ 10 ^ 200) :
  0 ≤ K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2) ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + HeightSwitch.shiftQ (K ^ 2)) - 1⌋
```

- `HeightSwitch.Lattice.unbounded_test` · line 6448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Lattice.unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.grid (K ^ 2) h < 0.18 → 39e-3 ≤ HeightSwitch.grid (K ^ 2) h ∧ HeightSwitch.lateTest (K ^ 2) h
```

- `HeightSwitch.Threshold.tail13` · line 6501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.tail13 {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
  HeightSwitch.sharpCost (↑j + 14) ≤ Real.exp (-s) / (2 * 10 ^ 180) * (1 / 2) ^ j
```

- `HeightSwitch.Threshold.measured13` · line 6532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.measured13 {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (j : ℕ) : |HeightSwitch.measured s n h (j + 13)| ≤ 1 / (2 * 10 ^ 180) * (1 / 2) ^ j
```

- `HeightSwitch.Threshold.effective13` · line 6545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n h : ℕ}
  (hh : 1 ≤ h) (hn : h < n) (hw : HeightSwitch.Sharp (K ^ 2) (HeightSwitch.width n) (↑h + 2)) :
  |HeightSwitch.adjustment (K ^ 2) n h - ∑ j ∈ range 13, HeightSwitch.measured (K ^ 2) n h j| ≤ 1 / 10 ^ 180
```

- `HeightSwitch.Threshold.audit_ok` · line 6560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.audit_ok (a b : ℕ) (h : HeightSwitch.Threshold.audit a b = true) (r : ℕ) (hr : r < b) :
  HeightSwitch.Bounds.passes
    (HeightSwitch.Bounds.boxes HeightSwitch.Lattice.betweenS HeightSwitch.Threshold.narrowW HeightSwitch.Threshold.tinyX
      a r)
```

- `HeightSwitch.Threshold.tested_ok` · line 6570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.tested_ok (n : ℕ) (h : HeightSwitch.Threshold.tested n = true) (j r : ℕ) (hj : j < n)
  (hr : r ≤ j) :
  HeightSwitch.Bounds.passes
    (HeightSwitch.Bounds.boxes HeightSwitch.Lattice.betweenS HeightSwitch.Threshold.narrowW HeightSwitch.Threshold.tinyX
      (j + 1) r)
```

- `HeightSwitch.Threshold.sumB_ok` · line 6580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sumB_ok {f : ℕ → HeightSwitch.Bounds.Box} {g : ℕ → ℝ} (n : ℕ)
  (h : ∀ j < n, HeightSwitch.Bounds.Fits (f j) (g j)) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.sumB f n) (∑ j ∈ range n, g j)
```

- `HeightSwitch.Threshold.fine_power` · line 6588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.fine_power {s : ℝ} (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s) (hl : 2 ≤ s)
  (hu : s ≤ 3) {a : ℕ} (ha : 1 ≤ a) :
  HeightSwitch.Bounds.Fits
    (HeightSwitch.Lattice.powers (HeightSwitch.Lattice.evBox HeightSwitch.Lattice.betweenS) (a ^ 2 - 1))
    (Real.exp (-(↑a ^ 2 * s)) / Real.exp (-s))
```

- `HeightSwitch.Threshold.precise_piece` · line 6596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.precise_piece {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hb : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹)
  (hm : 10 ^ 199 ≤ HeightSwitch.width n) (hv : HeightSwitch.Threshold.tested 13 = true) (j r : ℕ) (hj : j < 13)
  (hr : r ≤ j) : HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.fineUnit (j + 1) r) (HeightSwitch.piece s n h j r)
```

- `HeightSwitch.Threshold.double_eq` · line 6614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.double_eq (f : ℕ → ℝ) (n : ℕ) :
  ∑ u ∈ range n, ∑ v ∈ range n, f (u - v + (v - u)) = ∑ u ∈ range n, (f 0 + 2 * ∑ v ∈ range u, f (v + 1))
```

- `HeightSwitch.Threshold.total_fit` · line 6631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.total_fit {s : ℝ} {n h : ℕ} (hw : HeightSwitch.Sharp s (HeightSwitch.width n) (↑h + 2))
  (hs : HeightSwitch.Bounds.Fits HeightSwitch.Lattice.betweenS s)
  (hb : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - s * HeightSwitch.width n))
  (hx : HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹)
  (hm : 10 ^ 199 ≤ HeightSwitch.width n) (hv : HeightSwitch.Threshold.tested 13 = true) :
  HeightSwitch.Bounds.Fits HeightSwitch.Threshold.total (∑ j ∈ range 13, HeightSwitch.measured s n h j)
```

- `HeightSwitch.Threshold.slope_fit` · line 6647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Bounds.Fits HeightSwitch.Threshold.slopeBox (-HeightSwitch.curvature (K ^ 2))
```

- `HeightSwitch.Threshold.close_input` · line 6657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) :
  have n := HeightSwitch.previous (K ^ 2) h;
  10 ^ 199 ≤ HeightSwitch.width n ∧
    HeightSwitch.Bounds.Fits HeightSwitch.Threshold.tinyX (HeightSwitch.width n)⁻¹ ∧
      HeightSwitch.Bounds.Fits HeightSwitch.Threshold.narrowW ((↑h + 2) ^ 2 - K ^ 2 * HeightSwitch.width n) ∧
        HeightSwitch.scaled (K ^ 2) n h ≤ HeightSwitch.grid (K ^ 2) h + 1 / 10 ^ 190
```

- `HeightSwitch.Threshold.cutoff_fit` · line 6705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.cutoff_fit (i : ℤ) :
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.edge i) (HeightSwitch.Threshold.cutoff i)
```

- `HeightSwitch.Threshold.threshold_fit` · line 6709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) (hv : HeightSwitch.Threshold.tested 13 = true)
  (i : ℤ) :
  have n := HeightSwitch.previous (K ^ 2) h;
  HeightSwitch.Bounds.Fits (HeightSwitch.Threshold.thresholdBox i)
    (-HeightSwitch.curvature (K ^ 2) * HeightSwitch.Threshold.cutoff i +
      Real.exp (-K ^ 2) * HeightSwitch.adjustment (K ^ 2) n h)
```

- `HeightSwitch.Threshold.sign_cut` · line 6733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.18) (hc : HeightSwitch.Threshold.Certificate) :
  have n := HeightSwitch.previous (K ^ 2) h;
  (HeightSwitch.scaled (K ^ 2) n h ≤ HeightSwitch.Threshold.cutoff (-1) → HeightSwitch.observed (K ^ 2) n h < 0) ∧
    (HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.scaled (K ^ 2) n h → 0 < HeightSwitch.observed (K ^ 2) n h)
```

- `HeightSwitch.Threshold.edge_bounds` · line 6761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.edge_bounds :
  HeightSwitch.Threshold.cutoff 2 < 0.18 ∧
    HeightSwitch.Threshold.cutoff (-2) + 1 / 10 ^ 190 ≤ HeightSwitch.Threshold.cutoff (-1) ∧
      0.10471295192345 < HeightSwitch.Threshold.cutoff (-2) ∧ HeightSwitch.Threshold.cutoff 2 < 0.10471295192346
```

- `HeightSwitch.Threshold.sharp_late` · line 6766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hc : HeightSwitch.Threshold.Certificate) :
  (HeightSwitch.lateTest (K ^ 2) h → HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h) ∧
    (HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K ^ 2) h → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.with_cutoff` · line 6782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hc : HeightSwitch.Threshold.Certificate) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.width_cutoff` · line 6799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.width_cutoff :
  HeightSwitch.Threshold.cutoff 2 - HeightSwitch.Threshold.cutoff (-2) = 4 / 10 ^ 160
```

- `HeightSwitch.Threshold.tight_cert` · line 6805 · verified · axioms `propext`

```lean
HeightSwitch.Threshold.tight_cert :
  HeightSwitch.Threshold.tested 13 = true ∧
    (HeightSwitch.Threshold.thresholdBox (-1)).hi < 0 ∧ 0 < (HeightSwitch.Threshold.thresholdBox 2).lo
```

- `HeightSwitch.Threshold.exact_test` · line 6808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (h : ℕ),
      18 * 10 ^ 99 < h + 2 →
        HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
          (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Threshold.sufficient_gap` · line 6813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Threshold.sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (hg : ∀ (h : ℕ), 18 * 10 ^ 99 < h + 2 → HeightSwitch.Threshold.cutoff 2 ≤ HeightSwitch.grid (K ^ 2) h) :
  HeightSwitch.Law
```

- `HeightSwitch.Isolation.residual_small` · line 6830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i h : ℕ}
  (hl : i ≤ h) (he : HeightSwitch.Isolation.possible (K ^ 2) h) :
  0 ≤ HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ∧
    HeightSwitch.residual (K ^ 2) (HeightSwitch.previous (K ^ 2) h) h ≤ 1 / (↑i + 2) ^ 2
```

- `HeightSwitch.Isolation.triangle` · line 6853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {i j k D : ℕ}
  (hij : i < j) (hjk : j < k) (hd : k - i ≤ D) (hi : HeightSwitch.Isolation.possible (K ^ 2) i)
  (hj : HeightSwitch.Isolation.possible (K ^ 2) j) (hk' : HeightSwitch.Isolation.possible (K ^ 2) k) :
  ∃ u, 1 ≤ u ∧ u ≤ D ^ 3 ∧ ∃ v, |↑u - K ^ 2 * ↑v| ≤ ↑D * (1 / (↑i + 2) ^ 2)
```

- `HeightSwitch.Isolation.rational_cert` · line 6897 · verified · axioms `propext`

```lean
HeightSwitch.Isolation.rational_cert :
  10 ^ 147 < HeightSwitch.Isolation.P ∧
    HeightSwitch.Isolation.Q ≤ 2 * 10 ^ 149 ∧
      HeightSwitch.Isolation.P.Coprime HeightSwitch.Isolation.Q ∧
        -HeightSwitch.Bounds.S ≤
            10 ^ 149 *
              (↑HeightSwitch.Isolation.Q * HeightSwitch.Lattice.betweenS.lo -
                ↑HeightSwitch.Isolation.P * HeightSwitch.Bounds.S) ∧
          10 ^ 149 *
              (↑HeightSwitch.Isolation.Q * HeightSwitch.Lattice.betweenS.hi -
                ↑HeightSwitch.Isolation.P * HeightSwitch.Bounds.S) ≤
            HeightSwitch.Bounds.S
```

- `HeightSwitch.Isolation.rational_est` · line 6901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  |↑HeightSwitch.Isolation.Q * K ^ 2 - ↑HeightSwitch.Isolation.P| ≤ 1 / 10 ^ 149
```

- `HeightSwitch.Isolation.separated` · line 6915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Isolation.Separation (K ^ 2) (10 ^ 49) (1 / 10 ^ 150)
```

- `HeightSwitch.Isolation.isolated` · line 6947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Isolation.Sparse (K ^ 2) 0 (10 ^ 49)
```

- `HeightSwitch.Isolation.irr_sep` · line 6958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
  ∃ δ, 0 < δ ∧ HeightSwitch.Isolation.Separation s D δ
```

- `HeightSwitch.Isolation.sparse_all` · line 6984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (D : ℕ) :
  ∃ N, HeightSwitch.Isolation.Sparse (K ^ 2) N D
```

- `HeightSwitch.Isolation.miss_position` · line 7002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {n : ℕ}
  (hn : 1 ≤ n) (he : ↑(modalHeight n) ≠ HeightSwitch.guess (K ^ 2) n) :
  have h := modalHeight n - 1;
  HeightSwitch.Isolation.possible (K ^ 2) h ∧ n = HeightSwitch.previous (K ^ 2) h
```

- `HeightSwitch.Isolation.sort_three` · line 7041 · verified · axioms none

```lean
HeightSwitch.Isolation.sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c) (hab : a ≠ b)
  (hac : a ≠ c) (hbc : b ≠ c) : ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k
```

- `HeightSwitch.Isolation.sparse_card` · line 7056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_card {s : ℝ} {N D : ℕ} (h : HeightSwitch.Isolation.Sparse s N D) (hd : 0 < D)
  (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ HeightSwitch.Isolation.possible s i) : #T ≤ 2 * (H / D + 1)
```

- `HeightSwitch.Isolation.sparse_misses` · line 7075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {B D : ℕ}
  (hb : HeightSwitch.Isolation.Sparse (K ^ 2) B D) (hd : 0 < D) (N : ℕ) :
  HeightSwitch.misses (K ^ 2) N ≤ 1 + B + 2 * ((HeightSwitch.guess (K ^ 2) N).toNat / D + 1)
```

- `HeightSwitch.Isolation.sparse_estimate` · line 7112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {B D : ℕ}
  (hb : HeightSwitch.Isolation.Sparse (K ^ 2) B D) (hd : 0 < D) (N : ℕ) (hn : 1 ≤ N) :
  ↑(HeightSwitch.misses (K ^ 2) N) * ↑D ≤ (↑B + 3) * ↑D + 6 * √↑N
```

- `HeightSwitch.Isolation.uniform_exceptions` · line 7138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (N : ℕ)
  (hn : 1 ≤ N) : ↑(HeightSwitch.misses (K ^ 2) N) ≤ 3 + 6 * √↑N / 10 ^ 49
```

- `HeightSwitch.Isolation.negligible` · line 7144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Isolation.negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  Filter.Tendsto (fun N => ↑(HeightSwitch.misses (K ^ 2) N) / √↑N) Filter.atTop (nhds 0)
```

- `HeightSwitch.Records.record_exists` · line 7177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
  ∃ m, HeightSwitch.Records.Record α m ∧ m ≤ N ∧ HeightSwitch.Records.err α m ≤ 1 / (↑N + 1)
```

- `HeightSwitch.Records.class_forced` · line 7199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X) (hm : m ≤ 3 * X)
  (he : HeightSwitch.Records.err α m ≤ 1 / (3 * ↑X + 1)) (hr : 0 < ↑X * α - ↑n - β)
  (hg : ↑X * (↑X * α - ↑n - β) < 0.11) : HeightSwitch.Records.num α m * ↑X - ↑m * ↑n = ⌊↑m * β + 2 / 3⌋
```

- `HeightSwitch.Records.record_coprime` · line 7222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_coprime {α : ℝ} {m : ℕ} (h : HeightSwitch.Records.Record α m) :
  m.Coprime (HeightSwitch.Records.num α m).natAbs
```

- `HeightSwitch.Records.unique_class` · line 7240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.unique_class {s : ℝ} {m : ℕ} (h : HeightSwitch.Records.Record (1 / s) m) {X Y : ℤ}
  (hx : HeightSwitch.Records.num (1 / s) m * X ≡ HeightSwitch.Records.classValue s m [ZMOD ↑m])
  (hy : HeightSwitch.Records.num (1 / s) m * Y ≡ HeightSwitch.Records.classValue s m [ZMOD ↑m]) : X ≡ Y [ZMOD ↑m]
```

- `HeightSwitch.Records.check_star` · line 7251 · verified · axioms `propext`

```lean
HeightSwitch.Records.check_star :
  HeightSwitch.Records.mStar.Coprime HeightSwitch.Records.aStar ∧
    10 ^ 198 < HeightSwitch.Records.mStar ∧
      HeightSwitch.Records.mStar ≤ 10 ^ 199 ∧
        -HeightSwitch.Bounds.S ≤
            10 ^ 200 *
              (↑HeightSwitch.Records.aStar * HeightSwitch.Lattice.betweenS.lo -
                ↑HeightSwitch.Records.mStar * HeightSwitch.Bounds.S) ∧
          10 ^ 200 *
              (↑HeightSwitch.Records.aStar * HeightSwitch.Lattice.betweenS.hi -
                ↑HeightSwitch.Records.mStar * HeightSwitch.Bounds.S) ≤
            HeightSwitch.Bounds.S
```

- `HeightSwitch.Records.star_est` · line 7255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  |↑HeightSwitch.Records.aStar * K ^ 2 - ↑HeightSwitch.Records.mStar| ≤ 1 / 10 ^ 200
```

- `HeightSwitch.Records.record_large` · line 7269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {m : ℕ}
  (h : HeightSwitch.Records.Record (1 / K ^ 2) m) (he : HeightSwitch.Records.err (1 / K ^ 2) m ≤ 1 / 10 ^ 200) :
  10 ^ 198 < m
```

- `HeightSwitch.Records.candidate_exists` · line 7299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) {h : ℕ}
  (hh : 18 * 10 ^ 99 < h + 2) (hg : HeightSwitch.grid (K ^ 2) h < 0.11) :
  ∃ m, 10 ^ 198 < m ∧ HeightSwitch.Records.Record (1 / K ^ 2) m ∧ HeightSwitch.Records.Candidate (K ^ 2) m ((h + 2) ^ 2)
```

- `HeightSwitch.Records.record_criterion` · line 7333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (h : ℕ),
            18 * 10 ^ 99 < h + 2 →
              HeightSwitch.Records.Candidate (K ^ 2) m ((h + 2) ^ 2) →
                HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
                  (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Records.record_opposite` · line 7351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_opposite {α : ℝ} {m n : ℕ} (hm : HeightSwitch.Records.Record α m)
  (hn : HeightSwitch.Records.Record α n) (h : m < n) (hh : n < 2 * m) :
  HeightSwitch.Records.deviationAt α m * HeightSwitch.Records.deviationAt α n < 0
```

- `HeightSwitch.Records.records_double` · line 7378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.records_double {α : ℝ} {i j k : ℕ} (hi : HeightSwitch.Records.Record α i)
  (hj : HeightSwitch.Records.Record α j) (hk : HeightSwitch.Records.Record α k) (hij : i < j) (hjk : j < k) : 2 * i ≤ k
```

- `HeightSwitch.Records.determinant_ne` · line 7388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.determinant_ne {α : ℝ} {m n : ℕ} (hm : HeightSwitch.Records.Record α m)
  (hn : HeightSwitch.Records.Record α n) (h : m < n) :
  ↑m * HeightSwitch.Records.num α n - ↑n * HeightSwitch.Records.num α m ≠ 0
```

- `HeightSwitch.Records.candidate_span` · line 7406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_span {s : ℝ} {m n X : ℕ} (hm : HeightSwitch.Records.Record (1 / s) m)
  (hn : HeightSwitch.Records.Record (1 / s) n) (h : m < n) (hc : HeightSwitch.Records.Candidate s m X) :
  3 * X + 1 < m + n
```

- `HeightSwitch.Records.candidate_unique` · line 7427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : HeightSwitch.Records.Record (1 / s) m)
  (hn : HeightSwitch.Records.Record (1 / s) n) (h : m < n) (hd : n ≤ 3 * m) (hx : HeightSwitch.Records.Candidate s m X)
  (hy : HeightSwitch.Records.Candidate s m Y) : X = Y
```

- `HeightSwitch.Records.later_record` · line 7443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : HeightSwitch.Records.Record α m) :
  ∃ n, HeightSwitch.Records.Record α n ∧ m < n
```

- `HeightSwitch.Records.finite_step` · line 7462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m : ℕ)
  (hr : HeightSwitch.Records.Record (1 / K ^ 2) m) : {h | HeightSwitch.Records.Required (K ^ 2) m h}.Finite
```

- `HeightSwitch.Records.sparse_criterion` · line 7477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.sparse_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (h : ℕ),
            HeightSwitch.Records.Required (K ^ 2) m h →
              HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
                (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

- `HeightSwitch.Records.rootClass_spec` · line 7494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.rootClass_spec {s : ℝ} {m : ℕ} (hr : HeightSwitch.Records.Record (1 / s) m) :
  HeightSwitch.Records.rootClass s m < m ∧
    HeightSwitch.Records.num (1 / s) m * ↑(HeightSwitch.Records.rootClass s m) ≡
      HeightSwitch.Records.classValue s m [ZMOD ↑m]
```

- `HeightSwitch.Records.candidate_mod` · line 7519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_mod {s : ℝ} {m X : ℕ} (hr : HeightSwitch.Records.Record (1 / s) m)
  (hc : HeightSwitch.Records.Candidate s m X) : X % m = HeightSwitch.Records.rootClass s m
```

- `HeightSwitch.Records.candidate_index` · line 7530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.candidate_index {s : ℝ} {m h : ℕ} (hr : HeightSwitch.Records.Record (1 / s) m)
  (hc : HeightSwitch.Records.Candidate s m ((h + 2) ^ 2)) :
  ∃ j,
    HeightSwitch.Records.indexSquare s m j = (h + 2) ^ 2 ∧
      ∀ (n : ℕ), HeightSwitch.Records.Record (1 / s) n → m < n → 3 * m * j < m + n
```

- `HeightSwitch.Records.final_criterion` · line 7551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.final_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (m : ℕ),
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (j : ℕ),
            (∀ (n : ℕ), HeightSwitch.Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) →
              HeightSwitch.Records.Check (K ^ 2) m j
```

- `HeightSwitch.Records.by_records` · line 7566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.by_records
  (H :
    ∀ (K : ℝ),
      0 < K →
        IsMaxOn heightDensity (Set.Ioi 0) K →
          ∀ (m : ℕ),
            10 ^ 198 < m →
              HeightSwitch.Records.Record (1 / K ^ 2) m →
                ∀ (j : ℕ),
                  (∀ (n : ℕ), HeightSwitch.Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) →
                    HeightSwitch.Records.Check (K ^ 2) m j) :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.Records.first_best` · line 7582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.first_best {x : ℝ} {p : ℤ} (h : HeightSwitch.Records.Best x 1 p) : ∃ n, ↑p / ↑1 = x.convergent n
```

- `HeightSwitch.Records.best_step` · line 7597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : HeightSwitch.Records.Best x m p) :
  ∃ r, 0 < r ∧ r < m ∧ ↑r = p - ↑m * ⌊x⌋ ∧ HeightSwitch.Records.Best (Int.fract x)⁻¹ r ↑m
```

- `HeightSwitch.Records.best_convergent` · line 7663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : HeightSwitch.Records.Best x m p) :
  ∃ n, ↑p / ↑m = x.convergent n
```

- `HeightSwitch.Records.record_convergent` · line 7680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : HeightSwitch.Records.Record x m) :
  ∃ n, (x.convergent n).den = m
```

- `HeightSwitch.Records.convergent_criterion` · line 7693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  HeightSwitch.Law ↔
    ∀ (t : ℕ),
      have m := ((1 / K ^ 2).convergent t).den;
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (j : ℕ),
            (∀ (n : ℕ), HeightSwitch.Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) →
              HeightSwitch.Records.Check (K ^ 2) m j
```

- `HeightSwitch.Records.sufficient_nonsquare` · line 7704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.Records.sufficient_nonsquare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
  (H :
    ∀ (t : ℕ),
      have m := ((1 / K ^ 2).convergent t).den;
      10 ^ 198 < m →
        HeightSwitch.Records.Record (1 / K ^ 2) m →
          ∀ (j : ℕ),
            (∀ (n : ℕ), HeightSwitch.Records.Record (1 / K ^ 2) n → m < n → 3 * m * j < m + n) →
              HeightSwitch.Records.Candidate (K ^ 2) m (HeightSwitch.Records.indexSquare (K ^ 2) m j) →
                ¬IsSquare (HeightSwitch.Records.indexSquare (K ^ 2) m j)) :
  HeightSwitch.Law
```

- `HeightSwitch.empirical_shift_fails` · line 7725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.empirical_shift_fails {K r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  ¬HeightSwitch.Formula (K ^ 2) 3.6 r
```

- `HeightSwitch.empirical_example` · line 7751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
  modalHeight 277257 = 860 ∧ ⌊√(K ^ 2 * 277257 + 3.6) - 1⌋ = 861
```

- `HeightSwitch.law_through_200` · line 7778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_through_200 :
  ∃ K q r,
    K ∈ Set.Ioi 0 ∧
      IsMaxOn heightDensity (Set.Ioi 0) K ∧
        ∀ (n : ℕ), 1 ≤ n → n ≤ 10 ^ 200 → 0 ≤ K ^ 2 * ↑n + q ∧ ↑(modalHeight n) = ⌊√(K ^ 2 * ↑n + q) + r⌋
```

- `HeightSwitch.law_iff_test` · line 7787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightSwitch.law_iff_test :
  HeightSwitch.Law ↔
    ∀ (K : ℝ),
      0 < K →
        IsMaxOn heightDensity (Set.Ioi 0) K →
          ∀ (h : ℕ),
            18 * 10 ^ 99 < h + 2 →
              HeightSwitch.Threshold.cutoff (-2) < HeightSwitch.grid (K ^ 2) h ∧
                (HeightSwitch.grid (K ^ 2) h < HeightSwitch.Threshold.cutoff 2 → HeightSwitch.lateTest (K ^ 2) h)
```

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
