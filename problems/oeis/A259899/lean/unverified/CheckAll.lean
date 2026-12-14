import salvage

namespace HeightSwitch
open OMA.S_oeis_a259899 Real
noncomputable section
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r := by
  intro hf
  have hr := forced_r hk hm hf
  subst r
  obtain ⟨hs,hu⟩ := precise_scale hk hm
  have hq := (precise_shift hk hm).2
  unfold sLo at hs
  unfold sHi at hu
  unfold qHi at hq
  have hw : (860:ℕ) < modalHeight 277257 := by
    rw [formula_cross hf (by decide) (by norm_num)]
    push_cast
    linarith
  obtain ⟨hn, he⟩ := Lattice.certified_200 hk hm 277257 (by decide) (by norm_num)
  have hh : ((860:ℕ):ℤ) < (modalHeight 277257:ℤ) := by exact_mod_cast hw
  rw [he, ← floor_boundary (sq_pos_of_pos hk) 277257 860 hn, boundary_le (sq_pos_of_pos hk)] at hh
  push_cast at hh
  linarith
end
end HeightSwitch

namespace HeightSwitch
open OMA.S_oeis_a259899 Real
noncomputable section

theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861 := by
  obtain ⟨hs,hu⟩ := precise_scale hk hm
  obtain ⟨hl,hq⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hu
  unfold qLo at hl
  unfold qHi at hq
  obtain ⟨hn,he⟩ := Lattice.certified_200 hk hm 277257 (by decide) (by norm_num)
  have eq (y : ℝ) (a : ℕ) (hy : 0 ≤ y)
      (h₁ : ((a:ℝ)+1)^2 ≤ y) (h₂ : y < ((a:ℝ)+2)^2) : ⌊√y-1⌋ = (a:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · linarith [(Real.le_sqrt (by positivity) hy).mpr h₁]
    · linarith [(Real.sqrt_lt' (by positivity)).mpr h₂]
  push_cast at hn he
  constructor
  · rw [eq _ 860 hn (by push_cast; linarith) (by push_cast; linarith)] at he
    exact_mod_cast he
  · exact eq _ 861 (by positivity) (by push_cast; linarith) (by push_cast; linarith)
end
end HeightSwitch

namespace HeightSwitch
open OMA.S_oeis_a259899

/-- The existential law through row 10^200. -/
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  obtain ⟨K, ⟨hk, hm⟩, _⟩ := scale_unique
  refine ⟨K, shiftQ (K^2), -1, hk, hm, fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using Lattice.certified_200 hk hm n hn hu

theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h) := by
  constructor
  · exact fun hl _ hk hm => (Threshold.exact_test hk hm).mp hl
  · intro ht
    obtain ⟨K, ⟨hk, hm⟩, _⟩ := scale_unique
    exact (Threshold.exact_test hk hm).mpr (ht K hk hm)
end HeightSwitch
#print axioms HeightSwitch.left
#print axioms HeightSwitch.right
#print axioms HeightSwitch.step
#print axioms HeightSwitch.terminal
#print axioms HeightSwitch.diagonal
#print axioms HeightSwitch.terminal_pos
#print axioms HeightSwitch.cross
#print axioms HeightSwitch.compare_space
#print axioms HeightSwitch.compare_time
#print axioms HeightSwitch.W_zero
#print axioms HeightSwitch.W_out
#print axioms HeightSwitch.W_init
#print axioms HeightSwitch.W_step
#print axioms HeightSwitch.J_first
#print axioms HeightSwitch.C_zero
#print axioms HeightSwitch.C_step
#print axioms HeightSwitch.J_second
#print axioms HeightSwitch.E_swap
#print axioms HeightSwitch.unfold_walk
#print axioms HeightSwitch.W_return
#print axioms HeightSwitch.mem_P
#print axioms HeightSwitch.trim
#print axioms HeightSwitch.P_step
#print axioms HeightSwitch.P_card
#print axioms HeightSwitch.count_E
#print axioms HeightSwitch.count_pos
#print axioms HeightSwitch.middle_pos
#print axioms HeightSwitch.chain_ratio
#print axioms HeightSwitch.compare_next
#print axioms HeightSwitch.compare_rows
#print axioms HeightSwitch.higher_later
#print axioms HeightSwitch.compare_columns
#print axioms HeightSwitch.mode_spec
#print axioms HeightSwitch.mode_strict
#print axioms HeightSwitch.mode_mono
#print axioms HeightSwitch.peak
#print axioms HeightSwitch.win_iff
#print axioms HeightSwitch.mode_of_switches
#print axioms HeightSwitch.boundary_le
#print axioms HeightSwitch.floor_boundary
#print axioms HeightSwitch.boundary_above
#print axioms HeightSwitch.boundary_incr
#print axioms HeightSwitch.formula_of_switches
#print axioms HeightSwitch.switches_of_formula
#print axioms HeightSwitch.floor_criterion
#print axioms HeightSwitch.sufficient
#print axioms HeightSwitch.term_sum
#print axioms HeightSwitch.term_deriv
#print axioms HeightSwitch.G_deriv
#print axioms HeightSwitch.theta_int
#print axioms HeightSwitch.inversion
#print axioms HeightSwitch.density_eq
#print axioms HeightSwitch.G_sq
#print axioms HeightSwitch.G_inv
#print axioms HeightSwitch.inversion_one
#print axioms HeightSwitch.density_dual
#print axioms HeightSwitch.G_positive
#print axioms HeightSwitch.G_grows
#print axioms HeightSwitch.density_deriv
#print axioms HeightSwitch.weighted_deriv
#print axioms HeightSwitch.tail_negative
#print axioms HeightSwitch.right_tail
#print axioms HeightSwitch.dual_tail
#print axioms HeightSwitch.left_tail
#print axioms HeightSwitch.scale_exists
#print axioms HeightSwitch.major_start
#print axioms HeightSwitch.major_step
#print axioms HeightSwitch.major_bound
#print axioms HeightSwitch.summand_major
#print axioms HeightSwitch.curvature_neg
#print axioms HeightSwitch.density_second
#print axioms HeightSwitch.slope_strict
#print axioms HeightSwitch.scale_range
#print axioms HeightSwitch.scale_unique
#print axioms HeightSwitch.bin_vanish
#print axioms HeightSwitch.bin_reflect
#print axioms HeightSwitch.bin_pascal
#print axioms HeightSwitch.per_sum
#print axioms HeightSwitch.per_step
#print axioms HeightSwitch.per_symm
#print axioms HeightSwitch.per_shift
#print axioms HeightSwitch.per_init
#print axioms HeightSwitch.images
#print axioms HeightSwitch.B_symm
#print axioms HeightSwitch.paired
#print axioms HeightSwitch.reflection
#print axioms HeightSwitch.telescope_down
#print axioms HeightSwitch.telescope_up
#print axioms HeightSwitch.triangle
#print axioms HeightSwitch.compare_sum
#print axioms HeightSwitch.bin_raise
#print axioms HeightSwitch.bin_raise'
#print axioms HeightSwitch.delta_step
#print axioms HeightSwitch.delta_one
#print axioms HeightSwitch.delta_two
#print axioms HeightSwitch.delta_three
#print axioms HeightSwitch.delta_four
#print axioms HeightSwitch.delta_diff
#print axioms HeightSwitch.fourth
#print axioms HeightSwitch.compare_weighted
#print axioms HeightSwitch.width_pos
#print axioms HeightSwitch.B_nonneg
#print axioms HeightSwitch.B_pos
#print axioms HeightSwitch.ratio_nonneg
#print axioms HeightSwitch.ratio_zero
#print axioms HeightSwitch.B_next
#print axioms HeightSwitch.ratio_step
#print axioms HeightSwitch.loss_step
#print axioms HeightSwitch.ratio_exp
#print axioms HeightSwitch.step_upper
#print axioms HeightSwitch.step_lower
#print axioms HeightSwitch.ratio_upper
#print axioms HeightSwitch.fifth
#print axioms HeightSwitch.ratio_lower
#print axioms HeightSwitch.exp_upper
#print axioms HeightSwitch.loss_bounds
#print axioms HeightSwitch.bin_error_hi
#print axioms HeightSwitch.bin_error_lo
#print axioms HeightSwitch.bin_error
#print axioms HeightSwitch.kernel_eq
#print axioms HeightSwitch.pol_bound
#print axioms HeightSwitch.ratio_le
#print axioms HeightSwitch.ratio_scaled
#print axioms HeightSwitch.kernel_bound
#print axioms HeightSwitch.quad_der
#print axioms HeightSwitch.lead_der1
#print axioms HeightSwitch.lead_der2
#print axioms HeightSwitch.lead_der3
#print axioms HeightSwitch.lead_der4
#print axioms HeightSwitch.corr_der1
#print axioms HeightSwitch.corr_der2
#print axioms HeightSwitch.lead_bounds
#print axioms HeightSwitch.corr_bounds
#print axioms HeightSwitch.center_bound
#print axioms HeightSwitch.cubic_der
#print axioms HeightSwitch.taylor_lead
#print axioms HeightSwitch.linear_der
#print axioms HeightSwitch.taylor_corr
#print axioms HeightSwitch.kernel_taylor
#print axioms HeightSwitch.avg_eq
#print axioms HeightSwitch.avg_bound
#print axioms HeightSwitch.Window.square
#print axioms HeightSwitch.radius_ge
#print axioms HeightSwitch.center_range
#print axioms HeightSwitch.arg_range
#print axioms HeightSwitch.geom_bounds
#print axioms HeightSwitch.deviation
#print axioms HeightSwitch.kernel_window
#print axioms HeightSwitch.pair_estimate
#print axioms HeightSwitch.offset_ge
#print axioms HeightSwitch.offset_cast
#print axioms HeightSwitch.block_sum
#print axioms HeightSwitch.block_avg
#print axioms HeightSwitch.sum_first
#print axioms HeightSwitch.sum_square
#print axioms HeightSwitch.moment
#print axioms HeightSwitch.sum_local
#print axioms HeightSwitch.block_estimate
#print axioms HeightSwitch.error_pos
#print axioms HeightSwitch.cost_sum
#print axioms HeightSwitch.bias_sum
#print axioms HeightSwitch.slope_sum
#print axioms HeightSwitch.base_sum
#print axioms HeightSwitch.model_sum
#print axioms HeightSwitch.scale_bounds
#print axioms HeightSwitch.scale_curv
#print axioms HeightSwitch.shift_formula
#print axioms HeightSwitch.comparison_expansion
#print axioms HeightSwitch.comparison_sign
#print axioms HeightSwitch.outside_error
#print axioms HeightSwitch.exp_eight
#print axioms HeightSwitch.exp_large
#print axioms HeightSwitch.two_bound
#print axioms HeightSwitch.tail_power
#print axioms HeightSwitch.three_tail
#print axioms HeightSwitch.base_general
#print axioms HeightSwitch.base_small
#print axioms HeightSwitch.scale_refined
#print axioms HeightSwitch.test_eq
#print axioms HeightSwitch.poly_bound
#print axioms HeightSwitch.test_bounds
#print axioms HeightSwitch.test_tail
#print axioms HeightSwitch.shift_range
#print axioms HeightSwitch.boundary_window
#print axioms HeightSwitch.near_iff
#print axioms HeightSwitch.reduction
#print axioms HeightSwitch.from_close
#print axioms HeightSwitch.wave_positive
#print axioms HeightSwitch.wave_zero
#print axioms HeightSwitch.wave_end
#print axioms HeightSwitch.rate_pos
#print axioms HeightSwitch.rate_lt
#print axioms HeightSwitch.wave_step
#print axioms HeightSwitch.W_reach
#print axioms HeightSwitch.W_upper
#print axioms HeightSwitch.W_lower
#print axioms HeightSwitch.W_return_upper
#print axioms HeightSwitch.W_growth
#print axioms HeightSwitch.eventually_win
#print axioms HeightSwitch.mode_unbounded
#print axioms HeightSwitch.stable_sign
#print axioms HeightSwitch.wide_boundary
#print axioms HeightSwitch.straddle
#print axioms HeightSwitch.stable_comparisons
#print axioms HeightSwitch.mode_straddles
#print axioms HeightSwitch.eventual_floor_bounds
#print axioms HeightSwitch.formula_cross
#print axioms HeightSwitch.mode_cross
#print axioms HeightSwitch.formula_dist
#print axioms HeightSwitch.forced_r
#print axioms HeightSwitch.circle_return
#print axioms HeightSwitch.square_return
#print axioms HeightSwitch.tiny_square
#print axioms HeightSwitch.square_grid
#print axioms HeightSwitch.signed_grid
#print axioms HeightSwitch.irrational_squares
#print axioms HeightSwitch.gap_hits
#print axioms HeightSwitch.forced_q
#print axioms HeightSwitch.exact_criterion
#print axioms HeightSwitch.loss2_step
#print axioms HeightSwitch.log_step2
#print axioms HeightSwitch.seventh
#print axioms HeightSwitch.ratio_sandwich
#print axioms HeightSwitch.loss2_cast
#print axioms HeightSwitch.exp_small_limit
#print axioms HeightSwitch.exp_ratio_limit
#print axioms HeightSwitch.bin_second
#print axioms HeightSwitch.kernel_second
#print axioms HeightSwitch.remainder_point
#print axioms HeightSwitch.fourth_remainder
#print axioms HeightSwitch.second_remainder
#print axioms HeightSwitch.tendsto_mid
#print axioms HeightSwitch.point_limit
#print axioms HeightSwitch.tilt_square_limit
#print axioms HeightSwitch.tendsto_zero_sq
#print axioms HeightSwitch.tilt_limit
#print axioms HeightSwitch.drift_limit
#print axioms HeightSwitch.offset_limit
#print axioms HeightSwitch.extra_limit
#print axioms HeightSwitch.pair_limit
#print axioms HeightSwitch.block_limit
#print axioms HeightSwitch.second_expansion
#print axioms HeightSwitch.exp_eight_up
#print axioms HeightSwitch.two_lower
#print axioms HeightSwitch.base_tail
#print axioms HeightSwitch.sharp_scale
#print axioms HeightSwitch.sharp_tests
#print axioms HeightSwitch.sharp_shift
#print axioms HeightSwitch.coeff_plain
#print axioms HeightSwitch.abs_monomial
#print axioms HeightSwitch.plain_bound
#print axioms HeightSwitch.block_plain
#print axioms HeightSwitch.shifted_bound
#print axioms HeightSwitch.eval_block_0
#print axioms HeightSwitch.bound_block_0
#print axioms HeightSwitch.eval_block_1
#print axioms HeightSwitch.bound_block_1
#print axioms HeightSwitch.eval_block_2
#print axioms HeightSwitch.bound_block_2
#print axioms HeightSwitch.correction_tail
#print axioms HeightSwitch.tail_actual
#print axioms HeightSwitch.correction_neg
#print axioms HeightSwitch.tau_pos
#print axioms HeightSwitch.focus_rows
#print axioms HeightSwitch.width_top
#print axioms HeightSwitch.focus_mem
#print axioms HeightSwitch.focus_zero
#print axioms HeightSwitch.focus_limit
#print axioms HeightSwitch.normalized_sign
#print axioms HeightSwitch.close_estimate
#print axioms HeightSwitch.near_close
#print axioms HeightSwitch.timely
#print axioms HeightSwitch.grid_facts
#print axioms HeightSwitch.previous_estimate
#print axioms HeightSwitch.rational_spacing
#print axioms HeightSwitch.rational_grid
#print axioms HeightSwitch.required_grid_gap
#print axioms HeightSwitch.eventual_switches
#print axioms HeightSwitch.all_large_columns
#print axioms HeightSwitch.eventually_unimodal
#print axioms HeightSwitch.between_rows
#print axioms HeightSwitch.guess_step
#print axioms HeightSwitch.guess_mono
#print axioms HeightSwitch.exceptions
#print axioms HeightSwitch.density_one
#print axioms HeightSwitch.fastB_cast
#print axioms HeightSwitch.double_diff
#print axioms HeightSwitch.unit_cast
#print axioms HeightSwitch.fastSum_eq
#print axioms HeightSwitch.strip_eq
#print axioms HeightSwitch.sign_exact
#print axioms HeightSwitch.exp_interval
#print axioms HeightSwitch.exp_close_bounds
#print axioms HeightSwitch.four_tail
#print axioms HeightSwitch.rel_exp
#print axioms HeightSwitch.base_tail3
#print axioms HeightSwitch.precise_scale
#print axioms HeightSwitch.tight_tests
#print axioms HeightSwitch.test_tail3
#print axioms HeightSwitch.precise_shift
#print axioms HeightSwitch.segment_spec
#print axioms HeightSwitch.checked_row
#print axioms HeightSwitch.quartic_pos
#print axioms HeightSwitch.descending_tail
#print axioms HeightSwitch.win_of_check
#print axioms HeightSwitch.tail_agrees
#print axioms HeightSwitch.first_segment
#print axioms HeightSwitch.second_segment
#print axioms HeightSwitch.verified_prefix
#print axioms HeightSwitch.prefix_comparison
#print axioms HeightSwitch.prefix_formula
#print axioms HeightSwitch.Bounds.S_pos
#print axioms HeightSwitch.Bounds.Fits.whole
#print axioms HeightSwitch.Bounds.Fits.add
#print axioms HeightSwitch.Bounds.Fits.neg
#print axioms HeightSwitch.Bounds.Fits.sub
#print axioms HeightSwitch.Bounds.down_le
#print axioms HeightSwitch.Bounds.le_up
#print axioms HeightSwitch.Bounds.Fits.div
#print axioms HeightSwitch.Bounds.mul_corners
#print axioms HeightSwitch.Bounds.Fits.mul
#print axioms HeightSwitch.Bounds.compute_fits
#print axioms HeightSwitch.Bounds.valid_three
#print axioms HeightSwitch.Bounds.bounds_three
#print axioms HeightSwitch.Bounds.scale_fits
#print axioms HeightSwitch.Bounds.x_fits
#print axioms HeightSwitch.Bounds.w_fits
#print axioms HeightSwitch.Bounds.rem_fits
#print axioms HeightSwitch.Bounds.err_fits
#print axioms HeightSwitch.Bounds.mult_fits
#print axioms HeightSwitch.Bounds.valid.safe_at
#print axioms HeightSwitch.Bounds.box_approx
#print axioms HeightSwitch.jet_bound
#print axioms HeightSwitch.exp_jet
#print axioms HeightSwitch.cosh_jet
#print axioms HeightSwitch.sinh_jet
#print axioms HeightSwitch.expo_split
#print axioms HeightSwitch.quart_split
#print axioms HeightSwitch.mean_exp
#print axioms HeightSwitch.cosh_expand
#print axioms HeightSwitch.sinh_expand
#print axioms HeightSwitch.exp_expand
#print axioms HeightSwitch.inside_expand
#print axioms HeightSwitch.outer_expand
#print axioms HeightSwitch.localX_eq
#print axioms HeightSwitch.sample_pair
#print axioms HeightSwitch.small_log
#print axioms HeightSwitch.seventh_tight
#print axioms HeightSwitch.ratio_refined
#print axioms HeightSwitch.ratio_pair
#print axioms HeightSwitch.Sharp.arg
#print axioms HeightSwitch.quart_nonneg
#print axioms HeightSwitch.ratio_weight
#print axioms HeightSwitch.real_pair_sandwich
#print axioms HeightSwitch.fit_sandwich
#print axioms HeightSwitch.scaled_sample
#print axioms HeightSwitch.paired_box
#print axioms HeightSwitch.piece_fits
#print axioms HeightSwitch.measured_eq
#print axioms HeightSwitch.head_fits
#print axioms HeightSwitch.Sharp.weight
#print axioms HeightSwitch.sharp_kernel_window
#print axioms HeightSwitch.sharp_pair_estimate
#print axioms HeightSwitch.sharp_block_estimate
#print axioms HeightSwitch.sharpCost_eq
#print axioms HeightSwitch.sharp_tail
#print axioms HeightSwitch.measured_tail
#print axioms HeightSwitch.measured_sum
#print axioms HeightSwitch.effective_tail
#print axioms HeightSwitch.slope_term_bound
#print axioms HeightSwitch.slope_scale_bound
#print axioms HeightSwitch.fit_bounds
#print axioms HeightSwitch.adjustment_bounds
#print axioms HeightSwitch.switch_estimates
#print axioms HeightSwitch.sign_arithmetic
#print axioms HeightSwitch.observed_sign
#print axioms HeightSwitch.switch_signs
#print axioms HeightSwitch.all_timely
#print axioms HeightSwitch.extra_certificate
#print axioms HeightSwitch.two_before
#print axioms HeightSwitch.column_bounds
#print axioms HeightSwitch.unimodal
#print axioms HeightSwitch.all_rows
#print axioms HeightSwitch.rational_repeat
#print axioms HeightSwitch.exact_residual
#print axioms HeightSwitch.forced_prediction
#print axioms HeightSwitch.law_iff_switches
#print axioms HeightSwitch.before_boundary
#print axioms HeightSwitch.late_iff
#print axioms HeightSwitch.late_bounds
#print axioms HeightSwitch.law_iff_late
#print axioms HeightSwitch.effective_reduction
#print axioms HeightSwitch.of_grid_bound
#print axioms HeightSwitch.Lattice.powers_ok
#print axioms HeightSwitch.Lattice.series_ok
#print axioms HeightSwitch.Lattice.series_accuracy
#print axioms HeightSwitch.Lattice.ev_ok
#print axioms HeightSwitch.Lattice.ev_power
#print axioms HeightSwitch.Lattice.baseB_ok
#print axioms HeightSwitch.Lattice.testB_ok
#print axioms HeightSwitch.Lattice.first_ok
#print axioms HeightSwitch.Lattice.sign_cert
#print axioms HeightSwitch.Lattice.far_terms
#print axioms HeightSwitch.Lattice.far_fit
#print axioms HeightSwitch.Lattice.base_eval
#print axioms HeightSwitch.Lattice.test_eval
#print axioms HeightSwitch.Lattice.neg_of_cert
#print axioms HeightSwitch.Lattice.pos_of_cert
#print axioms HeightSwitch.Lattice.val_ok
#print axioms HeightSwitch.Lattice.val_s
#print axioms HeightSwitch.Lattice.val_q
#print axioms HeightSwitch.Lattice.fine_bounds
#print axioms HeightSwitch.Lattice.clearRun_spec
#print axioms HeightSwitch.Lattice.excluded
#print axioms HeightSwitch.Lattice.band_impossible
#print axioms HeightSwitch.Lattice.mul_interval
#print axioms HeightSwitch.Lattice.threat_impossible
#print axioms HeightSwitch.Lattice.scan_safe
#print axioms HeightSwitch.Lattice.threat_of_small
#print axioms HeightSwitch.Lattice.grid_prefix
#print axioms HeightSwitch.Lattice.known_prefix
#print axioms HeightSwitch.Lattice.long_prefix
#print axioms HeightSwitch.Lattice.covered
#print axioms HeightSwitch.Lattice.certified_200
#print axioms HeightSwitch.Lattice.unbounded_test
#print axioms HeightSwitch.Threshold.tail13
#print axioms HeightSwitch.Threshold.measured13
#print axioms HeightSwitch.Threshold.effective13
#print axioms HeightSwitch.Threshold.audit_ok
#print axioms HeightSwitch.Threshold.tested_ok
#print axioms HeightSwitch.Threshold.sumB_ok
#print axioms HeightSwitch.Threshold.fine_power
#print axioms HeightSwitch.Threshold.precise_piece
#print axioms HeightSwitch.Threshold.double_eq
#print axioms HeightSwitch.Threshold.total_fit
#print axioms HeightSwitch.Threshold.slope_fit
#print axioms HeightSwitch.Threshold.close_input
#print axioms HeightSwitch.Threshold.cutoff_fit
#print axioms HeightSwitch.Threshold.threshold_fit
#print axioms HeightSwitch.Threshold.sign_cut
#print axioms HeightSwitch.Threshold.edge_bounds
#print axioms HeightSwitch.Threshold.sharp_late
#print axioms HeightSwitch.Threshold.with_cutoff
#print axioms HeightSwitch.Threshold.width_cutoff
#print axioms HeightSwitch.Threshold.tight_cert
#print axioms HeightSwitch.Threshold.exact_test
#print axioms HeightSwitch.Threshold.sufficient_gap
#print axioms HeightSwitch.Isolation.residual_small
#print axioms HeightSwitch.Isolation.triangle
#print axioms HeightSwitch.Isolation.rational_cert
#print axioms HeightSwitch.Isolation.rational_est
#print axioms HeightSwitch.Isolation.separated
#print axioms HeightSwitch.Isolation.isolated
#print axioms HeightSwitch.Isolation.irr_sep
#print axioms HeightSwitch.Isolation.sparse_all
#print axioms HeightSwitch.Isolation.miss_position
#print axioms HeightSwitch.Isolation.sort_three
#print axioms HeightSwitch.Isolation.sparse_card
#print axioms HeightSwitch.Isolation.sparse_misses
#print axioms HeightSwitch.Isolation.sparse_estimate
#print axioms HeightSwitch.Isolation.uniform_exceptions
#print axioms HeightSwitch.Isolation.negligible
#print axioms HeightSwitch.Records.record_exists
#print axioms HeightSwitch.Records.class_forced
#print axioms HeightSwitch.Records.record_coprime
#print axioms HeightSwitch.Records.unique_class
#print axioms HeightSwitch.Records.check_star
#print axioms HeightSwitch.Records.star_est
#print axioms HeightSwitch.Records.record_large
#print axioms HeightSwitch.Records.candidate_exists
#print axioms HeightSwitch.Records.record_criterion
#print axioms HeightSwitch.Records.record_opposite
#print axioms HeightSwitch.Records.records_double
#print axioms HeightSwitch.Records.determinant_ne
#print axioms HeightSwitch.Records.candidate_span
#print axioms HeightSwitch.Records.candidate_unique
#print axioms HeightSwitch.Records.later_record
#print axioms HeightSwitch.Records.finite_step
#print axioms HeightSwitch.Records.sparse_criterion
#print axioms HeightSwitch.Records.rootClass_spec
#print axioms HeightSwitch.Records.candidate_mod
#print axioms HeightSwitch.Records.candidate_index
#print axioms HeightSwitch.Records.final_criterion
#print axioms HeightSwitch.Records.by_records
#print axioms HeightSwitch.Records.first_best
#print axioms HeightSwitch.Records.best_step
#print axioms HeightSwitch.Records.best_convergent
#print axioms HeightSwitch.Records.record_convergent
#print axioms HeightSwitch.Records.convergent_criterion
#print axioms HeightSwitch.Records.sufficient_nonsquare
#print axioms HeightSwitch.empirical_shift_fails
#print axioms HeightSwitch.empirical_example
#print axioms HeightSwitch.law_through_200
#print axioms HeightSwitch.law_iff_test
