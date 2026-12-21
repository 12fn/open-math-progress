# oeis-a268298

A268298: G.f.: Sum_{n=-oo..+oo} x^n * (1 - x^n)^(3*n).

[Left to Solve](https://lefttosolve.com/p/oeis-a268298) · [OEIS A268298](https://oeis.org/A268298)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T21:02:18Z
- Time spent · 715 min
- Outcome · checkpoint → checkpoint → checkpoint → checkpoint → checkpoint → released (gap)

**Approach.** Expand the generating function, cancel the factors of three in pairs and prove nonvanishing of the remaining signed binomial sum by congruences, dominance, simultaneous carries and entropy comparisons.

**Where it broke.** Remaining in reduced_iff. For Candidate k M with many central divisors, tm_cluster_zero needs a fixed finite set of limiting heights and a separating interval of positive relative width. No uniform such interval is proved. When both t and M.minFac grow, the mate of a near-diagonal term may also have limiting height zero. The counts do not eliminate isolated equalities.

**Salvage.** `A268298.positive_term`, `A268298.negative_term`, `A268298.divisor_sum`, `A268298.cancel_three`, `A268298.paired`, `A268298.power_three`, `A268298.B_nonzero`, `A268298.prime_cofactor`, `A268298.choose_dvd_aux`, `A268298.alt_choose`, `A268298.F_mul`, `A268298.F_mod`, `A268298.F_first`, `A268298.G_swap`, `A268298.residual`, `A268298.sum_prime_factor`, `A268298.G_high_low`, `A268298.odd_block`, `A268298.sigma_prime_to`, `A268298.odd_congruence`, `A268298.odd_large_prime`, `A268298.F_relate`, `A268298.F_second_dvd`, `A268298.D_scale`, `A268298.F_scale`, `A268298.prime_split_aux`, `A268298.G_end`, `A268298.G_both`, `A268298.G_outer`, `A268298.even_block`, `A268298.even_congruence`, `A268298.even_obstruction`, `A268298.even_pure`, `A268298.lift_poly`, `A268298.choose_lift`, `A268298.F_both_dvd`, `A268298.F_D_mod`, `A268298.F_lift`, `A268298.G_lift`, `A268298.inner_lift`, `A268298.inner_persist`, `A268298.inner_pure`, `A268298.inner_two_seed`, `A268298.G_unit`, `A268298.G_tail`, `A268298.pure_transfer`, `A268298.two_small`, `A268298.power_two`, `A268298.prime_power`, `A268298.log_by_count`, `A268298.lcm_mono`, `A268298.level_bound`, `A268298.count_filter_nat`, `A268298.lcm_step`, `A268298.lcm_four`, `A268298.six_step_floor`, `A268298.six_step_dvd`, `A268298.factorial_six`, `A268298.lcm_six`, `A268298.carry_iff`, `A268298.choose_count`, `A268298.rem_as`, `A268298.common_carry`, `A268298.common_dvd`, `A268298.common_lower`, `A268298.wt_succ`, `A268298.wt_peak`, `A268298.wt_sum`, `A268298.wt_upper`, `A268298.wt_lower`, `A268298.binom_seventeen`, `A268298.exp_44`, `A268298.common_impossible`, `A268298.choose_step`, `A268298.triple_step`, `A268298.step_comparison`, `A268298.ratio_step`, `A268298.ratio_mono`, `A268298.quartic`, `A268298.weight_upper`, `A268298.weight_lower`, `A268298.shift_choose`, `A268298.choose_prev_upper`, `A268298.choose_prev_lower`, `A268298.exp_poly`, `A268298.far_size`, `A268298.upper_size`, `A268298.lower_size`, `A268298.F_residue`, `A268298.F_odd`, `A268298.semi_mod`, `A268298.finite_check`, `A268298.finite_row`, `A268298.finite_rows`, `A268298.small_neq`, `A268298.semi_ineq`, `A268298.two_primes`, `A268298.fifth_large`, `A268298.double_prime`, `A268298.semiprime`, `A268298.double_carry`, `A268298.double_dvd`, `A268298.ten_gap`, `A268298.double_window`, `A268298.UV_step`, `A268298.UV_mono`, `A268298.UV_cross`, `A268298.UV_small`, `A268298.UV_lower`, `A268298.UV_upper`, `A268298.UV_neq`, `A268298.high_three`, `A268298.middle_gap`, `A268298.double_formula`, `A268298.double_absurd`, `A268298.cofactor_twice_prime`, `A268298.binom_step_lo`, `A268298.binom_step_hi`, `A268298.binom_iter_lo`, `A268298.binom_iter_hi`, `A268298.slope_one`, `A268298.H_step`, `A268298.ratio_iter`, `A268298.H_first`, `A268298.H_second_step_aux`, `A268298.H_second_step`, `A268298.H_second`, `A268298.H_last`, `A268298.ratio_bound`, `A268298.H_both`, `A268298.grow_step`, `A268298.grow_lower`, `A268298.grow`, `A268298.grow_two`, `A268298.grow_big`, `A268298.mag_prod`, `A268298.mag_zero`, `A268298.mag_grow`, `A268298.mag_grow_big`, `A268298.subtotal_le`, `A268298.subtotal_ge`, `A268298.subtotal_cut`, `A268298.subtotal_base`, `A268298.subtotal_tail`, `A268298.mag_base_le`, `A268298.opposite`, `A268298.main_term`, `A268298.dyad_split`, `A268298.dyad_large`, `A268298.fastMag_eq`, `A268298.fastSum_eq`, `A268298.dyad_finite`, `A268298.dyad_small`, `A268298.dyad_high`, `A268298.dyad_middle`, `A268298.dyad_neq`, `A268298.signed_even`, `A268298.signed_total`, `A268298.dyad_formula`, `A268298.cofactor_power_two`, `A268298.high_odd`, `A268298.inner_even`, `A268298.inner_endpoint`, `A268298.even_digit`, `A268298.pure_even_obstruction`, `A268298.cofactor_prime_square`, `A268298.odd_prime_split`, `A268298.square_three_power`, `A268298.exp_five_four`, `A268298.exp_ratio`, `A268298.binom_compare`, `A268298.mag_double`, `A268298.mag_total`, `A268298.signed_sparse`, `A268298.abs_B_min`, `A268298.min_inj`, `A268298.sparse`, `A268298.high_cofactor`, `A268298.large_prime`, `A268298.five_ratio_big`, `A268298.five_test`, `A268298.five_ratio`, `A268298.last_term`, `A268298.last_abs`, `A268298.gap_sum`, `A268298.factor_gap`, `A268298.dvd_small`, `A268298.high_cofactor_gap`, `A268298.large_prime_gap`, `A268298.F_two`, `A268298.F_upper`, `A268298.even_start`, `A268298.even_neg`, `A268298.even_block_neg`, `A268298.even_reduce`, `A268298.even_high`, `A268298.high_four`, `A268298.high_eight`, `A268298.middle_odd`, `A268298.twice_middle`, `A268298.choose_prime_factor`, `A268298.choose_twodigit`, `A268298.choose_twodigit_pow`, `A268298.D_twodigit`, `A268298.G_twodigit`, `A268298.G_next`, `A268298.inner_four`, `A268298.inner_deep`, `A268298.G_deep_end`, `A268298.deep_block`, `A268298.deep_congruence`, `A268298.deep_obstruction`, `A268298.deep_exact`, `A268298.large_prime_power`, `A268298.interior_lift`, `A268298.interior_persist`, `A268298.ends_vanish`, `A268298.split_inner`, `A268298.reduce_interior`, `A268298.mixed_transfer`, `A268298.two_anti`, `A268298.interior_two`, `A268298.central_two`, `A268298.five_seed`, `A268298.double_power_formula`, `A268298.five_small`, `A268298.five_many`, `A268298.twice_many`, `A268298.choose_twice`, `A268298.square_interior`, `A268298.square_outer`, `A268298.G_F`, `A268298.twice_square`, `A268298.twice_prime_power`, `A268298.split_boundary`, `A268298.interior_iter`, `A268298.boundary_obstruction`, `A268298.choose_front`, `A268298.choose_back`, `A268298.avoid_end`, `A268298.boundary_vanish`, `A268298.interior_zero`, `A268298.interior_even`, `A268298.even_general`, `A268298.lucas_prev`, `A268298.F_front_lucas`, `A268298.F_back_lucas`, `A268298.G_lucas`, `A268298.reduced_block`, `A268298.reduced_congruence`, `A268298.lucas_obstruction`, `A268298.avoid_product`, `A268298.avoid_product'`, `A268298.reduced_unit`, `A268298.isolatedG`, `A268298.isolated_three`, `A268298.reduced_single`, `A268298.isolated_prime`, `A268298.D_choose_p`, `A268298.inner_three`, `A268298.inner_odd_digit`, `A268298.endpoint_digits`, `A268298.pure_odd_obstruction`, `A268298.eight_exp`, `A268298.eight_final`, `A268298.wide_abs`, `A268298.wide_sum`, `A268298.wide_gap`, `A268298.prime_wide`, `A268298.choose_short`, `A268298.five_nine_seed`, `A268298.five_nine_low`, `A268298.five_nine`, `A268298.strip_first`, `A268298.strip_second`, `A268298.pure_odd_strip`, `A268298.prime_power_strip`, `A268298.three_prime_power`, `A268298.ratio_exclude`, `A268298.pure_spaced`, `A268298.pure_window`, `A268298.pure_cubic`, `A268298.odd_high_transfer`, `A268298.small_seeds`, `A268298.small_odd`, `A268298.small_digits`, `A268298.small_cubic_odd`, `A268298.cofactor_cubic`, `A268298.sum_opposing`, `A268298.small_eight_test`, `A268298.eight_all`, `A268298.abs_G_small`, `A268298.abs_G_big`, `A268298.abs_G_small8`, `A268298.opposing_exists8`, `A268298.opposing_exists`, `A268298.cutoff_estimate`, `A268298.opposition`, `A268298.G_odd_pos`, `A268298.cutoff_bound`, `A268298.proper_divisor`, `A268298.proper_required`, `A268298.reverse_required`, `A268298.rough_high`, `A268298.cutoff_separation`, `A268298.odd_of_large_minFac`, `A268298.rough_window`, `A268298.max_opposite`, `A268298.cross_sign`, `A268298.cross_intro`, `A268298.odd_crossing`, `A268298.large_odd_prime`, `A268298.two_prime_min`, `A268298.semiprime_window`, `A268298.exactF_eq`, `A268298.coefficient_formula`, `A268298.summand_cut`, `A268298.coefficient_eq`, `A268298.powerTest_spec`, `A268298.intervalTest_spec`, `A268298.first_thousand`, `A268298.checked_prefix`, `A268298.mixed_later`, `A268298.prime_anti`, `A268298.prime_interior`, `A268298.small_central`, `A268298.seed_small`, `A268298.seeds_dyadic`, `A268298.dyadic_test`, `A268298.prime_test`, `A268298.small_checks`, `A268298.five_dyadic`, `A268298.seven_dyadic`, `A268298.small_coprime`, `A268298.small_cofactor_power`, `A268298.cancel_digit`, `A268298.lucas_minus_one`, `A268298.lucas_plus_one`, `A268298.F_mul_upper`, `A268298.J_mod`, `A268298.combinedG_mod`, `A268298.combined_congruence`, `A268298.combined_obstruction`, `A268298.combined_eq`, `A268298.second_obstruction`, `A268298.sum_four_primes`, `A268298.first_residue`, `A268298.second_residue`, `A268298.first_example`, `A268298.second_example`, `A268298.interior_half`, `A268298.endpoint_half`, `A268298.dyadic_pair`, `A268298.dyadic_pair_ne`, `A268298.choose_tail`, `A268298.frob_err_zero`, `A268298.choose_lift_strong`, `A268298.F_unshift_scale`, `A268298.F_shift_id`, `A268298.F_shift_scale`, `A268298.lucas_minus_power`, `A268298.lucas_plus_power`, `A268298.cancel_many`, `A268298.frontDigit_mod`, `A268298.backDigit_mod`, `A268298.endpointDigit_mod`, `A268298.threeDigit_congruence`, `A268298.threeDigit_obstruction`, `A268298.front_exact_three`, `A268298.other_three`, `A268298.unique_three`, `A268298.power_unique_three`, `A268298.three_period`, `A268298.high_power_gap`, `A268298.three_two_period`, `A268298.three_classes`, `A268298.cofactor_fourth`, `A268298.alt_many`, `A268298.cube_side`, `A268298.cube_end`, `A268298.cube_identity`, `A268298.cube_digit`, `A268298.cofactor_cube_digit`, `A268298.one_exception`, `A268298.central_small`, `A268298.pair_exclude`, `A268298.near_exclude`, `A268298.near_rest`, `A268298.near_sizes`, `A268298.near_left`, `A268298.near_right`, `A268298.even_first_excluded`, `A268298.even_bound`, `A268298.near_square_odd`, `A268298.divisor_square_growth`, `A268298.three_order_near`, `A268298.even_order`, `A268298.fermatTest_ok`, `A268298.fermat_checked`, `A268298.even_restriction`, `A268298.shifted_endpoint`, `A268298.prime_edge`, `A268298.prime_interior_necessary`, `A268298.inner_small_mixed`, `A268298.interior_mixed_odd`, `A268298.prime_mixed_odd`, `A268298.prime_mixed_even`, `A268298.central_prime`, `A268298.central_unit`, `A268298.pair_v`, `A268298.mixed_even_done`, `A268298.odd_unit`, `A268298.mixed_odd_done`, `A268298.larger_power`, `A268298.odd_after`, `A268298.odd_before`, `A268298.before_qpow`, `A268298.odd_two_prime`, `A268298.mixed_even_gap`, `A268298.mixed_odd_gap`, `A268298.narrow_even_not_dvd`, `A268298.mixed_odd_large`, `A268298.weighted_pair`, `A268298.thirteen_weight`, `A268298.scale_opposition`, `A268298.thirteen_eleven`, `A268298.inner_prime_sum`, `A268298.nine_seed`, `A268298.nine_small`, `A268298.prime_persist`, `A268298.nine_later`, `A268298.nine_seven`, `A268298.unique_factor_digit`, `A268298.nine_central`, `A268298.nine_even_test`, `A268298.nine_odd_test`, `A268298.nine_even`, `A268298.nine_odd`, `A268298.nine_larger_power`, `A268298.odd_top`, `A268298.odd_sigma`, `A268298.before_general`, `A268298.mixed_after`, `A268298.sigma_restriction`, `A268298.exp_four_three`, `A268298.exp_ratio8`, `A268298.binom_compare8`, `A268298.mag_step8`, `A268298.mag_total8`, `A268298.three_five_base`, `A268298.ratio_persist`, `A268298.three_five_ratio`, `A268298.three_five_total`, `A268298.odd_divisor_gap`, `A268298.odd_factor_close`, `A268298.odd_factor_all`, `A268298.fac_pair`, `A268298.fac_exp`, `A268298.bin_lower_nat`, `A268298.bin_upper_nat`, `A268298.bin_monotone_half`, `A268298.bin_size_lower`, `A268298.bin_size_upper`, `A268298.cube_size_lower`, `A268298.cube_size_upper`, `A268298.small_cube_check`, `A268298.cube_big`, `A268298.cube_equation`, `A268298.cube_digit_simple`, `A268298.cube_variables`, `A268298.constant_block`, `A268298.three_signed`, `A268298.cube_end_block`, `A268298.cube_end_expansion`, `A268298.unit_cancel_mod`, `A268298.cube_first`, `A268298.cube_choose_t`, `A268298.cube_second`, `A268298.cube_eliminate`, `A268298.cube_impossible`, `A268298.cofactor_cube`, `A268298.compare_two_terms`, `A268298.two_term_compare`, `A268298.two_term_window`, `A268298.large_pair_sizes`, `A268298.size_left`, `A268298.size_right`, `A268298.shifted_repeated`, `A268298.top_block`, `A268298.third_choose_zero`, `A268298.even_inner_seed`, `A268298.even_inner_digit`, `A268298.even_top_congr`, `A268298.even_top_window`, `A268298.top_digit_two`, `A268298.sixth_w`, `A268298.cofactor_sixth`, `A268298.even_second_digit`, `A268298.even_middle_exclude`, `A268298.middle_odd_gap`, `A268298.large_odd_coprime`, `A268298.middle_odd_factor`, `A268298.prime_cofactor_pair`, `A268298.larger_minFac`, `A268298.poly_ratio`, `A268298.rational_lower`, `A268298.universal_lower`, `A268298.universal_upper`, `A268298.separated_window`, `A268298.large_factor_rest`, `A268298.large_factor_window`, `A268298.rough_top`, `A268298.semi_middle_rest`, `A268298.semiprime_tight`, `A268298.two_three_base`, `A268298.two_three_persist`, `A268298.two_three_ratio`, `A268298.even_opposing`, `A268298.even_only_opponent`, `A268298.even_four_general`, `A268298.large_even_four`, `A268298.twice_range_base`, `A268298.twice_range_step`, `A268298.twice_range`, `A268298.one_tail`, `A268298.twice_peak`, `A268298.even_tail_small`, `A268298.even_twice_general`, `A268298.large_even_twice`, `A268298.top_side`, `A268298.top_weight`, `A268298.wsum_eq`, `A268298.weight_test`, `A268298.eighth_identity`, `A268298.eighth_test`, `A268298.eighth_mod`, `A268298.cofactor_eighth`, `A268298.fifth_identity`, `A268298.fifth_mod`, `A268298.fifth_test`, `A268298.seventh_identity`, `A268298.seventh_mod`, `A268298.seventh_test`, `A268298.high_period_gap`, `A268298.small_odd_high`, `A268298.pow_odd_high`, `A268298.cofactor_fifth_top`, `A268298.cofactor_seventh_top`, `A268298.choose_shift_pow`, `A268298.even_third_hi`, `A268298.even_third_lo`, `A268298.even_third_seed`, `A268298.even_third`, `A268298.signed_step`, `A268298.second_block`, `A268298.even_third_residue`, `A268298.middle_three_size`, `A268298.even_middle_three`, `A268298.even_refined`, `A268298.cofactor_tenth`, `A268298.band_cancel`, `A268298.band_above`, `A268298.pure_band`, `A268298.fourth_band_arith`, `A268298.even_refined_four`, `A268298.cofactor_twelfth`, `A268298.digit_multiple`, `A268298.odd_band_low`, `A268298.odd_band_high`, `A268298.low_digit_divisor`, `A268298.odd_near_three`, `A268298.five_adjacent`, `A268298.fifteen_adjacent`, `A268298.gap_five_compare`, `A268298.gap_seven_compare`, `A268298.gap_five_mag`, `A268298.gap_five`, `A268298.gap_negative`, `A268298.gap_seven`, `A268298.group_previous`, `A268298.group_square`, `A268298.group_odd`, `A268298.separated_powers`, `A268298.fifth_div_size`, `A268298.fifth_quotient`, `A268298.fifth_algebra`, `A268298.fifth_residue`, `A268298.front_shift`, `A268298.rear_shift`, `A268298.rear_top`, `A268298.fifth_three`, `A268298.fifth_low`, `A268298.lucasC_mod`, `A268298.lucasF_mod`, `A268298.lucasG_mod`, `A268298.lucasPure_zero`, `A268298.fifth_checks`, `A268298.small_fifth_test`, `A268298.fifth_window`, `A268298.cofactor_fifth`, `A268298.strong_exp_gap`, `A268298.upper_size_twice`, `A268298.ratio_bounds`, `A268298.small_middle_mag`, `A268298.middle_divisor`, `A268298.middle_arith`, `A268298.small_sum_le`, `A268298.middle_tail_lt`, `A268298.middle_product`, `A268298.middle_high`, `A268298.middle_force`, `A268298.middle_rough`, `A268298.central_factors`, `A268298.prime_triple_side`, `A268298.rough_triple`, `A268298.central_wide`, `A268298.central_near`, `A268298.list_product_bounds`, `A268298.odd_length_bound`, `A268298.prime_side_gap`, `A268298.central_separated`, `A268298.swapped_sign_parity`, `A268298.central_upper`, `A268298.central_odd_right`, `A268298.central_even_window`, `A268298.central_even_four`, `A268298.central_ratio`, `A268298.central_four`, `A268298.central_small_odd`, `A268298.central_opponent_sign`, `A268298.central_stride`, `A268298.central_four_tight`, `A268298.central_eight_tight`, `A268298.small_seventh_test`, `A268298.seventh_restriction`, `A268298.ten_gap_remainder`, `A268298.double_remainder`, `A268298.double_mag_remainder`, `A268298.double_window_with_tail`, `A268298.UV_pure_step`, `A268298.UV_pure_mono`, `A268298.UV_low_half`, `A268298.UV_high_half`, `A268298.double_tail_exclude`, `A268298.mag_four_steps`, `A268298.small_remainder`, `A268298.two_peak_tail`, `A268298.double_peaks`, `A268298.central_double`, `A268298.rough_twice_gap`, `A268298.near_central_ratio`, `A268298.near_central_size`, `A268298.twice_peak_all`, `A268298.below_thirtytwo`, `A268298.close_pair_exclude`, `A268298.divisor_twice_bound`, `A268298.twice_rough_large`, `A268298.twice_rough_small`, `A268298.twice_rough`, `A268298.central_double_prime`, `A268298.end_ratio`, `A268298.end_terms`, `A268298.strict_slope`, `A268298.H_strict_step`, `A268298.H_strict`, `A268298.H_twentyseven`, `A268298.penultimate`, `A268298.last_three`, `A268298.long_prefix`, `A268298.dyadic_tail`, `A268298.dyadic_low`, `A268298.dyadic_all`, `A268298.dyadic_range`, `A268298.high_dyadic`, `A268298.null_shift`, `A268298.null_three`, `A268298.null_power`, `A268298.last_floor`, `A268298.last_lucas`, `A268298.period_null`, `A268298.odd_step`, `A268298.band_early`, `A268298.band_late`, `A268298.null_at_boundary`, `A268298.period_band`, `A268298.one_period_band`, `A268298.seventh_class`, `A268298.shift_last`, `A268298.shift_upper`, `A268298.shift_good`, `A268298.cube_mod_nine`, `A268298.geom_mod_nine`, `A268298.geom_weight`, `A268298.scaled_good`, `A268298.period_weight`, `A268298.scaled_other_three`, `A268298.factor_weight`, `A268298.sum_at_multiples`, `A268298.sum_weights`, `A268298.weight_period`, `A268298.null_at_square`, `A268298.weight_top_twelve`, `A268298.lower_twelve`, `A268298.cofactor_fourteenth`, `A268298.geom_three`, `A268298.geom_tower`, `A268298.harmonic_dvd`, `A268298.harmonic_check`, `A268298.geom_power_dvd`, `A268298.geom_harmonic`, `A268298.harmonic_good`, `A268298.harmonic_weight`, `A268298.harmonic_other`, `A268298.harmonic_factor`, `A268298.harmonic_sum`, `A268298.harmonic_period`, `A268298.harmonic_length`, `A268298.harmonic_top`, `A268298.harmonic_pure`, `A268298.harmonic_front`, `A268298.odd_harmonic_check`, `A268298.harmonic_transfer`, `A268298.odd_endpoint_algebra`, `A268298.odd_top_length`, `A268298.period_plus`, `A268298.odd_harmonic_force`, `A268298.top_pattern`, `A268298.nine_near_small`, `A268298.nine_far_bin`, `A268298.nine_far`, `A268298.nine_increment`, `A268298.nine_step_ratio`, `A268298.eighteen_step_ratio`, `A268298.nine_increase`, `A268298.nine_near`, `A268298.nine_cut`, `A268298.narrow_opposition`, `A268298.any_dense`, `A268298.cross_nine_intro`, `A268298.odd_nine`, `A268298.factor_lengths`, `A268298.length_spacing`, `A268298.close_lengths`, `A268298.length_window`, `A268298.even_length_bound`, `A268298.balanced_length`, `A268298.mass_lt`, `A268298.tailBound`, `A268298.above_bound`, `A268298.chain_cut`, `A268298.even_margin`, `A268298.even_block_margin`, `A268298.chain_mass_neg`, `A268298.chain_mass_pos`, `A268298.chain_sum`, `A268298.signed_sum_lt`, `A268298.chain_exclude`, `A268298.half_split`, `A268298.length_blocks`, `A268298.chain_length`, `A268298.chain_length_neg`, `A268298.chain_length_pos`, `A268298.split_product`, `A268298.any_length_window`, `A268298.odd_any_length`, `A268298.adjusted_sum`, `A268298.chain_value`, `A268298.chainPart_bounds`, `A268298.strong_grow`, `A268298.chainPart_lower`, `A268298.mag_twice_bound`, `A268298.chainPart_upper`, `A268298.chainPart_gap`, `A268298.not_three_pow2`, `A268298.split_pair`, `A268298.split_shift`, `A268298.Leader.pos`, `A268298.Leader.size`, `A268298.make_leader`, `A268298.chain_leader`, `A268298.Leader.prox`, `A268298.ratio_three_bins`, `A268298.ratio_three_mag`, `A268298.leader_triple_ratio`, `A268298.leader_triple`, `A268298.chain_residual`, `A268298.chain_prime`, `A268298.large_chain`, `A268298.chain_prime_large`, `A268298.prime_dyad_test`, `A268298.chain_prime_small`, `A268298.prime_dyad`, `A268298.exp_quad`, `A268298.slope_quad`, `A268298.quad_weight`, `A268298.quad_bins`, `A268298.quad_mags`, `A268298.Leader.eight`, `A268298.Leader.near`, `A268298.extreme_cost`, `A268298.balanced_extremes`, `A268298.card_anti_le`, `A268298.make_near`, `A268298.sum_near`, `A268298.chain_near`, `A268298.rate_num_pos`, `A268298.rate_den_pos`, `A268298.rate_bin`, `A268298.rate_prev`, `A268298.rate_bound`, `A268298.rate_exp`, `A268298.rateLimit_pos`, `A268298.rate_cross`, `A268298.rate_sep`, `A268298.rate_val`, `A268298.rate_val_pair`, `A268298.rate_data`, `A268298.rate_injective`, `A268298.abs_scaled_base`, `A268298.abs_scaled`, `A268298.scaled_separate`, `A268298.separated_sum`, `A268298.scaled_sum`, `A268298.above_scaled`, `A268298.mass_twice_lt`, `A268298.region_lower`, `A268298.scale_criterion`, `A268298.large_dvd_pow`, `A268298.prime_common`, `A268298.prime_scale`, `A268298.scale_exp_suffices`, `A268298.exponent_large`, `A268298.large_dvd_succ`, `A268298.prime_common_succ`, `A268298.even_scale`, `A268298.prime_free_pow`, `A268298.prime_bound_large`, `A268298.factor_limits`, `A268298.finite_prime_powers`, `A268298.geom_unit_test`, `A268298.geom_test_23`, `A268298.geom_test_46`, `A268298.quotient_geom_eq`, `A268298.quotient_geom_mod`, `A268298.geom243_period`, `A268298.short_geom`, `A268298.geoWeight_eq`, `A268298.geoWeight_mod`, `A268298.geoTable_mod`, `A268298.geoValue_mod`, `A268298.geo_nonzero`, `A268298.geo_end`, `A268298.geo_end_mod`, `A268298.geo_term`, `A268298.geo_front`, `A268298.geo_join`, `A268298.geo_result`, `A268298.small_23_test`, `A268298.top_23`, `A268298.top_46`, `A268298.geom_test_17`, `A268298.geom_test_47`, `A268298.geom_test_51`, `A268298.odd_geo_nonzero`, `A268298.geoLast_eq`, `A268298.geoLast_nine`, `A268298.geo_end_three`, `A268298.geo_odd_end`, `A268298.stride_sum`, `A268298.stride_geo_term`, `A268298.stride_inner`, `A268298.stride_front`, `A268298.stride_cancel`, `A268298.top_fine`, `A268298.stride_result`, `A268298.geo_off`, `A268298.top_51`, `A268298.small_17_test`, `A268298.small_47_test`, `A268298.top_17`, `A268298.top_47`, `A268298.sumWeights_eq`, `A268298.tall_factor_1269`, `A268298.tall_test_1269`, `A268298.tall_factor_10773`, `A268298.tall_test_10773`, `A268298.geom_tall`, `A268298.geom_tall_mul`, `A268298.tall_last`, `A268298.geo_end_precise`, `A268298.tall_rear`, `A268298.tall_other`, `A268298.tall_off`, `A268298.tall_term`, `A268298.stride_range`, `A268298.tall_front`, `A268298.tall_fine`, `A268298.tall_top`, `A268298.top_1269`, `A268298.top_10773`, `A268298.top_progressions`, `A268298.top_seven`, `A268298.long_factor_133`, `A268298.long_test_133`, `A268298.long_factor_141`, `A268298.long_test_141`, `A268298.long_factor_399`, `A268298.long_test_399`, `A268298.long_factor_1197`, `A268298.long_test_1197`, `A268298.three_lift_diff`, `A268298.three_power_diff`, `A268298.geom_triple_diff`, `A268298.geom_lift`, `A268298.geom_two_expand`, `A268298.geo_product_lift`, `A268298.geom_lift_even`, `A268298.geo_weight_lift`, `A268298.geo_transfer`, `A268298.geom_cycle`, `A268298.test_geom_eq`, `A268298.long_geom_weight`, `A268298.long_table_mod`, `A268298.long_value_mod`, `A268298.long_nonzero`, `A268298.long_geo_term`, `A268298.long_front`, `A268298.long_top`, `A268298.top_three_left`, `A268298.big_test_start`, `A268298.big_factor`, `A268298.big_test_mid`, `A268298.big_test_last`, `A268298.block_rem_eq`, `A268298.geom_division`, `A268298.binary_geom_eq`, `A268298.big_value_eq`, `A268298.exact_test_3591`, `A268298.big_nonzero`, `A268298.choose_shift_lt`, `A268298.big_end_shift`, `A268298.big_weight`, `A268298.endpoint_3591`, `A268298.front_last_3591`, `A268298.front_3591`, `A268298.strict_top_gap`, `A268298.top_3591`, `A268298.top_pair`, `A268298.weighted_front_shift`, `A268298.weighted_tall_term`, `A268298.uniform_front`, `A268298.end_five_shift`, `A268298.uniform_rear`, `A268298.uniform_gap`, `A268298.uniform_top`, `A268298.uniform_1269`, `A268298.uniform_10773`, `A268298.check_3591`, `A268298.check_other_windows`, `A268298.uniform_seven`, `A268298.odd_window_fail`, `A268298.upper_pair`, `A268298.lift_value_eq`, `A268298.lift_test`, `A268298.lift_factor_16`, `A268298.lift_factor_423`, `A268298.pair_test_16_4_2`, `A268298.pair_test_16_7_32`, `A268298.pair_test_16_7_56`, `A268298.pair_test_16_9_275`, `A268298.pair_test_16_9_704`, `A268298.lift_residue_16`, `A268298.pair_test_423_3_2`, `A268298.pair_test_423_5_8`, `A268298.pair_test_423_5_20`, `A268298.pair_test_423_6_116`, `A268298.pair_test_423_6_155`, `A268298.lift_residue_423`, `A268298.pair_weight`, `A268298.pair_16_weights`, `A268298.pair_423_weights`, `A268298.pair_last`, `A268298.pair_front`, `A268298.pair_exact`, `A268298.upper_residues`, `A268298.forty_growth`, `A268298.forty_upper`, `A268298.forty_lower`, `A268298.forty_gap`, `A268298.step_update`, `A268298.forty_step`, `A268298.forty_tall_term`, `A268298.forty_off`, `A268298.forty_front`, `A268298.forty_rear`, `A268298.forty_residue`, `A268298.forty_data`, `A268298.forty_top`, `A268298.tall_factor_51`, `A268298.forty_test_51`, `A268298.forty_51`, `A268298.forty_test_1269`, `A268298.forty_1269`, `A268298.forty_test_10773`, `A268298.forty_10773`, `A268298.forty_seven`, `A268298.check_forty_windows`, `A268298.forty_window_fail`, `A268298.forty_main`, `A268298.large_check_16`, `A268298.large_check_423`, `A268298.large_window_fail`, `A268298.top_limit`, `A268298.semi_variable`, `A268298.variable_cubic`, `A268298.semi_digit`, `A268298.variable_digit`, `A268298.D_pred`, `A268298.F_deeper`, `A268298.F_deeper_hi`, `A268298.odd_last_low`, `A268298.odd_last_high`, `A268298.odd_seed`, `A268298.inner_odd_second`, `A268298.odd_endpoint_second`, `A268298.odd_second`, `A268298.lucas_degree_one`, `A268298.partial_step`, `A268298.choose_harm`, `A268298.coeff_partial_harm`, `A268298.odd_harmonic_digit`, `A268298.cube_digit_data`, `A268298.odd_cube_harm`, `A268298.tableMod_pos`, `A268298.tableMod_coprime`, `A268298.tableMod_avoid`, `A268298.tableMod_totient`, `A268298.avoidsBlock_sum`, `A268298.tableMod_mean`, `A268298.avoidsBlock_mul`, `A268298.tableMod_pair`, `A268298.tableWeight_mean`, `A268298.tableWeight_pos`, `A268298.tableWeight_inv`, `A268298.weighted_card`, `A268298.weighted_image`, `A268298.tableEntries_sub`, `A268298.tableEntries_weighted`, `A268298.tableEntries_prod`, `A268298.tableLoss_est`, `A268298.tableLoss_prod`, `A268298.recip_mass_large`, `A268298.tableDecay`, `A268298.product_size_of_min`, `A268298.power_product`, `A268298.solution_product`, `A268298.square_cover`, `A268298.table_count`, `A268298.level_density_bound`, `A268298.level_density_zero`, `A268298.counterexample_density_zero`, `A268298.short_good`, `A268298.short_weight`, `A268298.short_test`, `A268298.short_bound`, `A268298.short_period`, `A268298.short_front`, `A268298.short_length`, `A268298.short_force`, `A268298.brief_off`, `A268298.brief_term`, `A268298.brief_front`, `A268298.brief_top`, `A268298.brief_cancel`, `A268298.checkWeights_dvd`, `A268298.brief_factor_153`, `A268298.brief_test_153`, `A268298.brief_residue_153`, `A268298.brief_factor_11421`, `A268298.brief_test_11421`, `A268298.brief_residue_11421`, `A268298.brief_factor_32319`, `A268298.brief_test_32319`, `A268298.brief_residue_32319`, `A268298.brief_gcd`, `A268298.brief_step`, `A268298.brief_choices`, `A268298.brief_none`, `A268298.brief_read`, `A268298.brief_compare`, `A268298.brief_low_5`, `A268298.brief_low_11`, `A268298.brief_high_11`, `A268298.brief_low_17`, `A268298.brief_high_17`, `A268298.brief_low_23`, `A268298.brief_high_23`, `A268298.brief_low_29`, `A268298.brief_high_29`, `A268298.brief_mass`, `A268298.brief_small`, `A268298.brief_band`, `A268298.brief_big_check`, `A268298.brief_small_check`, `A268298.brief_one_check`, `A268298.brief_digits`, `A268298.brief_first`, `A268298.brief_one`, `A268298.brief_no_top`, `A268298.any_front`, `A268298.any_rear`, `A268298.any_term`, `A268298.any_cancel`, `A268298.any_top`, `A268298.upper_pair_weight`, `A268298.upper_pair_weight_product`, `A268298.pair_nine_scale`, `A268298.pair_lift`, `A268298.pair_equal_lift`, `A268298.pair_mixed_lift`, `A268298.pair_lift_induct`, `A268298.pair_equal_all`, `A268298.pair_mixed_all`, `A268298.pair_last_digit`, `A268298.pair_two_test`, `A268298.pair_two_impossible`, `A268298.pair_upper_class`, `A268298.square_small_test`, `A268298.square_base`, `A268298.square_early_weight`, `A268298.square_far_weight`, `A268298.square_early`, `A268298.square_top_step`, `A268298.square_bot_step`, `A268298.square_drop`, `A268298.square_mid_sum`, `A268298.square_mid_point`, `A268298.square_early_sum`, `A268298.square_mid_total`, `A268298.square_far_total`, `A268298.square_loss_total`, `A268298.square_coeff`, `A268298.odd_square_crossing`, `A268298.square_coprime`, `A268298.square_ratio_prime`, `A268298.square_blocks`, `A268298.square_factor_lengths`, `A268298.narrow_tail`, `A268298.middle_narrow`, `A268298.pq_three_free`, `A268298.pq_equation`, `A268298.pq_lucas`, `A268298.pq_small_check`, `A268298.pq_first`, `A268298.pq_polynomial`, `A268298.pq_high_dvd`, `A268298.pq_low_dvd`, `A268298.pq_rows_0`, `A268298.pq_rows_64`, `A268298.pq_rows_128`, `A268298.pq_rows_192`, `A268298.pq_rows_512`, `A268298.pq_rows_832`, `A268298.pq_shorts`, `A268298.pq_remainder`, `A268298.pq_table_member`, `A268298.pq_line_member`, `A268298.pq_exclude`, `A268298.pq_adjacent`, `A268298.pq_bounds`, `A268298.pq_small_result`, `A268298.pq_low_result`, `A268298.pq_high_result`, `A268298.pq_range`, `A268298.pq_two`, `A268298.pq_rows_all`, `A268298.prime_times_square`, `A268298.pq_eight`, `A268298.pq_free`, `A268298.pq_seed`, `A268298.pq_seed_lt`, `A268298.pq_seed_auto`, `A268298.pq_power_bounds`, `A268298.pq_mod`, `A268298.pq_fail`, `A268298.pq_test_odd`, `A268298.pq_test_even`, `A268298.middle_third`, `A268298.pq_odd_adj`, `A268298.pq_odd_shape`, `A268298.pq_odd_choose`, `A268298.pq_odd_lead`, `A268298.pq_odd_test`, `A268298.pq_between`, `A268298.pq_odd_big`, `A268298.pq_odd_finite`, `A268298.pq_odd_five`, `A268298.pq_odd_done`, `A268298.G_next_sq`, `A268298.inner_four_sq`, `A268298.pq_fourth_mod`, `A268298.pq_second_mod`, `A268298.pq_even_algebra`, `A268298.pq_avoid_front`, `A268298.pq_four_front`, `A268298.pq_even_adj`, `A268298.pq_even_shape`, `A268298.pq_even_finite`, `A268298.pq_even_low`, `A268298.pq_even_done`, `A268298.prime_between_powers`, `A268298.chain_injective`, `A268298.chain_count`, `A268298.chain_triple`, `A268298.chain_four`, `A268298.chain_bounds`, `A268298.chain_center`, `A268298.prime_pair_nonsquare`, `A268298.rough_prime_times_power`, `A268298.rough_square_times_odd`, `A268298.RelUnit.refl`, `A268298.RelUnit.symm`, `A268298.RelUnit.trans`, `A268298.RelUnit.scale`, `A268298.RelUnit.cancel`, `A268298.RelUnit.factor`, `A268298.RelUnit.dvd`, `A268298.RelUnit.modEq`, `A268298.F_down_step`, `A268298.F_up_step`, `A268298.rel_down_step`, `A268298.rel_up_step`, `A268298.rel_down_pow`, `A268298.rel_up_pow`, `A268298.rel_front`, `A268298.rel_rear`, `A268298.rel_front_block`, `A268298.rel_rear_block`, `A268298.rel_mod_scale`, `A268298.rel_difference`, `A268298.relative_sum`, `A268298.rel_pair_sum`, `A268298.rel_pair_front`, `A268298.rel_pair_rear`, `A268298.rel_middle_shift`, `A268298.rel_middle`, `A268298.rel_transfer`, `A268298.rel_link`, `A268298.rel_middle_one`, `A268298.rel_middle_mixed`, `A268298.rel_middle_two`, `A268298.fiveCheck_all`, `A268298.fiveCheck_large`, `A268298.five_residue`, `A268298.fiveR_test`, `A268298.fiveR_reduce`, `A268298.five_mod_end`, `A268298.five_pair_eq`, `A268298.five_error`, `A268298.five_step`, `A268298.five_early`, `A268298.five_upper`, `A268298.five_high`, `A268298.five_lower`, `A268298.five_exp`, `A268298.five_range`, `A268298.five_intervals`, `A268298.five_arch`, `A268298.five_times_prime`, `A268298.eleven_error`, `A268298.eleven_step`, `A268298.eleven_early`, `A268298.eleven_asc`, `A268298.eleven_window`, `A268298.eleven_mid`, `A268298.eleven_high`, `A268298.elevenCheck_all`, `A268298.elevenCheck_large`, `A268298.eleven_test`, `A268298.eleven_fail`, `A268298.eleven_times_prime`, `A268298.sev_three_cancel`, `A268298.sev_front`, `A268298.sev_odd`, `A268298.sev_sum`, `A268298.sev_initial`, `A268298.sev_K`, `A268298.sev_E`, `A268298.sev_alg`, `A268298.sev_upper`, `A268298.sev_lower`, `A268298.seventh_fifth_digit`, `A268298.rel_middle_other`, `A268298.rel_middle_order`, `A268298.rel_table`, `A268298.rel_middle_row`, `A268298.rel_middle_rows`, `A268298.even_rel_endpoint`, `A268298.even_rel_digit`, `A268298.central_even_approx`, `A268298.central_even_small`, `A268298.even_fourth_seed`, `A268298.even_fourth`, `A268298.small_band_impossible`, `A268298.even_fourth_digit`, `A268298.even_offset`, `A268298.even_refined_five`, `A268298.cancel_short`, `A268298.reflect_first`, `A268298.reflect_eq`, `A268298.refl_scale`, `A268298.reflect_double`, `A268298.double_Ico`, `A268298.double_sum`, `A268298.refl_total`, `A268298.reflect_congruence`, `A268298.central_even_strong`, `A268298.central_even_residue`, `A268298.even_precision`, `A268298.even_deep_offset`, `A268298.even_refined_seven`, `A268298.mag_four`, `A268298.mag_total_four`, `A268298.mag_asc`, `A268298.mag_leader`, `A268298.mag_unequal`, `A268298.mag_needed`, `A268298.logWeightDeriv`, `A268298.binEntropy_deriv`, `A268298.entDiff_deriv`, `A268298.entSlope_deriv`, `A268298.entCurve_bound`, `A268298.convex_of_slopes`, `A268298.ent_convex`, `A268298.ent_width`, `A268298.ent_log_drop`, `A268298.ent_fall`, `A268298.ent_span`, `A268298.ent_rate_log`, `A268298.ent_rate_cmp`, `A268298.mag_factor`, `A268298.ent_from_close`, `A268298.EntPair.height`, `A268298.EntPair.h_span`, `A268298.EntPair.y_span`, `A268298.ent_cover`, `A268298.ent_card_size`, `A268298.ent_card_image`, `A268298.ent_y_card`, `A268298.ent_h_card`, `A268298.ent_harm_cover`, `A268298.ent_hyper_two`, `A268298.ent_hyper_three`, `A268298.ent_small_g`, `A268298.ent_large_g`, `A268298.ent_cover_both`, `A268298.ent_estimate`, `A268298.ent_needed`, `A268298.level_power_bound`, `A268298.choose_negative`, `A268298.choose_neg_shift`, `A268298.choose_low_vanish`, `A268298.choose_neg_drop`, `A268298.choose_mid_two`, `A268298.two_choose_scale`, `A268298.choose_neg_four`, `A268298.two_parity`, `A268298.two_last`, `A268298.two_next`, `A268298.two_early`, `A268298.neg_choose_swap`, `A268298.twoBase_swap`, `A268298.twoBase_zero`, `A268298.twoDelta_sum`, `A268298.twoDelta_force`, `A268298.dy_front`, `A268298.dy_pair`, `A268298.dy_interior`, `A268298.dy_edge`, `A268298.dy_interior_dvd`, `A268298.dy_digits`, `A268298.sign_small`, `A268298.sign_mod`, `A268298.sign_plus`, `A268298.sign_residue`, `A268298.sign_unique`, `A268298.sign_drop`, `A268298.sign_test`, `A268298.sign_flip`, `A268298.sign_large_prime`, `A268298.sign_large_three`, `A268298.sign_next`, `A268298.sign_next_prime`, `A268298.sign_next_three`, `A268298.choose_top_step`, `A268298.choose_trim`, `A268298.rate_trim`, `A268298.rate_upper_two`, `A268298.rate_five`, `A268298.rate_twelve`, `A268298.rate_middle`, `A268298.rate_eleven`, `A268298.dy_value`, `A268298.dy_three_bound`, `A268298.dy_three_lower`, `A268298.dy_rate_test`, `A268298.dy_six_calc`, `A268298.dy_six`, `A268298.dy_nine`, `A268298.dy_no_next`, `A268298.dy_mod_three`, `A268298.dy_coeff`, `A268298.dy_middle`, `A268298.dy_middle_exclusion`, `A268298.choose_trim6`, `A268298.rate_trim6`, `A268298.rate_five6`, `A268298.rate_lower_five`, `A268298.dy_short_upper`, `A268298.dy_short_three`, `A268298.dy_short`, `A268298.dy_few`, `A268298.dy_few_calc`, `A268298.dy_low_digit`, `A268298.dy_low_next`, `A268298.dy_low_options`, `A268298.dy_low_few`, `A268298.dy_low_exclusion`, `A268298.dy_first_two`, `A268298.dy_seven`, `A268298.even_anti`, `A268298.odd_zero_reduce`, `A268298.fac_extend`, `A268298.bin_ratio`, `A268298.mag_ratio`, `A268298.mag_divides`, `A268298.mag_pair_lower`, `A268298.tri_third`, `A268298.tri_mag`, `A268298.tri_needed`, `A268298.bell_slope_deriv`, `A268298.bell_deriv`, `A268298.bell_second`, `A268298.bell_curve`, `A268298.bell_chord`, `A268298.bell_distance`, `A268298.bell_rate_cmp`, `A268298.bell_eval`, `A268298.bell_spread`, `A268298.mag_spread`, `A268298.bell_gap`, `A268298.bell_negative`, `A268298.tune_start`, `A268298.tune_curve`, `A268298.tune_points`, `A268298.tune_main`, `A268298.Tight.span`, `A268298.EntPair.tight`, `A268298.count_layer`, `A268298.count_split`, `A268298.count_ident`, `A268298.slope_sep`, `A268298.slope_inj`, `A268298.small_ratio_card`, `A268298.tight_card`, `A268298.divisor_window`, `A268298.clump_scale`, `A268298.clump_width`, `A268298.clump_u`, `A268298.clump_t`, `A268298.clump_fixed`, `A268298.clump_sum`, `A268298.clump_card`, `A268298.clustered_card`, `A268298.clump_ordered`, `A268298.clump_from`, `A268298.small_ratio_reduce`, `A268298.clustered_from`, `A268298.clump_spread`, `A268298.count_short_product`, `A268298.EntPair.y_wide`, `A268298.count_y_wide`, `A268298.count_long_gap`, `A268298.count_ratio_row`, `A268298.count_ratio`, `A268298.ent_from_pair`, `A268298.short_choice`, `A268298.tri_route`, `A268298.tri_raw`, `A268298.triLog_bound`, `A268298.tri_estimate`, `A268298.square_or_triple`, `A268298.square_triple_card`, `A268298.tri_level`, `A268298.level_four_fifths`, `A268298.sign_two_units`, `A268298.gen_rel_up_step`, `A268298.gen_rel_up_pow`, `A268298.gen_rel_rear`, `A268298.exactTwo.modEq`, `A268298.exactTwo_iff`, `A268298.exactTwo_move`, `A268298.exactTwo_neg`, `A268298.exactTwo_mul`, `A268298.exactTwo_div`, `A268298.exactTwo_rel`, `A268298.exactTwo_pow`, `A268298.exactTwo_unit`, `A268298.exactTwo_scale`, `A268298.exactTwo_bump`, `A268298.dy_seed_one`, `A268298.dy_seed_three`, `A268298.dy_transfer`, `A268298.dy_transfer_one`, `A268298.dy_transfer_three`, `A268298.dy_den_three`, `A268298.dy_den_upper`, `A268298.dy_den_pair`, `A268298.dy_den_first`, `A268298.dy_den_second`, `A268298.dy_den_one`, `A268298.dy_den_five`, `A268298.dy_eleven_calc`, `A268298.dy_den_class`, `A268298.dy_digits_odd`, `A268298.dy_mod_odd`, `A268298.rate_five_late`, `A268298.rate_seven`, `A268298.rate_nine_ten`, `A268298.dy_odd_test`, `A268298.dy_odd_low_digit`, `A268298.odd_few_9_23`, `A268298.odd_few_7_7`, `A268298.odd_few_7_223`, `A268298.odd_few_5_7`, `A268298.odd_few_3_7`, `A268298.dy_odd_low_options`, `A268298.dy_odd_low`, `A268298.dy_coeff_odd`, `A268298.dy_middle_odd`, `A268298.dy_middle_odd_exclusion`, `A268298.dy_odd_seven`, `A268298.dy_all_seven`, `A268298.dy_odd_delta`, `A268298.dy_odd_last`, `A268298.dy_odd_seed`, `A268298.dy_odd_transfer`, `A268298.dy_odd_bound`, `A268298.dy_odd_den`, `A268298.dy_three_all`, `A268298.bin_entropy_scale`, `A268298.ent_diff_scale`, `A268298.local_ent_y`, `A268298.local_ent_x`, `A268298.local_card`, `A268298.local_count`, `A268298.local_leaf_card`, `A268298.local_sum`, `A268298.local_group_card`, `A268298.local_cluster_card`, `A268298.LocalWing.enlarge`, `A268298.local_ordered`, `A268298.local_from`, `A268298.LocalWing.scale`, `A268298.local_reduce`, `A268298.local_weight`, `A268298.local_spread_radius`, `A268298.local_branch`, `A268298.local_close`, `A268298.local_count_short`, `A268298.local_short_choice`, `A268298.local_route`, `A268298.local_far_y`, `A268298.local_far_card`, `A268298.local_long_card`, `A268298.local_narrow_row`, `A268298.local_narrow_card`, `A268298.local_raw`, `A268298.localLog_bound`, `A268298.local_estimate`, `A268298.local_square_card`, `A268298.local_level`, `A268298.level_three_quarters`, `A268298.slope_rat_cop`, `A268298.slope_rat`, `A268298.bounded_pair`, `A268298.fixed_scale_exists`, `A268298.ent_scale_gh`, `A268298.fc_gap`, `A268298.fc_g_size`, `A268298.fc_ent_y`, `A268298.fc_ent_x`, `A268298.fc_cost_base`, `A268298.fc_far_sq`, `A268298.fc_x_card`, `A268298.fc_y_card`, `A268298.fc_card_image`, `A268298.fc_row_card`, `A268298.fc_key_card`, `A268298.fc_triple`, `A268298.fc_extract`, `A268298.fc_upper`, `A268298.fc_log_pos`, `A268298.fc_of_close`, `A268298.fc_sequence_close`, `A268298.fc_uniform`, `A268298.fc_box_card`, `A268298.fc_encode`, `A268298.fc_box_extract`, `A268298.fc_box_close`, `A268298.fc_key_sharp`, `A268298.fc_sharp`, `A268298.fc_div_dyadic`, `A268298.fc_log_dyadic`, `A268298.dy_prime_count`, `A268298.fc_multiple`, `A268298.fc_div_sum`, `A268298.fc_sequence_prime`, `A268298.fc_slice`, `A268298.fc_log_le`, `A268298.fc_large_count`, `A268298.large_prime_level`, `A268298.fc_top_unique`, `A268298.fc_top_card`, `A268298.fc_top_or_large`, `A268298.semiprime_level`, `A268298.pc_band`, `A268298.pc_width`, `A268298.pc_row`, `A268298.pure_level_card`, `A268298.six_table`, `A268298.middle_no_six`, `A268298.sr_more_table`, `A268298.middle_no_nine`, `A268298.variable_plus`, `A268298.semi_lucas_check`, `A268298.sr_edge`, `A268298.sr_div_cases`, `A268298.sr_front`, `A268298.sr_after`, `A268298.bit_step_valid`, `A268298.log_bits_bound`, `A268298.log_bits_ratio`, `A268298.log_bits_lo`, `A268298.log_bits_hi`, `A268298.bits_entropy_lo`, `A268298.bits_entropy_hi`, `A268298.sr_cert311`, `A268298.sr_cert347`, `A268298.entropy_upper_cert`, `A268298.entropy_abs_cert`, `A268298.sr_mag`, `A268298.sr_entropy`, `A268298.sr_slope`, `A268298.sr_slope_diff`, `A268298.sr_slope_abs`, `A268298.sr_ent_div`, `A268298.sr_scale`, `A268298.sr_log_small`, `A268298.sr_log_large`, `A268298.sr_pair_cert`, `A268298.sr_delta`, `A268298.sr_delta_nat`, `A268298.sr_quotient`, `A268298.sr_delta_large`, `A268298.sr_range_check`, `A268298.sr_range`, `A268298.sr_below`, `A268298.taK_eq`, `A268298.taK_zero`, `A268298.taK_nonneg`, `A268298.taK_le`, `A268298.taK_ge`, `A268298.taK_one`, `A268298.taK_tail`, `A268298.taWave_cont`, `A268298.taWave_norm`, `A268298.taWave_re`, `A268298.taWave_RL`, `A268298.taK_cont`, `A268298.ta_cont_aux`, `A268298.taErr_cont`, `A268298.taErr_small`, `A268298.taTwo_norm`, `A268298.taTwo_re`, `A268298.taTwo_int`, `A268298.taTwo_inner`, `A268298.taPole_eq`, `A268298.taPole_int`, `A268298.taPole_upper`, `A268298.taPole_lower`, `A268298.taCoef_nonneg`, `A268298.ta_sum`, `A268298.ta_sum_coef`, `A268298.ta_term`, `A268298.ta_term_wave`, `A268298.ta_series_aux`, `A268298.ta_wave_integral`, `A268298.taAux_cont_s`, `A268298.taPole_cont`, `A268298.ta_wave_sum`, `A268298.ta_mass`, `A268298.taLeft_sum`, `A268298.taLeft_pos`, `A268298.taK_limit`, `A268298.taRest_sum`, `A268298.taRest_limit`, `A268298.taCoef_le`, `A268298.taCoef_nonprime`, `A268298.taCoef_prime`, `A268298.taPrime_pos`, `A268298.taPrime_sum`, `A268298.ta_point`, `A268298.ta_force`, `A268298.ta_prime_interval`, `A268298.ta_rel_interval`, `A268298.ta_lucas`, `A268298.ta_carry`, `A268298.ta_pick`, `A268298.ta_pick_shift`, `A268298.ta_double`, `A268298.ta_log_sqrt`, `A268298.ta_choose_log`, `A268298.ta_common_large`, `A268298.ta_common`, `A268298.fixed_semiprime_large`, `A268298.tf_choose`, `A268298.tf_inv_pow`, `A268298.tf_choose_small`, `A268298.tf_div_info`, `A268298.tf_base_term`, `A268298.tf_base_limit`, `A268298.tf_choose_cmp`, `A268298.tf_choose_between`, `A268298.tf_abs_F`, `A268298.tf_hole`, `A268298.tf_hole_max`, `A268298.tf_base_abs`, `A268298.tf_base_scale`, `A268298.tf_scaled_choose`, `A268298.tf_factor`, `A268298.tf_between`, `A268298.tf_seq_left`, `A268298.tf_seq_right`, `A268298.tf_base_ne`, `A268298.tf_base_ne_pair`, `A268298.tf_thin_congr`, `A268298.tf_thin_add`, `A268298.tf_thin_poly`, `A268298.tf_base_thin`, `A268298.tf_weight`, `A268298.tf_weight_small`, `A268298.tf_seq_pred`, `A268298.tf_thin_F`, `A268298.tf_thin_G`, `A268298.tfSel_unique`, `A268298.tf_part_props`, `A268298.tf_part_eq`, `A268298.tf_part_dvd`, `A268298.tf_mod`, `A268298.tf_cross_dvd`, `A268298.tf_good_dvd`, `A268298.tf_cross_open`, `A268298.tf_good_open`, `A268298.tf_offset_good`, `A268298.tf_offset_event`, `A268298.tf_repeat`, `A268298.tf_point`, `A268298.tf_window`, `A268298.tf_dist`, `A268298.tf_interval`, `A268298.tf_thin_exclude`, `A268298.tf_seq_exclude`, `A268298.tf_seq_bounds`, `A268298.fixed_cofactor_prime`, `A268298.tm_exp_four_three`, `A268298.tm_exp_ratio8`, `A268298.tm_binom_compare8`, `A268298.tm_mag_step8`, `A268298.tm_mag_total`, `A268298.tm_signed_sparse`, `A268298.tm_thin_mul`, `A268298.tm_thin_le`, `A268298.tm_thin_one`, `A268298.tm_thin_sum`, `A268298.tm_thin_close`, `A268298.tm_choose_exp`, `A268298.tm_sqrt_frac`, `A268298.tm_choose_est`, `A268298.tm_thin_small`, `A268298.tm_ratio_rev`, `A268298.tm_ratio_trans`, `A268298.tm_ratio_add`, `A268298.tm_ratio_sum`, `A268298.tm_ratio_sign`, `A268298.tm_lim_sub`, `A268298.tm_lim_min`, `A268298.tm_choose_identity`, `A268298.tm_ratio_choose_le`, `A268298.tm_ratio_choose`, `A268298.tm_thin_primes`, `A268298.tm_ratio_primes`, `A268298.tm_repeat`, `A268298.tm_carry_open`, `A268298.tm_carry_shift`, `A268298.tm_shift`, `A268298.tm_carry_mod`, `A268298.tm_interval`, `A268298.tm_not_dvd`, `A268298.tm_avoid`, `A268298.tm_y`, `A268298.tm_k`, `A268298.tm_gap_real`, `A268298.tm_coef`, `A268298.tm_end_thin`, `A268298.tm_sparse_sum`, `A268298.tm_carry_neg`, `A268298.tm_inside_dvd`, `A268298.tm_inside_zero`, `A268298.tm_negative_flip`, `A268298.tm_split`, `A268298.tm_y_bound`, `A268298.tm_cluster_ratio`, `A268298.tm_cluster_zero`, `A268298.tm_impossible`, `A268298.tm_three`, `A268298.tmG_exact`, `A268298.tmG_bound_aux`, `A268298.tmG_bound`, `A268298.tm_row_props`, `A268298.tm_row_factor`, `A268298.tm_row_q`, `A268298.tm_row_inj`, `A268298.tm_row_sum`, `A268298.tm_fixed_index`, `A268298.tm_row_pos`, `A268298.tm_root_limit`, `A268298.tm_row_low`, `A268298.tm_row_mate`, `A268298.tm_no_rows`, `A268298.tm_no_seq`, `A268298.tm_card`, `A268298.tm_one_count`, `A268298.fixed_exponent_bounded_divisors`, `A268298.tm_fixed_k_count`, `A268298.bounded_divisors`, `A268298.tm_factors_card`, `A268298.bounded_prime_factors`, `A268298.th_top`, `A268298.th_bot`, `A268298.th_rate`, `A268298.th_compare`, `A268298.th_short`, `A268298.th_pair`, `A268298.th_sparse`, `A268298.th_constraints`, `A268298.th_sum`, `A268298.th_all_zero`, `A268298.th_prime`, `A268298.th_row_index`, `A268298.th_move`, `A268298.th_low`, `A268298.th_mate`, `A268298.th_no_rows`, `A268298.th_no_seq`, `A268298.th_one_count`, `A268298.variable_prime_divisor`, `A268298.variable_min_fac`, `A268298.tw_sparse_mag`, `A268298.tw_sparse`, `A268298.tw_off`, `A268298.tw_sum`, `A268298.tw_small`, `A268298.tw_ends`, `A268298.tw_vanish`, `A268298.tw_thin`, `A268298.tw_zero`, `A268298.tw_move_all`, `A268298.tw_move`, `A268298.tw_mate`, `A268298.tw_no_rows`, `A268298.tw_no_seq`, `A268298.tw_upper`, `A268298.tw_span_card`, `A268298.tw_low`, `A268298.tw_bound`, `A268298.tw_make`, `A268298.central_divisors`, `A268298.tw_fiber`, `A268298.tw_pow_le`, `A268298.central_many`, `A268298.uniform_large_power`, `A268298.tg_resultant`, `A268298.tg_check`, `A268298.tg_coeff`, `A268298.tg_nonzero`, `A268298.tg_size`, `A268298.tg_j`, `A268298.tg_bound`, `A268298.tg_far`, `A268298.tg_mid`, `A268298.semiprime_gap`, `A268298.tg_table`, `A268298.tg_close`, `A268298.tg_twin`, `A268298.twin_semiprime`, `A268298.tg_square_gap`, `A268298.semiprime_even_gap`, `A268298.tz_poly`, `A268298.tz_small`, `A268298.tz_mag`, `A268298.tz_m`, `A268298.tz_large`, `A268298.tz_witness`, `A268298.tz_max`, `A268298.tz_index`, `A268298.tz_count`, `A268298.tz_total`, `A268298.tz_out`, `A268298.tz_leader`, `A268298.tz_pair`, `A268298.tz_log_upper`, `A268298.tz_stirling`, `A268298.tz_log_mul`, `A268298.tz_entropy`, `A268298.tz_approx`, `A268298.tz_score`, `A268298.tz_factor`, `A268298.tz_extract`, `A268298.tz_box_card`, `A268298.tz_encode`, `A268298.tz_box_extract`, `A268298.tz_key_card`, `A268298.tz_uniform`, `A268298.dyadic_uniform`, `A268298.tu_down`, `A268298.tu_up`, `A268298.tu_other`, `A268298.tu_unique`, `A268298.tu_height`, `A268298.tu_max`, `A268298.tu_size`, `A268298.tu_near`, `A268298.tu_rough`, `A268298.rough_prime_unique`, `A268298.prime_uniform`, `A268298.large_prime_sqrt`, `A268298.semiprime_sqrt`, `A268298.tv_sign`, `A268298.tv_monic`, `A268298.tv_nonzero`, `A268298.tv_div`, `A268298.tv_size`, `A268298.tv_card`, `A268298.tv_big`, `A268298.tv_entropy`, `A268298.tv_span`, `A268298.tv_det`, `A268298.tv_dir`, `A268298.tv_index`, `A268298.big_semiprime_count`, `A268298.tv_top`, `A268298.tv_grow`, `A268298.tv_pow`, `A268298.tv_jump`, `A268298.tv_top_unique`, `A268298.tv_split`, `A268298.semiprime_uniform`, `A268298.semiprime_fourth`, `A268298.tv_classify`, `A268298.tv_final_bound`, `A268298.fourth_root_level`, `A268298.not_power_three`, `A268298.candidate_of_eq`, `A268298.reduced_iff`, `A268298.outside_candidates`

**Closeness (self-estimate).** 69/100

**Recorded Lean result.** No proof of ∀ k M : ℕ, Candidate k M → ∑ z ∈ M.divisorsAntidiagonal, G (3^(k+1)*z.2) z.1 ≠ 0. Thus OMA.solution is missing.

**Dead-end summary.**

DEAD END: The signed residual can be shown to have a sparse zero set. I could not show that the zero set is empty.

Write N = 3^k M with 3 ∤ M and put t = 3^(k+1). For d,e positive let F(d,e) = (−1)^(e−1) binom(d,e−1). Expanding coefficients and pairing the terms with 3 dividing the second coordinate gives

    a(N) − 1 = ∑_{fg=M, f>1} (F(tg,f) − F(f,tg)).

The right side is empty for M=1. In Lean, residual uses G to absorb the unit term, and reduced_iff reduces the converse to Remaining. The structure Candidate records necessary conditions for cancellation.

The following are consequences of the partial proof.

* For each fixed bound on the number of prime factors counted with multiplicity, there are only finitely many solutions a(N)=1 with that bound. This is bounded_prime_factors. More generally bounded_divisors gives the analogous conclusion for a bounded divisor count. Neither gives an explicit cutoff for the last solution.
* For any fixed L>0, fixed_cofactor_prime excludes M=Lq for every sufficiently large prime q uniformly in k. If min(t,M.minFac) is bounded, central_many forces arbitrary numbers of comparable divisors in sufficiently large exceptions, even after removing a factor with bounded divisor count.
* For fixed C, prime_uniform bounds the number of exceptional primes q with M=Lq and tL≤Cq by a constant independent of k and L. The bound is one when L>1 and both t and L.minFac are at least 256C, by rough_prime_unique.
* For M=pq with distinct primes p<q there are no exceptions for q=p+2 by twin_semiprime. For 3N≤2^(4D), D≥12, fourth_root_level bounds the number of possible exceptions with M a prime power or a product of two primes by A·2^D·D². For the full level set level_three_quarters gives O(X^(3/4) log^6 X) up to X.

The obstruction to finishing the argument occurs at the comparison of sums of opposite signs. With a bounded number of terms one can extract limits of the heights min(tg,f)/√(tM). For limits strictly between zero and one, simultaneous carries modulo primes in a fixed relative interval separate a cluster of equal limiting height. The product of these primes forces exact zero in the cluster, which contradicts a magnitude comparison when its limiting height is small. This argument needs a fixed finite list and a suitable positive limiting height. It gives no uniform control for arbitrarily many central divisors. Also, when t and the least prime factor both grow, moving a factor away from height one may give limiting height zero. Even a bound of one prime in a given row leaves the possibility that the two leading terms differ by precisely the smaller signed terms.

A missing sufficient lemma is that for every Candidate k M the sum of G (t*z.2) z.1 over M.divisorsAntidiagonal is nonzero. No counterexample has been established.

**Logged details.**

- 2026-12-13T21:02:18Z · checkpoint · round 1 · closeness 32 · new-lemmas 356 · continue 1 · stall 0 · 119m
- 2026-12-13T23:01:36Z · checkpoint · round 2 · closeness 44 · new-lemmas 292 · continue 1 · stall 0 · 239m
- 2026-12-14T01:00:39Z · checkpoint · round 3 · closeness 52 · new-lemmas 373 · continue 1 · stall 0 · 358m
- 2026-12-14T02:59:44Z · checkpoint · round 4 · closeness 59 · new-lemmas 282 · continue 1 · stall 0 · 477m
- 2026-12-14T04:58:51Z · checkpoint · round 5 · closeness 64 · new-lemmas 333 · continue 1 · stall 0 · 596m
- 2026-12-14T07:08:46Z · released · 715m

**Lean files.** [`Adjacent.lean`](lean/Adjacent.lean), [`Alt.lean`](lean/Alt.lean), [`AnyDouble.lean`](lean/AnyDouble.lean), [`AnyFinish.lean`](lean/AnyFinish.lean), [`AnyFront.lean`](lean/AnyFront.lean), [`AnyLength.lean`](lean/AnyLength.lean), [`AnyLift.lean`](lean/AnyLift.lean), [`AnyPair.lean`](lean/AnyPair.lean), [`AnyResidue.lean`](lean/AnyResidue.lean), [`AnyScale.lean`](lean/AnyScale.lean), [`AnySum.lean`](lean/AnySum.lean), [`Balance.lean`](lean/Balance.lean), [`Band.lean`](lean/Band.lean), [`BandSides.lean`](lean/BandSides.lean), [`BellChord.lean`](lean/BellChord.lean), [`BellCurve.lean`](lean/BellCurve.lean), [`BellDeriv.lean`](lean/BellDeriv.lean), [`BellGeom.lean`](lean/BellGeom.lean), [`BellMain.lean`](lean/BellMain.lean), [`BellRate.lean`](lean/BellRate.lean), [`BigCheck.lean`](lean/BigCheck.lean), [`BigEnd.lean`](lean/BigEnd.lean), [`BigFront.lean`](lean/BigFront.lean), [`BigRule.lean`](lean/BigRule.lean), [`BlockAll.lean`](lean/BlockAll.lean), [`BlockCases.lean`](lean/BlockCases.lean), [`BlockCheck.lean`](lean/BlockCheck.lean), [`BlockEnd.lean`](lean/BlockEnd.lean), [`BlockFinish.lean`](lean/BlockFinish.lean), [`BlockFormula.lean`](lean/BlockFormula.lean), [`BlockLow.lean`](lean/BlockLow.lean), [`BlockTail.lean`](lean/BlockTail.lean), [`BoundExponent.lean`](lean/BoundExponent.lean), [`BoundFamily.lean`](lean/BoundFamily.lean), [`BoundPrime.lean`](lean/BoundPrime.lean), [`Bounds.lean`](lean/Bounds.lean), [`Brief11421.lean`](lean/Brief11421.lean), [`Brief153.lean`](lean/Brief153.lean), [`Brief32319.lean`](lean/Brief32319.lean), [`BriefBand.lean`](lean/BriefBand.lean), [`BriefBins.lean`](lean/BriefBins.lean), [`BriefCheck.lean`](lean/BriefCheck.lean), [`BriefCompare.lean`](lean/BriefCompare.lean), [`BriefDigits.lean`](lean/BriefDigits.lean), [`BriefFactors.lean`](lean/BriefFactors.lean), [`BriefFinish.lean`](lean/BriefFinish.lean), [`BriefJoin.lean`](lean/BriefJoin.lean), [`BriefMass.lean`](lean/BriefMass.lean), [`BriefOne.lean`](lean/BriefOne.lean), [`BriefRange.lean`](lean/BriefRange.lean), [`BriefStep.lean`](lean/BriefStep.lean), [`BriefTop.lean`](lean/BriefTop.lean), [`CalChecks.lean`](lean/unverified/CalChecks.lean), [`CentralDouble.lean`](lean/CentralDouble.lean), [`CentralUniversal.lean`](lean/CentralUniversal.lean), [`ChainCases.lean`](lean/ChainCases.lean), [`ChainCenter.lean`](lean/ChainCenter.lean), [`ChainCount.lean`](lean/ChainCount.lean), [`ChainLengths.lean`](lean/ChainLengths.lean), [`ChainMain.lean`](lean/ChainMain.lean), [`ChainMass.lean`](lean/ChainMass.lean), [`ChainNear.lean`](lean/ChainNear.lean), [`ChainPrime.lean`](lean/ChainPrime.lean), [`ChainRange.lean`](lean/ChainRange.lean), [`ChainRough.lean`](lean/ChainRough.lean), [`ChainSigns.lean`](lean/ChainSigns.lean), [`ChainSmall.lean`](lean/ChainSmall.lean), [`ChainSum.lean`](lean/ChainSum.lean), [`ChainTest.lean`](lean/ChainTest.lean), [`ChainValue.lean`](lean/ChainValue.lean), [`CheckRound.lean`](lean/unverified/CheckRound.lean), [`Checked.lean`](lean/Checked.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`CloseDouble.lean`](lean/CloseDouble.lean), [`ClosePair.lean`](lean/ClosePair.lean), [`ClumpBase.lean`](lean/ClumpBase.lean), [`ClumpCard.lean`](lean/ClumpCard.lean), [`ClumpMake.lean`](lean/ClumpMake.lean), [`ClumpReduce.lean`](lean/ClumpReduce.lean), [`ClumpSpread.lean`](lean/ClumpSpread.lean), [`ClumpSum.lean`](lean/ClumpSum.lean), [`ClumpWidth.lean`](lean/ClumpWidth.lean), [`Compress.lean`](lean/Compress.lean), [`CountAdd.lean`](lean/CountAdd.lean), [`CountBound.lean`](lean/CountBound.lean), [`CountCases.lean`](lean/CountCases.lean), [`CountLayer.lean`](lean/CountLayer.lean), [`CountLevel.lean`](lean/CountLevel.lean), [`CountLong.lean`](lean/CountLong.lean), [`CountMain.lean`](lean/CountMain.lean), [`CountRatio.lean`](lean/CountRatio.lean), [`CountRoute.lean`](lean/CountRoute.lean), [`CountThin.lean`](lean/CountThin.lean), [`CountWide.lean`](lean/CountWide.lean), [`Cross.lean`](lean/Cross.lean), [`CrossNine.lean`](lean/CrossNine.lean), [`Cube.lean`](lean/Cube.lean), [`CubeDigits.lean`](lean/CubeDigits.lean), [`CubeEnd.lean`](lean/CubeEnd.lean), [`CubeIn.lean`](lean/CubeIn.lean), [`CubeRange.lean`](lean/CubeRange.lean), [`CubeSize.lean`](lean/CubeSize.lean), [`DensePair.lean`](lean/DensePair.lean), [`DensityCheck.lean`](lean/unverified/DensityCheck.lean), [`Digits.lean`](lean/Digits.lean), [`Double.lean`](lean/Double.lean), [`DoublePeaks.lean`](lean/DoublePeaks.lean), [`DoubleRatio.lean`](lean/DoubleRatio.lean), [`DoubleRemainder.lean`](lean/DoubleRemainder.lean), [`DyClass.lean`](lean/DyClass.lean), [`DyDen.lean`](lean/DyDen.lean), [`DyDenOne.lean`](lean/DyDenOne.lean), [`DyDenPair.lean`](lean/DyDenPair.lean), [`DyFew.lean`](lean/DyFew.lean), [`DyLimit.lean`](lean/DyLimit.lean), [`DyLowDigit.lean`](lean/DyLowDigit.lean), [`DyLowFinish.lean`](lean/DyLowFinish.lean), [`DyLowNext.lean`](lean/DyLowNext.lean), [`DyMiddle.lean`](lean/DyMiddle.lean), [`DyMinor.lean`](lean/DyMinor.lean), [`DyRateLow.lean`](lean/DyRateLow.lean), [`DyRates.lean`](lean/DyRates.lean), [`DySeeds.lean`](lean/DySeeds.lean), [`DySeven.lean`](lean/DySeven.lean), [`DyShort.lean`](lean/DyShort.lean), [`DySmall.lean`](lean/DySmall.lean), [`DyThAll.lean`](lean/DyThAll.lean), [`DyThOdd.lean`](lean/DyThOdd.lean), [`DyThSeed.lean`](lean/DyThSeed.lean), [`DyThree.lean`](lean/DyThree.lean), [`DyTransfer.lean`](lean/DyTransfer.lean), [`DyValue.lean`](lean/DyValue.lean), [`Dyad.lean`](lean/Dyad.lean), [`DyadStrict.lean`](lean/DyadStrict.lean), [`ECenter.lean`](lean/ECenter.lean), [`EDeep.lean`](lean/EDeep.lean), [`EFiveBound.lean`](lean/EFiveBound.lean), [`EFour.lean`](lean/EFour.lean), [`EHigh.lean`](lean/EHigh.lean), [`ELow.lean`](lean/ELow.lean), [`EOffset.lean`](lean/EOffset.lean), [`ETelescope.lean`](lean/ETelescope.lean), [`Eight.lean`](lean/Eight.lean), [`Eleven.lean`](lean/Eleven.lean), [`ElevenBin.lean`](lean/ElevenBin.lean), [`ElevenFinish.lean`](lean/ElevenFinish.lean), [`ElevenJoin.lean`](lean/ElevenJoin.lean), [`ElevenResidue.lean`](lean/ElevenResidue.lean), [`ElevenSize.lean`](lean/ElevenSize.lean), [`ElevenSmall.lean`](lean/ElevenSmall.lean), [`EndBounds.lean`](lean/EndBounds.lean), [`EndRatio.lean`](lean/EndRatio.lean), [`EntBase.lean`](lean/EntBase.lean), [`EntBoth.lean`](lean/EntBoth.lean), [`EntBoxes.lean`](lean/EntBoxes.lean), [`EntConvex.lean`](lean/EntConvex.lean), [`EntCover.lean`](lean/EntCover.lean), [`EntFactor.lean`](lean/EntFactor.lean), [`EntFall.lean`](lean/EntFall.lean), [`EntFibers.lean`](lean/EntFibers.lean), [`EntHyper.lean`](lean/EntHyper.lean), [`EntLevel.lean`](lean/EntLevel.lean), [`EntRate.lean`](lean/EntRate.lean), [`EntSecond.lean`](lean/EntSecond.lean), [`EntSpan.lean`](lean/EntSpan.lean), [`EntVertical.lean`](lean/EntVertical.lean), [`EntWidth.lean`](lean/EntWidth.lean), [`Eval.lean`](lean/Eval.lean), [`Even.lean`](lean/Even.lean), [`EvenAdj.lean`](lean/EvenAdj.lean), [`EvenBound.lean`](lean/EvenBound.lean), [`EvenCenter.lean`](lean/EvenCenter.lean), [`EvenInterior.lean`](lean/EvenInterior.lean), [`EvenOpp.lean`](lean/EvenOpp.lean), [`EvenRel.lean`](lean/EvenRel.lean), [`EvenRelNext.lean`](lean/EvenRelNext.lean), [`EvenStrong.lean`](lean/EvenStrong.lean), [`EvenTop.lean`](lean/EvenTop.lean), [`ExactShift.lean`](lean/ExactShift.lean), [`ExactTwo.lean`](lean/ExactTwo.lean), [`Examples.lean`](lean/Examples.lean), [`Extra.lean`](lean/Extra.lean), [`FCBox.lean`](lean/FCBox.lean), [`FCDyadic.lean`](lean/FCDyadic.lean), [`FCEncode.lean`](lean/FCEncode.lean), [`FCExtract.lean`](lean/FCExtract.lean), [`FCFiber.lean`](lean/FCFiber.lean), [`FCFiberY.lean`](lean/FCFiberY.lean), [`FCGap.lean`](lean/FCGap.lean), [`FCKey.lean`](lean/FCKey.lean), [`FCLarge.lean`](lean/FCLarge.lean), [`FCLevel.lean`](lean/FCLevel.lean), [`FCMain.lean`](lean/FCMain.lean), [`FCProbe.lean`](lean/unverified/FCProbe.lean), [`FCRat.lean`](lean/FCRat.lean), [`FCScale.lean`](lean/FCScale.lean), [`FCSemi.lean`](lean/FCSemi.lean), [`FCSharp.lean`](lean/FCSharp.lean), [`FCSlice.lean`](lean/FCSlice.lean), [`FCSum.lean`](lean/FCSum.lean), [`FCTop.lean`](lean/FCTop.lean), [`FCUpper.lean`](lean/FCUpper.lean), [`FCWidth.lean`](lean/FCWidth.lean), [`FactorEst.lean`](lean/FactorEst.lean), [`FastLucas.lean`](lean/FastLucas.lean), [`FastW11421.lean`](lean/FastW11421.lean), [`FastW153.lean`](lean/FastW153.lean), [`FastW32319.lean`](lean/FastW32319.lean), [`FifthSmall.lean`](lean/FifthSmall.lean), [`Final.lean`](lean/Final.lean), [`FinishCube.lean`](lean/FinishCube.lean), [`FinishDyad.lean`](lean/FinishDyad.lean), [`FinishNine.lean`](lean/FinishNine.lean), [`Finite.lean`](lean/Finite.lean), [`Finite0.lean`](lean/Finite0.lean), [`FiveAJoin.lean`](lean/FiveAJoin.lean), [`FiveAlg.lean`](lean/FiveAlg.lean), [`FiveArch.lean`](lean/FiveArch.lean), [`FiveDiv.lean`](lean/FiveDiv.lean), [`FiveFinish.lean`](lean/FiveFinish.lean), [`FiveFullJoin.lean`](lean/FiveFullJoin.lean), [`FiveIntervals.lean`](lean/FiveIntervals.lean), [`FiveLarge.lean`](lean/FiveLarge.lean), [`FiveModEnd.lean`](lean/FiveModEnd.lean), [`FiveNine.lean`](lean/FiveNine.lean), [`FivePairEq.lean`](lean/FivePairEq.lean), [`FiveRelative.lean`](lean/FiveRelative.lean), [`FiveResidue.lean`](lean/FiveResidue.lean), [`FiveResidues.lean`](lean/FiveResidues.lean), [`FiveRows.lean`](lean/FiveRows.lean), [`FiveSize.lean`](lean/FiveSize.lean), [`FiveSmallPair.lean`](lean/FiveSmallPair.lean), [`FiveUpper.lean`](lean/FiveUpper.lean), [`FiveWJoin.lean`](lean/FiveWJoin.lean), [`FiveWeights.lean`](lean/FiveWeights.lean), [`FortyFamilies.lean`](lean/FortyFamilies.lean), [`FortyFinish.lean`](lean/FortyFinish.lean), [`FortyFront.lean`](lean/FortyFront.lean), [`FortyGap.lean`](lean/FortyGap.lean), [`FortyHigh.lean`](lean/FortyHigh.lean), [`FortyLimit.lean`](lean/FortyLimit.lean), [`FortyMid.lean`](lean/FortyMid.lean), [`FortyRear.lean`](lean/FortyRear.lean), [`FortySafe.lean`](lean/FortySafe.lean), [`FortySize.lean`](lean/FortySize.lean), [`FortyStep.lean`](lean/FortyStep.lean), [`FortyTop.lean`](lean/FortyTop.lean), [`FortyWindow.lean`](lean/FortyWindow.lean), [`Fourteenth.lean`](lean/Fourteenth.lean), [`FourthBand.lean`](lean/FourthBand.lean), [`Gap.lean`](lean/Gap.lean), [`GapFive.lean`](lean/GapFive.lean), [`GapOdd.lean`](lean/GapOdd.lean), [`General.lean`](lean/General.lean), [`GeoBoth.lean`](lean/GeoBoth.lean), [`GeoCalc.lean`](lean/GeoCalc.lean), [`GeoEnd.lean`](lean/GeoEnd.lean), [`GeoFinish.lean`](lean/GeoFinish.lean), [`GeoFront.lean`](lean/GeoFront.lean), [`GeoLift.lean`](lean/GeoLift.lean), [`GeoPeriod.lean`](lean/GeoPeriod.lean), [`GeoTransfer.lean`](lean/GeoTransfer.lean), [`GeomTower.lean`](lean/GeomTower.lean), [`GroupOdd.lean`](lean/GroupOdd.lean), [`Groups.lean`](lean/Groups.lean), [`Half.lean`](lean/Half.lean), [`Harmonic.lean`](lean/Harmonic.lean), [`HarmonicAlg.lean`](lean/HarmonicAlg.lean), [`HarmonicCheckOdd.lean`](lean/HarmonicCheckOdd.lean), [`HarmonicForce.lean`](lean/HarmonicForce.lean), [`HarmonicFront.lean`](lean/HarmonicFront.lean), [`HarmonicOdd.lean`](lean/HarmonicOdd.lean), [`HarmonicPeriod.lean`](lean/HarmonicPeriod.lean), [`HarmonicPure.lean`](lean/HarmonicPure.lean), [`HarmonicScale.lean`](lean/HarmonicScale.lean), [`HarmonicSum.lean`](lean/HarmonicSum.lean), [`HarmonicTop.lean`](lean/HarmonicTop.lean), [`HighPower.lean`](lean/HighPower.lean), [`Ineq.lean`](lean/unverified/Ineq.lean), [`InteriorEven.lean`](lean/InteriorEven.lean), [`Isolated.lean`](lean/Isolated.lean), [`LargeEven.lean`](lean/LargeEven.lean), [`LargeOdd.lean`](lean/LargeOdd.lean), [`LargeWindow.lean`](lean/LargeWindow.lean), [`Larger.lean`](lean/Larger.lean), [`LastLucas.lean`](lean/LastLucas.lean), [`LeaderNear.lean`](lean/LeaderNear.lean), [`LengthEven.lean`](lean/LengthEven.lean), [`LengthNine.lean`](lean/LengthNine.lean), [`LengthRange.lean`](lean/LengthRange.lean), [`Lift.lean`](lean/Lift.lean), [`LimitTry.lean`](lean/LimitTry.lean), [`LocalBound.lean`](lean/LocalBound.lean), [`LocalBranch.lean`](lean/LocalBranch.lean), [`LocalCard.lean`](lean/LocalCard.lean), [`LocalCases.lean`](lean/LocalCases.lean), [`LocalClose.lean`](lean/LocalClose.lean), [`LocalEnt.lean`](lean/LocalEnt.lean), [`LocalFar.lean`](lean/LocalFar.lean), [`LocalLeaf.lean`](lean/LocalLeaf.lean), [`LocalLevel.lean`](lean/LocalLevel.lean), [`LocalLong.lean`](lean/LocalLong.lean), [`LocalMake.lean`](lean/LocalMake.lean), [`LocalNarrow.lean`](lean/LocalNarrow.lean), [`LocalRaw.lean`](lean/LocalRaw.lean), [`LocalReduce.lean`](lean/LocalReduce.lean), [`LocalRise.lean`](lean/LocalRise.lean), [`LocalRoute.lean`](lean/LocalRoute.lean), [`LocalSum.lean`](lean/LocalSum.lean), [`LocalWeight.lean`](lean/LocalWeight.lean), [`Long1197.lean`](lean/Long1197.lean), [`Long133.lean`](lean/Long133.lean), [`Long141.lean`](lean/Long141.lean), [`Long399.lean`](lean/Long399.lean), [`LongCheck.lean`](lean/LongCheck.lean), [`LongFinish.lean`](lean/LongFinish.lean), [`LongPrefix.lean`](lean/LongPrefix.lean), [`Look4.lean`](lean/unverified/Look4.lean), [`LookG.lean`](lean/LookG.lean), [`Lucas.lean`](lean/Lucas.lean), [`MagAsym.lean`](lean/MagAsym.lean), [`MagFour.lean`](lean/MagFour.lean), [`MagNeed.lean`](lean/MagNeed.lean), [`MagPair.lean`](lean/MagPair.lean), [`Middle.lean`](lean/Middle.lean), [`MiddleArb.lean`](lean/MiddleArb.lean), [`MiddleCommon.lean`](lean/MiddleCommon.lean), [`MiddleForce.lean`](lean/MiddleForce.lean), [`MiddleNarrow.lean`](lean/MiddleNarrow.lean), [`MiddleSize.lean`](lean/MiddleSize.lean), [`MiddleTail.lean`](lean/MiddleTail.lean), [`MiddleTriple.lean`](lean/MiddleTriple.lean), [`MiddleWide.lean`](lean/MiddleWide.lean), [`Mixed.lean`](lean/Mixed.lean), [`Near.lean`](lean/Near.lean), [`NearPower.lean`](lean/NearPower.lean), [`NegBase.lean`](lean/NegBase.lean), [`NegCheck.lean`](lean/unverified/NegCheck.lean), [`NegDigits.lean`](lean/NegDigits.lean), [`NegEdge.lean`](lean/NegEdge.lean), [`NegExcept.lean`](lean/NegExcept.lean), [`NegFront.lean`](lean/NegFront.lean), [`NegInterior.lean`](lean/NegInterior.lean), [`NegLink.lean`](lean/NegLink.lean), [`NegParity.lean`](lean/NegParity.lean), [`NegShift.lean`](lean/NegShift.lean), [`NegSum.lean`](lean/NegSum.lean), [`NegZero.lean`](lean/NegZero.lean), [`NextDigit.lean`](lean/NextDigit.lean), [`Nine.lean`](lean/Nine.lean), [`NineFar.lean`](lean/NineFar.lean), [`NineRatio.lean`](lean/NineRatio.lean), [`NineStep.lean`](lean/NineStep.lean), [`NullPower.lean`](lean/NullPower.lean), [`NullShift.lean`](lean/NullShift.lean), [`Obstruct.lean`](lean/Obstruct.lean), [`OddAny.lean`](lean/OddAny.lean), [`OddBand.lean`](lean/OddBand.lean), [`OddCubeH.lean`](lean/OddCubeH.lean), [`OddDeeper.lean`](lean/OddDeeper.lean), [`OddDigit.lean`](lean/OddDigit.lean), [`OddDigits.lean`](lean/OddDigits.lean), [`OddFew.lean`](lean/OddFew.lean), [`OddGap.lean`](lean/OddGap.lean), [`OddGeo.lean`](lean/OddGeo.lean), [`OddGeoCalc.lean`](lean/OddGeoCalc.lean), [`OddHarm.lean`](lean/OddHarm.lean), [`OddLength.lean`](lean/OddLength.lean), [`OddLow.lean`](lean/OddLow.lean), [`OddLowEnd.lean`](lean/OddLowEnd.lean), [`OddMiddle.lean`](lean/OddMiddle.lean), [`OddPartial.lean`](lean/OddPartial.lean), [`OddRate.lean`](lean/OddRate.lean), [`OddRateTest.lean`](lean/OddRateTest.lean), [`OddResult.lean`](lean/OddResult.lean), [`OddSeed.lean`](lean/OddSeed.lean), [`OddSeven.lean`](lean/OddSeven.lean), [`OddThree.lean`](lean/OddThree.lean), [`OneTail.lean`](lean/OneTail.lean), [`Oppose.lean`](lean/Oppose.lean), [`Oppose1.lean`](lean/Oppose1.lean), [`Order.lean`](lean/Order.lean), [`PCClose.lean`](lean/PCClose.lean), [`PCCount.lean`](lean/PCCount.lean), [`PCSpan.lean`](lean/PCSpan.lean), [`PQAlgebra.lean`](lean/PQAlgebra.lean), [`PQAllJoin.lean`](lean/PQAllJoin.lean), [`PQBase.lean`](lean/PQBase.lean), [`PQDigits.lean`](lean/PQDigits.lean), [`PQEight.lean`](lean/PQEight.lean), [`PQEnd.lean`](lean/PQEnd.lean), [`PQEval.lean`](lean/PQEval.lean), [`PQEvenAdj.lean`](lean/PQEvenAdj.lean), [`PQEvenFinite.lean`](lean/PQEvenFinite.lean), [`PQEvenLow.lean`](lean/PQEvenLow.lean), [`PQExtract.lean`](lean/PQExtract.lean), [`PQFinish.lean`](lean/PQFinish.lean), [`PQFinite.lean`](lean/PQFinite.lean), [`PQFourth.lean`](lean/PQFourth.lean), [`PQFront.lean`](lean/PQFront.lean), [`PQGap.lean`](lean/PQGap.lean), [`PQGlue.lean`](lean/PQGlue.lean), [`PQJoin.lean`](lean/PQJoin.lean), [`PQMain.lean`](lean/PQMain.lean), [`PQOddBig.lean`](lean/PQOddBig.lean), [`PQOddDone.lean`](lean/PQOddDone.lean), [`PQOddFinite.lean`](lean/PQOddFinite.lean), [`PQOddGap.lean`](lean/PQOddGap.lean), [`PQOddLead.lean`](lean/PQOddLead.lean), [`PQPower.lean`](lean/PQPower.lean), [`PQRJoin.lean`](lean/PQRJoin.lean), [`PQResidue.lean`](lean/PQResidue.lean), [`PQSeed.lean`](lean/PQSeed.lean), [`PQShort.lean`](lean/PQShort.lean), [`PQSmall.lean`](lean/PQSmall.lean), [`PQTable.lean`](lean/PQTable.lean), [`PQTest.lean`](lean/PQTest.lean), [`PQThird.lean`](lean/PQThird.lean), [`PQUse.lean`](lean/PQUse.lean), [`PairCalc.lean`](lean/PairCalc.lean), [`PairCheck.lean`](lean/PairCheck.lean), [`PairFinish.lean`](lean/PairFinish.lean), [`PairFront.lean`](lean/PairFront.lean), [`PairWeights.lean`](lean/PairWeights.lean), [`PeriodBand.lean`](lean/PeriodBand.lean), [`PeriodNull.lean`](lean/PeriodNull.lean), [`Prefix.lean`](lean/Prefix.lean), [`PrimeAudit.lean`](lean/PrimeAudit.lean), [`PrimeScale.lean`](lean/PrimeScale.lean), [`Proper.lean`](lean/Proper.lean), [`QuadWeight.lean`](lean/QuadWeight.lean), [`Query.lean`](lean/unverified/Query.lean), [`RBase.lean`](lean/RBase.lean), [`RCheck.lean`](lean/unverified/RCheck.lean), [`Rassemble.lean`](lean/unverified/Rassemble.lean), [`Rate.lean`](lean/Rate.lean), [`RateCases.lean`](lean/RateCases.lean), [`RateGap.lean`](lean/RateGap.lean), [`RateSep.lean`](lean/RateSep.lean), [`RateTrim.lean`](lean/RateTrim.lean), [`RateTrim6.lean`](lean/RateTrim6.lean), [`RateVal.lean`](lean/RateVal.lean), [`Ratio43.lean`](lean/Ratio43.lean), [`Reduction.lean`](lean/Reduction.lean), [`Reduction1.lean`](lean/Reduction1.lean), [`Reduction4a.lean`](lean/Reduction4a.lean), [`ReflectBase.lean`](lean/ReflectBase.lean), [`ReflectDouble.lean`](lean/ReflectDouble.lean), [`ReflectMain.lean`](lean/ReflectMain.lean), [`ReflectStep.lean`](lean/ReflectStep.lean), [`ReflectSum.lean`](lean/ReflectSum.lean), [`RelClasses.lean`](lean/RelClasses.lean), [`RelDual.lean`](lean/RelDual.lean), [`RelMiddle.lean`](lean/RelMiddle.lean), [`RelOrder.lean`](lean/RelOrder.lean), [`RelOther.lean`](lean/RelOther.lean), [`RelPair.lean`](lean/RelPair.lean), [`RelPower.lean`](lean/RelPower.lean), [`RelRow.lean`](lean/RelRow.lean), [`RelShift.lean`](lean/RelShift.lean), [`RelTable.lean`](lean/RelTable.lean), [`RelTerms.lean`](lean/RelTerms.lean), [`RelTotal.lean`](lean/RelTotal.lean), [`RelUnits.lean`](lean/RelUnits.lean), [`RoughTop.lean`](lean/RoughTop.lean), [`RoughTwice.lean`](lean/RoughTwice.lean), [`SRBits.lean`](lean/SRBits.lean), [`SRBitsEnt.lean`](lean/SRBitsEnt.lean), [`SRCompare.lean`](lean/SRCompare.lean), [`SRDelta.lean`](lean/SRDelta.lean), [`SREdge.lean`](lean/SREdge.lean), [`SRFront.lean`](lean/SRFront.lean), [`SRMore.lean`](lean/SRMore.lean), [`SRProbe.lean`](lean/SRProbe.lean), [`SRQDigit.lean`](lean/SRQDigit.lean), [`SRRange.lean`](lean/SRRange.lean), [`SRScale.lean`](lean/SRScale.lean), [`SRSlope.lean`](lean/SRSlope.lean), [`ScaleCriterion.lean`](lean/ScaleCriterion.lean), [`Scaled.lean`](lean/Scaled.lean), [`ScaledSum.lean`](lean/ScaledSum.lean), [`Scratch.lean`](lean/unverified/Scratch.lean), [`Second.lean`](lean/Second.lean), [`SemiAux.lean`](lean/unverified/SemiAux.lean), [`SemiDigit.lean`](lean/SemiDigit.lean), [`SemiEnd.lean`](lean/unverified/SemiEnd.lean), [`SemiMix.lean`](lean/SemiMix.lean), [`SemiTight.lean`](lean/SemiTight.lean), [`SemiVariable.lean`](lean/SemiVariable.lean), [`SemiWindow.lean`](lean/SemiWindow.lean), [`SevAlg.lean`](lean/SevAlg.lean), [`SevDigit.lean`](lean/SevDigit.lean), [`SevEarly.lean`](lean/SevEarly.lean), [`SevLower.lean`](lean/SevLower.lean), [`SevStart.lean`](lean/SevStart.lean), [`SevSum.lean`](lean/SevSum.lean), [`SevUpper.lean`](lean/SevUpper.lean), [`SeventhClass.lean`](lean/SeventhClass.lean), [`SeventhSmall.lean`](lean/SeventhSmall.lean), [`ShiftSquare.lean`](lean/ShiftSquare.lean), [`Short.lean`](lean/Short.lean), [`Short4a.lean`](lean/Short4a.lean), [`Short5a.lean`](lean/Short5a.lean), [`Short5b.lean`](lean/Short5b.lean), [`Short6d.lean`](lean/Short6d.lean), [`ShortChecked.lean`](lean/ShortChecked.lean), [`ShortForce.lean`](lean/ShortForce.lean), [`ShortFront.lean`](lean/ShortFront.lean), [`ShortInner.lean`](lean/ShortInner.lean), [`ShortMod.lean`](lean/ShortMod.lean), [`ShortPeriod.lean`](lean/ShortPeriod.lean), [`ShortScale.lean`](lean/ShortScale.lean), [`Sigma.lean`](lean/Sigma.lean), [`SixRows.lean`](lean/SixRows.lean), [`Sixth.lean`](lean/Sixth.lean), [`Size.lean`](lean/Size.lean), [`SizePower.lean`](lean/SizePower.lean), [`SizeTwo.lean`](lean/SizeTwo.lean), [`SmallBand.lean`](lean/SmallBand.lean), [`SmallL.lean`](lean/SmallL.lean), [`Sparse.lean`](lean/Sparse.lean), [`Special.lean`](lean/Special.lean), [`Special1.lean`](lean/Special1.lean), [`SplitPair.lean`](lean/SplitPair.lean), [`Square.lean`](lean/Square.lean), [`SquareBin.lean`](lean/SquareBin.lean), [`SquareDrop.lean`](lean/SquareDrop.lean), [`SquareFactors.lean`](lean/SquareFactors.lean), [`SquareFinish.lean`](lean/SquareFinish.lean), [`SquareGap.lean`](lean/SquareGap.lean), [`SquareMass.lean`](lean/SquareMass.lean), [`SquareRatio.lean`](lean/SquareRatio.lean), [`SquareTest.lean`](lean/SquareTest.lean), [`SquareTotal.lean`](lean/SquareTotal.lean), [`StepCheck.lean`](lean/StepCheck.lean), [`Stride.lean`](lean/Stride.lean), [`StrideFront.lean`](lean/StrideFront.lean), [`StrideOff.lean`](lean/StrideOff.lean), [`Strip.lean`](lean/Strip.lean), [`StrongGap.lean`](lean/StrongGap.lean), [`T.lean`](lean/T.lean), [`TA.lean`](lean/TA.lean), [`TD.lean`](lean/unverified/TD.lean), [`TaAux.lean`](lean/TaAux.lean), [`TaBounds.lean`](lean/TaBounds.lean), [`TaCarry.lean`](lean/TaCarry.lean), [`TaDouble.lean`](lean/TaDouble.lean), [`TaExtra.lean`](lean/TaExtra.lean), [`TaForce.lean`](lean/TaForce.lean), [`TaGrow.lean`](lean/TaGrow.lean), [`TaKernel.lean`](lean/TaKernel.lean), [`TaPick.lean`](lean/TaPick.lean), [`TaPole.lean`](lean/TaPole.lean), [`TaPrime.lean`](lean/TaPrime.lean), [`TaProbe.lean`](lean/unverified/TaProbe.lean), [`TaRel.lean`](lean/TaRel.lean), [`TaSemi.lean`](lean/TaSemi.lean), [`TaSeries.lean`](lean/TaSeries.lean), [`TaSwap.lean`](lean/TaSwap.lean), [`TaWave.lean`](lean/TaWave.lean), [`TableBlock.lean`](lean/TableBlock.lean), [`TableCauchy.lean`](lean/TableCauchy.lean), [`TableCheck.lean`](lean/unverified/TableCheck.lean), [`TableCount.lean`](lean/TableCount.lean), [`TableDecay.lean`](lean/TableDecay.lean), [`TableDensity.lean`](lean/TableDensity.lean), [`TableEstimate.lean`](lean/TableEstimate.lean), [`TableFactor.lean`](lean/TableFactor.lean), [`TableMean.lean`](lean/TableMean.lean), [`TailThree.lean`](lean/TailThree.lean), [`TallEnd.lean`](lean/TallEnd.lean), [`TallFinish.lean`](lean/TallFinish.lean), [`TallFront.lean`](lean/TallFront.lean), [`TallGeom.lean`](lean/TallGeom.lean), [`TallOdd.lean`](lean/unverified/TallOdd.lean), [`TallOff.lean`](lean/TallOff.lean), [`TallOne.lean`](lean/TallOne.lean), [`TallSum.lean`](lean/TallSum.lean), [`TallTwo.lean`](lean/TallTwo.lean), [`Tenth.lean`](lean/Tenth.lean), [`TestGeom.lean`](lean/TestGeom.lean), [`TestMvt.lean`](lean/unverified/TestMvt.lean), [`TfBase.lean`](lean/TfBase.lean), [`TfBetween.lean`](lean/TfBetween.lean), [`TfCross.lean`](lean/TfCross.lean), [`TfFinish.lean`](lean/TfFinish.lean), [`TfFixed.lean`](lean/TfFixed.lean), [`TfHole.lean`](lean/TfHole.lean), [`TfLimit.lean`](lean/TfLimit.lean), [`TfNonzero.lean`](lean/TfNonzero.lean), [`TfPoint.lean`](lean/TfPoint.lean), [`TfScale.lean`](lean/TfScale.lean), [`TfSelect.lean`](lean/TfSelect.lean), [`TfShift.lean`](lean/TfShift.lean), [`TfThin.lean`](lean/TfThin.lean), [`TfWeight.lean`](lean/TfWeight.lean), [`TgBound.lean`](lean/TgBound.lean), [`TgClose.lean`](lean/TgClose.lean), [`TgGap.lean`](lean/TgGap.lean), [`TgPoly.lean`](lean/TgPoly.lean), [`TgSize.lean`](lean/TgSize.lean), [`TgTable.lean`](lean/TgTable.lean), [`TgTwin.lean`](lean/TgTwin.lean), [`ThCompare.lean`](lean/ThCompare.lean), [`ThFixed.lean`](lean/ThFixed.lean), [`ThIsolate.lean`](lean/ThIsolate.lean), [`ThLimit.lean`](lean/ThLimit.lean), [`ThMate.lean`](lean/ThMate.lean), [`ThMove.lean`](lean/ThMove.lean), [`ThRows.lean`](lean/ThRows.lean), [`ThSparse.lean`](lean/ThSparse.lean), [`ThirdBlock.lean`](lean/ThirdBlock.lean), [`ThirdDigit.lean`](lean/ThirdDigit.lean), [`ThirdWindow.lean`](lean/ThirdWindow.lean), [`ThreeFive.lean`](lean/ThreeFive.lean), [`TinySum.lean`](lean/TinySum.lean), [`TmCluster.lean`](lean/TmCluster.lean), [`TmEnd.lean`](lean/TmEnd.lean), [`TmFactors.lean`](lean/TmFactors.lean), [`TmFixed.lean`](lean/TmFixed.lean), [`TmInside.lean`](lean/TmInside.lean), [`TmInterval.lean`](lean/TmInterval.lean), [`TmIsolate.lean`](lean/TmIsolate.lean), [`TmLim.lean`](lean/TmLim.lean), [`TmMate.lean`](lean/TmMate.lean), [`TmRatio.lean`](lean/TmRatio.lean), [`TmRepeat.lean`](lean/TmRepeat.lean), [`TmRow.lean`](lean/TmRow.lean), [`TmRowLim.lean`](lean/TmRowLim.lean), [`TmRows.lean`](lean/TmRows.lean), [`TmSmall.lean`](lean/TmSmall.lean), [`TmStep.lean`](lean/TmStep.lean), [`TmSystem.lean`](lean/TmSystem.lean), [`TmThin.lean`](lean/TmThin.lean), [`TopBlock.lean`](lean/TopBlock.lean), [`TopOdd.lean`](lean/TopOdd.lean), [`TopOddFinish.lean`](lean/TopOddFinish.lean), [`TopOddTests.lean`](lean/TopOddTests.lean), [`TopPair.lean`](lean/TopPair.lean), [`TopPattern.lean`](lean/TopPattern.lean), [`TopShort.lean`](lean/TopShort.lean), [`TopThree.lean`](lean/TopThree.lean), [`TopWeightShift.lean`](lean/TopWeightShift.lean), [`Transfer.lean`](lean/Transfer.lean), [`TriFac.lean`](lean/TriFac.lean), [`TriNeed.lean`](lean/TriNeed.lean), [`TriOdd.lean`](lean/TriOdd.lean), [`TriPair.lean`](lean/TriPair.lean), [`TriThird.lean`](lean/TriThird.lean), [`TripleGeom.lean`](lean/TripleGeom.lean), [`TuCompare.lean`](lean/TuCompare.lean), [`TuHeight.lean`](lean/TuHeight.lean), [`TuLevel.lean`](lean/TuLevel.lean), [`TuRough.lean`](lean/TuRough.lean), [`TuStep.lean`](lean/TuStep.lean), [`TuUniform.lean`](lean/TuUniform.lean), [`TuneBell.lean`](lean/TuneBell.lean), [`TuneCard.lean`](lean/TuneCard.lean), [`TuneCount.lean`](lean/TuneCount.lean), [`TuneCurve.lean`](lean/TuneCurve.lean), [`TuneMain.lean`](lean/TuneMain.lean), [`TuneRatio.lean`](lean/TuneRatio.lean), [`TvArch.lean`](lean/TvArch.lean), [`TvCount.lean`](lean/TvCount.lean), [`TvCubic.lean`](lean/TvCubic.lean), [`TvDir.lean`](lean/TvDir.lean), [`TvEnt.lean`](lean/TvEnt.lean), [`TvFourth.lean`](lean/TvFourth.lean), [`TvLevel.lean`](lean/TvLevel.lean), [`TvPure.lean`](lean/TvPure.lean), [`TvRows.lean`](lean/TvRows.lean), [`TvSign.lean`](lean/TvSign.lean), [`TvSize.lean`](lean/TvSize.lean), [`TvSpan.lean`](lean/TvSpan.lean), [`TvTop.lean`](lean/TvTop.lean), [`TwBand.lean`](lean/TwBand.lean), [`TwDense.lean`](lean/TwDense.lean), [`TwFiber.lean`](lean/TwFiber.lean), [`TwMate.lean`](lean/TwMate.lean), [`TwMove.lean`](lean/TwMove.lean), [`TwPowers.lean`](lean/TwPowers.lean), [`TwRow.lean`](lean/TwRow.lean), [`TwRows.lean`](lean/TwRows.lean), [`TwSparse.lean`](lean/TwSparse.lean), [`TwTail.lean`](lean/TwTail.lean), [`TwiceRange.lean`](lean/TwiceRange.lean), [`TwoCases.lean`](lean/TwoCases.lean), [`TwoPeak.lean`](lean/TwoPeak.lean), [`TwoThree.lean`](lean/TwoThree.lean), [`TzBox.lean`](lean/TzBox.lean), [`TzCompare.lean`](lean/TzCompare.lean), [`TzDyadic.lean`](lean/TzDyadic.lean), [`TzEncode.lean`](lean/TzEncode.lean), [`TzEntropy.lean`](lean/TzEntropy.lean), [`TzFactor.lean`](lean/TzFactor.lean), [`TzGroup.lean`](lean/TzGroup.lean), [`TzKey.lean`](lean/TzKey.lean), [`TzLeader.lean`](lean/TzLeader.lean), [`TzPair.lean`](lean/TzPair.lean), [`TzRow.lean`](lean/TzRow.lean), [`TzSmall.lean`](lean/TzSmall.lean), [`TzStirling.lean`](lean/TzStirling.lean), [`TzTail.lean`](lean/TzTail.lean), [`TzWitness.lean`](lean/TzWitness.lean), [`UniformBound.lean`](lean/UniformBound.lean), [`UniformFamilies.lean`](lean/UniformFamilies.lean), [`UniformFront.lean`](lean/UniformFront.lean), [`Unique.lean`](lean/Unique.lean), [`UniqueDrop.lean`](lean/UniqueDrop.lean), [`UniqueFlip.lean`](lean/UniqueFlip.lean), [`UniqueMain.lean`](lean/UniqueMain.lean), [`UniqueNext.lean`](lean/UniqueNext.lean), [`UniqueSign.lean`](lean/UniqueSign.lean), [`UniqueThree.lean`](lean/UniqueThree.lean), [`UniversalSize.lean`](lean/UniversalSize.lean), [`UniversalWindow.lean`](lean/UniversalWindow.lean), [`UpperRange.lean`](lean/UpperRange.lean), [`Vander.lean`](lean/Vander.lean), [`WeightDrop.lean`](lean/WeightDrop.lean), [`WeightEight.lean`](lean/WeightEight.lean), [`WeightFive.lean`](lean/WeightFive.lean), [`WeightPeriod.lean`](lean/WeightPeriod.lean), [`WeightScale.lean`](lean/WeightScale.lean), [`WeightSum.lean`](lean/WeightSum.lean), [`Weights.lean`](lean/Weights.lean), [`Whole.lean`](lean/unverified/Whole.lean), [`Wide.lean`](lean/Wide.lean), [`Wieferich.lean`](lean/Wieferich.lean), [`Window.lean`](lean/Window.lean), [`WindowEval.lean`](lean/WindowEval.lean), [`WindowOthers.lean`](lean/WindowOthers.lean), [`beforeSev.lean`](lean/beforeSev.lean), [`pre4_Reduction.lean`](lean/pre4_Reduction.lean), [`pre4_salvage.lean`](lean/pre4_salvage.lean), [`pre5_Reduction.lean`](lean/pre5_Reduction.lean), [`pre5_salvage.lean`](lean/pre5_salvage.lean), [`pre6_Reduction.lean`](lean/pre6_Reduction.lean), [`round1.lean`](lean/round1.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`salvage4a.lean`](lean/salvage4a.lean), [`salvage5.lean`](lean/salvage5.lean), [`salvage639.lean`](lean/salvage639.lean), [`salvage6a.lean`](lean/salvage6a.lean), [`salvage6b.lean`](lean/salvage6b.lean), [`salvage6d.lean`](lean/salvage6d.lean), [`salvage6f.lean`](lean/salvage6f.lean)

## Lemma index

### [`Adjacent.lean`](lean/Adjacent.lean)

**verified (not standalone, imports `Larger.lean`).**

- `A268298.odd_after` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_after {k M f g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (hf : 3 ≤ f) (hg : 0 < g) (heq : f * g = M)
  (hl : 3 * f ≤ 2 * (3 ^ (k + 1) * g)) (he : a (3 ^ k * M) = 1) : ∃ x y, x * y = M ∧ f < x ∧ f < 8 * (3 ^ (k + 1) * y)
```

- `A268298.odd_before` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_before {k M f g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (hf : 1 < f) (hg : 0 < g) (heq : f * g = M)
  (hl : 3 * (3 ^ (k + 1) * g) ≤ 2 * f) (he : a (3 ^ k * M) = 1) : ∃ x y, x * y = M ∧ x < f ∧ 3 ^ (k + 1) * g < 8 * x
```

- `A268298.before_qpow` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.before_qpow {p q x y r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (heq : x * y = q * p ^ r)
  (hx : x < q * p ^ s) : x ≤ p ^ s
```

- `A268298.odd_two_prime` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_two_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p) (r : ℕ) :
  Odd (q * p ^ r) ∧ ¬3 ∣ q * p ^ r
```

- `A268298.mixed_even_gap` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mixed_even_gap {k q p : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (ht : 8 ≤ 3 ^ (k + 1))
  (hu : 3 * 3 ^ (k + 1) ≤ 2 * q) (s : ℕ) : a (3 ^ k * (q * p ^ (2 * s))) ≠ 1
```

- `A268298.mixed_odd_gap` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mixed_odd_gap {k q p s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p)
  (ht : 8 * 3 ^ (k + 1) ≤ p) (hu : 3 * p ≤ 2 * (3 ^ (k + 1) * q)) : a (3 ^ k * (q * p ^ (2 * s + 1))) ≠ 1
```

- `A268298.narrow_even_not_dvd` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.narrow_even_not_dvd {p n : ℕ} (hp : Odd p) (hn : Even n) (h1 : 0 < n) (h2 : n < 2 * p) : ¬p ∣ n
```

- `A268298.mixed_odd_large` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mixed_odd_large {k q p s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p)
  (ht : 8 * 3 ^ (k + 1) ≤ p) (hs : 0 < s) : a (3 ^ k * (q * p ^ (2 * s + 1))) ≠ 1
```

### [`Alt.lean`](lean/Alt.lean)

**verified (not standalone, imports `HighPower.lean`).**

- `A268298.alt_many` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.alt_many {d b m p : ℕ} (hp : Nat.Prime p) (hd : p ^ (b + m) ∣ d + 1) {i : ℕ} (hi : i < p ^ b) :
  (-1) ^ i * ↑(d.choose i) ≡ 1 [ZMOD ↑p ^ (m + 1)]
```

- `A268298.cube_side` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_side {k g y : ℕ} (hy : 1 < y) (h : y ≤ 3 ^ k) (hg : 0 < g) :
  ∃ z, z ≡ 1 [ZMOD 9] ∧ F (3 ^ (k + 1) * g) y * (↑y - 1) = -(↑(3 ^ (k + 1)) * ↑g * z)
```

- `A268298.cube_end` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_end {k M : ℕ} (h : 3 ^ (k + 1) ≤ M + 1) (h' : M + 1 < 2 * 3 ^ (k + 1)) :
  ∃ u, u ≡ 1 [ZMOD 3] ∧ F M (3 ^ (k + 1)) * (↑M + 1) = ↑(3 ^ (k + 1)) * u
```

- `A268298.cube_identity` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_identity {p t A B C x y u : ℤ} (ht : t ≠ 0) (hx : A * (p - 1) = -(t * p ^ 2 * x))
  (hy : B * (p ^ 2 - 1) = -(t * p * y)) (hu : C * (p ^ 3 + 1) = t * u) (he : A + B = C) : cubeExpr p x y u = 0
```

- `A268298.cube_digit` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_digit {p x y u : ℤ} (hx : x ≡ 1 [ZMOD 9]) (hy : y ≡ 1 [ZMOD 9]) (hu : u ≡ 1 [ZMOD 3])
  (he : cubeExpr p x y u = 0) : p ≡ 7 [ZMOD 9]
```

- `A268298.cofactor_cube_digit` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_cube_digit {k p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (he : a (3 ^ k * p ^ 3) = 1) : p ≡ 7 [MOD 9]
```

### [`AnyDouble.lean`](lean/AnyDouble.lean)

**verified (not standalone, imports `AnyScale.lean`).**

- `A268298.pair_lift` · line 5 · verified · axioms `propext`

```lean
A268298.pair_lift {u A B x y : ℕ} (h : x ≡ y [MOD 3]) (h1 : u ∣ A) (h2 : B = x * A) : B ≡ y * A [MOD 3 * u]
```

- `A268298.pair_equal_lift` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.pair_equal_lift {p q z u : ℕ} (hp : 1 < p) (hq : 1 < q) (hp1 : p ≡ 1 [MOD 3]) (hq1 : q ≡ 1 [MOD 3])
  (hp' : u ∣ p - 1) (hq' : u ∣ q - 1) (hu : 3 ∣ u) (hu2 : u.Coprime 2)
  (hd : 9 * u ∣ (p * (p - 1) + q * (q - 1)) * (p * q + 1) + (p - 1) * (q - 1) * z) : 3 * u ∣ p + q - 2
```

- `A268298.pair_mixed_lift` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_mixed_lift {p q z u : ℕ} (hp : 1 < p) (hq : 1 < q) (hq1 : q ≡ 2 [MOD 3]) (hz : z ≡ 1 [MOD 3])
  (hp' : u ∣ p - 1) (hq' : u ∣ q + 1) (hu : 3 ∣ u)
  (hd : 9 * u ∣ (p * (p - 1) + q * (q - 1)) * (p * q + 1) + (p - 1) * (q - 1) * z) : 3 * u ∣ p + q
```

### [`AnyFinish.lean`](lean/AnyFinish.lean)

**verified (not standalone, imports `AnyResidue.lean`).**

- `A268298.pair_upper_class` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_upper_class {p q k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hpq : p < q)
  (hl : 2 * (p * q) < 3 * 3 ^ (k + 1)) (ht : 3 ^ (k + 1) < p * q) (he : a (3 ^ k * (p * q)) = 1) : pairClass p q
```

### [`AnyFront.lean`](lean/AnyFront.lean)

**verified (not standalone, imports `BriefFinish.lean`).**

- `A268298.any_front` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_front {t f g b j W : ℕ} (hf : 1 < f) (hg : 1 < g) (ht : t = 3 ^ (b + j)) (hs : f < t) (hd : f - 1 ∣ W)
  (hw : f ≤ 3 ^ b ∨ 3 ^ j ∣ W / (f - 1)) : G (t * g) f * ↑W ≡ -(↑t * ↑(g * (W / (f - 1)))) [ZMOD ↑t * 3 ^ (j + 1)]
```

- `A268298.any_rear` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_rear {t M W : ℕ} (ht : Odd t) (ht' : 1 < t) (hs : t + 1 < M) (hd : M + 1 ∣ W) :
  G t M * ↑W = -(↑t * ↑(W / (M + 1) * (M + 1).choose t))
```

- `A268298.any_term` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_term {t f g b j W M : ℕ} (ht : t = 3 ^ (b + j)) (ht' : 2 < t) (hs : M / M.minFac < t) (hm : t + 1 < M)
  (hd : M + 1 ∣ W) (hw : ∀ (x : ℕ), x ∣ M → 1 < x → x < M → x - 1 ∣ W ∧ (x ≤ 3 ^ b ∨ 3 ^ j ∣ W / (x - 1)))
  (he : f * g = M) : G (t * g) f * ↑W ≡ -(↑t * ↑(anyWeight W M t f g)) [ZMOD ↑t * 3 ^ (j + 1)]
```

### [`AnyLength.lean`](lean/AnyLength.lean)

**verified (not standalone, imports `ChainCases.lean`).**

- `A268298.split_product` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.split_product {x y L R : ℕ} (hx : 0 < x) (he : x * y = L * R) :
  ∃ f g u v, f * g = L ∧ u * v = R ∧ x = f * u ∧ y = g * v
```

- `A268298.any_length_window` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_length_window {k M L R A B : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (hm : L * R = M)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ L → A ≤ q ∧ q ≤ B) (he : a (3 ^ k * M) = 1) :
  ∃ i j, i + j = L.primeFactorsList.length ∧ A ^ i < 9 * 3 ^ (k + 1) * R * B ^ j ∧ 3 ^ (k + 1) * A ^ j < 9 * R * B ^ i
```

### [`AnyLift.lean`](lean/AnyLift.lean)

**verified (not standalone, imports `AnyDouble.lean`).**

- `A268298.pair_lift_induct` · line 5 · verified · axioms `propext`

```lean
A268298.pair_lift_induct {A B : ℕ} (ha : 3 ∣ A) (hb : 3 ∣ B)
  (step : ∀ (i : ℕ), 3 ^ (i + 1) ∣ A → 3 ^ (i + 1) ∣ B → 3 ^ (i + 2) ∣ A + B) (i : ℕ) :
  3 ^ (i + 1) ∣ A ∨ 3 ^ (i + 1) ∣ B → 3 ^ (i + 2) ∣ A + B
```

- `A268298.pair_equal_all` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_equal_all {p q k t : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≠ q)
  (ht : t = 3 ^ (k + 1)) (hl : 2 * (p * q) < 3 * t) (hm : t + 1 < p * q) (hp1 : p ≡ 1 [MOD 3]) (hq1 : q ≡ 1 [MOD 3])
  (he : a (3 ^ k * (p * q)) = 1) (i : ℕ) : 3 ^ (i + 1) ∣ p - 1 ∨ 3 ^ (i + 1) ∣ q - 1 → 3 ^ (i + 2) ∣ p + q - 2
```

- `A268298.pair_mixed_all` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_mixed_all {p q k t : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≠ q)
  (ht : t = 3 ^ (k + 1)) (hl : 2 * (p * q) < 3 * t) (hm : t + 1 < p * q) (hp1 : p ≡ 1 [MOD 3]) (hq1 : q ≡ 2 [MOD 3])
  (hz : (p * q + 1).choose t ≡ 1 [MOD 3]) (he : a (3 ^ k * (p * q)) = 1) (i : ℕ) :
  3 ^ (i + 1) ∣ p - 1 ∨ 3 ^ (i + 1) ∣ q + 1 → 3 ^ (i + 2) ∣ p + q
```

### [`AnyPair.lean`](lean/AnyPair.lean)

**verified (not standalone, imports `AnySum.lean`).**

- `A268298.upper_pair_weight` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.upper_pair_weight {p q k t b j W : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hpq : p < q)
  (ht : t = 3 ^ (k + 1)) (hb : t = 3 ^ (b + j)) (hs : q < t) (hs' : q ≤ 3 ^ b) (hm : t + 1 < p * q) (hd : p * q + 1 ∣ W)
  (hpw : p - 1 ∣ W) (hqw : q - 1 ∣ W) (he : a (3 ^ k * (p * q)) = 1) :
  3 ^ (j + 1) ∣ q * (W / (p - 1)) + p * (W / (q - 1)) + W / (p * q + 1) * (p * q + 1).choose t
```

- `A268298.upper_pair_weight_product` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.upper_pair_weight_product {p q k t b j : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hpq : p < q)
  (ht : t = 3 ^ (k + 1)) (hb : t = 3 ^ (b + j)) (hs : q < t) (hs' : q ≤ 3 ^ b) (hm : t + 1 < p * q)
  (he : a (3 ^ k * (p * q)) = 1) :
  3 ^ (j + 1) ∣ (p * (p - 1) + q * (q - 1)) * (p * q + 1) + (p - 1) * (q - 1) * (p * q + 1).choose t
```

### [`AnyResidue.lean`](lean/AnyResidue.lean)

**verified (not standalone, imports `AnyLift.lean`).**

- `A268298.pair_last_digit` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_last_digit {p q k t : ℕ} (hp : 5 ≤ p) (_hpq : p < q) (ht : t = 3 ^ (k + 1)) (hl : 2 * (p * q) < 3 * t)
  (hm : t + 1 < p * q) : (p * q + 1).choose t ≡ 1 [MOD 9] ∨ (p * q + 1).choose t ≡ 4 [MOD 9]
```

- `A268298.pair_two_test` · line 19 · verified · axioms `propext`

```lean
A268298.pair_two_test (x y : Fin 9) :
  ↑x % 3 = 1 →
    ↑y % 3 = 1 →
      ∀ (z : Fin 5), ↑z = 1 ∨ ↑z = 4 → ¬9 ∣ ((↑x + 1) * ↑x + (↑y + 1) * ↑y) * ((↑x + 1) * (↑y + 1) + 1) + ↑x * ↑y * ↑z
```

- `A268298.pair_two_impossible` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.pair_two_impossible {p q z : ℕ} (hp : 1 < p) (hq : 1 < q) (hp2 : p ≡ 2 [MOD 3]) (hq2 : q ≡ 2 [MOD 3])
  (hz : z ≡ 1 [MOD 9] ∨ z ≡ 4 [MOD 9]) (hd : 9 ∣ (p * (p - 1) + q * (q - 1)) * (p * q + 1) + (p - 1) * (q - 1) * z) :
  False
```

### [`AnyScale.lean`](lean/AnyScale.lean)

**verified (not standalone, imports `AnyPair.lean`).**

- `A268298.pair_nine_scale` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_nine_scale {p q k t u : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≠ q)
  (ht : t = 3 ^ (k + 1)) (hl : 2 * (p * q) < 3 * t) (hm : t + 1 < p * q) (hu : 0 < u) (ha : u ∣ p - 1)
  (hbc : u ∣ q - 1 ∨ u ∣ p * q + 1) (he : a (3 ^ k * (p * q)) = 1) :
  9 * u ∣ (p * (p - 1) + q * (q - 1)) * (p * q + 1) + (p - 1) * (q - 1) * (p * q + 1).choose t
```

### [`AnySum.lean`](lean/AnySum.lean)

**verified (not standalone, imports `AnyFront.lean`).**

- `A268298.any_cancel` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_cancel {t S j : ℕ} (ht : 0 < t) (h : 0 ≡ -(↑t * ↑S) [ZMOD ↑t * 3 ^ (j + 1)]) : 3 ^ (j + 1) ∣ S
```

- `A268298.any_top` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_top {M k b j W : ℕ} (h3 : ¬3 ∣ M) (ht : 3 ^ (k + 1) = 3 ^ (b + j)) (hs : M / M.minFac < 3 ^ (k + 1))
  (hm : 3 ^ (k + 1) + 1 < M) (hd : M + 1 ∣ W)
  (hw : ∀ (x : ℕ), x ∣ M → 1 < x → x < M → x - 1 ∣ W ∧ (x ≤ 3 ^ b ∨ 3 ^ j ∣ W / (x - 1))) (he : a (3 ^ k * M) = 1) :
  3 ^ (j + 1) ∣ ∑ z ∈ M.divisorsAntidiagonal, anyWeight W M (3 ^ (k + 1)) z.1 z.2
```

### [`Balance.lean`](lean/Balance.lean)

**verified (not standalone, imports `LeaderNear.lean`).**

- `A268298.extreme_cost` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.extreme_cost.{u_1} {α : Type u_1} (S : Finset α) (w : α → ℤ) (he : ∑ i ∈ S, w i = 0) {j : α} (hj : j ∈ S)
  {c : ℤ} (hc : ∀ i ∈ S, w i ≤ c) : -w j ≤ ↑(#S) * c
```

- `A268298.balanced_extremes` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.balanced_extremes.{u_1} {α : Type u_1} (S : Finset α) (w : α → ℤ) (he : ∑ i ∈ S, w i = 0) (hne : S.Nonempty)
  (hn : ∀ i ∈ S, w i ≠ 0) : ∃ i ∈ S, ∃ j ∈ S, w i < 0 ∧ 0 < w j ∧ -w i ≤ ↑(#S) * w j ∧ w j ≤ ↑(#S) * -w i
```

- `A268298.card_anti_le` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.card_anti_le (L : ℕ) : #L.divisorsAntidiagonal ≤ L
```

### [`Band.lean`](lean/Band.lean)

**verified (not standalone, imports `Tenth.lean`).**

- `A268298.band_cancel` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.band_cancel {x y z a : ℕ} (ha : 0 < a) (hl : 2 * (z * a) < x * a + 1 - y * a)
  (hu : 2 * (x * a + 1 - y * a) < 5 * (z * a)) : y + 2 * z ≤ x ∧ 2 * x < 2 * y + 5 * z
```

- `A268298.band_above` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.band_above {p t b : ℕ} (hp : 256 ≤ p) (hb : 3 ≤ b) (hl : p ^ b * p + 2 * t ≤ t * p)
  (hu : 2 * (t * p) < 2 * (p ^ b * p) + 5 * t) :
  p ^ b + 2 * p ^ (b - 1) + 3 * p ^ (b - 2) < t ∧ t < p ^ b + 3 * p ^ (b - 1)
```

- `A268298.pure_band` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pure_band {p b m k : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hb : 3 ≤ b) (hm : 0 < m)
  (hl : 2 * p ^ b < 3 * 3 ^ (k + 1)) (hu : 2 * 3 ^ (k + 1) < 3 * p ^ b) (he : a (3 ^ k * p ^ (b + 2 * m)) = 1) :
  have t := 3 ^ (k + 1);
  t + 2 * p ^ (b - 1) < p ^ b ∧ 2 * p ^ b < 2 * t + 5 * p ^ (b - 1) ∨
    p ^ b + 2 * p ^ (b - 1) + 3 * p ^ (b - 2) < t ∧ t < p ^ b + 3 * p ^ (b - 1)
```

### [`BandSides.lean`](lean/BandSides.lean)

**verified (not standalone, imports `PeriodNull.lean`).**

- `A268298.odd_step` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.odd_step {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a < b) : a + 1 < b
```

- `A268298.band_early` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.band_early {p b m i t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hto : Odd t) (hl : 2 * p ^ b < 3 * t) (hi : i < b + m) :
  p ^ i + 1 < t * p ^ (b + 2 * m - i)
```

- `A268298.band_late` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.band_late {p b m i t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hto : Odd t) (hu : 2 * t < 3 * p ^ b) (hi : b + m ≤ i)
  (hi' : i ≤ b + 2 * m) (h : b + m < i ∨ t < p ^ b) : t * p ^ (b + 2 * m - i) + 1 < p ^ i
```

- `A268298.null_at_boundary` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.null_at_boundary {p b k : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hb : 3 ≤ b) (ht : p ^ b < 3 ^ (k + 1))
  (hu : 2 * 3 ^ (k + 1) < 3 * p ^ b) (he : a (3 ^ k * p ^ (b + 2)) = 1) : 3 ∣ F (3 ^ (k + 1) * p - 1) (p ^ (b + 1) - 1)
```

### [`BellChord.lean`](lean/BellChord.lean)

**verified (not standalone, imports `BellCurve.lean`).**

- `A268298.bell_chord` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_chord {P T a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ^ 2 < P) (ht : c ≤ T) :
  (b - a) * (c - b) * (b - a + (c - b)) ≤ T * ((c - b) * (bell P b - bell P a) + (b - a) * (bell P b - bell P c))
```

- `A268298.bell_distance` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_distance {T d w L m n : ℝ} (ht : 0 < T) (hd : 1 ≤ d) (hw : 0 ≤ w) (hl : 0 ≤ L) (hw' : w ≤ d ^ 2)
  (hm : m ≤ 4 * L) (hn : n ≤ 45 * d * L) (hh : d * w * (d + w) ≤ T * (w * m + d * n)) : w ^ 2 ≤ T * (49 * d * L)
```

### [`BellCurve.lean`](lean/BellCurve.lean)

**verified (not standalone, imports `BellDeriv.lean`).**

- `A268298.bell_second` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_second {P T z : ℝ} (hz : 0 < z) (hp : z ^ 2 < P) (ht : z ≤ T) :
  ∃ d, HasDerivAt (fun t => -T * bellSlope (P / t ^ 2) - 2 * t) d z ∧ 0 ≤ d
```

- `A268298.bell_curve` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_curve {P T a c : ℝ} (ha : 0 < a) (hc : c ^ 2 < P) (ht : c ≤ T) :
  ConvexOn ℝ (Set.Icc a c) fun t => -T * bell P t - t ^ 2
```

### [`BellDeriv.lean`](lean/BellDeriv.lean)

**verified (not standalone, imports `TriNeed.lean`).**

- `A268298.bell_slope_deriv` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_slope_deriv {u : ℝ} (hu : 1 < u) : ∃ d, HasDerivAt bellSlope d u ∧ 1 / u ≤ d
```

- `A268298.bell_deriv` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_deriv {P z : ℝ} (hz : 0 < z) (hp : z ^ 2 < P) : HasDerivAt (bell P) (bellSlope (P / z ^ 2)) z
```

### [`BellGeom.lean`](lean/BellGeom.lean)

**verified (not standalone, imports `BellRate.lean`).**

- `A268298.bell_spread` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_spread {P T a b c L W : ℝ} (ha : 0 < a) (hd : 1 ≤ b - a) (hc : 0 < c) (hbP : b ^ 2 < P) (hcP : c ^ 2 < P)
  (hP : P ≤ T ^ 2) (hT : 0 < T) (ht : T ≤ (b - a) ^ 2) (hl : 0 ≤ L) (hh : |bell P a - bell P b| ≤ 4 * L)
  (hn : bell P a - bell P c ≤ (37 * (b - a) + 4) * L) (hw : b - a ≤ W) (hw' : T * (49 * (b - a) * L) ≤ W ^ 2) :
  |c - a| ≤ 2 * W ∧ |c - b| ≤ 2 * W
```

### [`BellMain.lean`](lean/BellMain.lean)

**verified (not standalone, imports `BellGeom.lean`).**

- `A268298.mag_spread` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_spread {P a b c : ℕ} {T L W : ℝ} (hp : 0 < P) (h : magClose P a b) (hh : magThird P a b c) (hP : ↑P ≤ T ^ 2)
  (hT : 0 < T) (ht : T ≤ (↑b - ↑a) ^ 2) (hl : Real.log (2 * ↑P) ≤ L) (hw : ↑b - ↑a ≤ W)
  (hw' : T * (49 * (↑b - ↑a) * L) ≤ W ^ 2) : |↑c - ↑a| ≤ 2 * W ∧ |↑c - ↑b| ≤ 2 * W
```

### [`BellRate.lean`](lean/BellRate.lean)

**verified (not standalone, imports `BellChord.lean`).**

- `A268298.bell_rate_cmp` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_rate_cmp {m P a b c d : ℕ} (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hd : c < d) (hab : P = a * b)
  (hcd : P = c * d) (hm : mag P a ≤ (2 * P) ^ m * mag P c) :
  binEntropy ↑a ↑b - binEntropy ↑c ↑d ≤ (↑m + 3) * Real.log (2 * ↑P)
```

- `A268298.bell_eval` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bell_eval {P a : ℕ} (ha : 0 < a) (hd : a ∣ P) : bell ↑P ↑a = binEntropy ↑a ↑(P / a)
```

### [`BigCheck.lean`](lean/BigCheck.lean)

**verified (not standalone, imports `LongFinish.lean`).**

- `A268298.big_test_start` · line 24 · verified · axioms `propext`

```lean
A268298.big_test_start : bigValue (3 ^ 9) 2 % 3 ^ 9 ≠ 0 ∧ bigValue (3 ^ 9) 8 % 3 ^ 9 ≠ 0
```

### [`BigEnd.lean`](lean/BigEnd.lean)

**verified (not standalone, imports `BigRule.lean`).**

- `A268298.choose_shift_lt` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_shift_lt {p a b x n k : ℕ} (hp : Nat.Prime p) (hd : p ^ (a + b) ∣ x) (hk : k < p ^ (b + 1))
  (ha : 0 < a) : ↑((x + n).choose k) ≡ ↑(n.choose k) [ZMOD ↑p ^ a]
```

- `A268298.big_end_shift` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.big_end_shift {M t b : ℕ} (ht : t = 3 ^ (b + 1 + 7)) (hm : t ≤ M + 1) (hh : 2187 * (M + 1 - t) < t) :
  F M t * (↑M + 1) ≡ ↑t [ZMOD ↑t * 3 ^ 8]
```

- `A268298.big_weight` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.big_weight {p i : ℕ} (hc : p ≡ 2 [MOD 3]) (hi : Even i) (h : 81 ∣ hugeW / i) : 3 ^ 4 ∣ geoWeight p hugeW i
```

- `A268298.endpoint_3591` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.endpoint_3591 {p t b : ℕ} (hc : p ≡ 2 [MOD 3]) (ht : t = 3 ^ (b + 1 + 7)) (hm : t ≤ p ^ 3591 + 1)
  (hh : 2187 * (p ^ 3591 + 1 - t) < t) :
  F (p ^ 3591) t * (↑p ^ hugeW - 1) ≡ ↑t * geoLast p hugeW 3591 [ZMOD ↑t * 3 ^ 12]
```

### [`BigFront.lean`](lean/BigFront.lean)

**verified (not standalone, imports `BigEnd.lean`).**

- `A268298.front_last_3591` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.front_last_3591 {p b t m : ℕ} (hp : 1 < p) (hc : p ≡ 2 [MOD 3]) (ht : t = 3 ^ (b + 7)) (hl : p ^ 3590 ≤ 3 ^ b) :
  G (t * p ^ m) (p ^ 3590) * (↑p ^ hugeW - 1) ≡ -(↑t * (↑p ^ m * geoWeight p hugeW 3590)) [ZMOD ↑t * 3 ^ 12]
```

- `A268298.front_3591` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.front_3591 {p b t : ℕ} (hp : 6561 ≤ p) (hc : p ≡ 2 [MOD 3]) (ht : t = 3 ^ (b + 7)) (hl : p ^ 3590 ≤ 3 ^ b) :
  inner p (3591 - 2) t 1 * (↑p ^ hugeW - 1) ≡
    -(↑t * ∑ i ∈ range (3591 - 1), ↑p ^ (3591 - (i + 1)) * geoWeight p hugeW (i + 1)) [ZMOD ↑t * 3 ^ 12]
```

### [`BigRule.lean`](lean/BigRule.lean)

**verified (not standalone, imports `BlockFormula.lean`).**

- `A268298.exact_test_3591` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exact_test_3591 {p d : ℕ} (hp : p ≡ 2 [MOD 3]) (hd : 0 < d) (hd' : d ≤ 5)
  (h : geoOddExact p hugeW 3591 ≡ 0 [ZMOD 3 ^ 12]) : bigValue (3 ^ (7 + d)) (p % 3 ^ d) % 3 ^ (7 + d) = 0
```

- `A268298.big_nonzero` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.big_nonzero {p : ℕ} (hp : p ≡ 2 [MOD 3]) : ¬geoOddExact p hugeW 3591 ≡ 0 [ZMOD 3 ^ 12]
```

### [`BlockAll.lean`](lean/BlockAll.lean)

**verified (not standalone, imports `BlockLow.lean`).**

- `A268298.dyadic_all` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyadic_all {u v s : ℕ} (hu : 0 < u) (hv : v = 27 ∨ 81 ≤ v) (ho : Odd v) (hl : u * 2 ^ s < 2 * v)
  (hz : s = 0 → u < v) : ∑ j ∈ range (s + 3 + 1), G (v * 2 ^ (s + 3 - j)) (u * 2 ^ j) < 0
```

- `A268298.dyadic_range` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyadic_range {k L s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L * 2 ^ (s + 3)) (hk : 2 ≤ k)
  (hl : L * 2 ^ s < 2 * 3 ^ (k + 1)) (hz : s = 0 → L < 3 ^ (k + 1)) : a (3 ^ k * (L * 2 ^ (s + 3))) < 1
```

### [`BlockCases.lean`](lean/BlockCases.lean)

**verified (not standalone, imports `BlockCheck.lean`).**

- `A268298.big_factor` · line 7 · verified · axioms `propext`

```lean
A268298.big_factor (i : Fin 3591) : 0 < ↑i → ↑i ∣ hugeW
```

- `A268298.big_test_mid` · line 11 · verified · axioms `propext`

```lean
A268298.big_test_mid (i : Fin 81) : ↑i % 9 = 5 → ↑i % 27 ≠ 14 → bigValue (3 ^ 11) ↑i % 3 ^ 11 ≠ 0
```

- `A268298.big_test_last` · line 16 · verified · axioms `propext`

```lean
A268298.big_test_last (i : Fin 243) : ↑i % 27 = 14 → bigValue (3 ^ 12) ↑i % 3 ^ 12 ≠ 0
```

### [`BlockCheck.lean`](lean/BlockCheck.lean)

**verified (not standalone, imports `LongFinish.lean`).**

- `A268298.big_test_start` · line 24 · verified · axioms `propext`

```lean
A268298.big_test_start : bigValue (3 ^ 9) 2 % 3 ^ 9 ≠ 0 ∧ bigValue (3 ^ 9) 8 % 3 ^ 9 ≠ 0
```

### [`BlockEnd.lean`](lean/BlockEnd.lean)

**verified (not standalone, imports `DyadStrict.lean`).**

- `A268298.penultimate` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.penultimate {a v : ℕ} (hv : 27 ≤ v) (hl : a < v) (hu : v < 2 * a) : G (4 * v) (2 * a) + G (2 * v) (4 * a) < 0
```

- `A268298.last_three` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.last_three {a v : ℕ} (hv : v = 27 ∨ 81 ≤ v) (ha : Even a) (hl : a < 2 * v) (hu : v < 2 * a) (hne : a ≠ v) :
  G (8 * v) a + G (4 * v) (2 * a) + G (2 * v) (4 * a) < 0
```

### [`BlockFinish.lean`](lean/BlockFinish.lean)

**verified (not standalone, imports `BlockAll.lean`).**

- `A268298.high_dyadic` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_dyadic {k M : ℕ} (h3 : ¬3 ∣ M) (hl : 1000 < 3 ^ k * M) (h8 : 8 ∣ M) (h : M ≤ 16 * 3 ^ (k + 1))
  (hz : 16 ∣ M ∨ M ≤ 8 * 3 ^ (k + 1)) : a (3 ^ k * M) < 1
```

### [`BlockFormula.lean`](lean/BlockFormula.lean)

**verified (not standalone, imports `BlockCases.lean`).**

- `A268298.block_rem_eq` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.block_rem_eq {m x b n : ℕ} (hm : 1 < m) (hn : n < 64 ^ b) : blockRem m x b n = x ^ n % m
```

- `A268298.geom_division` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_division {m z : ℕ} (hm : 1 < m) (hz : 2 < z) (n : ℕ) :
  (z ^ n % (m * (z - 1)) - 1) / (z - 1) = (z ^ n - 1) / (z - 1) % m
```

- `A268298.binary_geom_eq` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.binary_geom_eq {m : ℕ} (hm : 2 < m) (hm' : 2 * m ≤ 64 ^ 4) (x n : ℕ) : binaryGeom m x n = testGeom m x n
```

- `A268298.big_value_eq` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.big_value_eq {m : ℕ} (hm : 2 < m) (hm' : 2 * m ≤ 64 ^ 4) (p : ℕ) : bigValue m p = longValue m p hugeW 3591
```

### [`BlockLow.lean`](lean/BlockLow.lean)

**verified (not standalone, imports `LongPrefix.lean`).**

- `A268298.dyadic_tail` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyadic_tail (u v s : ℕ) :
  ∑ j ∈ range (s + 3 + 1), G (v * 2 ^ (s + 3 - j)) (u * 2 ^ j) =
    ∑ j ∈ range s, G (v * 2 ^ (s + 3 - j)) (u * 2 ^ j) + G (8 * v) (u * 2 ^ s) + G (4 * v) (2 * (u * 2 ^ s)) +
        G (2 * v) (4 * (u * 2 ^ s)) +
      G v (8 * (u * 2 ^ s))
```

- `A268298.dyadic_low` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyadic_low {u v s : ℕ} (hu : 0 < u) (hv : v = 27 ∨ 81 ≤ v) (ho : Odd v) (hl : u * 2 ^ s < 2 * v)
  (hh : v < 2 * (u * 2 ^ s)) (hz : s = 0 → u < v) : ∑ j ∈ range (s + 3 + 1), G (v * 2 ^ (s + 3 - j)) (u * 2 ^ j) < 0
```

### [`BlockTail.lean`](lean/BlockTail.lean)

**verified (not standalone, imports `TinySum.lean`).**

- `A268298.above_bound` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.above_bound {k M b : ℕ} (h3 : ¬3 ∣ M) (hb : 9 * b ^ 2 ≤ 3 ^ (k + 1) * M) (he : a (3 ^ k * M) = 1) :
  |∑ z ∈ M.divisorsAntidiagonal, above (3 ^ (k + 1)) b z.1 z.2| ≤ tailMass (3 ^ (k + 1) * M) b
```

- `A268298.chain_cut` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_cut {t f g r b : ℕ} (h : 2 ^ r * min (t * g) f ≤ b ∨ b < min (t * g) f) :
  ∑ j ∈ range (r + 1), above t b (f * 2 ^ j) (g * 2 ^ (r - j)) = if b < min (t * g) f then chain r f (t * g) else 0
```

### [`BoundExponent.lean`](lean/BoundExponent.lean)

**verified (not standalone, imports `PrimeScale.lean`).**

- `A268298.scale_exp_suffices` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.scale_exp_suffices {p t L h c s : ℕ} (hp : Nat.Prime p) (hs : scaleExp p t L h c ≤ s) :
  rateLimit (t * (L * p ^ (2 * h + c))) (L * p ^ (2 * h + c)) < p ^ s
```

- `A268298.exponent_large` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exponent_large {p k L r : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
  (hr : exponentLimit p (3 ^ (k + 1)) L ≤ r) : a (3 ^ k * (L * p ^ r)) ≠ 1
```

### [`BoundFamily.lean`](lean/BoundFamily.lean)

**verified (not standalone, imports `BoundPrime.lean`).**

- `A268298.factor_limits` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.factor_limits {p L k r : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L) (hr : 0 < r)
  (h : a (3 ^ k * (L * p ^ r)) = 1) : p < primeLimit (3 ^ (k + 1)) L ∧ r < exponentLimit p (3 ^ (k + 1)) L
```

- `A268298.finite_prime_powers` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.finite_prime_powers {L : ℕ} (h3 : ¬3 ∣ L) (k : ℕ) :
  {z | Nat.Prime z.1 ∧ z.1 ≠ 3 ∧ 0 < z.2 ∧ a (3 ^ k * (L * z.1 ^ z.2)) = 1}.Finite
```

### [`BoundPrime.lean`](lean/BoundPrime.lean)

**verified (not standalone, imports `BoundExponent.lean`).**

- `A268298.large_dvd_succ` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_dvd_succ {p L r s x : ℕ} (hp : Nat.Prime p) (hL : 0 < L) (hx : x ∣ L * p ^ r) (hl : L * p ^ s < x) :
  p ^ (s + 1) ∣ x
```

- `A268298.prime_common_succ` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_common_succ {p L r t : ℕ} (hp : Nat.Prime p) (hL : 0 < L) (ht : 0 < t) (s : ℕ) :
  commonScale t (L * p ^ r) (t * L * p ^ s) (p ^ (s + 1))
```

- `A268298.even_scale` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_scale {p L k s : ℕ} (hp : Nat.Prime p) (h3 : ¬3 ∣ L * p ^ (2 * (s + 1))) (ht : 9 ≤ 3 ^ (k + 1) * L)
  (hl : 3 ^ (k + 1) * L + 3 ≤ p) (hd : rateLimit (3 ^ (k + 1) * L) L < p ^ (s + 1)) :
  a (3 ^ k * (L * p ^ (2 * (s + 1)))) ≠ 1
```

- `A268298.prime_free_pow` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_free_pow {p L : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L) (r : ℕ) : ¬3 ∣ L * p ^ r
```

- `A268298.prime_bound_large` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_bound_large {p L k r : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L) (hr : 0 < r)
  (hl : primeLimit (3 ^ (k + 1)) L ≤ p) : a (3 ^ k * (L * p ^ r)) ≠ 1
```

### [`Bounds.lean`](lean/Bounds.lean)

**verified.**

- `A268298.log_by_count` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.log_by_count {n p b : ℕ} (hp : Nat.Prime p) (hb : Nat.log p n < b) :
  Nat.log p n = ∑ i ∈ Ico 1 b, if p ^ i ≤ n then 1 else 0
```

- `A268298.lcm_mono` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lcm_mono {m n : ℕ} (h : m ≤ n) : m.lcmUpto ≤ n.lcmUpto
```

- `A268298.level_bound` · line 26 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.level_bound {n a b w : ℕ} (h : n = a + b) (hba : b ≤ a) (_hw : 0 < w) :
  (if w ≤ n then 1 else 0) ≤ (if w ≤ a then 1 else 0) + if w ≤ a % w + b % w then 1 else 0
```

- `A268298.count_filter_nat` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_filter_nat (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
  (∑ i ∈ s, if P i then 1 else 0) = #(filter P s)
```

- `A268298.lcm_step` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lcm_step {n a b : ℕ} (h : n = a + b) (hba : b ≤ a) : n.lcmUpto ∣ a.lcmUpto * n.choose a
```

- `A268298.lcm_four` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lcm_four (n : ℕ) : n.lcmUpto ≤ 4 ^ n
```

- `A268298.six_step_floor` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.six_step_floor (m w : ℕ) (hw : 0 < w) :
  (if w ≤ 6 * m then 1 else 0) + (3 * m / w + 2 * m / w + 2 * m / w) ≤
    (if w ≤ 2 * m then 1 else 0) + (6 * m / w + m / w)
```

- `A268298.six_step_dvd` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.six_step_dvd (m : ℕ) :
  (6 * m).lcmUpto * ((3 * m).factorial * (2 * m).factorial * (2 * m).factorial) ∣
    (2 * m).lcmUpto * ((6 * m).factorial * m.factorial)
```

- `A268298.factorial_six` · line 113 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.factorial_six (m : ℕ) :
  (6 * m).factorial * m.factorial ≤ 108 ^ m * ((3 * m).factorial * (2 * m).factorial * (2 * m).factorial)
```

- `A268298.lcm_six` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lcm_six (m : ℕ) : (6 * m).lcmUpto ≤ 1728 ^ m
```

- `A268298.carry_iff` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.carry_iff {n k w : ℕ} (h : k ≤ n) (hw : 0 < w) : w ≤ k % w + (n - k) % w ↔ n % w < k % w
```

- `A268298.choose_count` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_count {n k p b : ℕ} (hp : Nat.Prime p) (h : k ≤ n) (hb : Nat.log p n < b) :
  (n.choose k).factorization p = ∑ i ∈ Ico 1 b, if n % p ^ i < k % p ^ i then 1 else 0
```

- `A268298.rem_as` · line 159 · verified · axioms `propext`

```lean
A268298.rem_as {n a b d : ℕ} (he : n = a * d + b) (h : b < d) : n % d = b
```

- `A268298.common_carry` · line 162 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.common_carry {p q w : ℕ} (hp : 100 ≤ p) (hl : 107 * p ≤ 20 * q) (hu : 5 * q ≤ 28 * p) (hw : q / 6 < w)
  (hc : q % w < q / 17 % w) : 3 * q % w < (p - 1) % w ∧ q % w < (3 * p - 1) % w
```

- `A268298.common_dvd` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.common_dvd {p q : ℕ} (hp : 100 ≤ p) (hl : 107 * p ≤ 20 * q) (_hu : 5 * q ≤ 28 * p) (n k : ℕ) (hk : k ≤ n)
  (hn : n ≤ 3 * q) (hc : ∀ (w : ℕ), q / 6 < w → q % w < q / 17 % w → n % w < k % w) :
  q.choose (q / 17) ∣ (q / 6).lcmUpto * n.choose k
```

- `A268298.common_lower` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.common_lower {p q : ℕ} (hp : 100 ≤ p) (hl : 107 * p ≤ 20 * q) (hu : 5 * q ≤ 28 * p)
  (he : (3 * q).choose (p - 1) = q.choose (3 * p - 1) + (p * q).choose 2) :
  q.choose (q / 17) ≤ 1728 ^ ((q + 35) / 36) * (p * q) ^ 2
```

- `A268298.wt_succ` · line 218 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.wt_succ {n i : ℕ} (a b : ℕ) (h : i < n) : wt n a b (i + 1) * ((i + 1) * b) = wt n a b i * ((n - i) * a)
```

- `A268298.wt_peak` · line 228 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.wt_peak {n k a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (hk : k ≤ n) (hl : k * b ≤ (n - k + 1) * a)
  (hu : (n - k) * a ≤ (k + 1) * b) (i : ℕ) (hi : i ≤ n) : wt n a b i ≤ wt n a b k
```

- `A268298.wt_sum` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.wt_sum (n a b : ℕ) : ∑ i ∈ range (n + 1), wt n a b i = (a + b) ^ n
```

- `A268298.wt_upper` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.wt_upper {n k : ℕ} (a b : ℕ) (hk : k ≤ n) : n.choose k * a ^ k * b ^ (n - k) ≤ (a + b) ^ n
```

- `A268298.wt_lower` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.wt_lower {n k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : k ≤ n) (hl : k * b ≤ (n - k + 1) * a)
  (hu : (n - k) * a ≤ (k + 1) * b) : (a + b) ^ n ≤ (n + 1) * (n.choose k * a ^ k * b ^ (n - k))
```

- `A268298.binom_seventeen` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.binom_seventeen (q : ℕ) : 44 ^ (q / 17) ≤ (q + 1) * q.choose (q / 17)
```

- `A268298.exp_44` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exp_44 (h : ℕ) (hh : 200 ≤ h) : 1728 ^ (17 * h + 51) * (17 * (h + 1)) ^ 180 < (44 ^ 36) ^ h
```

- `A268298.common_impossible` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.common_impossible {p q : ℕ} (hp : 100 ≤ p) (hl : 107 * p ≤ 20 * q) (hu : 5 * q ≤ 28 * p) (hq : 3400 ≤ q) :
  (3 * q).choose (p - 1) ≠ q.choose (3 * p - 1) + (p * q).choose 2
```

### [`Brief11421.lean`](lean/Brief11421.lean)

**verified (not standalone, imports `Brief153.lean`).**

- `A268298.brief_factor_11421` · line 9 · verified · axioms `propext`

```lean
A268298.brief_factor_11421 (i : Fin 5711) : 0 < ↑i → ↑i ∣ briefW11421
```

- `A268298.brief_test_11421` · line 14 · verified · axioms `propext`

```lean
A268298.brief_test_11421 : 3 ^ (7 + 1) ∣ sumWeights briefW11421 5710 + 2 * (briefW11421 / 11421) * 217
```

- `A268298.brief_residue_11421` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_residue_11421 {p r k w : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w)
  (hr : r = 3 ^ w * 11421) (hr' : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 217 [MOD 729]
```

### [`Brief153.lean`](lean/Brief153.lean)

**verified (not standalone, imports `BriefTop.lean`).**

- `A268298.brief_factor_153` · line 9 · verified · axioms `propext`

```lean
A268298.brief_factor_153 (i : Fin 77) : 0 < ↑i → ↑i ∣ briefW153
```

- `A268298.brief_test_153` · line 14 · verified · axioms `propext`

```lean
A268298.brief_test_153 : 3 ^ (3 + 1) ∣ sumWeights briefW153 76 + 2 * (briefW153 / 153) * 22
```

- `A268298.brief_residue_153` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_residue_153 {p r k w : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w)
  (hr : r = 3 ^ w * 153) (hr' : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 22 [MOD 27]
```

### [`Brief32319.lean`](lean/Brief32319.lean)

**verified (not standalone, imports `Brief11421.lean`).**

- `A268298.brief_factor_32319` · line 9 · verified · axioms `propext`

```lean
A268298.brief_factor_32319 (i : Fin 16160) : 0 < ↑i → ↑i ∣ briefW32319
```

- `A268298.brief_test_32319` · line 14 · verified · axioms `propext`

```lean
A268298.brief_test_32319 : 3 ^ (8 + 1) ∣ sumWeights briefW32319 16159 + 2 * (briefW32319 / 32319) * 163
```

- `A268298.brief_residue_32319` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_residue_32319 {p r k w : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w)
  (hr : r = 3 ^ w * 32319) (hr' : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 163 [MOD 729]
```

### [`BriefBand.lean`](lean/BriefBand.lean)

**verified (not standalone, imports `BriefMass.lean`).**

- `A268298.brief_small` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_small (p : ℕ) (hp : Nat.Prime p) (hp' : 5 ≤ p) (hu : p < 41) (hc : p ≡ 2 [MOD 3]) :
  p = 5 ∨ p = 11 ∨ p = 17 ∨ p = 23 ∨ p = 29
```

- `A268298.brief_band` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_band {p k r : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hu : p < 41) (hc : p ≡ 2 [MOD 3]) (hr : 7 ≤ r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) : briefBand p (3 ^ (k + 1)) (p ^ r)
```

### [`BriefBins.lean`](lean/BriefBins.lean)

**verified (not standalone, imports `BriefCompare.lean`).**

- `A268298.brief_low_5` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_low_5 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 5 * Q) (hl : 2 * (5 * Q) < 3 * t)
  (hg : 243 * (5 * Q + 1 - t) < 122 * t) : (5 * Q).choose (5 * Q + 1 - t) < (t * 5).choose (Q - 1)
```

- `A268298.brief_low_11` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_low_11 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 11 * Q) (hl : 2 * (11 * Q) < 3 * t)
  (hg : 243 * (11 * Q + 1 - t) < 62 * t) : (11 * Q).choose (11 * Q + 1 - t) < (t * 11).choose (Q - 1)
```

- `A268298.brief_high_11` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_high_11 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 11 * Q) (hl : 2 * (11 * Q) < 3 * t)
  (hg : 67 * t ≤ 243 * (11 * Q + 1 - t)) : (t * 11).choose Q < (11 * Q).choose (11 * Q + 1 - t)
```

- `A268298.brief_low_17` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_low_17 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 17 * Q) (hl : 2 * (17 * Q) < 3 * t)
  (hg : 243 * (17 * Q + 1 - t) < 21 * t) : (17 * Q).choose (17 * Q + 1 - t) < (t * 17).choose (Q - 1)
```

- `A268298.brief_high_17` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_high_17 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 17 * Q) (hl : 2 * (17 * Q) < 3 * t)
  (hg : 54 * t ≤ 243 * (17 * Q + 1 - t)) : (t * 17).choose Q < (17 * Q).choose (17 * Q + 1 - t)
```

- `A268298.brief_low_23` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_low_23 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 23 * Q) (hl : 2 * (23 * Q) < 3 * t)
  (hg : 243 * (23 * Q + 1 - t) < 21 * t) : (23 * Q).choose (23 * Q + 1 - t) < (t * 23).choose (Q - 1)
```

- `A268298.brief_high_23` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_high_23 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 23 * Q) (hl : 2 * (23 * Q) < 3 * t)
  (hg : 54 * t ≤ 243 * (23 * Q + 1 - t)) : (t * 23).choose Q < (23 * Q).choose (23 * Q + 1 - t)
```

- `A268298.brief_low_29` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_low_29 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 29 * Q) (hl : 2 * (29 * Q) < 3 * t)
  (hg : 243 * (29 * Q + 1 - t) < 19 * t) : (29 * Q).choose (29 * Q + 1 - t) < (t * 29).choose (Q - 1)
```

- `A268298.brief_high_29` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_high_29 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t < 29 * Q) (hl : 2 * (29 * Q) < 3 * t)
  (hg : 20 * t ≤ 243 * (29 * Q + 1 - t)) : (t * 29).choose Q < (29 * Q).choose (29 * Q + 1 - t)
```

### [`BriefCheck.lean`](lean/BriefCheck.lean)

**verified (not standalone, imports `BriefBand.lean`).**

- `A268298.brief_big_check` · line 12 · verified · axioms `propext`

```lean
A268298.brief_big_check (i : Fin 7) :
  0 < ↑i →
    ∀ (j : Fin 5),
      1 ≤ ↑j →
        have p := 6 * ↑j + 5;
        briefTest p (3 ^ ↑i * 47) = true ∧
          briefTest p (3 ^ ↑i * 133) = true ∧ (↑i ≤ 2 → briefTest p (3 ^ ↑i * 51) = true)
```

- `A268298.brief_small_check` · line 19 · verified · axioms `propext`

```lean
A268298.brief_small_check (i : Fin 69) : 3 ≤ ↑i → ∀ (j : Fin 5), 1 ≤ ↑j → briefTest (6 * ↑j + 5) (2 * ↑i + 1) = true
```

### [`BriefCompare.lean`](lean/BriefCompare.lean)

**verified (not standalone, imports `BriefRange.lean`).**

- `A268298.brief_compare` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_compare {N K M J x u : ℕ} (hx : 2048 ≤ x) (hk : 0 < K) (hn : K < N) (hj : 0 < J) (hm : 2 * J ≤ M)
  (hu : 0 < u) (h1 : M ^ M ≤ u * (J ^ J * (M - J) ^ (M - J))) (h2 : 2 * u * (K ^ K * (N - K) ^ (N - K)) ≤ N ^ N)
  (h3 : u * N * (N - K) * (N * 2048 + 1) * 1 ^ 2048 < 2 ^ 2048) :
  (M * (x + 1)).choose (J * (x + 1)) < (N * x).choose (K * x - 1)
```

### [`BriefDigits.lean`](lean/BriefDigits.lean)

**verified (not standalone, imports `BriefJoin.lean`).**

- `A268298.brief_digits` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_digits {p k r : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hu : p < 41) (hc : p ≡ 2 [MOD 3]) (hr : 7 ≤ r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (ht : 3 ^ (k + 1) < p ^ r) (he : a (3 ^ k * p ^ r) = 1) :
  ¬((p ^ r + 1).choose (3 ^ (k + 1)) ≡ 217 [MOD 729] ∨
      (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 163 [MOD 729] ∨ (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 22 [MOD 27])
```

- `A268298.brief_first` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_first {p k s : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hs : 3 ≤ s) (he : a (3 ^ k * p ^ (2 * s + 1)) = 1) :
  p ∣ 3 ^ (k + 1) + 3 ^ (k + 1) / p ∨ p ^ s ∣ 3 ^ (k + 1) - 1
```

- `A268298.brief_one` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_one {p k s : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hu : p < 41) (hc : p ≡ 1 [MOD 3]) (hs : 3 ≤ s)
  (hs' : s < 69) (hl : 2 * p ^ (2 * s + 1) < 3 * 3 ^ (k + 1)) (ht : 3 ^ (k + 1) < p ^ (2 * s + 1)) :
  a (3 ^ k * p ^ (2 * s + 1)) ≠ 1
```

### [`BriefFactors.lean`](lean/BriefFactors.lean)

**verified (not standalone, imports `BriefTop.lean`).**

- `A268298.checkWeights_dvd` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.checkWeights_dvd {W n : ℕ} (h : checkWeights W n = true) (i : ℕ) (hi : 0 < i) (hu : i ≤ n) : i ∣ W
```

### [`BriefFinish.lean`](lean/BriefFinish.lean)

**verified (not standalone, imports `BriefDigits.lean`).**

- `A268298.brief_no_top` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_no_top {p k r : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hu : p < 41) (hr : 7 ≤ r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) : a (3 ^ k * p ^ r) ≠ 1
```

### [`BriefJoin.lean`](lean/BriefJoin.lean)

**verified (not standalone, imports `BriefCheck.lean`, `BriefOne.lean`, `FastW32319.lean`).**

No named theorems or lemmas found.

### [`BriefMass.lean`](lean/BriefMass.lean)

**verified (not standalone, imports `BriefBins.lean`).**

- `A268298.brief_mass` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_mass {p k r : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) :
  have Q := p ^ (r - 1);
  have t := 3 ^ (k + 1);
  t < p * Q ∧
    2 * (p * Q) < 3 * t ∧
      (t * p).choose (Q - 1) ≤ (p * Q).choose (p * Q + 1 - t) ∧ (p * Q).choose (p * Q + 1 - t) ≤ (t * p).choose Q
```

### [`BriefOne.lean`](lean/BriefOne.lean)

**verified (not standalone, imports `BriefBand.lean`).**

- `A268298.brief_one_check` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_one_check (i : Fin 69) :
  3 ≤ ↑i → ∀ (j : Fin 7), 1 ≤ ↑j → Nat.Prime (6 * ↑j + 1) → briefOne (6 * ↑j + 1) (2 * ↑i + 1) = true
```

### [`BriefRange.lean`](lean/BriefRange.lean)

**verified (not standalone, imports `BriefStep.lean`).**

- `A268298.brief_choices` · line 7 · verified · axioms none

```lean
A268298.brief_choices (i : Fin 122) :
  fastC (243 + ↑i) ↑i ≡ 217 [MOD 729] ∨ fastC (243 + ↑i) ↑i ≡ 163 [MOD 729] →
    ↑i = 18 ∨ ↑i = 20 ∨ ↑i = 54 ∨ ↑i = 56 ∨ ↑i = 61 ∨ ↑i = 67
```

- `A268298.brief_none` · line 11 · verified · axioms none

```lean
A268298.brief_none (i : Fin 5) : ¬fastC (9 + ↑i) ↑i ≡ 22 [MOD 27]
```

- `A268298.brief_read` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_read {M t a k : ℕ} (ha : a < k + 1) (ht : t = 3 ^ (k + 1)) (hl : 2 * M < 3 * t) (hu : t < M) :
  ∃ h ≤ 3 ^ a / 2,
    h * t ≤ 3 ^ a * (M + 1 - t) ∧
      3 ^ a * (M + 1 - t) < (h + 1) * t ∧ (M + 1).choose t ≡ fastC (3 ^ a + h) h [MOD 3 ^ (a + 1)]
```

### [`BriefStep.lean`](lean/BriefStep.lean)

**verified (not standalone, imports `BriefTop.lean`).**

- `A268298.brief_gcd` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_gcd {a h : ℕ} (hh : 0 < h) (hl : h < 3 ^ a) :
  ∃ d, 0 < d ∧ d ∣ 3 ^ a + h ∧ d * 3 ^ (a + 1) / (d * 3 ^ (a + 1)).gcd h = 3 ^ (a + 1)
```

- `A268298.brief_step` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_step {t b a e : ℕ} (ht : t = 3 ^ (b + a)) (he : e < t) :
  (t + e).choose e ≡ (3 ^ a + e / 3 ^ b).choose (e / 3 ^ b) [MOD 3 ^ (a + 1)]
```

### [`BriefTop.lean`](lean/BriefTop.lean)

**verified (not standalone, imports `ShortInner.lean`).**

- `A268298.brief_top` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_top {p k r n w j L W : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hj : 0 < j) (hj' : j ≤ 8)
  (hv : 2 ≤ w) (hr : r = 3 ^ w * n) (hr' : 7 ≤ r) (hn : n = 2 * L + 1) (hw : 0 < W) (hw' : 3 ^ j ∣ W)
  (hd : ∀ (i : ℕ), 0 < i → i ≤ L → i ∣ W) (hd' : n ∣ W) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) : 3 ^ (j + 1) ∣ sumWeights W L + 2 * (W / n) * (p ^ r + 1).choose (3 ^ (k + 1))
```

- `A268298.brief_cancel` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_cancel {x m a c z d : ℕ} (hm : 0 < m) (h : m ∣ a + c * x) (h' : m ∣ a + c * z) (he : m / m.gcd c = d) :
  x ≡ z [MOD d]
```

### [`CalChecks.lean`](lean/unverified/CalChecks.lean)

**unverified (not standalone, imports `MagAsym.lean`) — fails.**

First error

> Unknown constant `Nat.div_mul_eq_mul_div`

No named theorems or lemmas found.

### [`CentralDouble.lean`](lean/CentralDouble.lean)

**verified (not standalone, imports `DoublePeaks.lean`).**

- `A268298.central_double` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_double {d R k : ℕ} (h3 : ¬3 ∣ 2 * d * R) (hk : 384 ≤ 3 ^ (k + 1)) (hd : 5 ≤ d)
  (hl : 3 ^ (k + 1) * (2 * d) < R) (hadj : ∀ (x : ℕ), x ∣ 2 * d * R → x < R → x ≤ 2 * d)
  (hprev : ∀ (x : ℕ), x ∣ 2 * d * R → x < 2 * d → x = d ∨ 192 * x ≤ d) : a (3 ^ k * (2 * d * R)) ≠ 1
```

- `A268298.rough_twice_gap` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.rough_twice_gap {d x : ℕ} (hd : 1 < d) (hf : 384 ≤ d.minFac) (hx : x ∣ 2 * d) (hx' : x < 2 * d) :
  x = d ∨ 192 * x ≤ d
```

### [`CentralUniversal.lean`](lean/CentralUniversal.lean)

**verified (not standalone, imports `EvenAdj.lean`).**

- `A268298.central_ratio` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_ratio {p q k : ℕ} (h3 : ¬3 ∣ p * q) (hp : 0 < p) (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p)
  (he : a (3 ^ k * (p * q)) = 1) : 2 * q < 5 * (3 ^ (k + 1) * p)
```

- `A268298.central_four` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_four {p q k : ℕ} (h3 : ¬3 ∣ p * q) (hp : 0 < p) (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p)
  (h4 : 4 ∣ p * q) (he : a (3 ^ k * (p * q)) = 1) : q < 3 ^ (k + 1) * p
```

### [`ChainCases.lean`](lean/ChainCases.lean)

**verified (not standalone, imports `ChainRange.lean`).**

- `A268298.chain_length_neg` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_length_neg {k L r A B s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L * 2 ^ (r + 1)) (hB : 0 < B)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ L → A ≤ q ∧ q ≤ B) (hn : L.primeFactorsList.length = 2 * (s + 1))
  (hgap : 2 * (2 ^ (r + 1) * (3 ^ (k + 1) * B ^ s)) + 2 ≤ A ^ (s + 1))
  (hl : 5 * B ^ (s + 1) ≤ 3 ^ (k + 1) * A ^ (s + 1) * 2 ^ r)
  (hu : B ^ (s + 1) * 2 ^ (r + 1) < 4 * (3 ^ (k + 1) * A ^ (s + 1))) : a (3 ^ k * (L * 2 ^ (r + 1))) ≠ 1
```

- `A268298.chain_length_pos` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_length_pos {L A B s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L * 2) (hB : 0 < B)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ L → A ≤ q ∧ q ≤ B) (hn : L.primeFactorsList.length = 2 * (s + 1))
  (hgap : 12 * B ^ s + 2 ≤ A ^ (s + 1)) (ha : 15 ≤ A ^ (s + 1)) (hl : 3 * B ^ (s + 1) ≤ 4 * A ^ (s + 1)) : a (L * 2) ≠ 1
```

### [`ChainCenter.lean`](lean/ChainCenter.lean)

**verified (not standalone, imports `ChainCount.lean`).**

- `A268298.chain_bounds` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_bounds {L q r u v c d : ℕ} (hq : Nat.Prime q) (hL : 0 < L) (hm : u * v = L * q ^ r) (huv : u < v)
  (hv : v < c * u) (hx : ∃ x, x ∣ u * v ∧ x < u ∧ u < d * x) :
  (c * d ≤ q → 3 ≤ #L.divisors) ∧ (c * d ^ 2 ≤ q → 4 ≤ #L.divisors)
```

- `A268298.chain_center` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_center {L q r : ℕ} (hq : Nat.Prime q) (hL : 0 < L) (ho : Odd (L * q ^ r)) (h3 : ¬3 ∣ L * q ^ r)
  (hl : 10616832 ≤ L * q ^ r) (hn : ∀ (z : ℕ), z ^ 2 ≠ L * q ^ r) (he : a (L * q ^ r) = 1) :
  (6912 ≤ q → 3 ≤ #L.divisors) ∧
    (7962624 ≤ q → 4 ≤ #L.divisors) ∧ (108 ≤ q → #L.divisors ≤ 3 → ∃ u v, u * v = L * q ^ r ∧ 3 * u < v ∧ v < 6 * u)
```

### [`ChainCount.lean`](lean/ChainCount.lean)

**verified (not standalone, imports `PQPower.lean`).**

- `A268298.chain_injective` · line 5 · verified · axioms `propext`

```lean
A268298.chain_injective {q x y f i j : ℕ} (hq : Nat.Prime q) (hx : x = f * q ^ i) (hy : y = f * q ^ j) (hl : x < q * y)
  (hu : y < q * x) : x = y
```

- `A268298.chain_count` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_count {L q r : ℕ} (hq : Nat.Prime q) (hL : 0 < L) (S : Finset ℕ) (hd : ∀ x ∈ S, x ∣ L * q ^ r)
  (hs : ∀ x ∈ S, ∀ y ∈ S, x < q * y) : #S ≤ #L.divisors
```

- `A268298.chain_triple` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_triple {L q r x u v : ℕ} (hq : Nat.Prime q) (hL : 0 < L) (hm : u * v = L * q ^ r) (hx : x ∣ u * v)
  (hxu : x < u) (huv : u < v) (hvx : v < q * x) : 3 ≤ #L.divisors
```

- `A268298.chain_four` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_four {L q r x u v y : ℕ} (hq : Nat.Prime q) (hL : 0 < L) (hm : u * v = L * q ^ r) (hxy : x * y = u * v)
  (hxu : x < u) (huv : u < v) (hyx : y < q * x) : 4 ≤ #L.divisors
```

### [`ChainLengths.lean`](lean/ChainLengths.lean)

**verified (not standalone, imports `ChainMain.lean`).**

- `A268298.half_split` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.half_split {L A B s : ℕ} (hl : 0 < L) (h : ∀ (q : ℕ), Nat.Prime q → q ∣ L → A ≤ q ∧ q ≤ B)
  (hn : L.primeFactorsList.length = 2 * s) : ∃ f g, f * g = L ∧ A ^ s ≤ f ∧ A ^ s ≤ g
```

- `A268298.length_blocks` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.length_blocks {L A B s r t f g : ℕ} (hl : 0 < L) (ht : 0 < t) (hb : 0 < B)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ L → A ≤ q ∧ q ≤ B) (hn : L.primeFactorsList.length = 2 * (s + 1)) (he : f * g = L) :
  2 ^ r * min (t * g) f ≤ 2 ^ r * (t * B ^ s) ∨ A ^ (s + 1) ≤ f ∧ f ≤ B ^ (s + 1) ∧ A ^ (s + 1) ≤ g ∧ g ≤ B ^ (s + 1)
```

### [`ChainMain.lean`](lean/ChainMain.lean)

**verified (not standalone, imports `ChainSum.lean`).**

- `A268298.chain_exclude` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_exclude {k L r b : ℕ} {c : ℤ} (ho : Odd L) (h3 : ¬3 ∣ L * 2 ^ r)
  (hb : 9 * b ^ 2 ≤ 3 ^ (k + 1) * (L * 2 ^ r)) (hc : |c| = 1) (hn : ∃ f g, f * g = L ∧ b < min (3 ^ (k + 1) * g) f)
  (hh :
    ∀ (f g : ℕ),
      f * g = L →
        2 ^ r * min (3 ^ (k + 1) * g) f ≤ b ∨
          b < min (3 ^ (k + 1) * g) f ∧ tailMass (3 ^ (k + 1) * (L * 2 ^ r)) b < c * chain r f (3 ^ (k + 1) * g)) :
  a (3 ^ k * (L * 2 ^ r)) ≠ 1
```

### [`ChainMass.lean`](lean/ChainMass.lean)

**verified (not standalone, imports `ChainSigns.lean`).**

- `A268298.chain_mass_neg` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_mass_neg {u v b r : ℕ} (hu : b < u) (hv : Odd v) (hv' : 3 ≤ v) (hl : 5 * u ≤ v * 2 ^ r)
  (hh : u * 2 ^ (r + 1) < 4 * v) : tailMass (u * v * 2 ^ (r + 1)) b < -1 * chain (r + 1) u v
```

- `A268298.chain_mass_pos` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_mass_pos {u v b : ℕ} (hb : b < u / 2) (hu : 15 ≤ u) (ho : Odd u) (hl : 2 * u < v) (hh : v ≤ 4 * u) :
  tailMass (u * v * 2 ^ 1) b < 1 * chain 1 u v
```

### [`ChainNear.lean`](lean/ChainNear.lean)

**verified (not standalone, imports `Balance.lean`).**

- `A268298.make_near` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.make_near {L t r P x y u v a c : ℕ} (hL : 0 < L) (he : x * y = L) (hf : u * v = L) (hl : 512 * L ^ 2 ≤ P)
  (hs : 11520000 ≤ P) (ha : Leader P 3 x a (-chain r x (t * y))) (hc : Leader P 3 (t * v) c (chain r u (t * v)))
  (h1 : -chain r x (t * y) ≤ ↑(#L.divisorsAntidiagonal) * chain r u (t * v))
  (h2 : chain r u (t * v) ≤ ↑(#L.divisorsAntidiagonal) * -chain r x (t * y)) : nearDyad t L
```

- `A268298.sum_near` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.sum_near {L t r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (ht : Odd t) (ht3 : 3 ∣ t) (hb : 128 * (t * L) ≤ 2 ^ r)
  (hs : 11520000 ≤ t * (L * 2 ^ r)) (he : ∑ z ∈ L.divisorsAntidiagonal, chain r z.1 (t * z.2) = 0) : nearDyad t L
```

- `A268298.chain_near` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_near {L k r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (hb : 128 * (3 ^ (k + 1) * L) ≤ 2 ^ r)
  (hs : 11520000 ≤ 3 ^ (k + 1) * (L * 2 ^ r)) (he : a (3 ^ k * (L * 2 ^ r)) = 1) : nearDyad (3 ^ (k + 1)) L
```

### [`ChainPrime.lean`](lean/ChainPrime.lean)

**verified (not standalone, imports `Ratio43.lean`).**

- `A268298.chain_residual` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_residual {L k r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) :
  a (3 ^ k * (L * 2 ^ r)) - 1 = ∑ z ∈ L.divisorsAntidiagonal, chain r z.1 (3 ^ (k + 1) * z.2)
```

- `A268298.chain_prime` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k r : ℕ) :
  a (3 ^ k * (p * 2 ^ r)) - 1 = chain r 1 (3 ^ (k + 1) * p) + chain r p (3 ^ (k + 1))
```

- `A268298.large_chain` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_chain {L t r d P f g : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (ht : Odd t) (ht3 : 3 ∣ t) (hd : 1 ≤ d)
  (hl : 2 ^ (2 * d + 1) * (t * L) ≤ 2 ^ r) (hP : P = t * (L * 2 ^ r)) (hsize : 524288 ≤ P) (he : f * g = L) :
  (∃ a, Leader P d f a (-chain r f (t * g))) ∨ ∃ a, Leader P d (t * g) a (chain r f (t * g))
```

- `A268298.chain_prime_large` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_prime_large {p r : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hl : 24 * p ≤ 2 ^ r)
  (hs : 524288 ≤ 3 * (p * 2 ^ r)) : a (p * 2 ^ r) ≠ 1
```

### [`ChainRange.lean`](lean/ChainRange.lean)

**verified (not standalone, imports `ChainLengths.lean`).**

- `A268298.chain_length` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_length {k L r A B s : ℕ} {c : ℤ} (ho : Odd L) (h3 : ¬3 ∣ L * 2 ^ r) (hr : 1 ≤ r) (hB : 0 < B)
  (hc : |c| = 1) (h : ∀ (q : ℕ), Nat.Prime q → q ∣ L → A ≤ q ∧ q ≤ B) (hn : L.primeFactorsList.length = 2 * (s + 1))
  (hgap : 2 * (2 ^ r * (3 ^ (k + 1) * B ^ s)) + 2 ≤ A ^ (s + 1))
  (hh :
    ∀ (f g : ℕ),
      Odd f →
        Odd g →
          A ^ (s + 1) ≤ f →
            f ≤ B ^ (s + 1) →
              A ^ (s + 1) ≤ g →
                g ≤ B ^ (s + 1) →
                  tailMass (f * (3 ^ (k + 1) * g) * 2 ^ r) (2 ^ r * (3 ^ (k + 1) * B ^ s)) <
                    c * chain r f (3 ^ (k + 1) * g)) :
  a (3 ^ k * (L * 2 ^ r)) ≠ 1
```

### [`ChainRough.lean`](lean/ChainRough.lean)

**verified (not standalone, imports `ChainCenter.lean`).**

- `A268298.prime_pair_nonsquare` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_pair_nonsquare {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (ha : Odd a) (x : ℕ) :
  x ^ 2 ≠ p ^ a * q ^ b
```

- `A268298.rough_prime_times_power` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.rough_prime_times_power {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hbig : 6912 ≤ q)
  (r : ℕ) : a (p * q ^ r) ≠ 1
```

- `A268298.rough_square_times_odd` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.rough_square_times_odd {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp5 : 5 ≤ p) (hbig : 7962624 ≤ q)
  (hr : Odd r) : a (p ^ 2 * q ^ r) ≠ 1
```

### [`ChainSigns.lean`](lean/ChainSigns.lean)

**verified (not standalone, imports `BlockTail.lean`).**

- `A268298.even_margin` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_margin {l f : ℕ} (hf : 0 < f) (hl : 5 * f ≤ l) : G (2 * l) f + G l (2 * f) ≤ -↑((2 * l).choose (f - 1))
```

- `A268298.even_block_margin` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_block_margin {t f g r : ℕ} (ht : Odd t) (ht3 : 3 ≤ t) (hf : 0 < f) (hg : Odd g)
  (hl : 5 * f ≤ t * g * 2 ^ r) (h : f * g * 2 ^ (r + 1) < 4 * t) :
  ∑ j ∈ range (r + 1 + 1), G (t * g * 2 ^ (r + 1 - j)) (f * 2 ^ j) ≤ -↑((2 * (t * g * 2 ^ r)).choose (f - 1))
```

### [`ChainSmall.lean`](lean/ChainSmall.lean)

**verified (not standalone, imports `ChainTest.lean`).**

- `A268298.chain_prime_small` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_prime_small {p r : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hl : 24 * p ≤ 2 ^ r)
  (hs : 3 * (p * 2 ^ r) < 524288) : a (p * 2 ^ r) ≠ 1
```

- `A268298.prime_dyad` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_dyad {p r : ℕ} (hp : Nat.Prime p) (hl : 24 * p ≤ 2 ^ r) : a (p * 2 ^ r) ≠ 1
```

### [`ChainSum.lean`](lean/ChainSum.lean)

**verified (not standalone, imports `ChainMass.lean`).**

- `A268298.chain_sum` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_sum {L r t b : ℕ} (ho : Odd L)
  (hh : ∀ (f g : ℕ), f * g = L → 2 ^ r * min (t * g) f ≤ b ∨ b < min (t * g) f) :
  ∑ z ∈ (L * 2 ^ r).divisorsAntidiagonal, above t b z.1 z.2 =
    ∑ z ∈ L.divisorsAntidiagonal with b < min (t * z.2) z.1, chain r z.1 (t * z.2)
```

- `A268298.signed_sum_lt` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.signed_sum_lt.{u_1} {α : Type u_1} [DecidableEq α] (S : Finset α) (F : α → ℤ) {B c : ℤ} (hc : |c| = 1)
  (hb : 0 ≤ B) (hs : S.Nonempty) (h : ∀ i ∈ S, B < c * F i) : B < |∑ z ∈ S, F z|
```

### [`ChainTest.lean`](lean/ChainTest.lean)

**verified (not standalone, imports `ChainPrime.lean`).**

- `A268298.prime_dyad_test` · line 16 · verified · axioms `propext`

```lean
A268298.prime_dyad_test (p : Fin 86) (r : Fin 16) : primeDyadTest ↑p ↑r = true
```

### [`ChainValue.lean`](lean/ChainValue.lean)

**verified (not standalone, imports `OddAny.lean`).**

- `A268298.adjusted_sum` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.adjusted_sum {w P r : ℕ} (hw : Odd w) (hr : 0 < r) :
  ∑ j ∈ range (r + 1), adjusted P (w * 2 ^ j) = -chainPart P w r
```

- `A268298.chain_value` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chain_value {u v r P : ℕ} (hu : Odd u) (hv : Odd v) (hr : 0 < r) (he : P = u * v * 2 ^ r) :
  chain r u v = chainPart P v r - chainPart P u r
```

- `A268298.chainPart_bounds` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chainPart_bounds (P w r : ℕ) : -↑(subtotal P w r) ≤ chainPart P w r ∧ chainPart P w r ≤ ↑(subtotal P w r)
```

- `A268298.strong_grow` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.strong_grow {P s : ℕ} (hs : 41 ≤ s) (hd : 2 * s ∣ P) (hl : 4 * (2 * s) ^ 2 ≤ P) : 400 * mag P s ≤ mag P (2 * s)
```

- `A268298.chainPart_lower` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chainPart_lower {P v a b i r : ℕ} (hv : 0 < v) (hi : i + 1 ≤ r) (he : v * 2 ^ (i + 1) = a) (ha : 256 ≤ a)
  (hab : a < b) (hP : P = 4 * a * b) : 199 * ↑(mag P a) ≤ 200 * chainPart P v r
```

- `A268298.mag_twice_bound` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_twice_bound {P a b : ℕ} (ha : 256 ≤ a) (hab : a < b) (hb : b < 2 * a) (hP : P = 4 * a * b) :
  2 * mag P (2 * a) ≤ mag P a
```

- `A268298.chainPart_upper` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chainPart_upper {P v a b i r : ℕ} (hv : 0 < v) (hi : i + 1 ≤ r) (he : v * 2 ^ i = a) (ha : 256 ≤ a)
  (hab : a < b) (hb : b < 2 * a) (hP : P = 4 * a * b) : chainPart P v r ≤ 3 * ↑(mag P a)
```

- `A268298.chainPart_gap` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.chainPart_gap {P u v a b i j r : ℕ} (hu : 0 < u) (hv : 0 < v) (hi : i + 1 + 1 ≤ r) (hj : j + 1 ≤ r)
  (he : u * 2 ^ (i + 1) = a) (hf : v * 2 ^ (j + 1) = b) (ha : 256 ≤ a) (hab : a < b) (hb : b < 2 * a)
  (hP : P = 4 * a * b) :
  ↑(mag P a) < 200 * (chainPart P u r - chainPart P v r) ∧ chainPart P u r - chainPart P v r ≤ 4 * ↑(mag P a)
```

### [`CheckRound.lean`](lean/unverified/CheckRound.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a268298`

No named theorems or lemmas found.

### [`Checked.lean`](lean/Checked.lean)

**verified.**

- `A268298.positive_term` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.positive_term {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
  (X ^ n * (1 - X ^ n) ^ (3 * n)).coeff N = if n ∣ N then F (3 * n) (N / n) else 0
```

- `A268298.negative_term` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.negative_term {N n : ℕ} (hn : 0 < n) :
  (if 3 * n ^ 2 - n ≤ N ∧ n ∣ N - (3 * n ^ 2 - n) then
      (-1) ^ n * ↑((3 * n + (N - (3 * n ^ 2 - n)) / n - 1).choose ((N - (3 * n ^ 2 - n)) / n))
    else 0) =
    if n ∣ N then -F (N / n) (3 * n) else 0
```

- `A268298.divisor_sum` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.divisor_sum {N : ℕ} (hN : 0 < N) : a N = ∑ z ∈ N.divisorsAntidiagonal, B (3 * z.1) z.2
```

- `A268298.cancel_three` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cancel_three (N : ℕ) : ∑ z ∈ N.divisorsAntidiagonal with 3 ∣ z.2, B (3 * z.1) z.2 = 0
```

- `A268298.paired` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.paired {k M : ℕ} (hM : 0 < M) (hc : ¬3 ∣ M) :
  a (3 ^ k * M) = ∑ z ∈ M.divisorsAntidiagonal, B (3 ^ (k + 1) * z.2) z.1
```

- `A268298.power_three` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.power_three (k : ℕ) : a (3 ^ k) = 1
```

- `A268298.B_nonzero` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.B_nonzero {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) : B d e ≠ 0
```

- `A268298.prime_cofactor` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_cofactor {p : ℕ} (hp : Nat.Prime p) (h3 : p ≠ 3) (k : ℕ) : a (3 ^ k * p) ≠ 1
```

- `A268298.choose_dvd_aux` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_dvd_aux {d i b p : ℕ} (hp : Nat.Prime p) (hd : p ^ b ∣ d) (hd0 : 0 < d) (hi : 0 < i) (hlt : i < p ^ b) :
  p ∣ d.choose i
```

- `A268298.alt_choose` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.alt_choose {d b p : ℕ} (hp : Nat.Prime p) (hd : p ^ b ∣ d + 1) {i : ℕ} (hi : i < p ^ b) :
  (-1) ^ i * ↑(d.choose i) ≡ 1 [ZMOD ↑p]
```

- `A268298.F_mul` · line 227 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.F_mul {d e : ℕ} (hd : 0 < d) (he : 1 < e) :
  F d e * ↑(e - 1) = -(↑d * ((-1) ^ (e - 2) * ↑((d - 1).choose (e - 2))))
```

- `A268298.F_mod` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_mod {d e p b : ℕ} (hp : Nat.Prime p) (hd : p ^ b ∣ d) (hd0 : 0 < d) (he : 1 < e) (hc : ¬p ∣ e - 1) :
  F d e ≡ 0 [ZMOD ↑p ^ b]
```

- `A268298.F_first` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_first {d e p b : ℕ} (hp : Nat.Prime p) (hd : p ^ b ∣ d) (hd0 : 0 < d) (he : 1 < e) (hc : p ∣ e)
  (hlt : e ≤ p ^ b) : F d e ≡ ↑d [ZMOD ↑p ^ (b + 1)]
```

- `A268298.G_swap` · line 274 · verified · axioms `propext`

```lean
A268298.G_swap (d e : ℕ) : G d e = -G e d
```

- `A268298.residual` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.residual {k M : ℕ} (hM : 0 < M) (hc : ¬3 ∣ M) :
  a (3 ^ k * M) - 1 = ∑ z ∈ M.divisorsAntidiagonal, G (3 ^ (k + 1) * z.2) z.1
```

- `A268298.sum_prime_factor` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.sum_prime_factor {L p : ℕ} (hp : Nat.Prime p) (hc : L.Coprime p) (r : ℕ) (H : ℕ → ℕ → ℤ) :
  ∑ z ∈ (L * p ^ r).divisorsAntidiagonal, H z.1 z.2 =
    ∑ z ∈ L.divisorsAntidiagonal, ∑ j ∈ range (r + 1), H (z.1 * p ^ j) (z.2 * p ^ (r - j))
```

- `A268298.G_high_low` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.G_high_low {u v p s j : ℕ} (hp : Nat.Prime p) (hu : 0 < u) (hv : 0 < v) (hvp : v < p) (hs : 0 < s)
  (hj : j ≤ s) : G (u * p ^ (2 * s + 1 - j)) (v * p ^ j) ≡ if j = s then ↑(u * p ^ (s + 1)) else 0 [ZMOD ↑p ^ (s + 2)]
```

- `A268298.odd_block` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_block {u v p s : ℕ} (hp : Nat.Prime p) (hu : 0 < u) (hup : u < p) (hv : 0 < v) (hvp : v < p) (hs : 0 < s) :
  ∑ j ∈ range (2 * s + 1 + 1), G (u * p ^ (2 * s + 1 - j)) (v * p ^ j) ≡ (↑u - ↑v) * ↑p ^ (s + 1) [ZMOD ↑p ^ (s + 2)]
```

- `A268298.sigma_prime_to` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.sigma_prime_to {p : ℕ} (hp : Nat.Prime p) (L : ℕ) (hL : 0 < L) (h : 2 * L < p) : ¬p ∣ ∑ f ∈ L.divisors, f
```

- `A268298.odd_congruence` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_congruence {p k L s : ℕ} (hp : Nat.Prime p) (hs : 0 < s) (hL : 0 < L) (h3 : ¬3 ∣ L)
  (h : 3 ^ (k + 1) * L < p) :
  a (3 ^ k * (L * p ^ (2 * s + 1))) - 1 ≡ (↑(3 ^ (k + 1)) - 1) * ↑(∑ f ∈ L.divisors, f) * ↑p ^ (s + 1) [ZMOD
    ↑p ^ (s + 2)]
```

- `A268298.odd_large_prime` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_large_prime {p k L s : ℕ} (hp : Nat.Prime p) (hs : 0 < s) (hL : 0 < L) (h3 : ¬3 ∣ L)
  (h : 3 ^ (k + 1) * L < p) : a (3 ^ k * (L * p ^ (2 * s + 1))) ≠ 1
```

- `A268298.F_relate` · line 472 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.F_relate {x y : ℕ} (hy : 0 < y) : F x y * (↑x - ↑y + 1) = D x y
```

- `A268298.F_second_dvd` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_second_dvd {x y p b : ℕ} (hp : Nat.Prime p) (hx : p ∣ x) (hy : p ∣ y) (hy0 : 0 < y) (h : p ^ b ∣ y) :
  ↑p ^ b ∣ F x y
```

- `A268298.D_scale` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.D_scale {x y p s : ℕ} (hp : Nat.Prime p) (hy : 0 < y) :
  D (x * p ^ s) (y * p ^ s) ≡ ↑p ^ s * D x y [ZMOD ↑p ^ (s + 1)]
```

- `A268298.F_scale` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_scale {x y p s : ℕ} (hp : Nat.Prime p) (hs : 0 < s) (hy : 0 < y) :
  F (x * p ^ s) (y * p ^ s) ≡ ↑p ^ s * D x y [ZMOD ↑p ^ (s + 1)]
```

- `A268298.prime_split_aux` · line 530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_split_aux {p : ℕ} (hp : Nat.Prime p) (a b m n : ℕ) (ha : ¬p ^ a ∣ m) (hd : p ^ (a + b) ∣ m * n) :
  p ^ (b + 1) ∣ n
```

- `A268298.G_end` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.G_end {p s d e : ℕ} (hp : Nat.Prime p) (hd : p ^ (2 * s) ∣ d) (hd0 : 0 < d) (he : 0 < e) (he' : e < p ^ s) :
  G d e ≡ 0 [ZMOD ↑p ^ (s + 1)]
```

- `A268298.G_both` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.G_both {p s d e : ℕ} (hp : Nat.Prime p) (hs : 0 < s) (hd : p ^ s ∣ d) (he : p ∣ e) (hd0 : 0 < d) (he0 : 0 < e) :
  G d e ≡ 0 [ZMOD ↑p ^ s]
```

- `A268298.G_outer` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.G_outer {p s d e u v a b : ℕ} (hp : Nat.Prime p) (ha : s < a) (ha' : 2 * s ≤ a + b) (hu : 0 < u) (hv : 0 < v)
  (hv' : v < p ^ s) (hd : d = u * p ^ a) (he : e = v * p ^ b) : G d e ≡ 0 [ZMOD ↑p ^ (s + 1)]
```

- `A268298.even_block` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_block {p s u v : ℕ} (hp : Nat.Prime p) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hu' : u < p ^ s)
  (hv' : v < p ^ s) :
  ∑ j ∈ range (2 * s + 1), G (u * p ^ (2 * s - j)) (v * p ^ j) ≡ ↑p ^ s * (D u v - D v u) [ZMOD ↑p ^ (s + 1)]
```

- `A268298.even_congruence` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_congruence {p k L s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 0 < s) (hL : 0 < L) (h3 : ¬3 ∣ L)
  (hcop : L.Coprime p) (h : 3 ^ (k + 1) * L < p ^ s) :
  a (3 ^ k * (L * p ^ (2 * s))) - 1 ≡ ↑p ^ s * central (3 ^ (k + 1)) L [ZMOD ↑p ^ (s + 1)]
```

- `A268298.even_obstruction` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_obstruction {p k L s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 0 < s) (hL : 0 < L) (h3 : ¬3 ∣ L)
  (hcop : L.Coprime p) (h : 3 ^ (k + 1) * L < p ^ s) (he : a (3 ^ k * (L * p ^ (2 * s))) = 1) :
  ↑p ∣ central (3 ^ (k + 1)) L
```

- `A268298.even_pure` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_pure {p k s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 0 < s) (h : 3 ^ (k + 1) < p ^ s) :
  a (3 ^ k * p ^ (2 * s)) ≠ 1
```

- `A268298.lift_poly` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lift_poly.{u_1} {R : Type u_1} [CommRing R] {x y : R} {p : ℕ} (h : ↑p ∣ x - y) (a : ℕ) :
  ↑p ^ (a + 1) ∣ x ^ p ^ a - y ^ p ^ a
```

- `A268298.choose_lift` · line 678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_lift {p x a : ℕ} (hp : Nat.Prime p) (hx : p ^ a ∣ x) (y : ℕ) :
  ↑((x * p).choose (y * p)) ≡ ↑(x.choose y) [ZMOD ↑p ^ (a + 1)]
```

- `A268298.F_both_dvd` · line 701 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_both_dvd {p x y a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hb : 0 < b) (hx : p ^ a ∣ x) (hy : p ^ b ∣ y)
  (hx0 : 0 < x) (hy0 : 0 < y) : ↑p ^ max a b ∣ F x y
```

- `A268298.F_D_mod` · line 715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_D_mod {p x y a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hb : 0 < b) (hx : p ^ a ∣ x) (hy : p ^ b ∣ y)
  (hx0 : 0 < x) (hy0 : 0 < y) : F x y ≡ D x y [ZMOD ↑p ^ (a + b)]
```

- `A268298.F_lift` · line 725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_lift {p x y a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hb : 0 < b) (hx : p ^ a ∣ x) (hy : p ^ b ∣ y)
  (hx0 : 0 < x) (hy0 : 0 < y) : F (x * p) (y * p) ≡ F x y * ↑p [ZMOD ↑p ^ (a + b + 1)]
```

- `A268298.G_lift` · line 756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.G_lift {p x y a b : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (hb : 0 < b) (hx : p ^ a ∣ x) (hy : p ^ b ∣ y)
  (hx0 : 0 < x) (hy0 : 0 < y) : G (x * p) (y * p) ≡ G x y * ↑p [ZMOD ↑p ^ (a + b + 1)]
```

- `A268298.inner_lift` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.inner_lift {p u v : ℕ} (hp : Nat.Prime p) (hu : 0 < u) (hv : 0 < v) (r : ℕ) :
  inner p (r + 2) u v ≡ inner p r u v * ↑p [ZMOD ↑p ^ (r + 3)]
```

56 more declarations are in [`Checked.lean`](lean/Checked.lean).

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified (not standalone, imports `OddGap.lean`) — fails.**

First error

> Unknown constant `Nat.succ_mul_choose_eq`

No named theorems or lemmas found.

### [`CloseDouble.lean`](lean/CloseDouble.lean)

**verified (not standalone, imports `CentralDouble.lean`).**

- `A268298.near_central_ratio` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.near_central_ratio {u i : ℕ} (hu : 384 ≤ u) (hi : u ≤ i + 3) (hi' : i < u) :
  9 * (2 * u).choose (i + 1) ≤ 10 * (2 * u).choose i
```

- `A268298.near_central_size` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.near_central_size {u q : ℕ} (hu : 384 ≤ u) (hq : u < q) : 2 * ((2 * u).choose u + 1) ≤ (2 * q).choose (u - 1)
```

- `A268298.twice_peak_all` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.twice_peak_all {q u : ℕ} (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4 * u) :
  2 * |G (2 * u) q| ≤ ↑((2 * q).choose (u - 1))
```

### [`ClosePair.lean`](lean/ClosePair.lean)

**verified (not standalone, imports `CloseDouble.lean`).**

- `A268298.below_thirtytwo` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.below_thirtytwo {q u b : ℕ} (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4 * u) (hb : b = u / 32) :
  4 * mag (2 * u * q) b ≤ (2 * q).choose (u - 1)
```

- `A268298.close_pair_exclude` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.close_pair_exclude {k M f g x y u q : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M) (hf : f * g = M) (hx : x * y = M)
  (hne : f ≠ x) (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4 * u) (hP : 3 ^ (k + 1) * M = 2 * u * q)
  (hzu : |G (3 ^ (k + 1) * g) f| = |G (2 * q) u|) (hzv : |G (3 ^ (k + 1) * y) x| = |G (2 * u) q|)
  (hs : ∀ (c d : ℕ), c * d = M → c ≠ f → c ≠ x → min (3 ^ (k + 1) * d) c ≤ u / 32) : a (3 ^ k * M) ≠ 1
```

### [`ClumpBase.lean`](lean/ClumpBase.lean)

**verified (not standalone, imports `TuneCard.lean`).**

- `A268298.divisor_window` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.divisor_window {g h : ℕ} (hh : h ≤ 36 * g) : ↑(#(g * h).divisors) ≤ 12 * ↑g
```

- `A268298.clump_scale` · line 38 · verified · axioms `propext`

```lean
A268298.clump_scale {R g r : ℕ} (hr : 0 < R) (hg : g ≤ R ^ 2) (hs : r ^ 2 ≤ R ^ 15) : g * r ≤ R ^ 11
```

### [`ClumpCard.lean`](lean/ClumpCard.lean)

**verified (not standalone, imports `ClumpSum.lean`).**

- `A268298.clump_card` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_card {R g h : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 0 ≤ L) (hs : SmallRatio R L g h)
  (hc : ∀ n ∈ S, clump R L g h n) : ↑(#S) ≤ 1512 * L * ↑R ^ 24 * (1 + Real.log ↑(R ^ 15)) ^ 2
```

- `A268298.clustered_card` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clustered_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 0 ≤ L) (hc : ∀ n ∈ S, clustered R L n) :
  ↑(#S) ≤ (72 * (L + 16) + 2) * (1512 * L * ↑R ^ 24 * (1 + Real.log ↑(R ^ 15)) ^ 2)
```

### [`ClumpMake.lean`](lean/ClumpMake.lean)

**verified (not standalone, imports `ClumpCard.lean`).**

- `A268298.clump_ordered` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_ordered {R g h x y n c z r s : ℕ} {L : ℝ} (he : 3 * n = g * h * x * y) (hz : z ∣ g * h) (hp : 0 < g * h)
  (hc : c = z * r * s) (hl : r ≤ s) (hx : r ∣ x) (hy : s ∣ y) (hd : 0 < c) (hu : c ≤ R ^ 15) (hn : c ≠ g * y)
  (hw : |↑c - ↑g * ↑y| ≤ radius R L) (ha : |↑g * ↑x - ↑g * ↑y| ≤ ↑R ^ 11) : clump R L g h n
```

- `A268298.clump_from` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_from {R g h x y n c : ℕ} {L : ℝ} (he : 3 * n = g * h * x * y) (hp : 0 < g * h) (hc : c ∣ 3 * n)
  (hd : 0 < c) (hu : c ≤ R ^ 15) (h1 : c ≠ g * x) (h2 : c ≠ g * y) (hw : |↑c - ↑g * ↑x| ≤ radius R L)
  (hw' : |↑c - ↑g * ↑y| ≤ radius R L) (ha : |↑g * ↑x - ↑g * ↑y| ≤ ↑R ^ 11) : clump R L g h n
```

### [`ClumpReduce.lean`](lean/ClumpReduce.lean)

**verified (not standalone, imports `ClumpMake.lean`).**

- `A268298.small_ratio_reduce` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_ratio_reduce {R g h : ℕ} {L : ℝ} (hg : 0 < g) (hh : g < h) (hs : g ≤ R ^ 2) (ht : Tight R L (↑h / ↑g)) :
  ∃ i j m, SmallRatio R L i j ∧ g = i * m ∧ h = j * m
```

- `A268298.clustered_from` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clustered_from {R g h x y n c : ℕ} {L : ℝ} (he : 3 * n = g * y * (h * x)) (hg : 0 < g) (hh : g < h)
  (hs : g ≤ R ^ 2) (ht : Tight R L (↑h / ↑g)) (hc : c ∣ 3 * n) (hd : 0 < c) (hu : c ≤ R ^ 15) (h1 : c ≠ g * x)
  (h2 : c ≠ g * y) (hw : |↑c - ↑(g * x)| ≤ radius R L) (hw' : |↑c - ↑(g * y)| ≤ radius R L)
  (ha : |↑(g * x) - ↑(g * y)| ≤ ↑R ^ 11) : clustered R L n
```

### [`ClumpSpread.lean`](lean/ClumpSpread.lean)

**verified (not standalone, imports `ClumpReduce.lean`).**

- `A268298.clump_spread` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_spread {R P a b c : ℕ} {L : ℝ} (hr : 2 ≤ R) (hl : 1 ≤ L) (hp : 0 < P) (hu : P ≤ R ^ 30)
  (hl' : Real.log (2 * ↑P) ≤ L) (h : magClose P a b) (hh : magThird P a b c) (hd : R ^ 9 < b - a)
  (hd' : b - a ≤ R ^ 11) : c ≤ R ^ 15 ∧ |↑c - ↑a| ≤ radius R L ∧ |↑c - ↑b| ≤ radius R L
```

### [`ClumpSum.lean`](lean/ClumpSum.lean)

**verified (not standalone, imports `ClumpWidth.lean`).**

- `A268298.clump_fixed` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_fixed {R g h z r s : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 0 ≤ L) (hg : 0 < g) (hg' : g ≤ R ^ 2)
  (hr : 0 < r) (hs : 0 < s) (hc : ∀ n ∈ S, clumpEnd R L g h z r s n) : ↑(#S) ≤ 126 * L * ↑R ^ 24 / ↑g / ↑r / ↑s
```

- `A268298.clump_sum` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_sum {R g h z : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 0 ≤ L) (hg : 0 < g) (hg' : g ≤ R ^ 2)
  (hc : ∀ n ∈ S, ∃ r ∈ Icc 1 (R ^ 15), ∃ s ∈ Icc 1 (R ^ 15), clumpEnd R L g h z r s n) :
  ↑(#S) ≤ 126 * L * ↑R ^ 24 / ↑g * (1 + Real.log ↑(R ^ 15)) ^ 2
```

### [`ClumpWidth.lean`](lean/ClumpWidth.lean)

**verified (not standalone, imports `ClumpBase.lean`).**

- `A268298.clump_width` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_width {C D X : ℝ} (hc : 0 < C) (hd : 0 ≤ D) (I : Finset ℕ) (hi : ∀ i ∈ I, |X - C * ↑i| ≤ D) :
  ↑(#I) ≤ 2 * D / C + 1
```

- `A268298.clump_u` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_u {g r z s : ℕ} {W : ℝ} (hg : 0 < g) (hs : 0 < s) (hw : 0 ≤ W) (I : Finset ℕ)
  (hi : ∀ i ∈ I, z * r ≠ g * i ∧ |↑z * ↑r - ↑g * ↑i| * ↑s ≤ W) : ↑(#I) ≤ 3 * W / ↑s
```

- `A268298.clump_t` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.clump_t {g r : ℕ} {X D : ℝ} (hg : 0 < g) (hr : 0 < r) (hd : ↑g * ↑r ≤ D) (I : Finset ℕ)
  (hi : ∀ i ∈ I, |↑g * ↑r * ↑i - X| ≤ D) : ↑(#I) ≤ 3 * D / (↑g * ↑r)
```

### [`Compress.lean`](lean/Compress.lean)

**verified (not standalone, imports `Lift.lean`).**

- `A268298.F_unshift_scale` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_unshift_scale {p a x : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hx : p ^ a ∣ x) (y : ℕ) :
  F (x * p) (y * p + 1) ≡ F x (y + 1) [ZMOD ↑p ^ (a + 2)]
```

- `A268298.F_shift_id` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.F_shift_id {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : F (x - 1) y * ↑x = -(↑y * F x (y + 1))
```

- `A268298.F_shift_scale` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_shift_scale {p a y x : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hy : p ^ a ∣ y) (hy0 : 0 < y) (hx : 0 < x) :
  F (x * p - 1) (y * p) ≡ F (x - 1) y [ZMOD ↑p ^ (a + 2)]
```

- `A268298.lucas_minus_power` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucas_minus_power {p u : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (n r : ℕ) :
  F (u * p ^ r - 1) (n + 1) ≡ F (u - 1) (n / p ^ r + 1) [ZMOD ↑p]
```

- `A268298.lucas_plus_power` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucas_plus_power {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (u v r : ℕ) :
  F v (u * p ^ r + 1) ≡ F (v / p ^ r) (u + 1) [ZMOD ↑p]
```

- `A268298.cancel_many` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cancel_many {p d r : ℕ} {x c c₀ : ℤ} (hp : Nat.Prime p) (hd : ¬p ∣ d) (h : x * ↑d = ↑p ^ r * c)
  (hc : c ≡ c₀ [ZMOD ↑p]) : x ≡ ↑p ^ r * (c₀ * inverseRepr p d) [ZMOD ↑p ^ (r + 1)]
```

### [`CountAdd.lean`](lean/CountAdd.lean)

**verified (not standalone, imports `CountRoute.lean`).**

- `A268298.tri_raw` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.tri_raw {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L) (hc : ∀ n ∈ S, triCases R L n) :
  ↑(#S) ≤
    ↑R ^ 24 * (72 * L + 1) * (1 + Real.log (↑R ^ 24)) * (1 + Real.log (↑R ^ 24)) +
      (18 * ↑R ^ 15 * ((12 * L + 1) * ↑R ^ 8) * (1 + Real.log (18 * ↑R ^ 15)) * (1 + Real.log (↑R ^ 6)) +
        (↑R ^ 15 * ((72 * (L + 16) + 1) * ↑R ^ 9) * (1 + Real.log (↑R ^ 15)) +
          (72 * (L + 16) + 2) * (1512 * L * ↑R ^ 24 * (1 + Real.log (↑R ^ 15)) ^ 2)))
```

- `A268298.triLog_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.triLog_bound {R : ℕ} (hr : 0 < R) : 16 ≤ triLog R
```

### [`CountBound.lean`](lean/CountBound.lean)

**verified (not standalone, imports `CountAdd.lean`).**

- `A268298.tri_estimate` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.tri_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R) (hc : ∀ n ∈ S, triCases R (triLog R) n) :
  ↑(#S) ≤ 220000 * ↑R ^ 24 * triLog R ^ 4
```

### [`CountCases.lean`](lean/CountCases.lean)

**verified (not standalone, imports `CountRatio.lean`).**

- `A268298.ent_from_pair` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_from_pair {P N a b : ℕ} {L : ℝ} (hp : 0 < P) (hN : P ≤ N) (hL : 4 * Real.log (2 * ↑P) ≤ L)
  (h : magClose P a b) : ∃ g h x y, P = g * y * (h * x) ∧ a = g * x ∧ b = g * y ∧ EntPair N L g h x y
```

- `A268298.short_choice` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.short_choice {R g h x y : ℕ} {L : ℝ} (hr : 0 < R) (e : EntPair (R ^ 30) L g h x y)
  (hu : R ^ 6 ≤ g ∨ g * (y - x) ≤ R ^ 9 ∨ g * x ≤ R ^ 13 ∧ g * (y - x) ≤ R ^ 11) : g * (x * (y - x)) ≤ R ^ 24
```

### [`CountLayer.lean`](lean/CountLayer.lean)

**verified (not standalone, imports `TuneRatio.lean`).**

- `A268298.count_layer` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_layer.{u_1} {α : Type u_1} [Nonempty α] {S : Finset ℕ} {U V : ℝ} (p : α → ℕ → Prop) (hv : 0 ≤ V)
  (hc : ∀ n ∈ S, ∃ i, p i n) (hi : ∀ (I : Finset α), (∀ i ∈ I, ∃ n, p i n) → ↑(#I) ≤ U)
  (hb : ∀ (i : α) (T : Finset ℕ), (∀ n ∈ T, p i n) → ↑(#T) ≤ V) : ↑(#S) ≤ U * V
```

- `A268298.count_split` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_split {S : Finset ℕ} {A B : ℝ} (p q : ℕ → Prop) (hc : ∀ n ∈ S, p n ∨ q n)
  (hp : ∀ (T : Finset ℕ), (∀ n ∈ T, p n) → ↑(#T) ≤ A) (hq : ∀ (T : Finset ℕ), (∀ n ∈ T, q n) → ↑(#T) ≤ B) :
  ↑(#S) ≤ A + B
```

- `A268298.count_ident` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_ident {S : Finset ℕ} {Z : ℕ} (hc : ∀ n ∈ S, 3 * n = Z) : ↑(#S) ≤ 1
```

### [`CountLevel.lean`](lean/CountLevel.lean)

**verified (not standalone, imports `CountBound.lean`).**

- `A268298.square_or_triple` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.square_or_triple {M : ℕ} (k : ℕ) (hm : IsSquare M) : squareOrTriple (3 ^ k * M)
```

- `A268298.square_triple_card` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.square_triple_card {R : ℕ} {S : Finset ℕ} (hc : ∀ n ∈ S, n ≤ R ^ 30 ∧ squareOrTriple n) :
  ↑(#S) ≤ 2 * (↑R ^ 15 + 1)
```

- `A268298.tri_level` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.tri_level {n R : ℕ} (hr : 2 ≤ R) (hR : triLog R < ↑R ^ 6) (hu : 3 * n ≤ R ^ 30) (he : a n = 1) :
  triCases R (triLog R) n ∨ squareOrTriple n
```

### [`CountLong.lean`](lean/CountLong.lean)

**verified (not standalone, imports `CountWide.lean`).**

- `A268298.count_long_gap` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_long_gap {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L) (hc : ∀ n ∈ S, longGap R L n) :
  ↑(#S) ≤ 18 * ↑R ^ 15 * ((12 * L + 1) * ↑R ^ 8) * (1 + Real.log (18 * ↑R ^ 15)) * (1 + Real.log (↑R ^ 6))
```

### [`CountMain.lean`](lean/CountMain.lean)

**verified (not standalone, imports `CountLevel.lean`).**

- `A268298.level_four_fifths` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.level_four_fifths {N R : ℕ} (hr : 2 ≤ R) (hn : 3 * N ≤ R ^ 30) :
  ↑(#({n ∈ range N | a n = 1})) ≤ 220004 * ↑R ^ 24 * (16 + 4 * Real.log (18 * ↑R ^ 30)) ^ 4
```

### [`CountRatio.lean`](lean/CountRatio.lean)

**verified (not standalone, imports `CountLong.lean`).**

- `A268298.count_ratio_row` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_ratio_row {R g x : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L) (hg : R ^ 2 ≤ g)
  (hc : ∀ n ∈ S, ∃ h y, 3 * n = g * y * (h * x) ∧ Tight R L (↑h / ↑g) ∧ x < y ∧ g * (y - x) ≤ R ^ 11) :
  ↑(#S) ≤ (72 * (L + 16) + 1) * ↑R ^ 9
```

- `A268298.count_ratio` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_ratio {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L) (hc : ∀ n ∈ S, narrowRatio R L n) :
  ↑(#S) ≤ ↑(R ^ 15) * ((72 * (L + 16) + 1) * ↑R ^ 9) * (1 + Real.log ↑(R ^ 15))
```

### [`CountRoute.lean`](lean/CountRoute.lean)

**verified (not standalone, imports `CountCases.lean`).**

- `A268298.tri_route` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.tri_route {R n a b : ℕ} {L : ℝ} (hr : 2 ≤ R) (hp : 0 < 3 * n) (hu : 3 * n ≤ R ^ 30) (hl : 1 ≤ L)
  (hl' : L < ↑R ^ 6) (hlog : 4 * Real.log (2 * ↑(3 * n)) ≤ L) (hm : magClose (3 * n) a b)
  (ht : b ≤ 2 * a → ∃ c, magThird (3 * n) a b c) : triCases R L n
```

### [`CountThin.lean`](lean/CountThin.lean)

**verified (not standalone, imports `ClumpSpread.lean`).**

- `A268298.count_short_product` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_short_product {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
  (hc : ∀ n ∈ S, shortProduct R L n) :
  ↑(#S) ≤ ↑(R ^ 24) * (72 * L + 1) * (1 + Real.log ↑(R ^ 24)) * (1 + Real.log ↑(R ^ 24))
```

### [`CountWide.lean`](lean/CountWide.lean)

**verified (not standalone, imports `CountThin.lean`).**

- `A268298.EntPair.y_wide` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.y_wide {R g h x u y : ℕ} {L : ℝ} (e : EntPair (R ^ 30) L g h x u) (e' : EntPair (R ^ 30) L g h x y)
  (huy : u ≤ y) (hr : 0 < R) (hu : R ^ 11 ≤ g * (u - x)) : ↑y ≤ ↑u + 12 * L * ↑R ^ 8 / ↑g
```

- `A268298.count_y_wide` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.count_y_wide {R g h x : ℕ} {L : ℝ} (hr : 0 < R) (hl : 0 ≤ L) (hg : 1 ≤ g) (hgr : g ≤ R ^ 6) (T : Finset ℕ)
  (ht : ∀ i ∈ T, EntPair (R ^ 30) L g h x i ∧ R ^ 11 ≤ g * (i - x)) : ↑(#T) ≤ (12 * L + 1) * ↑R ^ 8 / ↑g
```

### [`Cross.lean`](lean/Cross.lean)

**verified (not standalone, imports `Proper.lean`).**

- `A268298.max_opposite` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.max_opposite {D l z : ℕ} (hz : z < D) (hc : cutoff D l < z) : l < 20 * z
```

- `A268298.cross_sign` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cross_sign {x y z w t M : ℕ} (ho : Odd M) (ht : Odd t) (ht3 : 3 ∣ t) (h3 : ¬3 ∣ M) (hx : 1 < x) (hz : 1 < z)
  (hxy : x * y = M) (hzw : z * w = M) (hne : G (t * y) x * G (t * w) z < 0) :
  x < t * y ∧ t * w < z ∨ z < t * w ∧ t * y < x
```

- `A268298.cross_intro` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cross_intro {x y z w t M : ℕ} (hx : 1 < x) (hz : 1 < z) (hxy : x * y = M) (hzw : z * w = M) (h1 : x < t * y)
  (h2 : t * w < z) (h3 : z < 20 * x) : crossing t M
```

- `A268298.odd_crossing` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_crossing {k M : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M) (he : a (3 ^ k * M) = 1) :
  closePair (3 ^ (k + 1)) M ∨ crossing (3 ^ (k + 1)) M
```

### [`CrossNine.lean`](lean/CrossNine.lean)

**verified (not standalone, imports `DensePair.lean`).**

- `A268298.any_dense` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.any_dense {k M : ℕ} (hM : 3 ≤ M) (h3 : ¬3 ∣ M) (he : a (3 ^ k * M) = 1) :
  closePair (3 ^ (k + 1)) M ∨ densePair (3 ^ (k + 1)) M
```

- `A268298.cross_nine_intro` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cross_nine_intro {x y z w t M : ℕ} (hx : 1 < x) (hz : 1 < z) (hxy : x * y = M) (hzw : z * w = M)
  (h1 : x < t * y) (h2 : t * w < z) (h3 : z < 9 * x) : crossNine t M
```

- `A268298.odd_nine` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_nine {k M : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M) (he : a (3 ^ k * M) = 1) :
  closePair (3 ^ (k + 1)) M ∨ crossNine (3 ^ (k + 1)) M
```

### [`Cube.lean`](lean/Cube.lean)

**verified (not standalone, imports `Window.lean`).**

- `A268298.odd_high_transfer` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_high_transfer {p k r : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp2 : p ≠ 2) (ht : ¬p ∣ 3 ^ (k + 1) - 1)
  (hn : ¬↑p ^ (r + 2) ∣ inner p r (3 ^ (k + 1)) 1) (i : ℕ) : a (3 ^ k * p ^ (r + 2 * i + 2)) ≠ 1
```

- `A268298.small_seeds` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_seeds :
  (inner 11 1 81 1 ≠ F (11 ^ 3) 81 ∧ ¬11 ^ 5 ∣ inner 11 3 81 1) ∧
    inner 17 1 81 1 ≠ F (17 ^ 3) 81 ∧ ¬17 ^ 5 ∣ inner 17 3 81 1
```

- `A268298.small_odd` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_odd {p s : ℕ} (hp : Nat.Prime p) (h : p = 11 ∨ p = 17) (hs : 0 < s) : a (3 ^ 3 * p ^ (2 * s + 1)) ≠ 1
```

- `A268298.small_digits` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_digits (p : Fin 20) (k : Fin 7) :
  Nat.Prime ↑p →
    5 ≤ ↑p →
      4 * ↑p ≤ 3 ^ (↑k + 1) →
        3 * 3 ^ (↑k + 1) ≤ 2 * ↑p ^ 3 → digitTest (↑p) (3 ^ (↑k + 1)) → ↑k = 3 ∧ (↑p = 11 ∨ ↑p = 17)
```

- `A268298.small_cubic_odd` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_cubic_odd {p k s : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp20 : p < 20) (hs : 0 < s)
  (ht : 4 * p ≤ 3 ^ (k + 1)) (hu : 3 * 3 ^ (k + 1) ≤ 2 * p ^ 3) : a (3 ^ k * p ^ (2 * s + 1)) ≠ 1
```

- `A268298.cofactor_cubic` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_cubic {p k r : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hr : 0 < r) (hu : 3 * 3 ^ (k + 1) ≤ 2 * p ^ 3) :
  a (3 ^ k * p ^ r) ≠ 1
```

### [`CubeDigits.lean`](lean/CubeDigits.lean)

**verified (not standalone, imports `CubeRange.lean`).**

- `A268298.cube_digit_simple` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_digit_simple {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 7 [MOD 9]) (ht : 3 ∣ t) (ht' : ¬p ∣ t)
  (hl : 2 * p ^ 2 + t ≤ p ^ 3) (hu : p ^ 3 < 3 * p ^ 2 + t) : ¬p ∣ t + t / p
```

- `A268298.cube_variables` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_variables {p k : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (he : a (3 ^ k * p ^ 3) = 1) :
  ∃ v u, 3 ^ (k + 1) = 1 + p * v ∧ v + 2 * p + u = p ^ 2 ∧ 2 * u < p ∧ u ≡ 3 [MOD 9] ∧ Odd u
```

### [`CubeEnd.lean`](lean/CubeEnd.lean)

**verified (not standalone, imports `CubeDigits.lean`).**

- `A268298.constant_block` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.constant_block {p b m w z : ℕ} (hp : Nat.Prime p) (hw : 0 < w) (hwz : w ≤ z)
  (h : ∀ (i : ℕ), w ≤ i → i < z → ¬p ^ b ∣ i) : F (p ^ (b + m) - 1) w ≡ F (p ^ (b + m) - 1) z [ZMOD ↑p ^ (m + 1)]
```

- `A268298.three_signed` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.three_signed {p : ℕ} (hp : Nat.Prime p) : 2 * F (p - 1) 3 ≡ 2 - 3 * ↑p [ZMOD ↑p ^ 2]
```

- `A268298.cube_end_block` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_end_block {p u : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (hu' : u < p) :
  2 * F (p ^ 2 - 1) (2 * p + u) ≡ 2 - 3 * ↑p [ZMOD ↑p ^ 2]
```

- `A268298.cube_end_expansion` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_end_expansion {p u : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : Odd u) (hu' : u < p) :
  2 * (2 * ↑p + ↑u) * ↑((p ^ 3).choose (p * (2 * p + u))) ≡ ↑p ^ 2 * (2 - 3 * ↑p) [ZMOD ↑p ^ 4]
```

### [`CubeIn.lean`](lean/CubeIn.lean)

**verified (not standalone, imports `CubeEnd.lean`).**

- `A268298.unit_cancel_mod` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.unit_cancel_mod {p r : ℕ} (hp : Nat.Prime p) {x y d : ℤ} (hd : ↑p ∣ d - 1) (h : x * d ≡ y * d [ZMOD ↑p ^ r]) :
  x ≡ y [ZMOD ↑p ^ r]
```

- `A268298.cube_first` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_first {p t v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (ht : t = 1 + p * v) :
  ↑((t * p ^ 2).choose (p - 1)) ≡ ↑p ^ 2 * (1 + ↑p * (↑v + 1)) [ZMOD ↑p ^ 4]
```

- `A268298.cube_choose_t` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_choose_t {p t v : ℕ} (hp : Nat.Prime p) (ht : t = 1 + p * v) (htp : p < t) :
  ↑(t.choose p) ≡ ↑v * (1 + ↑p) [ZMOD ↑p ^ 2]
```

- `A268298.cube_second` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_second {p t v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (ht : t = 1 + p * v) (htp : p < t) :
  ↑((t * p).choose (p ^ 2 - 1)) ≡ ↑p ^ 2 * ↑v [ZMOD ↑p ^ 4]
```

### [`CubeRange.lean`](lean/CubeRange.lean)

**verified (not standalone, imports `CubeSize.lean`).**

- `A268298.small_cube_check` · line 6 · verified · axioms `propext`

```lean
A268298.small_cube_check (i : Fin 15) (j : Fin 17) :
  have p := 18 * ↑i + 7;
  have t := 3 ^ ↑j;
  2 * p ^ 3 < 3 * t → t < p ^ 3 → ¬p ∣ t + t / p ∧ ¬p ∣ t - 1
```

- `A268298.cube_big` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_big {p k : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (he : a (3 ^ k * p ^ 3) = 1) : 256 ≤ p
```

- `A268298.cube_equation` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_equation {p k : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (he : a (3 ^ k * p ^ 3) = 1) :
  have t := 3 ^ (k + 1);
  t < p ^ 3 ∧
    2 * p ^ 3 < 3 * t ∧
      (t * p ^ 2).choose (p - 1) + (t * p).choose (p ^ 2 - 1) = (p ^ 3).choose (p ^ 3 + 1 - t) ∧
        2 * p ^ 2 < p ^ 3 + 1 - t ∧ 2 * (p ^ 3 + 1 - t) < 5 * p ^ 2
```

### [`CubeSize.lean`](lean/CubeSize.lean)

**verified (not standalone, imports `FactorEst.lean`).**

- `A268298.bin_monotone_half` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.bin_monotone_half {n a b : ℕ} (ha : a ≤ b) (hb : 2 * b ≤ n) : n.choose a ≤ n.choose b
```

- `A268298.bin_size_lower` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bin_size_lower {p t h x : ℕ} (hx : p ^ 2 ≤ x) (hp : 256 ≤ p) (ht : t < x * p) (hh : h + t = x * p + 1)
  (he : (t * p).choose (x - 1) ≤ 2 * (x * p).choose h) : 2 * x < h
```

- `A268298.bin_size_upper` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bin_size_upper {p t h x : ℕ} (hx : p ^ 2 ≤ x) (hp : 256 ≤ p) (ho : Odd x) (ht : t < x * p)
  (ht' : 2 * (x * p) < 3 * t) (hh : h + t = x * p + 1) (he : (x * p).choose h ≤ 2 * (t * p).choose (x - 1)) :
  2 * h < 5 * x
```

- `A268298.cube_size_lower` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_size_lower {p t h : ℕ} (hp : 256 ≤ p) (ht : t < p ^ 3) (hh : h + t = p ^ 3 + 1)
  (he : (t * p).choose (p ^ 2 - 1) ≤ (p ^ 3).choose h) : 2 * p ^ 2 < h
```

- `A268298.cube_size_upper` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_size_upper {p t h : ℕ} (hp : 256 ≤ p) (ho : Odd p) (ht : t < p ^ 3) (ht' : 2 * p ^ 3 < 3 * t)
  (hh : h + t = p ^ 3 + 1) (he : (p ^ 3).choose h ≤ 2 * (t * p).choose (p ^ 2 - 1)) : 2 * h < 5 * p ^ 2
```

### [`DensePair.lean`](lean/DensePair.lean)

**verified (not standalone, imports `NineRatio.lean`).**

- `A268298.narrow_opposition` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.narrow_opposition {M k f g D l : ℕ} (h3 : ¬3 ∣ M) (he : a (3 ^ k * M) = 1) (hf : 1 < f) (hg : 0 < g)
  (hfg : f * g = M) (hD : min (3 ^ (k + 1) * g) f = D) (hp : 3 ^ (k + 1) * M = D * l) (hd : 3 ≤ D) (hl : 3 * D ≤ 2 * l)
  (hu : l < 9 * D) :
  ∃ x y, 1 < x ∧ 0 < y ∧ x * y = M ∧ G (3 ^ (k + 1) * y) x * G (3 ^ (k + 1) * g) f < 0 ∧ l < 9 * min (3 ^ (k + 1) * y) x
```

### [`DensityCheck.lean`](lean/unverified/DensityCheck.lean)

**unverified (not standalone, imports `OddCubeH.lean`) — fails.**

First error

> Unknown constant `Nat.coprime_prod_right`

No named theorems or lemmas found.

### [`Digits.lean`](lean/Digits.lean)

**verified (not standalone, imports `Compress.lean`).**

- `A268298.frontDigit_mod` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.frontDigit_mod {p a u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (hv : 1 < v) :
  F (u * p ^ (a + 1)) v ≡ frontDigit p a u v [ZMOD ↑p ^ (a + 2)]
```

- `A268298.backDigit_mod` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.backDigit_mod {p a u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) :
  F v (u * p ^ (a + 1)) ≡ backDigit p a u v [ZMOD ↑p ^ (a + 2)]
```

- `A268298.endpointDigit_mod` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.endpointDigit_mod {p a u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (hv : 0 < v) :
  G (u * p ^ (a + 1)) v ≡ endpointDigit p a u v [ZMOD ↑p ^ (a + 2)]
```

- `A268298.threeDigit_congruence` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.threeDigit_congruence {k M : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M) :
  a (3 ^ k * M) - 1 ≡ threeDigit k M [ZMOD 3 ^ (k + 2)]
```

- `A268298.threeDigit_obstruction` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.threeDigit_obstruction {k M : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M) (he : a (3 ^ k * M) = 1) :
  3 ^ (k + 2) ∣ threeDigit k M
```

### [`Double.lean`](lean/Double.lean)

**verified (not standalone, imports `Checked.lean`).**

- `A268298.double_carry` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.double_carry {t q w : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) (hw : q / 5 < w)
  (hc : q % w < q / 10 % w) : 2 * q % w < (t - 1) % w ∧ q % w < (2 * t - 1) % w
```

- `A268298.double_dvd` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_dvd {q n k : ℕ} (hk : k ≤ n) (hn : n ≤ 2 * q)
  (hc : ∀ (w : ℕ), q / 5 < w → q % w < q / 10 % w → n % w < k % w) : q.choose (q / 10) ∣ (q / 5).lcmUpto * n.choose k
```

- `A268298.ten_gap` · line 44 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.ten_gap (h : ℕ) (hh : 100 ≤ h) : 4 ^ (2 * h + 1) * (10 * (h + 1)) ^ 3 < 25 ^ h
```

- `A268298.double_window` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_window {t q : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) : V t q ≠ U t q + t * q
```

- `A268298.UV_step` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_step {t q : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) :
  (U t (q + 1) + t * (q + 1)) * V t q ≤ (U t q + t * q) * V t (q + 1)
```

- `A268298.UV_mono` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_mono {t q r : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) (hr : q ≤ r) :
  (U t r + t * r) * V t q ≤ (U t q + t * q) * V t r
```

- `A268298.UV_cross` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_cross {t q : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) (he : V t q = U t q + t * q) {r : ℕ} (hr : 2 * t ≤ r) :
  (V t r < U t r + t * r → r < q) ∧ (U t r + t * r < V t r → q < r)
```

- `A268298.UV_small` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_small {k q : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) (hq : 2 * 3 ^ (k + 1) ≤ q) :
  V (3 ^ (k + 1)) q ≠ U (3 ^ (k + 1)) q + 3 ^ (k + 1) * q
```

- `A268298.UV_lower` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_lower {t q : ℕ} (ht : 729 ≤ t) (hl : 9 * t < 2 * q + 2) (hu : 2 * q ≤ 9 * t) : V t q < U t q + t * q
```

- `A268298.UV_upper` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_upper {t q : ℕ} (ht : 729 ≤ t) (hl : 24 * t ≤ 5 * q) (hu : 5 * q < 24 * t + 5) : U t q + t * q < V t q
```

- `A268298.UV_neq` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_neq {k q : ℕ} (hk : 1 ≤ k) (hq : 2 * 3 ^ (k + 1) ≤ q) :
  V (3 ^ (k + 1)) q ≠ U (3 ^ (k + 1)) q + 3 ^ (k + 1) * q
```

- `A268298.high_three` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_three {q k : ℕ} (hq : 1 < q) (hc : ¬3 ∣ q) (h : 2 * q < 3 ^ (k + 1)) :
  F (2 * 3 ^ (k + 1)) q + F (3 ^ (k + 1)) (2 * q) ≠ 3 ^ (k + 1) * ↑q
```

- `A268298.middle_gap` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.middle_gap {x y : ℕ} (hx : 5 ≤ x) (hy : x < y) (hu : y ≤ 2 * x + 1) :
  (2 * x).choose (y - 1) + 2 * (x * y) < U x y
```

- `A268298.double_formula` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_formula {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (k : ℕ) :
  a (3 ^ k * (2 * q)) - 1 = B (2 * 3 ^ (k + 1)) q + B (3 ^ (k + 1)) (2 * q) - 3 ^ (k + 1) * ↑q
```

- `A268298.double_absurd` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_absurd {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 1 ≤ k) : a (3 ^ k * (2 * q)) ≠ 1
```

### [`DoublePeaks.lean`](lean/DoublePeaks.lean)

**verified (not standalone, imports `TwoPeak.lean`).**

- `A268298.double_peaks` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_peaks {k M f g x y u q : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M) (hf : f * g = M) (hx : x * y = M) (hf1 : 1 < f)
  (hx1 : 1 < x) (hne : f ≠ x) (hw : ∃ c, c ∣ M ∧ 1 < c ∧ c ≠ f ∧ c ≠ x) (hu : 729 ≤ u) (hq : 4 * u ≤ q)
  (hP : 3 ^ (k + 1) * M = 2 * u * q) (hzu : min (3 ^ (k + 1) * g) f = u) (hzv : min (3 ^ (k + 1) * y) x = 2 * u)
  (hs : ∀ (c d : ℕ), c * d = M → c ≠ f → c ≠ x → min (3 ^ (k + 1) * d) c ≤ u / 192) : a (3 ^ k * M) ≠ 1
```

### [`DoubleRatio.lean`](lean/DoubleRatio.lean)

**verified (not standalone, imports `DoubleRemainder.lean`).**

- `A268298.UV_pure_step` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_pure_step {t q : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) : U t (q + 1) * V t q ≤ U t q * V t (q + 1)
```

- `A268298.UV_pure_mono` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_pure_mono {t q r : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) (hr : q ≤ r) : U t r * V t q ≤ U t q * V t r
```

- `A268298.UV_low_half` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_low_half {t q : ℕ} (ht : 729 ≤ t) (hl : 9 * t < 2 * q + 2) (hu : 2 * q ≤ 9 * t) : 2 * V t q < U t q
```

- `A268298.UV_high_half` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_high_half {t q : ℕ} (ht : 729 ≤ t) (hl : 24 * t ≤ 5 * q) (hu : 5 * q < 24 * t + 5) : 2 * U t q < V t q
```

- `A268298.double_tail_exclude` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_tail_exclude {t q E : ℕ} (ht : 729 ≤ t) (hq : 2 * t ≤ q) (hE : 0 < E) (hE' : 2 * E ≤ U t q)
  (hs : E ≤ 2 * mag (2 * t * q) (t / 192)) (he : V t q = U t q + E ∨ U t q = V t q + E) : False
```

### [`DoubleRemainder.lean`](lean/DoubleRemainder.lean)

**verified (not standalone, imports `SeventhSmall.lean`).**

- `A268298.ten_gap_remainder` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.ten_gap_remainder (h : ℕ) (hh : 100 ≤ h) : 4 ^ (6 * h + 3) * 2 ^ h * (10 * (h + 1)) ^ 3 < (25 ^ 3) ^ h
```

- `A268298.double_remainder` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_remainder {t q E : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) (hE : 0 < E)
  (hs : E ^ 3 ≤ 2 ^ (q / 10)) (he : V t q = U t q + E ∨ U t q = V t q + E) : False
```

- `A268298.double_mag_remainder` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_mag_remainder {t q b E : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) (hb : b = t / 192)
  (he : E ≤ 2 * mag (2 * t * q) b) : E ^ 3 ≤ 2 ^ (q / 10)
```

- `A268298.double_window_with_tail` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_window_with_tail {t q E : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) (hE : 0 < E)
  (hs : E ≤ 2 * mag (2 * t * q) (t / 192)) : V t q ≠ U t q + E ∧ U t q ≠ V t q + E
```

### [`DyClass.lean`](lean/DyClass.lean)

**verified (not standalone, imports `DyDenOne.lean`).**

- `A268298.dy_eleven_calc` · line 5 · verified · axioms `propext`

```lean
A268298.dy_eleven_calc : dyFew 11 6 ∧ dyFew 11 8
```

- `A268298.dy_den_class` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_class {p s : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (he : a (p * 2 ^ (2 * s)) = 1) : dyEvenClass p s
```

### [`DyDen.lean`](lean/DyDen.lean)

**verified (not standalone, imports `DyTransfer.lean`).**

- `A268298.dy_den_three` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_three {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp13 : 12 < p) (hs : 3 ≤ s)
  (h3 : ¬3 ∣ p * 2 ^ (2 * s)) (he : a (p * 2 ^ (2 * s)) = 1) : 3 * p ≤ 2 ^ (2 * s) ∧ exactTwo (3 * ↑p - 1) (s - 1)
```

- `A268298.dy_den_upper` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_upper {p s : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hs : 3 ≤ s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) : p + 1 < 3 * 2 ^ (2 * s)
```

### [`DyDenOne.lean`](lean/DyDenOne.lean)

**verified (not standalone, imports `DyDenPair.lean`).**

- `A268298.dy_den_one` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_one {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hs : 3 ≤ s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) : exactTwo (↑p - 1) (s + if (p - 2) / 2 ^ (2 * s) = 1 then 1 else 0)
```

- `A268298.dy_den_five` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_five {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5) (hs : 3 ≤ s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) :
  have J := (3 * p + 1) / 2 ^ (2 * s);
  1 ≤ J ∧ J ≤ 8 ∧ exactTwo (3 * ↑p + 1) (s + smallTwo J)
```

### [`DyDenPair.lean`](lean/DyDenPair.lean)

**verified (not standalone, imports `DyDen.lean`).**

- `A268298.dy_den_pair` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_pair {p s : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hs : 3 ≤ s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) : exactTwo (F (3 * 2 ^ (2 * s)) p + F (3 * p) (2 ^ (2 * s))) s
```

- `A268298.dy_den_first` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_first {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1) (hs : 3 ≤ s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) : exactTwo (F (3 * 2 ^ (2 * s)) p) s
```

- `A268298.dy_den_second` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_den_second {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 5) (hs : 3 ≤ s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) : exactTwo (F (3 * p) (2 ^ (2 * s))) s
```

### [`DyFew.lean`](lean/DyFew.lean)

**verified (not standalone, imports `DyShort.lean`).**

- `A268298.dy_few` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_few {p r : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 0 < r) (hh : dyFew p r) : a (p * 2 ^ r) ≠ 1
```

- `A268298.dy_few_calc` · line 24 · verified · axioms `propext`

```lean
A268298.dy_few_calc : dyFew 47 10 ∧ dyFew 79 8 ∧ dyFew 7 6
```

### [`DyLimit.lean`](lean/DyLimit.lean)

**verified (not standalone, imports `DySmall.lean`).**

- `A268298.dy_no_next` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_no_next {K p : ℕ} (hp : Nat.Prime p) (hK : K.Coprime p) (hk : 64 ≤ K) (hl : K + 1 < 3 * p) (h3 : ¬3 ∣ p * K)
  (he : a (p * K) = 1) : ¬p + 1 ∣ 3 * K
```

- `A268298.dy_mod_three` · line 22 · verified · axioms `propext`

```lean
A268298.dy_mod_three (s : ℕ) : 2 ^ (2 * s) % 3 = 1
```

- `A268298.dy_coeff` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_coeff {K D p d : ℕ} (hp : Nat.Prime p) (hk : 64 ≤ K) (ha : K = 4 * D) (hb : D % 3 = 1) (hl : K + 1 < 3 * p)
  (hu : p + 1 < 3 * K) (hne : ¬p + 1 ∣ 3 * K) (he : p + 1 = D * d) : d = 5 ∨ d = 8 ∨ d = 9 ∨ d = 11
```

### [`DyLowDigit.lean`](lean/DyLowDigit.lean)

**verified (not standalone, imports `DyFew.lean`).**

- `A268298.dy_low_digit` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_low_digit {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 7) (hs : 4 ≤ s) (hl : 2 ^ (2 * s) < 24 * p)
  (hu : 3 * p ≤ 2 ^ (2 * s) + 1) (h3 : ¬3 ∣ p * 2 ^ (2 * s)) (he : a (p * 2 ^ (2 * s)) = 1) :
  (p + 1) * 64 = 3 * 2 ^ (2 * s) ∨ 2 ^ (2 * (s - 2)) ∣ p + 1
```

### [`DyLowFinish.lean`](lean/DyLowFinish.lean)

**verified (not standalone, imports `DyLowNext.lean`).**

- `A268298.dy_low_exclusion` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_low_exclusion {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 7) (hs : 4 ≤ s) (hl : 2 ^ (2 * s) < 24 * p)
  (hu : 3 * p ≤ 2 ^ (2 * s) + 1) (h3 : ¬3 ∣ p * 2 ^ (2 * s)) : a (p * 2 ^ (2 * s)) ≠ 1
```

### [`DyLowNext.lean`](lean/DyLowNext.lean)

**verified (not standalone, imports `DyLowDigit.lean`).**

- `A268298.dy_low_next` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_low_next {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 7) (h3 : ¬3 ∣ p * 2 ^ r) (he : a (p * 2 ^ r) = 1)
  (hd : p + 1 ∣ 3 * 2 ^ r) : p * (p - 1) ≤ 6 * 2 ^ r
```

- `A268298.dy_low_options` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.dy_low_options {p D : ℕ} (hd : 16 ≤ D) (hm : D % 3 = 1) (hl : 3 * p ≤ 16 * D + 1) (hp : ¬3 ∣ p)
  (hw : D ∣ p + 1) : p + 1 = 2 * D ∨ p + 1 = 3 * D ∨ p + 1 = 5 * D
```

- `A268298.dy_low_few` · line 31 · verified · axioms `propext`

```lean
A268298.dy_low_few : dyFew 31 8 ∧ dyFew 47 8
```

### [`DyMiddle.lean`](lean/DyMiddle.lean)

**verified (not standalone, imports `DyLimit.lean`).**

- `A268298.dy_middle` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_middle {p s : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) (hs : 3 ≤ s) (hl : 2 ^ (2 * s) + 1 < 3 * p)
  (hu : p + 1 < 3 * 2 ^ (2 * s)) (h3 : ¬3 ∣ p * 2 ^ (2 * s)) (he : a (p * 2 ^ (2 * s)) = 1) : 2 ^ (2 * (s - 1)) ∣ p + 1
```

- `A268298.dy_middle_exclusion` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_middle_exclusion {p s : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) (hs : 3 ≤ s) (hl : 2 ^ (2 * s) + 1 < 3 * p)
  (h3 : ¬3 ∣ p * 2 ^ (2 * s)) : a (p * 2 ^ (2 * s)) ≠ 1
```

### [`DyMinor.lean`](lean/DyMinor.lean)

**verified (not standalone, imports `DyRateLow.lean`).**

- `A268298.dy_short_upper` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_short_upper {p r P : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 0 < r) (he : P = 3 * (p * 2 ^ r))
  (hl : P < 2 * (3 * p) * (2 * (3 * p) - 1)) :
  a (p * 2 ^ r) - 1 ≤ 1 + ↑(mag P p) - ↑(subtotal P 1 r) + ↑(subtotal P 3 r)
```

- `A268298.dy_short_three` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_short_three {P D p j : ℕ} (hd : 64 ≤ D) (hj : D = 2 ^ j) (he : p + 1 = 5 * D) (hP : P = 3 * (p * (16 * D))) :
  subtotal P 3 (j + 4) ≤ 2 * mag P (6 * D) + mag P (12 * D)
```

### [`DyRateLow.lean`](lean/DyRateLow.lean)

**verified (not standalone, imports `RateTrim6.lean`).**

- `A268298.rate_lower_five` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.rate_lower_five {D p : ℕ} (hd : 64 ≤ D) (he : p + 1 = 5 * D) :
  5 * (48 * D).choose (p - 1) < (6 * p).choose (8 * D - 1) ∧
    5 * (4 * p).choose (12 * D - 1) < (6 * p).choose (8 * D - 1) ∧
      5 * (8 * p).choose (6 * D - 1) < (6 * p).choose (8 * D - 1)
```

### [`DyRates.lean`](lean/DyRates.lean)

**verified (not standalone, imports `DyThree.lean`).**

- `A268298.dy_rate_test` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_rate_test {p D j d : ℕ} (hp : Nat.Prime p) (hD : D = 2 ^ j) (hl : 64 ≤ D) (hd : d = 5 ∨ d = 8 ∨ d = 11)
  (he : p + 1 = d * D) : a (p * 2 ^ (j + 2)) ≠ 1
```

### [`DySeeds.lean`](lean/DySeeds.lean)

**verified (not standalone, imports `ExactShift.lean`).**

- `A268298.dy_seed_one` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_seed_one {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hp5 : 5 ≤ p) : exactTwo (interior 2 0 3 p) 1
```

- `A268298.dy_seed_three` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_seed_three {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp13 : 12 < p) : exactTwo (interior 2 2 3 p) 3
```

### [`DySeven.lean`](lean/DySeven.lean)

**verified (not standalone, imports `DyLowFinish.lean`).**

- `A268298.dy_first_two` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_first_two {p s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : s ≤ 2) : a (p * 2 ^ (2 * s)) ≠ 1
```

- `A268298.dy_seven` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_seven {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 7) (s : ℕ) : a (p * 2 ^ (2 * s)) ≠ 1
```

### [`DyShort.lean`](lean/DyShort.lean)

**verified (not standalone, imports `DyMinor.lean`).**

- `A268298.dy_short` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_short {p D j : ℕ} (hp : Nat.Prime p) (hd : 64 ≤ D) (hj : D = 2 ^ j) (he : p + 1 = 5 * D) :
  a (p * 2 ^ (j + 4)) ≠ 1
```

### [`DySmall.lean`](lean/DySmall.lean)

**verified (not standalone, imports `DyRates.lean`).**

- `A268298.dy_six_calc` · line 6 · verified · axioms `propext`

```lean
A268298.dy_six_calc {p : ℕ} (hp : p = 79 ∨ p = 127 ∨ p = 175) :
  have P := 3 * (p * 2 ^ 6);
  1 + ↑(fastMag P p) - ↑(fastSum P 1 6) + ↑(fastSum P 3 6) - 2 * ↑(fastMag P 3) ≠ 0
```

- `A268298.dy_six` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_six {p : ℕ} (hp : Nat.Prime p) (hh : p = 79 ∨ p = 127 ∨ p = 175) : a (p * 2 ^ 6) ≠ 1
```

- `A268298.dy_nine` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_nine {p a : ℕ} (hp : Nat.Prime p) (ha : 1 ≤ a) (he : p + 1 = 9 * a ^ 2) : False
```

### [`DyThAll.lean`](lean/DyThAll.lean)

**verified (not standalone, imports `DyThOdd.lean`).**

- `A268298.dy_three_all` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_three_all {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp5 : 5 ≤ p) (he : a (p * 2 ^ r) = 1) :
  5 ≤ r ∧ 2 ^ r < 24 * p ∧ 3 * p ≤ 2 ^ r + 1 ∧ exactTwo (3 * ↑p - 1) ((r - 1) / 2)
```

### [`DyThOdd.lean`](lean/DyThOdd.lean)

**verified (not standalone, imports `DyThSeed.lean`).**

- `A268298.dy_odd_transfer` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_odd_transfer {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) (hs : 1 ≤ s)
  (h3 : ¬3 ∣ p * 2 ^ (2 * s + 1)) (he : a (p * 2 ^ (2 * s + 1)) = 1) : exactTwo (boundary 2 (2 * s + 1) 3 p) (s + 1)
```

- `A268298.dy_odd_bound` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_odd_bound {p r : ℕ} (hp : Nat.Prime p) (hr : 2 ≤ r) (h3 : ¬3 ∣ p * 2 ^ r) (he : a (p * 2 ^ r) = 1) :
  p < 3 * 2 ^ r
```

- `A268298.dy_odd_den` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_odd_den {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) (hs : 2 ≤ s)
  (h3 : ¬3 ∣ p * 2 ^ (2 * s + 1)) (he : a (p * 2 ^ (2 * s + 1)) = 1) :
  3 * p ≤ 2 ^ (2 * s + 1) + 1 ∧ exactTwo (3 * ↑p - 1) s
```

### [`DyThSeed.lean`](lean/DyThSeed.lean)

**verified (not standalone, imports `OddSeven.lean`).**

- `A268298.dy_odd_delta` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_odd_delta {p : ℕ} (hp8 : p % 8 = 3) : twoDelta p 1 2 ≡ 2 [ZMOD 4]
```

- `A268298.dy_odd_last` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_odd_last {p : ℕ} (hp8 : p % 8 = 3) : twoDelta p 2 1 ≡ 0 [ZMOD 2]
```

- `A268298.dy_odd_seed` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_odd_seed {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp7 : 7 ≤ p) : exactTwo (interior 2 1 3 p) 2
```

### [`DyThree.lean`](lean/DyThree.lean)

**verified (not standalone, imports `DyValue.lean`).**

- `A268298.dy_three_bound` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_three_bound {p D P j : ℕ} (hD : D = 2 ^ j) (hl : 4 * D < p) (hu : p + 1 < 12 * D)
  (he : P = 3 * (p * (4 * D))) : subtotal P 3 (j + 2) ≤ 2 * mag P (3 * D) + mag P (6 * D)
```

- `A268298.dy_three_lower` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_three_lower {P D j : ℕ} (hD : D = 2 ^ j) : mag P 3 + mag P (6 * D) ≤ subtotal P 3 (j + 2)
```

### [`DyTransfer.lean`](lean/DyTransfer.lean)

**verified (not standalone, imports `DySeeds.lean`).**

- `A268298.dy_transfer` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_transfer {k r u L i : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L * 2 ^ r) (he : a (3 ^ k * (L * 2 ^ r)) = 1)
  (hr : u + 2 * i + 2 = r) (hi : exactTwo (interior 2 u (3 ^ (k + 1)) L) (u + 1)) :
  exactTwo (boundary 2 r (3 ^ (k + 1)) L) (u + 1 + i)
```

- `A268298.dy_transfer_one` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_transfer_one {p s : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hs : 0 < s) (h3 : ¬3 ∣ p * 2 ^ (2 * s))
  (he : a (p * 2 ^ (2 * s)) = 1) : exactTwo (boundary 2 (2 * s) 3 p) s
```

- `A268298.dy_transfer_three` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_transfer_three {p s : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hp13 : 12 < p) (hs : 2 ≤ s)
  (h3 : ¬3 ∣ p * 2 ^ (2 * s)) (he : a (p * 2 ^ (2 * s)) = 1) : exactTwo (boundary 2 (2 * s) 3 p) (s + 1)
```

### [`DyValue.lean`](lean/DyValue.lean)

**verified (not standalone, imports `RateCases.lean`).**

- `A268298.dy_value` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_value {r p D P : ℕ} (hp : Nat.Prime p) (hr : 2 ^ r = 4 * D) (hd : 1 ≤ D) (hlo : 4 * D < p)
  (he : P = 3 * (p * 2 ^ r)) :
  a (p * 2 ^ r) - 1 = 1 + ↑(mag P p) - ↑(subtotal P 1 r) + ↑(subtotal P 3 r) - 2 * ↑(mag P 3)
```

### [`Dyad.lean`](lean/Dyad.lean)

**verified.**

- `A268298.binom_step_lo` · line 4 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.binom_step_lo {n k x y : ℕ} (hk : k ≤ n) (h : (n + 1 - k) * x ≤ (n + 1) * y) :
  x * n.choose k ≤ y * (n + 1).choose k
```

- `A268298.binom_step_hi` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.binom_step_hi {n k x y : ℕ} (hk : k ≤ n) (h : (n + 1) * x ≤ (n + 1 - k) * y) :
  x * (n + 1).choose k ≤ y * n.choose k
```

- `A268298.binom_iter_lo` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.binom_iter_lo {n k x y : ℕ} (hk : k ≤ n) (m : ℕ) (h : ∀ i < m, (n + i + 1 - k) * x ≤ (n + i + 1) * y) :
  x ^ m * n.choose k ≤ y ^ m * (n + m).choose k
```

- `A268298.binom_iter_hi` · line 37 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.binom_iter_hi {n k x y : ℕ} (hk : k ≤ n) (m : ℕ) (h : ∀ i < m, (n + i + 1) * x ≤ (n + i + 1 - k) * y) :
  x ^ m * (n + m).choose k ≤ y ^ m * n.choose k
```

- `A268298.slope_one` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.slope_one {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b < 2 * a) :
  26 * (4 * a - b + 1) * (4 * b - a + 5) ^ 4 ≤ 25 * b * (4 * b + 4) ^ 4
```

- `A268298.H_step` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_step {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b < 2 * a) :
  26 * H (b + 1) a * H a b ≤ 25 * H b a * H a (b + 1)
```

- `A268298.ratio_iter` · line 94 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.ratio_iter {x y r l : ℕ} {f g : ℕ → ℕ} (hr : l ≤ r) (hp : ∀ (i : ℕ), l ≤ i → i < r → 0 < g i)
  (h : ∀ (i : ℕ), l ≤ i → i < r → x * f (i + 1) * g i ≤ y * f i * g (i + 1)) :
  x ^ (r - l) * f r * g l ≤ y ^ (r - l) * f l * g r
```

- `A268298.H_first` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_first {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) : 26 ^ (b - a) * H b a ≤ 25 ^ (b - a) * H a b
```

- `A268298.H_second_step_aux` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_second_step_aux {a c u v x y : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2 * c) (hc' : c < a) (hv' : 0 < v)
  (hv : u * a ≤ (u - v) * (8 * c)) (huv : v < u) (hw : x * c * u ^ 8 ≤ y * (8 * a - c + 1) * v ^ 8) :
  x * H a (2 * (c + 1)) * H c (2 * a) ≤ y * H a (2 * c) * H (c + 1) (2 * a)
```

- `A268298.H_second_step` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_second_step {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2 * c) (hc' : c < a) :
  7 * H a (2 * (c + 1)) * H c (2 * a) ≤ 6 * H a (2 * c) * H (c + 1) (2 * a)
```

- `A268298.H_second` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_second {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2 * c) (hc' : c < a) :
  7 ^ (a - c) * H c (2 * a) ≤ 6 ^ (a - c) * H a (2 * c)
```

- `A268298.H_last` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_last {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2 * c) (hc' : c < a) : 21 * H c (2 * a) ≤ 10 * H a (2 * c)
```

- `A268298.ratio_bound` · line 189 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.ratio_bound {x y r m u v A B : ℕ} (hx : 0 < x) (hy : y ≤ x) (hm : m ≤ r) (hu : u * y ^ m ≤ v * x ^ m)
  (h : x ^ r * A ≤ y ^ r * B) : u * A ≤ v * B
```

- `A268298.H_both` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_both {a c : ℕ} (ha : 256 ≤ a) (hc : a < 2 * c) (hc' : c < a) :
  100 * (H (2 * c) a + 2 * H c (2 * a)) < 99 * H a (2 * c)
```

- `A268298.grow_step` · line 218 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.grow_step {n j : ℕ} (hj : 8 * j ≤ n) :
  2 * (2 * n).choose (j + 1) * n.choose j ≤ 5 * (2 * n).choose j * n.choose (j + 1)
```

- `A268298.grow_lower` · line 227 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.grow_lower {n j m : ℕ} (h : 4 * (j + m) ≤ n) : 3 ^ m * n.choose j ≤ n.choose (j + m)
```

- `A268298.grow` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.grow {l h u : ℕ} (hh : 1 ≤ h) (hl : 8 * h ≤ l) (hu : u * 5 ^ (h - 1) ≤ 3 * 6 ^ (h - 1)) :
  u * (2 * l).choose (h - 1) ≤ l.choose (2 * h - 1)
```

- `A268298.grow_two` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.grow_two {l h : ℕ} (hh : 1 ≤ h) (hl : 8 * h ≤ l) : 2 * (2 * l).choose (h - 1) ≤ l.choose (2 * h - 1)
```

- `A268298.grow_big` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.grow_big {l h : ℕ} (hh : 32 ≤ h) (hl : 8 * h ≤ l) : 200 * (2 * l).choose (h - 1) ≤ l.choose (2 * h - 1)
```

- `A268298.mag_prod` · line 274 · verified · axioms `propext`

```lean
A268298.mag_prod {P s l : ℕ} (hs : 0 < s) (he : P = s * l) : mag P s = l.choose (s - 1)
```

- `A268298.mag_zero` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_zero {P s : ℕ} (hs : P < s * (s - 1)) : mag P s = 0
```

- `A268298.mag_grow` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_grow {P s : ℕ} (hs : 0 < s) (hd : 2 * s ∣ P) (hl : 4 * (2 * s) ^ 2 ≤ P) : 2 * mag P s ≤ mag P (2 * s)
```

- `A268298.mag_grow_big` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_grow_big {P s : ℕ} (hs : 32 ≤ s) (hd : 2 * s ∣ P) (hl : 4 * (2 * s) ^ 2 ≤ P) : 200 * mag P s ≤ mag P (2 * s)
```

- `A268298.subtotal_le` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.subtotal_le {P v r : ℕ} (hv : 0 < v) (hd : v * 2 ^ r ∣ P) (hl : 4 * (v * 2 ^ r) ^ 2 ≤ P) :
  subtotal P v r ≤ 2 * mag P (v * 2 ^ r)
```

- `A268298.subtotal_ge` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.subtotal_ge {P v r i : ℕ} (hi : i ≤ r) : mag P (v * 2 ^ i) ≤ subtotal P v r
```

- `A268298.subtotal_cut` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.subtotal_cut {P v r i : ℕ} (hi : i ≤ r) (hl : P < 2 * (v * 2 ^ i) * (2 * (v * 2 ^ i) - 1)) :
  subtotal P v r = subtotal P v i
```

- `A268298.subtotal_base` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.subtotal_base {P v r : ℕ} : mag P v ≤ subtotal P v r
```

- `A268298.subtotal_tail` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.subtotal_tail {P v r : ℕ} : subtotal P v (r + 1) = mag P v + subtotal P (2 * v) r
```

- `A268298.mag_base_le` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_base_le {P v r : ℕ} (hv : 0 < v) (hd : v * 2 ^ r ∣ P) (hl : 4 * (v * 2 ^ r) ^ 2 ≤ P) :
  mag P v ≤ mag P (v * 2 ^ r)
```

- `A268298.opposite` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.opposite {P v a c i r : ℕ} (hv : 0 < v) (hi : i ≤ r) (he : v * 2 ^ i = 2 * c) (ha : 256 ≤ a) (hc : a < 2 * c)
  (hc' : c < a) (hP : P = 4 * a * (2 * c)) : 100 * subtotal P v r < 99 * mag P a
```

- `A268298.main_term` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.main_term {P v a b i r : ℕ} (hv : 0 < v) (hi : i + 1 ≤ r) (he : v * 2 ^ (i + 1) = a) (ha : 256 ≤ a)
  (hab : a < b) (hP : P = 4 * a * b) : mag P a ≤ subtotal P v r ∧ 200 * mag P v ≤ mag P a
```

- `A268298.dyad_split` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_split {t s : ℕ} (ht : 3 ≤ t) (h3 : 3 ∣ t) :
  ∃ i ≤ s, t * 2 ^ i < 2 * 2 ^ (s - i) ∧ 2 ^ (s - i) < 2 * (t * 2 ^ i) ∧ t * 2 ^ i ≠ 2 ^ (s - i) ∨ i = 0 ∧ 2 * 2 ^ s ≤ t
```

- `A268298.dyad_large` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_large {t s : ℕ} (ht : 3 ≤ t) (h3 : 3 ∣ t) (hts : t < 2 ^ s) (hl : 524288 ≤ t * 2 ^ (s + 3)) :
  subtotal (t * 2 ^ (s + 3)) t (s + 3) ≠ subtotal (t * 2 ^ (s + 3)) 2 (s + 2) + 2 * mag (t * 2 ^ (s + 3)) t
```

### [`DyadStrict.lean`](lean/DyadStrict.lean)

**verified (not standalone, imports `EndBounds.lean`).**

- `A268298.H_strict_step` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_strict_step {a b : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hb : b < 2 * a) (h' : H b a ≤ H a b) :
  H (b + 1) a < H a (b + 1)
```

- `A268298.H_strict` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_strict {a b : ℕ} (ha : 81 ≤ a) (hab : a < b) (hb : b ≤ 2 * a) : H b a < H a b
```

- `A268298.H_twentyseven` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.H_twentyseven {a : ℕ} (hl : 27 < a) (hu : a < 54) : H 54 a < H a 54
```

### [`ECenter.lean`](lean/ECenter.lean)

**verified (not standalone, imports `ReflectMain.lean`).**

- `A268298.central_even_residue` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_even_residue {p t a b s d : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd1 : 1 ≤ d) (hd6 : d ≤ 6)
  (hs : 2 * d ≤ s + 1) (ht : p ^ s < t) (hd : p ^ s ∣ t - 1) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2 * s) :
  G (t * p ^ a) (p ^ b) ≡ if b ≤ s then ↑p ^ a else 0 [ZMOD ↑p ^ (s + d)]
```

### [`EDeep.lean`](lean/EDeep.lean)

**verified (not standalone, imports `ETelescope.lean`).**

- `A268298.even_deep_offset` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_deep_offset {p s j m k : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hj : 1 ≤ j) (hj5 : j ≤ 5)
  (hs : 2 * j + 3 ≤ s) (hm : 2 * s = s + (j + 1) + 1 + 2 * m) (hl : 2 * p ^ (s + (j + 1) + 1) < 3 * 3 ^ (k + 1))
  (hu : 2 * 3 ^ (k + 1) < 3 * p ^ (s + (j + 1) + 1)) (he : a (3 ^ k * p ^ (2 * s)) = 1) : False
```

- `A268298.even_refined_seven` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_refined_seven {p k s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 0 < s)
  (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  8 ≤ s ∧
    16389 ≤ p ∧
      ∃ b m,
        2 * s = b + 2 * m ∧ s + 6 ≤ b ∧ (s + 8 ≤ b ∨ m ≤ 2) ∧ 2 * 3 ^ (k + 1) < 3 * p ^ b ∧ 2 * p ^ b < 3 * 3 ^ (k + 1)
```

### [`EFiveBound.lean`](lean/EFiveBound.lean)

**verified (not standalone, imports `EOffset.lean`).**

- `A268298.even_refined_five` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_refined_five {p k s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 0 < s) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  8 ≤ s ∧ 16389 ≤ p ∧ ∃ b m, 2 * s = b + 2 * m ∧ s + 6 ≤ b ∧ 2 * 3 ^ (k + 1) < 3 * p ^ b ∧ 2 * p ^ b < 3 * 3 ^ (k + 1)
```

### [`EFour.lean`](lean/EFour.lean)

**verified (not standalone, imports `ELow.lean`).**

- `A268298.even_fourth_seed` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_fourth_seed {p t : ℕ} (hp : Nat.Prime p) (ho : Odd p) (ht : p ^ 7 < t) (hd : p ^ 7 ∣ t - 1) :
  inner p 12 t 1 ≡ ↑p ^ 7 * (1 + ↑p + ↑p ^ 2 + ↑p ^ 3) [ZMOD ↑p ^ 11]
```

- `A268298.even_fourth` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_fourth {p t s : ℕ} (hp : Nat.Prime p) (ho : Odd p) (ht : p ^ 7 < t) (hd : p ^ 7 ∣ t - 1) (hs : 7 ≤ s) :
  inner p (2 * s - 2) t 1 ≡ ↑p ^ s * (1 + ↑p + ↑p ^ 2 + ↑p ^ 3) [ZMOD ↑p ^ (s + 4)]
```

### [`EHigh.lean`](lean/EHigh.lean)

**verified (not standalone, imports `EvenRelNext.lean`).**

- `A268298.central_even_approx` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_even_approx {p t a b s d : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hd1 : 1 ≤ d) (hs : 2 * d ≤ s + 1)
  (ht : p ^ s < t) (hd : p ^ s ∣ t - 1) (ha : s < a + d) (hb : s < b + d) (hab : a + b = 2 * s) :
  G (t * p ^ a) (p ^ b) ≡ ↑p ^ b * ↑((p ^ a).choose (p ^ b)) [ZMOD ↑p ^ (s + d)]
```

### [`ELow.lean`](lean/ELow.lean)

**verified (not standalone, imports `EHigh.lean`).**

- `A268298.central_even_small` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_even_small {p a b : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hab : b + 2 ≤ a) :
  ↑p ^ b * ↑((p ^ a).choose (p ^ b)) ≡ ↑p ^ a [ZMOD ↑p ^ (a + 3)]
```

### [`EOffset.lean`](lean/EOffset.lean)

**verified (not standalone, imports `SmallBand.lean`).**

- `A268298.even_fourth_digit` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_fourth_digit {p k s v : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp2 : p ≠ 2) (hs : 7 ≤ s)
  (hv : 3 ^ (k + 1) = 1 + p ^ s * v) (hu : 3 ^ (k + 1) ≤ p ^ (2 * s - 3) + 1) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  v + 1 ≡ p [MOD p ^ 4]
```

- `A268298.even_offset` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_offset {p s d m k v : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hd : 2 ≤ d) (hm : 0 < m)
  (hm' : 2 * s = s + d + 1 + 2 * m) (hv : 3 ^ (k + 1) = 1 + p ^ s * v) (hl : 2 * p ^ (s + d + 1) < 3 * 3 ^ (k + 1))
  (hu : 2 * 3 ^ (k + 1) < 3 * p ^ (s + d + 1)) (hr : v + 1 ≡ p [MOD p ^ d]) (he : a (3 ^ k * p ^ (2 * s)) = 1) : False
```

### [`ETelescope.lean`](lean/ETelescope.lean)

**verified (not standalone, imports `ECenter.lean`).**

- `A268298.even_precision` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_precision {p t s d : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (hs : 2 * d ≤ s + 1)
  (ht : p ^ s < t) (hd : p ^ s ∣ t - 1) : inner p (2 * s - 2) t 1 * (1 - ↑p) ≡ ↑p ^ s [ZMOD ↑p ^ (s + d)]
```

### [`Eight.lean`](lean/Eight.lean)

**verified (not standalone, imports `Sigma.lean`).**

- `A268298.exp_four_three` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exp_four_three : Real.exp (4 / 3) ≤ 4
```

- `A268298.exp_ratio8` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exp_ratio8 {x y k : ℕ} (hx : 0 < x) (h : 3 * k * y ≤ 4 * x) : (x + y) ^ k ≤ 4 * x ^ k
```

- `A268298.binom_compare8` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.binom_compare8 {m n k : ℕ} (hkn : k < n) (hn : n ≤ m) (h : 3 * k * (m - n) ≤ 4 * (n - k)) :
  m.choose k ≤ 4 * n.choose k
```

- `A268298.mag_step8` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_step8 {P j : ℕ} (hj : 0 < j) (h : 8 * (j + 1) ^ 2 ≤ P) : 3 * mag P j ≤ 2 * mag P (j + 1)
```

- `A268298.mag_total8` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_total8 {P d : ℕ} (hd : 0 < d) (h : 8 * d ^ 2 ≤ P) : ∑ i ∈ Ico 1 d, mag P i < 2 * mag P d
```

### [`Eleven.lean`](lean/Eleven.lean)

**verified (not standalone, imports `Special.lean`).**

- `A268298.scale_opposition` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.scale_opposition {k p q s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p)
  (hl : 3 * p ≤ 2 * (3 ^ (k + 1) * q)) (hs : 9 * 3 ^ (k + 1) ≤ q * p)
  (hc : 2 * (q * p * p ^ s).choose (3 ^ (k + 1) * p ^ s - 1) < (3 ^ (k + 1) * q * p ^ s).choose (p * p ^ s - 1)) :
  a (3 ^ k * (q * p ^ (2 * s + 1))) ≠ 1
```

- `A268298.thirteen_eleven` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.thirteen_eleven {s : ℕ} (hs : 0 < s) : a (3 ^ 1 * (11 * 13 ^ (2 * s + 1))) ≠ 1
```

### [`ElevenBin.lean`](lean/ElevenBin.lean)

**verified (not standalone, imports `FiveFinish.lean`).**

- `A268298.eleven_asc` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.eleven_asc {n i j : ℕ} (hi : i ≤ j) (hj : i + j ≤ n) : n.choose i ≤ n.choose j
```

- `A268298.eleven_window` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.eleven_window {x y k d a b L U v : ℕ} (hx : 2187 ≤ x) (hl : x < y) (hk : k ≤ y - 1) (hy : k + (y - 1) ≤ 11 * x)
  (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hkd : k * d = a * x) (hab : a + b = 11 * d)
  (hvy : 11 * y ≤ (1 + v) * x) (hw : L ^ d * (a ^ a * b ^ b) ≤ (a + b) ^ (a + b))
  (hw' : (1 + v) ^ (1 + v) ≤ U ^ 1 * (1 ^ 1 * v ^ v)) (hL : 0 < L) (h0 : b * (11 * 2187 + 1) * U ^ 2187 < L ^ 2187)
  (h1 : 2188 * U ≤ 2187 * L) : (11 * y).choose (x - 1) < (11 * x).choose (y - 1)
```

- `A268298.eleven_mid` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.eleven_mid {x y : ℕ} (hx : 2187 ≤ x) (h27 : 27 ∣ x) (hl : 2 * x < y) (hu : 11 * y ≤ 96 * x) :
  (11 * y).choose (x - 1) < (11 * x).choose (y - 1)
```

- `A268298.eleven_high` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.eleven_high {x y : ℕ} (hx : 2187 ≤ x) (h27 : 27 ∣ x) (hl : 44 * x ≤ 5 * y) (hu : y < 11 * x) :
  2 * (11 * x).choose (y - 1) < (11 * y).choose (x - 1)
```

### [`ElevenFinish.lean`](lean/ElevenFinish.lean)

**verified (not standalone, imports `ElevenJoin.lean`).**

- `A268298.eleven_times_prime` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.eleven_times_prime {q k : ℕ} (hq : Nat.Prime q) (h11 : 11 < q) (hl : 3 ^ (k + 1) < q) : a (3 ^ k * (11 * q)) ≠ 1
```

### [`ElevenJoin.lean`](lean/ElevenJoin.lean)

**verified (not standalone, imports `ElevenBin.lean`, `ElevenResidue.lean`, `ElevenSize.lean`, `ElevenSmall.lean`).**

No named theorems or lemmas found.

### [`ElevenResidue.lean`](lean/ElevenResidue.lean)

**verified (not standalone, imports `FiveFinish.lean`).**

- `A268298.eleven_test` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.eleven_test (i : Fin 81) :
  ¬3 ∣ ↑i →
    ∃ j,
      have q := ↑i;
      have X := 2 * q * (q - 1) * (11 * q + 1);
      have Y := 11 * 10 ^ 2 * 9 * (11 * q + 1);
      have Z := 2 * 10 * (q - 1) * 96;
      3 ^ ↑j ∣ X ∧ 3 ^ ↑j ∣ Y ∧ 3 ^ ↑j ∣ Z ∧ ¬3 ^ (↑j + 1) ∣ X + Y + Z
```

- `A268298.eleven_fail` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.eleven_fail {q : ℕ} (h3 : ¬3 ∣ q) : ¬middleTest 11 q 96
```

### [`ElevenSize.lean`](lean/ElevenSize.lean)

**verified (not standalone, imports `FiveFinish.lean`).**

- `A268298.eleven_error` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.eleven_error {x y : ℕ} (hx : 2187 ≤ x) (hl : x ≤ y) (hu : y < 11 * x) : 2 * (x * y).choose 10 < elevenA x y
```

- `A268298.eleven_step` · line 28 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.eleven_step {x y : ℕ} (hx : 2187 ≤ x) (hl : x ≤ y) (hu : y ≤ 2 * x) :
  2 * elevenA (y + 1) x * elevenA x y ≥ 3 * elevenA y x * elevenA x (y + 1)
```

- `A268298.eleven_early` · line 47 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.eleven_early {x y : ℕ} (hx : 2187 ≤ x) (hl : x < y) (hu : y ≤ 2 * x) : 2 * elevenA y x ≥ 3 * elevenA x y
```

### [`ElevenSmall.lean`](lean/ElevenSmall.lean)

**verified (not standalone, imports `FiveFinish.lean`).**

- `A268298.elevenCheck_all` · line 14 · verified · axioms `propext`

```lean
A268298.elevenCheck_all (i : Fin 1350) (a : Fin 2) (b : Fin 5) :
  have q := 6 * ↑i + 4 * ↑a + 1;
  have t := 3 ^ (↑b + 2);
  11 < q → q < 11 * t + 60 → t < q → t < 2187 → elevenCheck q t = true
```

- `A268298.elevenCheck_large` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.elevenCheck_large {k q t : ℕ} (hq : Nat.Prime q) (h5 : 11 < q) (ht : t = 3 ^ (k + 1)) (hk : 1 ≤ k)
  (hl : q < 11 * t + 60) (hu : t < q) (he : a (3 ^ k * (11 * q)) = 1) : 2187 ≤ t
```

### [`EndBounds.lean`](lean/EndBounds.lean)

**verified (not standalone, imports `EndRatio.lean`).**

- `A268298.end_terms` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.end_terms {K u v : ℕ} (hk : K = 8 ∨ K = 16) (hu : 0 < u) (hv : u ≤ v) (ho : Odd v) (hb : 4 * v ≤ K * u) :
  G (K * v) u + G v (K * u) ≤ 0
```

- `A268298.strict_slope` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.strict_slope {a b : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hb : b < 2 * a) :
  (4 * a - b + 1) * (4 * b - a + 5) ^ 4 < b * (4 * b + 4) ^ 4
```

### [`EndRatio.lean`](lean/EndRatio.lean)

**verified (not standalone, imports `RoughTwice.lean`).**

- `A268298.end_ratio` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.end_ratio {K u v : ℕ} (hk : 2 ≤ K) (hk' : K ^ K ≤ 3 * (K - 1) ^ K) (hu : 0 < u) (hv : u ≤ v)
  (hb : 4 * v ≤ K * u) : (K * v).choose (u - 1) ≤ (K * u).choose (v - 1)
```

### [`EntBase.lean`](lean/EntBase.lean)

**verified (not standalone, imports `MagNeed.lean`).**

- `A268298.logWeightDeriv` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.logWeightDeriv {f : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt f d z) (h : 0 < f z) :
  HasDerivAt (fun y => f y * Real.log (f y)) (d * (Real.log (f z) + 1)) z
```

- `A268298.binEntropy_deriv` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.binEntropy_deriv {a b : ℝ → ℝ} {u v z : ℝ} (ha : HasDerivAt a u z) (hb : HasDerivAt b v z) (h1 : 0 < a z)
  (h2 : a z < b z) :
  HasDerivAt (fun y => binEntropy (a y) (b y))
    (v * (Real.log (b z) - Real.log (b z - a z)) + u * (Real.log (b z - a z) - Real.log (a z))) z
```

- `A268298.entDiff_deriv` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.entDiff_deriv {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y) (hgy : g * y < h * x) :
  HasDerivAt (entDiff g h x) (entSlope g h x y) y
```

### [`EntBoth.lean`](lean/EntBoth.lean)

**verified (not standalone, imports `EntBoxes.lean`).**

- `A268298.ent_cover_both` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_cover_both {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
  (hc : ∀ n ∈ S, ∃ g h x y, 3 * n = g * y * (h * x) ∧ EntPair (R ^ 6) L g h x y) :
  ↑(#S) ≤
    18 * ↑R ^ 3 * ((12 * L + 2) * ↑R ^ 2) * (1 + Real.log (18 * ↑R ^ 3)) * (1 + Real.log (↑R ^ 2)) +
      ↑R ^ 4 * (72 * L + 1) * (1 + Real.log (↑R ^ 4)) * (1 + Real.log (↑R ^ 4))
```

- `A268298.ent_estimate` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R)
  (hc : ∀ n ∈ S, ∃ g h x y, 3 * n = g * y * (h * x) ∧ EntPair (R ^ 6) (4 * Real.log (18 * ↑R ^ 6)) g h x y) :
  ↑(#S) ≤ 1189 * ↑R ^ 5 * (1 + Real.log (18 * ↑R ^ 6)) ^ 3
```

### [`EntBoxes.lean`](lean/EntBoxes.lean)

**verified (not standalone, imports `EntHyper.lean`).**

- `A268298.ent_small_g` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_small_g {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
  (hc : ∀ n ∈ S, ∃ g h x y, 3 * n = g * y * (h * x) ∧ EntPair (R ^ 6) L g h x y ∧ g ≤ R ^ 2) :
  ↑(#S) ≤ 18 * ↑R ^ 3 * ((12 * L + 2) * ↑R ^ 2) * (1 + Real.log (18 * ↑R ^ 3)) * (1 + Real.log (↑R ^ 2))
```

- `A268298.ent_large_g` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_large_g {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
  (hc : ∀ n ∈ S, ∃ g h x y, 3 * n = g * y * (h * x) ∧ EntPair (R ^ 6) L g h x y ∧ R ^ 2 < g) :
  ↑(#S) ≤ ↑R ^ 4 * (72 * L + 1) * (1 + Real.log (↑R ^ 4)) * (1 + Real.log (↑R ^ 4))
```

### [`EntConvex.lean`](lean/EntConvex.lean)

**verified (not standalone, imports `EntSecond.lean`).**

- `A268298.convex_of_slopes` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.convex_of_slopes {D : Set ℝ} (hc : Convex ℝ D) (f f' f'' : ℝ → ℝ) (h1 : ∀ z ∈ D, HasDerivAt f (f' z) z)
  (h2 : ∀ z ∈ D, HasDerivAt f' (f'' z) z) (h3 : ∀ z ∈ D, 0 ≤ f'' z) : ConvexOn ℝ D f
```

- `A268298.ent_convex` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_convex {g h x Y : ℝ} (hg : 0 < g) (hx : 0 < x) (hY : g * Y < h * x) :
  ConvexOn ℝ (Set.Icc x Y) fun z => entDiff g h x z - g * (z - x) ^ 3 / (6 * Y ^ 2)
```

### [`EntCover.lean`](lean/EntCover.lean)

**verified (not standalone, imports `EntVertical.lean`).**

- `A268298.ent_cover` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_cover {S : Finset ℕ} (I : Finset ℕ) (p : ℕ → ℕ → Prop) (cost : ℕ → ℝ) (hc : ∀ n ∈ S, ∃ i ∈ I, p i n)
  (hb : ∀ i ∈ I, ∀ (T : Finset ℕ), (∀ n ∈ T, p i n) → ↑(#T) ≤ cost i) : ↑(#S) ≤ ∑ i ∈ I, cost i
```

- `A268298.ent_card_size` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_card_size {S : Finset ℕ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → ↑j ≤ ↑i + a) : ↑(#S) ≤ a + 1
```

- `A268298.ent_card_image` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_card_image {S : Finset ℕ} (p : ℕ → Prop) (f : ℕ → ℕ) (a : ℝ) (hc : ∀ n ∈ S, ∃ i, p i ∧ 3 * n = f i)
  (hb : ∀ (T : Finset ℕ), (∀ i ∈ T, p i) → ↑(#T) ≤ a) : ↑(#S) ≤ a
```

### [`EntFactor.lean`](lean/EntFactor.lean)

**verified (not standalone, imports `EntRate.lean`).**

- `A268298.EntPair.gpos` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.gpos {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : 0 < g
```

- `A268298.EntPair.xpos` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.xpos {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : 0 < x
```

- `A268298.EntPair.xy` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.xy {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : x < y
```

- `A268298.EntPair.low` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.low {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : g * y < h * x
```

- `A268298.EntPair.high` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.high {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : h * x < 18 * (g * y)
```

- `A268298.EntPair.bound` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.bound {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : g * y * (h * x) ≤ N
```

- `A268298.EntPair.near` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.near {N : ℕ} {L : ℝ} {g h x y : ℕ} (self : EntPair N L g h x y) : |entDiff ↑g ↑h ↑x ↑y| ≤ L
```

- `A268298.mag_factor` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_factor {P a b : ℕ} (_hp : 0 < P) (h : magClose P a b) :
  ∃ g h x y, P = g * y * (h * x) ∧ a = g * x ∧ b = g * y ∧ 0 < g ∧ 0 < x ∧ x < y
```

- `A268298.ent_from_close` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_from_close {P N a b : ℕ} {L : ℝ} (hp : 0 < P) (hN : P ≤ N) (hL : 4 * Real.log (2 * ↑P) ≤ L)
  (h : magClose P a b) : ∃ g h x y, P = g * y * (h * x) ∧ EntPair N L g h x y
```

### [`EntFall.lean`](lean/EntFall.lean)

**verified (not standalone, imports `EntWidth.lean`).**

- `A268298.ent_log_drop` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_log_drop {x y u v : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : 0 < u) (hv : 0 < v) (hv1 : v ≤ 1)
  (hne : 0 ≤ x * (1 - u) - y * (1 - v)) : x * Real.log u - y * Real.log v ≤ -(x * (1 - u) - y * (1 - v))
```

- `A268298.ent_fall` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_fall {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y) (hgy : g * y < h * x)
  (hs : h ≤ 36 * g * (y - x)) : ∃ d, HasDerivAt (fun z => entDiff g z x y) d h ∧ d ≤ -(1 / 36)
```

### [`EntFibers.lean`](lean/EntFibers.lean)

**verified (not standalone, imports `EntCover.lean`).**

- `A268298.ent_y_card` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_y_card {R g h x : ℕ} {L : ℝ} (hr : 0 < R) (hl : 0 ≤ L) (hg : 1 ≤ g) (hgr : g ≤ R ^ 2) (T : Finset ℕ)
  (ht : ∀ i ∈ T, EntPair (R ^ 6) L g h x i) : ↑(#T) ≤ (12 * L + 2) * ↑R ^ 2 / ↑g
```

- `A268298.ent_h_card` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_h_card {N g x y : ℕ} {L : ℝ} (hl : 0 ≤ L) (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair N L g i x y) :
  ↑(#T) ≤ 72 * L + 1
```

### [`EntHyper.lean`](lean/EntHyper.lean)

**verified (not standalone, imports `EntFibers.lean`).**

- `A268298.ent_harm_cover` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_harm_cover {S : Finset ℕ} (K : ℕ) (p : ℕ → ℕ → Prop) (C : ℝ) (hc0 : 0 ≤ C)
  (hc : ∀ n ∈ S, ∃ i ∈ Icc 1 K, p i n) (hb : ∀ i ∈ Icc 1 K, ∀ (T : Finset ℕ), (∀ n ∈ T, p i n) → ↑(#T) ≤ C / ↑i) :
  ↑(#S) ≤ C * (1 + Real.log ↑K)
```

- `A268298.ent_hyper_two` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_hyper_two {S : Finset ℕ} (K U : ℕ) (p : ℕ → ℕ → ℕ → Prop) (C : ℝ) (hc0 : 0 ≤ C) (hu : U ≤ K)
  (hc : ∀ n ∈ S, ∃ i j, 0 < i ∧ 0 < j ∧ i * j ≤ U ∧ p i j n)
  (hb : ∀ (i j : ℕ) (T : Finset ℕ), (∀ n ∈ T, p i j n) → ↑(#T) ≤ C) : ↑(#S) ≤ ↑U * C * (1 + Real.log ↑K)
```

- `A268298.ent_hyper_three` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_hyper_three {S : Finset ℕ} (K : ℕ) (p : ℕ → ℕ → ℕ → ℕ → Prop) (C : ℝ) (hc0 : 0 ≤ C) (hk : 1 ≤ K)
  (hc : ∀ n ∈ S, ∃ i j l, 0 < i ∧ 0 < j ∧ 0 < l ∧ i * (j * l) ≤ K ∧ p i j l n)
  (hb : ∀ (i j l : ℕ) (T : Finset ℕ), (∀ n ∈ T, p i j l n) → ↑(#T) ≤ C) :
  ↑(#S) ≤ ↑K * C * (1 + Real.log ↑K) * (1 + Real.log ↑K)
```

### [`EntLevel.lean`](lean/EntLevel.lean)

**verified (not standalone, imports `EntBoth.lean`).**

- `A268298.ent_needed` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_needed {n : ℕ} (hn : 0 < n) (he : a n = 1) (h : ¬∃ k, n = 3 ^ k) : ∃ i j, magClose (3 * n) i j
```

- `A268298.level_power_bound` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.level_power_bound {N R : ℕ} (hr : 0 < R) (hn : 3 * N ≤ R ^ 6) :
  ↑(#({n ∈ range N | a n = 1})) ≤ 1200 * ↑R ^ 5 * (1 + Real.log (18 * ↑R ^ 6)) ^ 3
```

### [`EntRate.lean`](lean/EntRate.lean)

**verified (not standalone, imports `EntSpan.lean`).**

- `A268298.ent_rate_log` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_rate_log {a b : ℕ} (ha : 0 < a) (hb : a < b) :
  Real.log ↑(rateNum b) - Real.log ↑(rateDen a b) = binEntropy ↑a ↑b
```

- `A268298.ent_rate_cmp` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_rate_cmp {P a b c d : ℕ} (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hd : c < d) (hab : P = a * b)
  (hcd : P = c * d) (hm : mag P a ≤ 4 * P * mag P c) : binEntropy ↑a ↑b - binEntropy ↑c ↑d ≤ 4 * Real.log (2 * ↑P)
```

### [`EntSecond.lean`](lean/EntSecond.lean)

**verified (not standalone, imports `EntBase.lean`).**

- `A268298.entSlope_deriv` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.entSlope_deriv {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y) (hgy : g * y < h * x) :
  HasDerivAt (entSlope g h x) (entCurve g h x y) y
```

- `A268298.entCurve_bound` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.entCurve_bound {g h x y Y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y) (hgy : g * y < h * x) (hyY : y ≤ Y) :
  g * (y - x) / Y ^ 2 ≤ entCurve g h x y
```

### [`EntSpan.lean`](lean/EntSpan.lean)

**verified (not standalone, imports `EntFall.lean`).**

- `A268298.ent_span` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_span {g a b x y L : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y) (hgy : g * y < a * x)
  (hs : b ≤ 36 * g * (y - x)) (hab : a ≤ b) (ha : entDiff g a x y ≤ L) (hb : -L ≤ entDiff g b x y) : b ≤ a + 72 * L
```

### [`EntVertical.lean`](lean/EntVertical.lean)

**verified (not standalone, imports `EntFactor.lean`).**

- `A268298.EntPair.height` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.height {N g h x y : ℕ} {L : ℝ} (e : EntPair N L g h x y) :
  0 < h ∧ g < h ∧ g * y ≤ N ∧ (g * y) ^ 2 ≤ N ∧ h * x ≤ 18 * (g * y) ∧ h ≤ 36 * g * (y - x)
```

- `A268298.EntPair.h_span` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.h_span {N g a b x y : ℕ} {L : ℝ} (e : EntPair N L g a x y) (e' : EntPair N L g b x y) (hab : a ≤ b) :
  ↑b ≤ ↑a + 72 * L
```

- `A268298.EntPair.y_span` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.EntPair.y_span {R g h x u y : ℕ} {L : ℝ} (e : EntPair (R ^ 6) L g h x u) (e' : EntPair (R ^ 6) L g h x y)
  (huy : u ≤ y) (hr : 0 < R) (hu : R ^ 2 ≤ g * (u - x)) : ↑y ≤ ↑u + 12 * L * ↑R ^ 2 / ↑g
```

### [`EntWidth.lean`](lean/EntWidth.lean)

**verified (not standalone, imports `EntConvex.lean`).**

- `A268298.ent_width` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_width {g h x u Y L : ℝ} (hg : 0 < g) (hx : 0 < x) (hu : x < u) (huY : u ≤ Y) (hY : g * Y < h * x)
  (h1 : -L ≤ entDiff g h x u) (h2 : entDiff g h x Y ≤ L) (hL : 0 ≤ L) : g * (u - x) ^ 2 * (Y - u) ≤ 12 * L * Y ^ 2
```

### [`Eval.lean`](lean/Eval.lean)

**verified (not standalone, imports `SemiWindow.lean`).**

- `A268298.exactF_eq` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactF_eq (x y : ℕ) : exactF x y = F x y
```

- `A268298.coefficient_formula` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.coefficient_formula (n b : ℕ) : coefficient n b = ∑ d ∈ Icc 1 b, summand n d
```

- `A268298.summand_cut` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.summand_cut {n d b : ℕ} (hn : 0 < n) (h : 3 * n ≤ b ^ 2) (hb : b < d) : summand n d = 0
```

- `A268298.coefficient_eq` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.coefficient_eq {n b : ℕ} (hn : 0 < n) (h : 3 * n ≤ b ^ 2) : a n = coefficient n b
```

### [`Even.lean`](lean/Even.lean)

**verified (not standalone, imports `Gap.lean`).**

- `A268298.F_two` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.F_two (d : ℕ) {e : ℕ} (he : 0 < e) : F d (2 * e) = -↑(d.choose (2 * e - 1))
```

- `A268298.F_upper` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_upper (d e : ℕ) : F d e ≤ ↑(d.choose (e - 1))
```

- `A268298.even_start` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_start {l f : ℕ} (hf : 0 < f) (hl : 5 * f ≤ l) : G (2 * l) f + G l (2 * f) < 0
```

- `A268298.even_neg` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_neg {d e : ℕ} (hd : 1 < d) (he : 0 < e) (h : Odd d ∨ 2 * e < d - 1) : G d (2 * e) ≤ 0
```

- `A268298.even_block_neg` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_block_neg {t f g r : ℕ} (ht : Odd t) (ht3 : 3 ≤ t) (hf : 0 < f) (hg : Odd g) (hl : 5 * f ≤ t * g * 2 ^ r)
  (h : f * g * 2 ^ (r + 1) < 4 * t) : ∑ j ∈ range (r + 1 + 1), G (t * g * 2 ^ (r + 1 - j)) (f * 2 ^ j) < 0
```

- `A268298.even_reduce` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_reduce {k L r : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L * 2 ^ (r + 1))
  (h :
    ∀ (f g : ℕ),
      f * g = L → 0 < f → Odd g → ∑ j ∈ range (r + 1 + 1), G (3 ^ (k + 1) * g * 2 ^ (r + 1 - j)) (f * 2 ^ j) < 0) :
  a (3 ^ k * (L * 2 ^ (r + 1))) < 1
```

- `A268298.even_high` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_high {k L r : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L * 2 ^ (r + 1)) (hl : 5 * L ≤ 3 ^ (k + 1) * 2 ^ r)
  (h : L * 2 ^ (r + 1) ≤ 4 * 3 ^ (k + 1)) : a (3 ^ k * (L * 2 ^ (r + 1))) < 1
```

- `A268298.high_four` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_four {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 4 ∣ M) (h : 5 * M ≤ 8 * 3 ^ (k + 1)) : a (3 ^ k * M) < 1
```

- `A268298.high_eight` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_eight {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 8 ∣ M) (h : M ≤ 4 * 3 ^ (k + 1)) : a (3 ^ k * M) < 1
```

- `A268298.middle_odd` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.middle_odd {x y : ℕ} (hx : 3 ≤ x) (ho : Odd x) (ho' : Odd y) (hy : x < y) (hu : y < 2 * x) :
  G (2 * x) y + G x (2 * y) < 0
```

- `A268298.twice_middle` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.twice_middle {k L : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L * 2) (h : 3 ^ (k + 1) < L) (h' : L < 2 * 3 ^ (k + 1)) :
  a (3 ^ k * (L * 2)) < 1
```

### [`EvenAdj.lean`](lean/EvenAdj.lean)

**verified (not standalone, imports `EvenCenter.lean`).**

- `A268298.central_odd_right` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_odd_right {p q : ℕ} (hp : 0 < p) (hq : 2 * p < q) (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p) : Odd q
```

- `A268298.central_even_window` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_even_window {d R k : ℕ} (h3 : ¬3 ∣ 2 * d * R) (hd : 5 ≤ d) (hl : 3 ^ (k + 1) * (2 * d) < R)
  (hadj : ∀ (x : ℕ), x ∣ 2 * d * R → x < R → x ≤ 2 * d)
  (hprev : ∀ (x : ℕ), x ∣ 2 * d * R → x < 2 * d → x = d ∨ 2 * x ≤ d) (he : a (3 ^ k * (2 * d * R)) = 1) :
  Odd d ∧ 2 * (3 ^ (k + 1) * (2 * d)) < R ∧ 2 * R < 5 * (3 ^ (k + 1) * (2 * d))
```

- `A268298.central_even_four` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_even_four {d R k : ℕ} (h3 : ¬3 ∣ 4 * d * R) (hd : 0 < d) (hl : 3 ^ (k + 1) * (4 * d) < R)
  (hadj : ∀ (x : ℕ), x ∣ 4 * d * R → x < R → x ≤ 4 * d) (he : a (3 ^ k * (4 * d * R)) = 1) :
  ∃ y, y ∣ 4 * d * R ∧ Odd y ∧ d < y ∧ y < 4 * d
```

### [`EvenBound.lean`](lean/EvenBound.lean)

**verified (not standalone, imports `NearPower.lean`).**

- `A268298.even_first_excluded` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_first_excluded {p k s : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hs : 2 ≤ s)
  (hv : 3 ^ (k + 1) = 1 + p ^ s * (p - 1)) : a (3 ^ k * p ^ (2 * s)) ≠ 1
```

- `A268298.even_bound` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_bound {p k s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 2 ≤ s) (ha : a (3 ^ k * p ^ (2 * s)) = 1) :
  1 + p ^ s * (2 * p - 1) ≤ 3 ^ (k + 1)
```

### [`EvenCenter.lean`](lean/EvenCenter.lean)

**verified (not standalone, imports `MiddleSize.lean`).**

- `A268298.swapped_sign_parity` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.swapped_sign_parity {x y u v : ℕ} (hy : 1 < y) (hv : 1 < v) (hx : y + 1 < x) (hu : v + 1 < u)
  (h : G y x * G v u < 0) : ¬(Even y ↔ Even v)
```

- `A268298.central_upper` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_upper {p q k : ℕ} (h3 : ¬3 ∣ p * q) (hp : 0 < p) (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p)
  (hq : 5 * (3 ^ (k + 1) * p) ≤ 2 * q) (he : a (3 ^ k * (p * q)) = 1) :
  ∃ y, y ∣ p * q ∧ y < p ∧ p < 2 * y ∧ ¬(Even y ↔ Even p)
```

### [`EvenInterior.lean`](lean/EvenInterior.lean)

**verified (not standalone, imports `TopBlock.lean`).**

- `A268298.third_choose_zero` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.third_choose_zero {p t : ℕ} (hp : Nat.Prime p) (ht : p ^ 2 < t) (hd : p ^ 3 ∣ t - 1) :
  ↑p ∣ ↑((t * p).choose (p ^ 3))
```

- `A268298.even_inner_seed` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_inner_seed {p t : ℕ} (hp : Nat.Prime p) (ho : Odd p) (ht : p ^ 2 < t) (hd : p ^ 3 ∣ t - 1) :
  inner p 2 t 1 ≡ ↑p ^ 2 * (1 + ↑p) [ZMOD ↑p ^ 4]
```

- `A268298.even_inner_digit` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_inner_digit {p t s : ℕ} (hp : Nat.Prime p) (ho : Odd p) (ht : p ^ 2 < t) (hd : p ^ 3 ∣ t - 1)
  (hs : 2 ≤ s) : inner p (2 * s - 2) t 1 ≡ ↑p ^ s * (1 + ↑p) [ZMOD ↑p ^ (s + 2)]
```

### [`EvenOpp.lean`](lean/EvenOpp.lean)

**verified (not standalone, imports `TwoThree.lean`).**

- `A268298.even_opposing` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_opposing {p d k : ℕ} (hd : 2 ≤ d) (hu : 3 ^ (k + 1) * (2 * d) < p) (h3 : ¬3 ∣ 2 * d * p)
  (he : a (3 ^ k * (2 * d * p)) = 1) :
  ∃ x y, x * y = 2 * d * p ∧ 2 * d < x ∧ d < 2 * y ∧ G (3 ^ (k + 1) * y) x * G (3 ^ (k + 1) * d) (2 * p) < 0
```

- `A268298.even_only_opponent` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_only_opponent {p d x y : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (h3 : ¬3 ∣ 2 * d * p) (hxy : x * y = 2 * d * p)
  (hx : 2 * d < x) (hy : d < 2 * y) : x = p ∧ y = 2 * d ∨ x = 2 * p ∧ y = d
```

- `A268298.even_four_general` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_four_general {p L k : ℕ} (hp : Odd p) (hL : 0 < L) (h4 : 4 ∣ L) (h3 : ¬3 ∣ L * p)
  (hu : 3 ^ (k + 1) * L < p)
  (hadj : ∀ (x y : ℕ), x * y = L * p → L < x → L < 4 * y → x = p ∧ y = L ∨ x = 2 * p ∧ 2 * y = L) :
  a (3 ^ k * (L * p)) ≠ 1
```

- `A268298.large_even_four` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_even_four {p L k : ℕ} (hp : Nat.Prime p) (hL : 0 < L) (h4 : 4 ∣ L) (h3 : ¬3 ∣ L * p)
  (hu : 3 ^ (k + 1) * L < p) : a (3 ^ k * (L * p)) ≠ 1
```

### [`EvenRel.lean`](lean/EvenRel.lean)

**verified (not standalone, imports `RelRow.lean`).**

- `A268298.even_rel_endpoint` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_rel_endpoint {p t s v j : ℕ} (hp : Nat.Prime p) (ht : 1 < t) (hv : t = 1 + p ^ s * v) (hj : j ≤ 2 * s)
  (hu : t ≤ p ^ (2 * s - j) + 1) : F (p ^ (2 * s)) t * ↑v ≡ -↑p ^ s [ZMOD ↑p ^ (s + j + 1)]
```

### [`EvenRelNext.lean`](lean/EvenRelNext.lean)

**verified (not standalone, imports `EvenRel.lean`).**

- `A268298.even_rel_digit` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_rel_digit {p k s v j : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp2 : p ≠ 2) (hs : 1 ≤ s)
  (hv : 3 ^ (k + 1) = 1 + p ^ s * v) (hj : j ≤ 2 * s) (hu : 3 ^ (k + 1) ≤ p ^ (2 * s - j) + 1)
  (hi : inner p (2 * s - 2) (3 ^ (k + 1)) 1 * (1 - ↑p) ≡ ↑p ^ s [ZMOD ↑p ^ (s + j + 1)])
  (he : a (3 ^ k * p ^ (2 * s)) = 1) : v + 1 ≡ p [MOD p ^ (j + 1)]
```

### [`EvenStrong.lean`](lean/EvenStrong.lean)

**verified (not standalone, imports `CentralUniversal.lean`).**

- `A268298.central_small_odd` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_small_odd {p q y : ℕ} (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p) (h : 2 * p < q) (hy : y ∣ p * q)
  (ho : Odd y) (hyp : y ≤ p) (n : ℕ) (hd : 2 ^ n ∣ p * q) : 2 ^ n * y ≤ p
```

- `A268298.central_opponent_sign` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_opponent_sign {p q x y t n : ℕ} (hadj : ∀ (z : ℕ), z ∣ p * q → z < q → z ≤ p) (h : 2 * p < q)
  (ht : t * p < 4 * q) (hd : 2 ^ n ∣ p * q) (hxy : x * y = p * q) (hx : p < x) (hy : p < 2 ^ n * y) (ht0 : 0 < t) :
  0 ≤ G (t * y) x
```

- `A268298.central_stride` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_stride {p q k n c u : ℕ} (h3 : ¬3 ∣ p * q) (hp : 0 < p) (hadj : ∀ (z : ℕ), z ∣ p * q → z < q → z ≤ p)
  (hd : 2 ^ n ∣ p * q) (hc : 2 ^ n = 2 * c) (hu : p = c * u) (h : 2 * p < q) (ht : 3 ^ (k + 1) * p < 4 * q)
  (ht' : 2 * c ≤ 3 ^ (k + 1)) (hl : 5 * (3 ^ (k + 1) * u) ≤ 2 * (c * q)) (he : a (3 ^ k * (p * q)) = 1) : False
```

- `A268298.central_four_tight` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_four_tight {p q k : ℕ} (h3 : ¬3 ∣ p * q) (hp : 0 < p) (hk : 1 ≤ k)
  (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p) (h4 : 4 ∣ p * q) (he : a (3 ^ k * (p * q)) = 1) :
  8 * q < 5 * (3 ^ (k + 1) * p)
```

- `A268298.central_eight_tight` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_eight_tight {p q k : ℕ} (h3 : ¬3 ∣ p * q) (hp : 0 < p) (hk : 1 ≤ k)
  (hadj : ∀ (x : ℕ), x ∣ p * q → x < q → x ≤ p) (h8 : 8 ∣ p * q) (he : a (3 ^ k * (p * q)) = 1) :
  4 * q < 3 ^ (k + 1) * p
```

### [`EvenTop.lean`](lean/EvenTop.lean)

**verified (not standalone, imports `EvenInterior.lean`).**

- `A268298.even_top_congr` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_top_congr {p k s w : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp2 : p ≠ 2) (hs : 3 ≤ s)
  (ht : p ^ 2 < 3 ^ (k + 1)) (hw : p ^ s * w + 3 ^ (k + 1) = p ^ (2 * s) + 1) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  F (p ^ (2 * s) - 1) (p ^ s * w) ≡ ↑w * (1 + ↑p) [ZMOD ↑p ^ 2]
```

- `A268298.even_top_window` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_top_window {p k s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 3 ≤ s)
  (ht : 2 * p ^ (2 * s) < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  ∃ w,
    p ^ s * w + 3 ^ (k + 1) = p ^ (2 * s) + 1 ∧
      2 * p ^ (s - 1) < w ∧ 2 * w < 5 * p ^ (s - 1) ∧ 2 * (↑w * (1 + ↑p)) ≡ 2 - 3 * ↑p [ZMOD ↑p ^ 2]
```

### [`ExactShift.lean`](lean/ExactShift.lean)

**verified (not standalone, imports `ExactTwo.lean`).**

- `A268298.exactTwo_mul` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_mul {s t : ℕ} {x y : ℤ} (hx : exactTwo x s) (hy : exactTwo y t) : exactTwo (x * y) (s + t)
```

- `A268298.exactTwo_div` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_div {s t : ℕ} {x y : ℤ} (hx : exactTwo x s) (hxy : exactTwo (x * y) (s + t)) : exactTwo y t
```

- `A268298.exactTwo_rel` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_rel {s : ℕ} {x y : ℤ} (hr : RelUnit 2 1 x y) (hy : exactTwo y s) : exactTwo x s
```

- `A268298.exactTwo_pow` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_pow (s : ℕ) : exactTwo (2 ^ s) s
```

- `A268298.exactTwo_unit` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_unit {x : ℤ} (hx : ¬2 ∣ x) : exactTwo x 0
```

- `A268298.exactTwo_scale` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_scale {x : ℤ} {s t : ℕ} (he : exactTwo x s) (i : ℕ) (h : s + i = t) : exactTwo (2 ^ i * x) t
```

- `A268298.exactTwo_bump` · line 33 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.exactTwo_bump {x y : ℤ} {s : ℕ} (hx : exactTwo x s) (hy : 2 ^ (s + 1) ∣ x + y) : exactTwo y s
```

### [`ExactTwo.lean`](lean/ExactTwo.lean)

**verified (not standalone, imports `RelDual.lean`).**

- `A268298.exactTwo.modEq` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo.modEq {x : ℤ} {s : ℕ} (h : exactTwo x s) : x ≡ 2 ^ s [ZMOD 2 ^ (s + 1)]
```

- `A268298.exactTwo_iff` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.exactTwo_iff {x : ℤ} {s : ℕ} : exactTwo x s ↔ RelUnit 2 1 x (2 ^ s)
```

- `A268298.exactTwo_move` · line 33 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.exactTwo_move {x y : ℤ} {s : ℕ} (h : exactTwo x s) (hm : x ≡ y [ZMOD 2 ^ (s + 1)]) : exactTwo y s
```

- `A268298.exactTwo_neg` · line 38 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.exactTwo_neg {x : ℤ} {s : ℕ} : exactTwo (-x) s ↔ exactTwo x s
```

### [`Examples.lean`](lean/Examples.lean)

**verified (not standalone, imports `Second.lean`).**

- `A268298.sum_four_primes` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.sum_four_primes {x y z : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y) (hz : Nat.Prime z) (ha : Nat.Coprime 4 x)
  (hb : (4 * x).Coprime y) (hc : (4 * x * y).Coprime z) (H : ℕ → ℕ → ℤ) :
  ∑ w ∈ (4 * x * y * z).divisorsAntidiagonal, H w.1 w.2 =
    ∑ a ∈ range 3,
      ∑ b ∈ range 2,
        ∑ c ∈ range 2,
          ∑ d ∈ range 2, H (2 ^ a * x ^ b * y ^ c * z ^ d) (2 ^ (2 - a) * x ^ (1 - b) * y ^ (1 - c) * z ^ (1 - d))
```

- `A268298.first_residue` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.first_residue : combined 281 3 (4 * 5 * 7 * 67) ≡ 9273 [ZMOD 281 ^ 2]
```

- `A268298.second_residue` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.second_residue : combined 67 9 (4 * 7 * 29 * 31) ≡ 1005 [ZMOD 67 ^ 2]
```

- `A268298.first_example` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.first_example : a 2635780 - 1 ≡ 9273 [ZMOD 281 ^ 2]
```

- `A268298.second_example` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.second_example : a 5059572 - 1 ≡ 1005 [ZMOD 67 ^ 2]
```

### [`Extra.lean`](lean/Extra.lean)

**verified (not standalone, imports `Checked.lean`).**

- `A268298.two_primes` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.two_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (h : p < q) :
  a (p * q) - 1 = B (3 * q) p + B (3 * p) q + B 3 (p * q)
```

- `A268298.fifth_large` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_large {q : ℕ} (hq : 11 ≤ q) : 2 * q * (q + 1) < q.choose 5
```

- `A268298.double_prime` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_prime {q : ℕ} (hq : Nat.Prime q) (h : 5 ≤ q) : a (2 * q) ≠ 1
```

- `A268298.semiprime` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.semiprime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (h : p < q) :
  a (p * q) ≠ 1
```

- `A268298.double_carry` · line 104 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.double_carry {t q w : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) (hw : q / 5 < w)
  (hc : q % w < q / 10 % w) : 2 * q % w < (t - 1) % w ∧ q % w < (2 * t - 1) % w
```

- `A268298.double_dvd` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_dvd {q n k : ℕ} (hk : k ≤ n) (hn : n ≤ 2 * q)
  (hc : ∀ (w : ℕ), q / 5 < w → q % w < q / 10 % w → n % w < k % w) : q.choose (q / 10) ∣ (q / 5).lcmUpto * n.choose k
```

- `A268298.ten_gap` · line 140 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.ten_gap (h : ℕ) (hh : 100 ≤ h) : 4 ^ (2 * h + 1) * (10 * (h + 1)) ^ 3 < 25 ^ h
```

- `A268298.double_window` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_window {t q : ℕ} (ht : 729 ≤ t) (hl : 9 * t ≤ 2 * q) (hu : 5 * q ≤ 24 * t) : V t q ≠ U t q + t * q
```

- `A268298.UV_step` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_step {t q : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) :
  (U t (q + 1) + t * (q + 1)) * V t q ≤ (U t q + t * q) * V t (q + 1)
```

- `A268298.UV_mono` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_mono {t q r : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) (hr : q ≤ r) :
  (U t r + t * r) * V t q ≤ (U t q + t * q) * V t r
```

- `A268298.UV_cross` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_cross {t q : ℕ} (ht : 3 ≤ t) (hq : 2 * t ≤ q) (he : V t q = U t q + t * q) {r : ℕ} (hr : 2 * t ≤ r) :
  (V t r < U t r + t * r → r < q) ∧ (U t r + t * r < V t r → q < r)
```

- `A268298.UV_small` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_small {k q : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) (hq : 2 * 3 ^ (k + 1) ≤ q) :
  V (3 ^ (k + 1)) q ≠ U (3 ^ (k + 1)) q + 3 ^ (k + 1) * q
```

- `A268298.UV_lower` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_lower {t q : ℕ} (ht : 729 ≤ t) (hl : 9 * t < 2 * q + 2) (hu : 2 * q ≤ 9 * t) : V t q < U t q + t * q
```

- `A268298.UV_upper` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_upper {t q : ℕ} (ht : 729 ≤ t) (hl : 24 * t ≤ 5 * q) (hu : 5 * q < 24 * t + 5) : U t q + t * q < V t q
```

- `A268298.UV_neq` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.UV_neq {k q : ℕ} (hk : 1 ≤ k) (hq : 2 * 3 ^ (k + 1) ≤ q) :
  V (3 ^ (k + 1)) q ≠ U (3 ^ (k + 1)) q + 3 ^ (k + 1) * q
```

- `A268298.high_three` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_three {q k : ℕ} (hq : 1 < q) (hc : ¬3 ∣ q) (h : 2 * q < 3 ^ (k + 1)) :
  F (2 * 3 ^ (k + 1)) q + F (3 ^ (k + 1)) (2 * q) ≠ 3 ^ (k + 1) * ↑q
```

- `A268298.middle_gap` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.middle_gap {x y : ℕ} (hx : 5 ≤ x) (hy : x < y) (hu : y ≤ 2 * x + 1) :
  (2 * x).choose (y - 1) + 2 * (x * y) < U x y
```

- `A268298.double_formula` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_formula {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (k : ℕ) :
  a (3 ^ k * (2 * q)) - 1 = B (2 * 3 ^ (k + 1)) q + B (3 ^ (k + 1)) (2 * q) - 3 ^ (k + 1) * ↑q
```

- `A268298.double_absurd` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_absurd {q k : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hk : 1 ≤ k) : a (3 ^ k * (2 * q)) ≠ 1
```

- `A268298.cofactor_twice_prime` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_twice_prime {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (k : ℕ) : a (3 ^ k * (2 * q)) ≠ 1
```

### [`FCBox.lean`](lean/FCBox.lean)

**verified (not standalone, imports `FCMain.lean`).**

- `A268298.fc_box_card` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_box_card (U C : ℕ) : ↑(#(fcBox U C)) ≤ 3 * (18 * ↑C) ^ 2 * ↑(#U.divisors)
```

- `A268298.fc_encode` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_encode {U p C a b c j : ℕ} (hu : 0 < U) (hp : 0 < p) (hd : p ∣ j) (he : U * p = a * b * c * j)
  (hs : c * j ≤ 18 * C * p) : (a, b, c) ∈ fcBox U C ∧ (c, a, b) ∈ fcBox U C ∧ (a, c, b) ∈ fcBox U C
```

### [`FCDyadic.lean`](lean/FCDyadic.lean)

**verified (not standalone, imports `FCSharp.lean`).**

- `A268298.fc_div_dyadic` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_div_dyadic (r : ℕ) : #(3 * 2 ^ r).divisors = 2 * (r + 1)
```

- `A268298.fc_log_dyadic` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_log_dyadic (r : ℕ) : fcLog (3 * 2 ^ r) ≤ 160 * (↑r + 1)
```

- `A268298.dy_prime_count` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dy_prime_count :
  ∃ A,
    0 < A ∧
      ∀ (r : ℕ) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ OMA.S_oeis_a268298.a (p * 2 ^ r) = 1) → ↑(#S) ≤ A * (↑r + 1) ^ 2
```

### [`FCEncode.lean`](lean/FCEncode.lean)

**verified (not standalone, imports `FCBox.lean`).**

- `A268298.fc_box_extract` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_box_extract {U p C N g h x y : ℕ} {L : ℝ} (hu : 0 < U) (hp : Nat.Prime p) (hc : U ≤ C * p)
  (he : U * p = g * y * (h * x)) (e : EntPair N L g h x y) : ∃ z ∈ fcBox U C, fcKey U C N L z p
```

- `A268298.fc_box_close` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_box_close {p U i j C : ℕ} (hp : Nat.Prime p) (hu : 0 < U) (hc : U ≤ C * p) (hm : magClose (U * p) i j) :
  ∃ z ∈ fcBox U C, fcKey U C (18 * U ^ 2) (fcLog U) z p
```

### [`FCExtract.lean`](lean/FCExtract.lean)

**verified (not standalone, imports `FCKey.lean`).**

- `A268298.fc_triple` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_triple {U p a b c j : ℕ} (hu : 0 < U) (hp : 0 < p) (hd : p ∣ j) (he : U * p = a * b * c * j) :
  (a, b, c) ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors
```

- `A268298.fc_extract` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_extract {U p C N g h x y : ℕ} {L : ℝ} (hu : 0 < U) (hp : Nat.Prime p) (hc : U ≤ C * p)
  (he : U * p = g * y * (h * x)) (e : EntPair N L g h x y) :
  ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors, fcKey U C N L z p
```

### [`FCFiber.lean`](lean/FCFiber.lean)

**verified (not standalone, imports `FCWidth.lean`).**

- `A268298.fc_x_card` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_x_card {C N g h y : ℕ} {R L : ℝ} {T : Finset ℕ} (hr : fixedScale C R) (hl : 1 ≤ L)
  (ht : ∀ i ∈ T, EntPair N L g h i y ∧ g ≤ C ∧ y ≤ C * i) : ↑(#T) ≤ fcCost R * L + 2
```

### [`FCFiberY.lean`](lean/FCFiberY.lean)

**verified (not standalone, imports `FCFiber.lean`).**

- `A268298.fc_y_card` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_y_card {C N g h x : ℕ} {R L : ℝ} {T : Finset ℕ} (hr : fixedScale C R) (hl : 1 ≤ L)
  (ht : ∀ i ∈ T, EntPair N L g h x i ∧ g ≤ C) : ↑(#T) ≤ fcCost R * L + 2
```

- `A268298.fc_card_image` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_card_image {S : Finset ℕ} {U : ℕ} (hu : 0 < U) (p : ℕ → Prop) (f : ℕ → ℕ) (a : ℝ)
  (hc : ∀ n ∈ S, ∃ i, p i ∧ U * n = f i) (hb : ∀ (T : Finset ℕ), (∀ i ∈ T, p i) → ↑(#T) ≤ a) : ↑(#S) ≤ a
```

### [`FCGap.lean`](lean/FCGap.lean)

**verified (not standalone, imports `FCScale.lean`).**

- `A268298.fc_gap` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_gap {C N g h x y : ℕ} {R L : ℝ} (hr : fixedScale C R) (hl : 1 ≤ L) (e : EntPair N L g h x y) (hgc : g ≤ C) :
  ↑g * (↑y - ↑x) ≤ L * R ^ 4 ∨ ↑x ≤ R ^ 2 * (↑y - ↑x)
```

- `A268298.fc_g_size` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_g_size {N a b h x y : ℕ} {L : ℝ} (e : EntPair N L a h x y) (e' : EntPair N L b h x y) (hab : a ≤ b) :
  ↑b ≤ ↑a + 72 * L
```

### [`FCKey.lean`](lean/FCKey.lean)

**verified (not standalone, imports `FCFiberY.lean`).**

- `A268298.fc_row_card` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_row_card {C N a b c : ℕ} {R L : ℝ} {T : Finset ℕ} (hr : fixedScale C R) (hl : 1 ≤ L)
  (ht : ∀ j ∈ T, fcRow C N L a b c j) : ↑(#T) ≤ 4 * (fcCost R * L + 2)
```

- `A268298.fc_key_card` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_key_card {U C N : ℕ} {R L : ℝ} {S : Finset ℕ} (hu : 0 < U) (hr : fixedScale C R) (hl : 1 ≤ L)
  (hc : ∀ p ∈ S, ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors, fcKey U C N L z p) :
  ↑(#S) ≤ ↑(#U.divisors) ^ 3 * (4 * (fcCost R * L + 2))
```

### [`FCLarge.lean`](lean/FCLarge.lean)

**verified (not standalone, imports `FCSlice.lean`).**

- `A268298.fc_log_le` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_log_le {U T : ℕ} (hu : 0 < U) (ht : U ≤ T) : fcLog U ≤ 150 * (1 + Real.log ↑T)
```

- `A268298.fc_large_count` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_large_count {C T : ℕ} {R : ℝ} {S : Finset ℕ} (hr : fixedScale C R) (ht : 0 < T)
  (hc : ∀ n ∈ S, ∃ U ∈ Icc 1 T, fcMatch U C n) :
  ↑(#S) ≤ 3 * (18 * ↑C) ^ 2 * (4 * (150 * fcCost R + 2)) * ↑T * (1 + Real.log ↑T) ^ 2
```

### [`FCLevel.lean`](lean/FCLevel.lean)

**verified (not standalone, imports `FCLarge.lean`).**

- `A268298.large_prime_level` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_prime_level {C : ℕ} (hC : 0 < C) :
  ∃ A,
    0 < A ∧
      ∀ (T : ℕ),
        0 < T →
          ∀ (S : Finset ℕ),
            (∀ n ∈ S,
                0 < n ∧
                  OMA.S_oeis_a268298.a n = 1 ∧
                    3 * C * n ≤ T ^ 2 ∧ ∃ p, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ n ∧ 3 * n ≤ C * p ^ 2) →
              ↑(#S) ≤ A * ↑T * (1 + Real.log ↑T) ^ 2
```

### [`FCMain.lean`](lean/FCMain.lean)

**verified (not standalone, imports `FCUpper.lean`).**

- `A268298.fc_sequence_close` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_sequence_close {k M p : ℕ} (hm : ¬3 ∣ M) (hp : Nat.Prime p) (hp3 : p ≠ 3) (he : a (3 ^ k * (M * p)) = 1) :
  ∃ i j, magClose (3 ^ (k + 1) * M * p) i j
```

- `A268298.fc_uniform` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_uniform (C : ℕ) :
  ∃ A,
    0 < A ∧
      ∀ (k M : ℕ),
        ¬3 ∣ M →
          ∀ (S : Finset ℕ),
            (∀ p ∈ S, Nat.Prime p ∧ 3 ^ (k + 1) * M ≤ C * p ∧ OMA.S_oeis_a268298.a (3 ^ k * (M * p)) = 1) →
              have U := 3 ^ (k + 1) * M;
              ↑(#S) ≤ 1 + A * ↑(#U.divisors) ^ 3 * fcLog U
```

### [`FCProbe.lean`](lean/unverified/FCProbe.lean)

**unverified (not standalone, imports `LocalLevel.lean`) — fails.**

First error

> Unknown constant `Nat.Coprime.sub_self_left`

No named theorems or lemmas found.

### [`FCRat.lean`](lean/FCRat.lean)

**verified (not standalone, imports `LocalLevel.lean`).**

- `A268298.slope_rat_cop` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.slope_rat_cop {g h : ℕ} (hg : 0 < g) (hh : g < h) (hc : g.Coprime h) : bellSlope (↑h / ↑g) ≠ 0
```

- `A268298.slope_rat` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.slope_rat {g h : ℕ} (hg : 0 < g) (hh : g < h) : bellSlope (↑h / ↑g) ≠ 0
```

### [`FCScale.lean`](lean/FCScale.lean)

**verified (not standalone, imports `FCRat.lean`).**

- `A268298.bounded_pair` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bounded_pair (s t : ℕ) (f : ℕ → ℕ → ℝ) : ∃ B, ∀ (i j : ℕ), i ≤ s → j ≤ t → f i j ≤ B
```

- `A268298.fixed_scale_exists` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fixed_scale_exists (C : ℕ) : ∃ R, fixedScale C R
```

- `A268298.ent_scale_gh` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_scale_gh {g h x y t : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y) (hl : g * y < h * x) (ht : 0 < t) :
  entDiff (t * g) (t * h) x y = t * entDiff g h x y
```

### [`FCSemi.lean`](lean/FCSemi.lean)

**verified (not standalone, imports `FCTop.lean`).**

- `A268298.semiprime_level` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.semiprime_level :
  ∃ A,
    0 < A ∧
      ∀ (T : ℕ),
        0 < T →
          ∀ (S : Finset ℕ),
            (∀ n ∈ S,
                3 * n ≤ T ^ 2 ∧
                  OMA.S_oeis_a268298.a n = 1 ∧
                    ∃ k p q, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ ¬3 ∣ p * q ∧ n = 3 ^ k * (p * q)) →
              ↑(#S) ≤ 2 * ↑T + 1 + A * ↑T * (1 + Real.log (32 * ↑T)) ^ 2
```

### [`FCSharp.lean`](lean/FCSharp.lean)

**verified (not standalone, imports `FCEncode.lean`).**

- `A268298.fc_key_sharp` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_key_sharp {U C N : ℕ} {R L : ℝ} {S : Finset ℕ} (hu : 0 < U) (hr : fixedScale C R) (hl : 1 ≤ L)
  (hc : ∀ p ∈ S, ∃ z ∈ fcBox U C, fcKey U C N L z p) :
  ↑(#S) ≤ 3 * (18 * ↑C) ^ 2 * ↑(#U.divisors) * (4 * (fcCost R * L + 2))
```

- `A268298.fc_sharp` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_sharp {C : ℕ} (hC : 0 < C) :
  ∃ A,
    0 < A ∧
      ∀ (k M : ℕ),
        ¬3 ∣ M →
          ∀ (S : Finset ℕ),
            (∀ p ∈ S, Nat.Prime p ∧ 3 ^ (k + 1) * M ≤ C * p ∧ OMA.S_oeis_a268298.a (3 ^ k * (M * p)) = 1) →
              have U := 3 ^ (k + 1) * M;
              ↑(#S) ≤ 1 + A * ↑(#U.divisors) * fcLog U
```

### [`FCSlice.lean`](lean/FCSlice.lean)

**verified (not standalone, imports `FCSum.lean`).**

- `A268298.fc_sequence_prime` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_sequence_prime {U n p : ℕ} (hu : 0 < U) (hp : Nat.Prime p) (hp3 : p ≠ 3) (hf : 3 * n = U * p)
  (he : a n = 1) : ∃ i j, magClose (U * p) i j
```

- `A268298.fc_slice` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_slice {U C : ℕ} {R : ℝ} {S : Finset ℕ} (hu : 0 < U) (hr : fixedScale C R) (ht : ∀ n ∈ S, fcMatch U C n) :
  ↑(#S) ≤ 3 * (18 * ↑C) ^ 2 * ↑(#U.divisors) * (4 * (fcCost R * fcLog U + 2))
```

### [`FCSum.lean`](lean/FCSum.lean)

**verified (not standalone, imports `FCDyadic.lean`).**

- `A268298.fc_multiple` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_multiple (T d : ℕ) (hd : 0 < d) : ↑(#({n ∈ Icc 1 T | d ∣ n})) ≤ ↑T / ↑d
```

- `A268298.fc_div_sum` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_div_sum (T : ℕ) : ∑ n ∈ Icc 1 T, ↑(#n.divisors) ≤ ↑T * (1 + Real.log ↑T)
```

### [`FCTop.lean`](lean/FCTop.lean)

**verified (not standalone, imports `FCLevel.lean`).**

- `A268298.fc_top_unique` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.fc_top_unique {M i j : ℕ} (hi : 2 * M < 3 * 3 ^ (i + 1)) (hj : 3 ^ (j + 1) < M) : j ≤ i
```

- `A268298.fc_top_card` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_top_card {T : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, fcTop T n) : ↑(#S) ≤ 2 * ↑T + 1
```

- `A268298.fc_top_or_large` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_top_or_large {T p q k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q) (h3 : ¬3 ∣ p * q)
  (he : a (3 ^ k * (p * q)) = 1) (hu : 3 * (3 ^ k * (p * q)) ≤ T ^ 2) :
  fcTop T (3 ^ k * (p * q)) ∨ 3 * (3 ^ k * (p * q)) ≤ 1024 * q ^ 2
```

### [`FCUpper.lean`](lean/FCUpper.lean)

**verified (not standalone, imports `FCExtract.lean`).**

- `A268298.fc_upper` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_upper {p U i j : ℕ} (hp : Nat.Prime p) (hm : magClose (U * p) i j) : p ≤ 18 * U
```

- `A268298.fc_log_pos` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_log_pos {U : ℕ} (hu : 0 < U) : 1 ≤ fcLog U
```

- `A268298.fc_of_close` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_of_close {p U i j C : ℕ} (hp : Nat.Prime p) (hu : 0 < U) (hc : U ≤ C * p) (hm : magClose (U * p) i j) :
  ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors, fcKey U C (18 * U ^ 2) (fcLog U) z p
```

### [`FCWidth.lean`](lean/FCWidth.lean)

**verified (not standalone, imports `FCGap.lean`).**

- `A268298.fc_ent_y` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_ent_y {g h x u y L B R : ℝ} (hg : 0 < g) (hx : 0 < x) (hu : x < u) (huy : u ≤ y) (hy : g * y < h * x)
  (hy' : y ≤ R * u) (h1 : |entDiff g h x u| ≤ L) (h2 : |entDiff g h x y| ≤ L) (hu' : u ^ 2 ≤ B * (u - x) ^ 2) :
  g * (y - u) ≤ 12 * R ^ 2 * L * B
```

- `A268298.fc_ent_x` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_ent_x {g h x v y L B R : ℝ} (hg : 0 < g) (hx : 0 < x) (hu : v < y) (hxv : x ≤ v) (hy : g * y < h * x)
  (hy' : y ≤ R * x) (h1 : |entDiff g h x y| ≤ L) (h2 : |entDiff g h v y| ≤ L) (hu' : y ^ 2 ≤ B * (y - v) ^ 2) :
  g * (v - x) ≤ 12 * R ^ 2 * L * B
```

- `A268298.fc_cost_base` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_cost_base {R : ℝ} (hr : 2 ≤ R) : 72 ≤ fcCost R
```

- `A268298.fc_far_sq` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fc_far_sq {x y R : ℝ} (hr : 2 ≤ R) (hx : 0 < x) (hy : x ≤ R ^ 2 * (y - x)) :
  y ^ 2 ≤ (R ^ 2 + 1) ^ 2 * (y - x) ^ 2
```

### [`FactorEst.lean`](lean/FactorEst.lean)

**verified (not standalone, imports `OddGap.lean`).**

- `A268298.fac_pair` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fac_pair (k : ℕ) : 2 ^ k * k.factorial ≤ (k + 1) ^ k
```

- `A268298.fac_exp` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fac_exp (k : ℕ) : (25 * k) ^ k ≤ 68 ^ k * k.factorial
```

- `A268298.bin_lower_nat` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bin_lower_nat {n k a b : ℕ} (h : (k + 1) * a ≤ 2 * b * (n + 1 - k)) : a ^ k ≤ b ^ k * n.choose k
```

- `A268298.bin_upper_nat` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bin_upper_nat {n k a b : ℕ} (hk : 0 < k) (h : 68 * n * b ≤ 25 * k * a) : b ^ k * n.choose k ≤ a ^ k
```

### [`FastLucas.lean`](lean/FastLucas.lean)

**verified (not standalone, imports `FiveResidue.lean`).**

- `A268298.lucasC_mod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucasC_mod {l : ℕ} (hl : Nat.Prime l) (fuel n i : ℕ) : ↑(n.choose i) ≡ ↑(lucasC l fuel n i) [ZMOD ↑l]
```

- `A268298.lucasF_mod` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucasF_mod {l : ℕ} (hl : Nat.Prime l) (d e : ℕ) : F d e ≡ lucasF l d e [ZMOD ↑l]
```

- `A268298.lucasG_mod` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucasG_mod {l : ℕ} (hl : Nat.Prime l) (d e : ℕ) : G d e ≡ lucasG l d e [ZMOD ↑l]
```

- `A268298.lucasPure_zero` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucasPure_zero {p k r l : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp2 : p ≠ 2) (hl : Nat.Prime l)
  (he : a (3 ^ k * p ^ (r + 2)) = 1) : lucasPure l p r (3 ^ (k + 1)) % ↑l = 0
```

- `A268298.fifth_checks` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_checks :
  lucasPure 31 7 3 (3 ^ 6) % 31 ≠ 0 ∧
    lucasPure 31 7 3 (3 ^ 7) % 31 ≠ 0 ∧ lucasPure 31 11 3 (3 ^ 9) % 31 ≠ 0 ∧ lucasPure 31 109 3 (3 ^ 13) % 31 ≠ 0
```

### [`FastW11421.lean`](lean/FastW11421.lean)

**verified (not standalone, imports `FastW153.lean`).**

- `A268298.brief_factor_11421` · line 9 · verified · axioms none

```lean
A268298.brief_factor_11421 : checkWeights briefW11421 5710 = true
```

- `A268298.brief_test_11421` · line 14 · verified · axioms `propext`

```lean
A268298.brief_test_11421 : 3 ^ (7 + 1) ∣ sumWeights briefW11421 5710 + 2 * (briefW11421 / 11421) * 217
```

- `A268298.brief_residue_11421` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_residue_11421 {p r k w : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w)
  (hr : r = 3 ^ w * 11421) (hr' : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 217 [MOD 729]
```

### [`FastW153.lean`](lean/FastW153.lean)

**verified (not standalone, imports `BriefFactors.lean`).**

- `A268298.brief_factor_153` · line 9 · verified · axioms none

```lean
A268298.brief_factor_153 : checkWeights briefW153 76 = true
```

- `A268298.brief_test_153` · line 14 · verified · axioms `propext`

```lean
A268298.brief_test_153 : 3 ^ (3 + 1) ∣ sumWeights briefW153 76 + 2 * (briefW153 / 153) * 22
```

- `A268298.brief_residue_153` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_residue_153 {p r k w : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w)
  (hr : r = 3 ^ w * 153) (hr' : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 22 [MOD 27]
```

### [`FastW32319.lean`](lean/FastW32319.lean)

**verified (not standalone, imports `FastW11421.lean`).**

- `A268298.brief_factor_32319` · line 9 · verified · axioms none

```lean
A268298.brief_factor_32319 : checkWeights briefW32319 16159 = true
```

- `A268298.brief_test_32319` · line 14 · verified · axioms `propext`

```lean
A268298.brief_test_32319 : 3 ^ (8 + 1) ∣ sumWeights briefW32319 16159 + 2 * (briefW32319 / 32319) * 163
```

- `A268298.brief_residue_32319` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.brief_residue_32319 {p r k w : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w)
  (hr : r = 3 ^ w * 32319) (hr' : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (p ^ r + 1).choose (3 ^ (k + 1)) ≡ 163 [MOD 729]
```

### [`FifthSmall.lean`](lean/FifthSmall.lean)

**verified (not standalone, imports `FastLucas.lean`).**

- `A268298.small_fifth_test` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_fifth_test (i : Fin 256) :
  Nat.Prime ↑i →
    5 ≤ ↑i →
      ∀ (j : Fin 26),
        have p := ↑i;
        have t := 3 ^ ↑j;
        2 * p ^ 3 < 3 * t →
          3 * t ≤ 2 * p ^ 5 →
            (20 ≤ p → 2 * t < 3 * p ^ 3) →
              p ∣ t + t / p ∨ p ^ 2 ∣ t - 1 ∧ p ∣ (t - 1) / p ^ 2 * (t + t / p) + 1 →
                p = 7 ∧ ↑j = 6 ∨ p = 7 ∧ ↑j = 7 ∨ p = 11 ∧ ↑j = 9 ∨ p = 109 ∧ ↑j = 13
```

- `A268298.fifth_window` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_window {p k : ℕ} (hp : Nat.Prime p) (hp' : 20 ≤ p) (ht : 3 * 3 ^ (k + 1) ≤ 2 * p ^ 5)
  (he : a (3 ^ k * p ^ 5) = 1) : 2 * 3 ^ (k + 1) < 3 * p ^ 3
```

- `A268298.cofactor_fifth` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_fifth {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℕ) : a (3 ^ k * p ^ 5) ≠ 1
```

### [`Final.lean`](lean/Final.lean)

**verified (not standalone, imports `Checked.lean`).**

- `A268298.two_primes` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.two_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (h : p < q) :
  a (p * q) - 1 = B (3 * q) p + B (3 * p) q + B 3 (p * q)
```

- `A268298.fifth_large` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_large {q : ℕ} (hq : 11 ≤ q) : 2 * q * (q + 1) < q.choose 5
```

- `A268298.double_prime` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.double_prime {q : ℕ} (hq : Nat.Prime q) (h : 5 ≤ q) : a (2 * q) ≠ 1
```

- `A268298.semiprime` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.semiprime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (h : p < q) :
  a (p * q) ≠ 1
```

### [`FinishCube.lean`](lean/FinishCube.lean)

**verified (not standalone, imports `CubeIn.lean`).**

- `A268298.cube_eliminate` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_eliminate {p u v : ℤ} (hp : 0 < p) (hv : v + 2 * p + u = p ^ 2)
  (he : 2 * (2 * p + u) * (p ^ 2 * (1 + p * (v + 1)) + p ^ 2 * v) ≡ p ^ 2 * (2 - 3 * p) [ZMOD p ^ 4]) :
  p ^ 2 ∣ 2 * (u ^ 2 - u + 1) + p * (8 * u - 9)
```

- `A268298.cube_impossible` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cube_impossible {p u : ℤ} (hp : p ≡ 7 [ZMOD 9]) (hu : u ≡ 3 [ZMOD 9]) (hu0 : 0 < u) (hu' : 2 * u < p)
  (hd : p ^ 2 ∣ 2 * (u ^ 2 - u + 1) + p * (8 * u - 9)) : False
```

- `A268298.cofactor_cube` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_cube {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℕ) : a (3 ^ k * p ^ 3) ≠ 1
```

### [`FinishDyad.lean`](lean/FinishDyad.lean)

**verified (not standalone, imports `Dyad.lean`, `Extra.lean`).**

- `A268298.fastMag_eq` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fastMag_eq (P v : ℕ) : fastMag P v = mag P v
```

- `A268298.fastSum_eq` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fastSum_eq (P v r : ℕ) : fastSum P v r = subtotal P v r
```

- `A268298.dyad_finite` · line 31 · verified · axioms `propext`

```lean
A268298.dyad_finite (k : Fin 11) (r : Fin 17) : dyadTest ↑k ↑r = true
```

- `A268298.dyad_small` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_small {k r : ℕ} (hl : 3 ^ (k + 1) * 2 ^ (r + 1) < 524288) :
  subtotal (3 ^ (k + 1) * 2 ^ (r + 1)) (3 ^ (k + 1)) (r + 1) ≠
    subtotal (3 ^ (k + 1) * 2 ^ (r + 1)) 2 r + 2 * mag (3 ^ (k + 1) * 2 ^ (r + 1)) (3 ^ (k + 1))
```

- `A268298.dyad_high` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_high {t r : ℕ} (ht : 3 ≤ t) (h : 2 ^ r < 2 * t - 1) :
  subtotal (t * 2 ^ (r + 1)) t (r + 1) ≠ subtotal (t * 2 ^ (r + 1)) 2 r + 2 * mag (t * 2 ^ (r + 1)) t
```

- `A268298.dyad_middle` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_middle {t s : ℕ} (ht : 3 ≤ t) (h : 2 ^ s < t) (h' : t < 2 ^ (s + 1)) (hl : 524288 ≤ t * 2 ^ (s + 3)) :
  subtotal (t * 2 ^ (s + 3)) t (s + 3) ≠ subtotal (t * 2 ^ (s + 3)) 2 (s + 2) + 2 * mag (t * 2 ^ (s + 3)) t
```

- `A268298.dyad_neq` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_neq (k r : ℕ) :
  subtotal (3 ^ (k + 1) * 2 ^ (r + 1)) (3 ^ (k + 1)) (r + 1) ≠
    subtotal (3 ^ (k + 1) * 2 ^ (r + 1)) 2 r + 2 * mag (3 ^ (k + 1) * 2 ^ (r + 1)) (3 ^ (k + 1))
```

- `A268298.signed_even` · line 109 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.signed_even (P v : ℕ) (hv : 0 < v) : signedMag P (2 * v) = -↑(mag P (2 * v))
```

- `A268298.signed_total` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.signed_total {P v : ℕ} (hv : Odd v) (r : ℕ) :
  ∑ i ∈ range (r + 1 + 1), signedMag P (v * 2 ^ i) = ↑(mag P v) - ↑(subtotal P (2 * v) r)
```

- `A268298.dyad_formula` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.dyad_formula (k r : ℕ) :
  a (3 ^ k * 2 ^ (r + 1)) - 1 =
    ↑(subtotal (3 ^ (k + 1) * 2 ^ (r + 1)) (3 ^ (k + 1)) (r + 1)) - ↑(subtotal (3 ^ (k + 1) * 2 ^ (r + 1)) 2 r) -
      2 * ↑(mag (3 ^ (k + 1) * 2 ^ (r + 1)) (3 ^ (k + 1)))
```

- `A268298.cofactor_power_two` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_power_two (k r : ℕ) : a (3 ^ k * 2 ^ (r + 1)) ≠ 1
```

### [`FinishNine.lean`](lean/FinishNine.lean)

**verified (not standalone, imports `Nine.lean`).**

- `A268298.unique_factor_digit` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.unique_factor_digit {p q s : ℕ} (hp : 9 < p) (hq : 1 < q) (hqp : q < p) {c : ℤ}
  (h : ∃ v, 9 * q - 1 = p ^ s * v ∧ ↑p ∣ ↑v * c + 1) (hs : 0 < s) :
  p ≤ 9 * q - 1 ∧ p ∣ 9 * q - 1 ∧ ↑p ∣ ↑((9 * q - 1) / p) * c + 1
```

- `A268298.nine_central` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.nine_central {q : ℕ} (hq : Nat.Prime q) (h3 : q ≠ 3) (hu : q < 14) :
  central 9 q = if q = 2 then -54 else if q = 5 then 675 else if q = 7 then 315 else if q = 11 then -396 else -6318
```

- `A268298.nine_even_test` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.nine_even_test (p : Fin 117) (q : Fin 14) :
  have P := ↑p;
  have Q := ↑q;
  have c := if Q = 2 then -54 else if Q = 5 then 675 else if Q = 7 then 315 else if Q = 11 then -396 else -6318;
  9 < P → Nat.Prime P → Nat.Prime Q → Q ≠ 3 → Q < P → ¬↑P ∣ c ∧ (P ∣ 9 * Q - 1 → ¬↑P ∣ ↑((9 * Q - 1) / P) * c + 1)
```

- `A268298.nine_odd_test` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.nine_odd_test (p q : Fin 72) :
  have P := ↑p;
  have Q := ↑q;
  have c := 9 * ↑Q + ↑(9 * Q / P) + 9 - ↑Q;
  9 < P →
    Nat.Prime P →
      Nat.Prime Q →
        Q ≠ 3 →
          Q < P →
            P < 9 * Q →
              ↑P ∣ c ∨ P ∣ 9 * Q - 1 ∧ ↑P ∣ ↑((9 * Q - 1) / P) * c + 1 →
                P = 13 ∧ Q = 11 ∨ P = 13 ∧ (Q = 2 ∨ Q = 5) ∨ P = 17 ∧ (Q = 5 ∨ Q = 7 ∨ Q = 11 ∨ Q = 13)
```

- `A268298.nine_even` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.nine_even {p q s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : q ≠ 3) (hqp : q < p) (hp9 : 9 < p)
  (hs : 0 < s) : a (3 ^ 1 * (q * p ^ (2 * s))) ≠ 1
```

- `A268298.nine_odd` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.nine_odd {p q s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : q ≠ 3) (hqp : q < p) (hp9 : 9 < p)
  (hs : 0 < s) : a (3 ^ 1 * (q * p ^ (2 * s + 1))) ≠ 1
```

- `A268298.nine_larger_power` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.nine_larger_power {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hqp : q < p)
  (hr : 2 ≤ r) : a (3 * (q * p ^ r)) ≠ 1
```

### [`Finite.lean`](lean/Finite.lean)

**verified.**

- `A268298.finite_check` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.finite_check : testRows 318 = true
```

- `A268298.finite_row` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.finite_row {p n i : ℕ} (h : testRow p n = true) (hi : i < n) : testPair p (3 * p + 2 + 2 * i) = true
```

- `A268298.finite_rows` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.finite_rows {n i : ℕ} (h : testRows n = true) (hi : i < n) (hp : Nat.Prime (5 + 2 * i)) :
  testRow (5 + 2 * i) (3 * (5 + 2 * i)) = true
```

- `A268298.small_neq` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_neq {p q : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp' : p < 640) (hq : Nat.Prime q) (hl : 3 * p < q)
  (hu : q < 9 * p) (hc : q ∣ cubic p) : (3 * q).choose (p - 1) ≠ q.choose (3 * p - 1) + (p * q).choose 2
```

### [`Finite0.lean`](lean/Finite0.lean)

**verified.**

- `A268298.finite_check` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.finite_check : testRows 318 = true
```

- `A268298.finite_row` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.finite_row {p n i : ℕ} (h : testRow p n = true) (hi : i < n) : testPair p (3 * p + 2 + 2 * i) = true
```

- `A268298.finite_rows` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.finite_rows {n i : ℕ} (h : testRows n = true) (hi : i < n) (hp : Nat.Prime (5 + 2 * i)) :
  testRow (5 + 2 * i) (3 * (5 + 2 * i)) = true
```

- `A268298.small_neq` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.small_neq {p q : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp' : p < 640) (hq : Nat.Prime q) (hl : 3 * p < q)
  (hu : q < 9 * p) (hc : q ∣ cubic p) : (3 * q).choose (p - 1) ≠ q.choose (3 * p - 1) + (p * q).choose 2
```

### [`FiveAJoin.lean`](lean/FiveAJoin.lean)

**verified (not standalone, imports `FiveLarge.lean`, `FiveRows.lean`).**

No named theorems or lemmas found.

### [`FiveAlg.lean`](lean/FiveAlg.lean)

**verified (not standalone, imports `FiveDiv.lean`).**

- `A268298.fifth_algebra` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_algebra {p t A B C D E a b c d e : ℤ} (ht : t ≠ 0) (h : A + B + C + D = E)
  (h1 : A * (p - 1) = -(t * p ^ 4 * a)) (h2 : B * (p ^ 2 - 1) = -(t * p ^ 3 * b))
  (h3 : C * (p ^ 3 - 1) = -(t * p ^ 2 * c)) (h4 : D * (p ^ 4 + 1) = -(t * p * d)) (h5 : E * (p ^ 5 + 1) = t * e) :
  fifthPoly p a b c d e = 0
```

- `A268298.fifth_residue` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_residue {p u : ℕ} {a b c d e : ℤ} (hc : p ≡ 2 [MOD 3]) (hb : b ≡ 1 [ZMOD 3]) (he : e ≡ ↑u [ZMOD 3])
  (h : fifthPoly (↑p) a b c d e = 0) : u ≡ 2 [MOD 3]
```

### [`FiveArch.lean`](lean/FiveArch.lean)

**verified (not standalone, imports `FiveAJoin.lean`).**

- `A268298.five_arch` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_arch {x y : ℕ} (hx : 2000 ≤ x) (hxy : x < y) (hy : y < 5 * x) (ho : Odd x)
  (he : fiveA x y = fiveA y x + (x * y).choose 4 ∨ fiveA y x = fiveA x y + (x * y).choose 4) :
  12 * x < 5 * y ∧ 2 * y < 5 * x
```

### [`FiveDiv.lean`](lean/FiveDiv.lean)

**verified (not standalone, imports `GroupOdd.lean`).**

- `A268298.fifth_div_size` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_div_size {p t b : ℕ} (hp : 256 ≤ p) (ht : t + 2 * p ^ 2 + p * b = p ^ 3 + b)
  (hl : 2 * p ^ 3 < 2 * t + 5 * p ^ 2) :
  have U := p ^ 2 + 2 * p + b + 4;
  U ≤ (p ^ 5 + 1) / t ∧ (p ^ 5 + 1) / t < U + 2
```

- `A268298.fifth_quotient` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_quotient {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 2 [MOD 3]) (ht : 3 ∣ t) (hu : t + 2 * p ^ 2 < p ^ 3)
  (hl : 2 * p ^ 3 < 2 * t + 5 * p ^ 2) (hd : p ∣ t + t / p) : ¬(p ^ 5 + 1) / t ≡ 2 [MOD 3]
```

### [`FiveFinish.lean`](lean/FiveFinish.lean)

**verified (not standalone, imports `FiveFullJoin.lean`).**

- `A268298.five_times_prime` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_times_prime {q : ℕ} (hq : Nat.Prime q) (h5 : 5 < q) (k : ℕ) : a (3 ^ k * (5 * q)) ≠ 1
```

### [`FiveFullJoin.lean`](lean/FiveFullJoin.lean)

**verified (not standalone, imports `FiveArch.lean`, `FivePairEq.lean`, `FiveSmallPair.lean`).**

No named theorems or lemmas found.

### [`FiveIntervals.lean`](lean/FiveIntervals.lean)

**verified (not standalone, imports `FiveWJoin.lean`).**

- `A268298.five_exp` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.five_exp {u l c x : ℕ} (hx : 2000 ≤ x) (h0 : (c * 2000) ^ 2 * u ^ 2000 < l ^ 2000)
  (h1 : 2001 ^ 2 * u ≤ 2000 ^ 2 * l) : (c * x) ^ 2 * u ^ x < l ^ x
```

- `A268298.five_range` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_range {x y d a b e f L U : ℕ} (hx : 2000 ≤ x) (hxy : x < y) (hu : 5 * y ≤ 12 * x) (hd : 0 < d) (ha : 0 < a)
  (hb : 0 < b) (he : 0 < e) (hf : 0 < f) (hab : a + b = 5 * d) (hl : a * x < y * d) (hr : 5 * y * e ≤ (e + f) * x)
  (hw : L ^ d * (a ^ a * b ^ b) ^ 2 ≤ ((a + b) ^ (a + b)) ^ 2)
  (hw' : ((e + f) ^ (e + f)) ^ 2 ≤ U ^ e * (e ^ e * f ^ f) ^ 2) (h0 : (50 * d * 2000) ^ 2 * U ^ 2000 < L ^ 2000)
  (h1 : 2001 ^ 2 * U ≤ 2000 ^ 2 * L) : 2 * fiveA x y < fiveA y x
```

### [`FiveLarge.lean`](lean/FiveLarge.lean)

**verified (not standalone, imports `FiveUpper.lean`).**

- `A268298.five_high` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_high {x y : ℕ} (hx : 2000 ≤ x) (hy : 5 * x ≤ 2 * y) (ho : Odd x) : 2 * fiveA y x < fiveA x y
```

### [`FiveModEnd.lean`](lean/FiveModEnd.lean)

**verified (not standalone, imports `FiveResidues.lean`).**

- `A268298.five_mod_end` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_mod_end {q t k : ℕ} (h5 : 5 < q) (h3 : ¬3 ∣ q) (ht : t = 3 ^ (k + 1)) (hbig : 2000 ≤ min q t)
  (hl : 12 * min q t < 5 * max q t) (hu : 2 * max q t < 5 * min q t)
  (he : F (t * q) 5 + F (t * 5) q - F (5 * q) t = 0) : False
```

### [`FiveNine.lean`](lean/FiveNine.lean)

**verified (not standalone, imports `Wide.lean`).**

- `A268298.choose_short` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_short (n k : ℕ) : n.choose k = shortC n k
```

- `A268298.five_nine_seed` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_nine_seed : ¬5 ^ 9 ∣ inner 5 7 9 1
```

- `A268298.five_nine_low` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_nine_low : inner 5 1 9 1 ≠ F (5 ^ 3) 9 ∧ inner 5 3 9 1 ≠ F (5 ^ 5) 9 ∧ inner 5 5 9 1 ≠ F (5 ^ 7) 9
```

- `A268298.five_nine` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_nine {s : ℕ} (hs : 0 < s) : a (3 ^ 1 * 5 ^ (2 * s + 1)) ≠ 1
```

### [`FivePairEq.lean`](lean/FivePairEq.lean)

**verified (not standalone, imports `FiveModEnd.lean`).**

- `A268298.five_pair_eq` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_pair_eq {k q t : ℕ} (hq : Nat.Prime q) (h5 : 5 < q) (ht : t = 3 ^ (k + 1)) (hk : 1 ≤ k)
  (he : a (3 ^ k * (5 * q)) = 1) : q < 5 * t ∧ t < 5 * q ∧ F (t * q) 5 + F (t * 5) q - F (5 * q) t = 0
```

### [`FiveRelative.lean`](lean/FiveRelative.lean)

**verified (not standalone, imports `RelClasses.lean`).**

- `A268298.five_residue` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_residue {t b j q m : ℕ} {Y Z : ℤ} (h5 : 5 < q) (ht : t = 3 ^ (b + j)) (hb : 3 < 3 ^ b)
  (hy : F (3 ^ j * 5 - 1) ((q - 2) / 3 ^ b + 1) = Y) (hz : F ((5 * q + 1) / 3 ^ b) (3 ^ j * 1 + 1) = -Z)
  (he : F (t * q) 5 + F (t * 5) q - F (5 * q) t = 0) (h1 : 3 ^ m ∣ ↑q * (↑q - 1) * (5 * ↑q + 1))
  (h2 : 3 ^ m ∣ Y * 20 * (5 * ↑q + 1)) (h3 : 3 ^ m ∣ Z * 4 * (↑q - 1)) :
  3 ^ (j + 1 + m) ∣ ↑q * (↑q - 1) * (5 * ↑q + 1) + Y * 20 * (5 * ↑q + 1) + Z * 4 * (↑q - 1)
```

### [`FiveResidue.lean`](lean/FiveResidue.lean)

**verified (not standalone, imports `FiveAlg.lean`).**

- `A268298.front_shift` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.front_shift {d e : ℕ} (he : 1 < e) (h : e + 1 < d) :
  G d e * (↑e - 1) = -(↑d * ((-1) ^ (e - 2) * ↑((d - 1).choose (e - 2))))
```

- `A268298.rear_shift` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.rear_shift {d e : ℕ} (he : 1 < e) (h : e + 1 < d) : G e d * (↑d + 1) = -(↑e * -F (d + 1) (e + 1))
```

- `A268298.rear_top` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.rear_top {d k : ℕ} :
  ∃ z, z ≡ ↑((d + 1) / 3 ^ (k + 1)) [ZMOD 3] ∧ F d (3 ^ (k + 1)) * (↑d + 1) = ↑(3 ^ (k + 1)) * z
```

- `A268298.fifth_three` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_three {p k : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
  (hu : 3 ^ (k + 1) + 2 * p ^ 2 < p ^ 3) (hl : 2 * p ^ 3 < 2 * 3 ^ (k + 1) + 5 * p ^ 2) (he : a (3 ^ k * p ^ 5) = 1) :
  (p ^ 5 + 1) / 3 ^ (k + 1) ≡ 2 [MOD 3]
```

- `A268298.fifth_low` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifth_low {p k : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hl : 2 * p ^ 3 < 3 * 3 ^ (k + 1))
  (hu : 2 * 3 ^ (k + 1) < 3 * p ^ 3) (he : a (3 ^ k * p ^ 5) = 1) : False
```

### [`FiveResidues.lean`](lean/FiveResidues.lean)

**verified (not standalone, imports `FiveRelative.lean`).**

- `A268298.fiveR_test` · line 10 · verified · axioms `propext`

```lean
A268298.fiveR_test (a : Fin 81) : ¬3 ∣ ↑a → ¬fiveR 0 1 2 ↑↑a ∧ ¬fiveR 1 (-3432) 7140 ↑↑a ∧ ¬fiveR 1 (-3432) 7770 ↑↑a
```

- `A268298.fiveR_reduce` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fiveR_reduce {q j : ℕ} {Y Z : ℤ} (hj : j ≤ 1) (h : fiveR j Y Z ↑q) : fiveR j Y Z ↑(q % 81)
```

### [`FiveRows.lean`](lean/FiveRows.lean)

**verified (not standalone, imports `FiveIntervals.lean`).**

- `A268298.five_intervals` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_intervals {x y : ℕ} (hx : 2000 ≤ x) (hxy : x < y) (hl : 6 * x < 5 * y) (hu : 5 * y ≤ 12 * x) :
  2 * fiveA x y < fiveA y x
```

### [`FiveSize.lean`](lean/FiveSize.lean)

**verified (not standalone, imports `RelClasses.lean`).**

- `A268298.five_error` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_error {x y : ℕ} (hx : 2000 ≤ x) (hl : x ≤ y) (hu : y < 5 * x) : 100 * (x * y).choose 4 < fiveA x y
```

- `A268298.five_step` · line 23 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.five_step {x y : ℕ} (hx : 2000 ≤ x) (hl : x ≤ y) (hu : 5 * y ≤ 6 * x) :
  51 * fiveA (y + 1) x * fiveA x y ≥ 52 * fiveA y x * fiveA x (y + 1)
```

- `A268298.five_early` · line 42 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.five_early {x y : ℕ} (hx : 2000 ≤ x) (hl : x < y) (hu : 5 * y ≤ 6 * x) : 51 * fiveA y x ≥ 52 * fiveA x y
```

### [`FiveSmallPair.lean`](lean/FiveSmallPair.lean)

**verified (not standalone, imports `RelClasses.lean`).**

- `A268298.fiveCheck_all` · line 14 · verified · axioms `propext`

```lean
A268298.fiveCheck_all (i : Fin 1667) (a : Fin 2) (b : Fin 7) :
  have q := 6 * ↑i + 4 * ↑a + 1;
  have t := 3 ^ (↑b + 2);
  5 < q → q < 5 * t → t < 5 * q → min q t < 2000 → fiveCheck q t = true
```

- `A268298.fiveCheck_large` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fiveCheck_large {k q t : ℕ} (hq : Nat.Prime q) (h5 : 5 < q) (ht : t = 3 ^ (k + 1)) (hk : 1 ≤ k) (hl : q < 5 * t)
  (hu : t < 5 * q) (he : a (3 ^ k * (5 * q)) = 1) : 2000 ≤ min q t
```

### [`FiveUpper.lean`](lean/FiveUpper.lean)

**verified (not standalone, imports `FiveSize.lean`).**

- `A268298.five_upper` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_upper {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (he : k * d = a * p) (hk : k ≤ n)
  (hn : n * d ≤ (a + b) * p) (hh : ((a + b) ^ (a + b)) ^ 2 ≤ c ^ d * (a ^ a * b ^ b) ^ 2) : n.choose k ^ 2 ≤ c ^ p
```

### [`FiveWJoin.lean`](lean/FiveWJoin.lean)

**verified (not standalone, imports `FiveUpper.lean`, `FiveWeights.lean`).**

No named theorems or lemmas found.

### [`FiveWeights.lean`](lean/FiveWeights.lean)

**verified (not standalone, imports `FiveSize.lean`).**

- `A268298.five_lower` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_lower {x y d a b L : ℕ} (hx : 2000 ≤ x) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 5 * d)
  (hl : a * x < y * d) (hu : 5 * y ≤ 12 * x) (hw : L ^ d * (a ^ a * b ^ b) ^ 2 ≤ ((a + b) ^ (a + b)) ^ 2) :
  L ^ x ≤ ((a + b) * (5 * x) * fiveA y x) ^ 2
```

### [`FortyFamilies.lean`](lean/FortyFamilies.lean)

**verified (not standalone, imports `FortyTop.lean`).**

- `A268298.tall_factor_51` · line 7 · verified · axioms `propext`

```lean
A268298.tall_factor_51 (l : Fin 26) : 0 < ↑l → ↑l ∣ tallW51
```

- `A268298.forty_test_51` · line 11 · verified · axioms `propext`

```lean
A268298.forty_test_51 (u : Fin 6) : ¬3 ^ (2 + 1) ∣ sumWeights tallW51 25 + 2 * (tallW51 / 51) * stepResidue ↑u
```

- `A268298.forty_51` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_51 {p k w : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
  (hl : 2 * p ^ (3 ^ w * 51) < 3 * 3 ^ (k + 1)) : a (3 ^ k * p ^ (3 ^ w * 51)) ≠ 1
```

- `A268298.forty_test_1269` · line 28 · verified · axioms `propext`

```lean
A268298.forty_test_1269 (u : Fin 6) : ¬3 ^ (5 + 1) ∣ sumWeights tallW1269 634 + 2 * (tallW1269 / 1269) * stepResidue ↑u
```

- `A268298.forty_1269` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_1269 {p k w : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
  (hl : 2 * p ^ (3 ^ w * 1269) < 3 * 3 ^ (k + 1)) : a (3 ^ k * p ^ (3 ^ w * 1269)) ≠ 1
```

- `A268298.forty_test_10773` · line 45 · verified · axioms `propext`

```lean
A268298.forty_test_10773 (u : Fin 6) :
  ¬3 ^ (7 + 1) ∣ sumWeights tallW10773 5386 + 2 * (tallW10773 / 10773) * stepResidue ↑u
```

- `A268298.forty_10773` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_10773 {p k w : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
  (hl : 2 * p ^ (3 ^ w * 10773) < 3 * 3 ^ (k + 1)) : a (3 ^ k * p ^ (3 ^ w * 10773)) ≠ 1
```

- `A268298.forty_seven` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_seven {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) : p ≡ 2 [MOD 3] ∧ (r = 16 ∨ r = 133 ∨ r = 141 ∨ r = 399 ∨ r = 423 ∨ r = 1197 ∨ r = 3591)
```

### [`FortyFinish.lean`](lean/FortyFinish.lean)

**verified (not standalone, imports `FortyWindow.lean`).**

- `A268298.forty_main` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_main {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) :
  6561 ≤ p ∧ (r = 16 ∧ (p % 19683 = 275 ∨ p % 19683 = 13826) ∨ r = 423 ∧ (p % 729 = 155 ∨ p % 729 = 359))
```

### [`FortyFront.lean`](lean/FortyFront.lean)

**verified (not standalone, imports `FortyStep.lean`).**

- `A268298.forty_tall_term` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u) (ht : t = 3 ^ (b + j))
  (hl : p ^ (r - 3) ≤ 3 ^ b) (hw : 0 < W) (hw' : 3 ^ j ∣ W) (hx : 3 ∣ ↑p ^ u - 1) (h1 : 0 < l) (h2 : u * l < r)
  (hd : l ∣ W) (hr : 3 ∣ r) (ht' : p ^ (r - 1) + 1 < t) :
  G (t * p ^ (r - u * l)) (p ^ (u * l)) * (↑p ^ (u * W) - 1) ≡ -(↑t * ↑p ^ r) * ↑(W / l) [ZMOD ↑t * 3 ^ (j + 1)]
```

- `A268298.forty_off` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_off {p k w r W j : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3 ^ j ∣ W)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (i : ℕ) (hi : 0 < i) (hi' : i < r) (hn : ¬2 * 3 ^ w ∣ i) :
  G (3 ^ (k + 1) * p ^ (r - i)) (p ^ i) * (↑p ^ (2 * 3 ^ w * W) - 1) ≡ 0 [ZMOD ↑(3 ^ (k + 1)) * 3 ^ (j + 1)]
```

- `A268298.forty_front` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_front {p k j b w r L W : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3]) (h3 : 3 ∣ r)
  (ht' : p ^ (r - 1) + 1 < 3 ^ (k + 1)) (ht : 3 ^ (k + 1) = 3 ^ (b + j)) (hl : p ^ (r - 3) ≤ 3 ^ b)
  (hg : 2 * p ^ r < 3 * 3 ^ (k + 1)) (hr : 2 ≤ r) (h1 : 2 * 3 ^ w * L < r) (h2 : r ≤ 2 * 3 ^ w * (L + 1)) (hw : 0 < W)
  (hw' : 3 ^ j ∣ W) (hd : ∀ (i : ℕ), 0 < i → i ≤ L → i ∣ W) :
  inner p (r - 2) (3 ^ (k + 1)) 1 * (↑p ^ (2 * 3 ^ w * W) - 1) ≡ -(↑(3 ^ (k + 1)) * ↑p ^ r) * ↑(sumWeights W L) [ZMOD
    ↑(3 ^ (k + 1)) * 3 ^ (j + 1)]
```

### [`FortyGap.lean`](lean/FortyGap.lean)

**verified (not standalone, imports `FortySize.lean`).**

- `A268298.forty_gap` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_gap {M k : ℕ} (hM : 2900 ≤ M) (hp : 41 ≤ M.minFac) (h3 : ¬3 ∣ M) (hl : 2 * M < 3 * 3 ^ (k + 1))
  (ht : 3 ^ (k + 1) < M) (he : a (3 ^ k * M) = 1) : 81 * (M + 1 - 3 ^ (k + 1)) < 6 * 3 ^ (k + 1)
```

### [`FortyHigh.lean`](lean/FortyHigh.lean)

**verified (not standalone, imports `FortyFinish.lean`).**

- `A268298.large_check_16` · line 11 · verified · axioms `propext`

```lean
A268298.large_check_16 (i : Fin 729) :
  largeWindowTest (19683 * ↑i + 275) 16 = true ∧ largeWindowTest (19683 * ↑i + 13826) 16 = true
```

- `A268298.large_check_423` · line 17 · verified · axioms `propext`

```lean
A268298.large_check_423 (u : Fin 27) (i : Fin 729) :
  have v := ↑u * 729 + ↑i;
  largeWindowTest (729 * v + 155) 423 = true ∧ largeWindowTest (729 * v + 359) 423 = true
```

### [`FortyLimit.lean`](lean/FortyLimit.lean)

**verified (not standalone, imports `FortyHigh.lean`).**

- `A268298.large_window_fail` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_window_fail {p k r : ℕ} (hp : Nat.Prime p) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) : largeWindowTest p r ≠ true
```

- `A268298.top_limit` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.top_limit {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) :
  14348907 ≤ p ∧ (r = 16 ∧ (p % 19683 = 275 ∨ p % 19683 = 13826) ∨ r = 423 ∧ (p % 729 = 155 ∨ p % 729 = 359))
```

### [`FortyMid.lean`](lean/FortyMid.lean)

**verified (not standalone, imports `FortyFinish.lean`).**

- `A268298.large_check_16` · line 11 · verified · axioms `propext`

```lean
A268298.large_check_16 (i : Fin 729) :
  largeWindowTest (19683 * ↑i + 275) 16 = true ∧ largeWindowTest (19683 * ↑i + 13826) 16 = true
```

- `A268298.large_check_423` · line 17 · verified · axioms `propext`

```lean
A268298.large_check_423 (u : Fin 3) (i : Fin 729) :
  have v := ↑u * 729 + ↑i;
  largeWindowTest (729 * v + 155) 423 = true ∧ largeWindowTest (729 * v + 359) 423 = true
```

### [`FortyRear.lean`](lean/FortyRear.lean)

**verified (not standalone, imports `FortyFront.lean`).**

- `A268298.forty_rear` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_rear {p j W n t : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W) (hw : 3 ^ j ∣ W) (hd : n ∣ W)
  (ht : Odd t) :
  F (p ^ n) t * (↑p ^ (2 * W) - 1) ≡ ↑t * (↑p ^ n * (2 * ↑(W / n) * ↑((p ^ n + 1).choose t))) [ZMOD ↑t * 3 ^ (j + 1)]
```

- `A268298.forty_residue` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_residue {M k : ℕ} (hM : 2900 ≤ M) (hp : 41 ≤ M.minFac) (h3 : ¬3 ∣ M) (hl : 2 * M < 3 * 3 ^ (k + 1))
  (ht : 3 ^ (k + 1) < M) (he : a (3 ^ k * M) = 1) : ∃ u, (M + 1).choose (3 ^ (k + 1)) ≡ stepResidue ↑u [MOD 243]
```

### [`FortySafe.lean`](lean/FortySafe.lean)

**verified (not standalone, imports `FortyMid.lean`).**

- `A268298.large_window_fail` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_window_fail {p k r : ℕ} (hp : Nat.Prime p) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) : largeWindowTest p r ≠ true
```

- `A268298.top_limit` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.top_limit {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) :
  1594323 ≤ p ∧ (r = 16 ∧ (p % 19683 = 275 ∨ p % 19683 = 13826) ∨ r = 423 ∧ (p % 729 = 155 ∨ p % 729 = 359))
```

### [`FortySize.lean`](lean/FortySize.lean)

**verified (not standalone, imports `PairFinish.lean`).**

- `A268298.forty_growth` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_growth {p : ℕ} (hp : 41 ≤ p) : (3 * p ^ 2) ^ 3 < 2 ^ p
```

- `A268298.forty_upper` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_upper {p Q t : ℕ} (hp : 41 ≤ p) (hQ : 0 < Q) (ht : t < Q * p) : (t * p).choose Q ^ 3 < 2 ^ (Q * p)
```

- `A268298.forty_lower` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_lower {M e : ℕ} (hM : 2900 ≤ M) (hl : 2 * M ≤ 29 * e) (hu : 2 * e ≤ M) : 2 ^ M < M.choose e ^ 3
```

### [`FortyStep.lean`](lean/FortyStep.lean)

**verified (not standalone, imports `FortyGap.lean`).**

- `A268298.step_update` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.step_update {h x y : ℕ} (hh : h < 5) (h1 : (81 + (h + 1)) * x = y * (h + 1))
  (hx : x ≡ stepResidue h [MOD 243]) : y ≡ stepResidue (h + 1) [MOD 243]
```

- `A268298.forty_step` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_step {t b e : ℕ} (ht : t = 3 ^ (b + 4)) (he : e < 6 * 3 ^ b) :
  (t + e).choose e ≡ stepResidue (e / 3 ^ b) [MOD 243]
```

### [`FortyTop.lean`](lean/FortyTop.lean)

**verified (not standalone, imports `FortyRear.lean`).**

- `A268298.forty_data` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_data {p r k j : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hj : j ≤ 7)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  (∃ u, (p ^ r + 1).choose (3 ^ (k + 1)) ≡ stepResidue ↑u [MOD 243]) ∧
    p ^ (r - 1) + 1 < 3 ^ (k + 1) ∧ ∃ b, 3 ^ (k + 1) = 3 ^ (b + j) ∧ p ^ (r - 3) ≤ 3 ^ b
```

- `A268298.forty_top` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_top {p k r n w j L W : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3]) (hj' : j ≤ 7)
  (hn3 : 3 ∣ n) (hr : r = 3 ^ w * n) (hr' : 7 ≤ r) (hn : n = 2 * L + 1) (hw : 0 < W) (hw' : 3 ^ j ∣ W)
  (hd : ∀ (i : ℕ), 0 < i → i ≤ L → i ∣ W) (hd' : n ∣ W) (h3 : 3 ^ (j + 1) ∣ W / n * 243)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) :
  ∃ u, 3 ^ (j + 1) ∣ sumWeights W L + 2 * (W / n) * stepResidue ↑u
```

### [`FortyWindow.lean`](lean/FortyWindow.lean)

**verified (not standalone, imports `FortyFamilies.lean`).**

- `A268298.check_forty_windows` · line 12 · verified · axioms `propext`

```lean
A268298.check_forty_windows (i : Fin 43) :
  41 ≤ 6 * ↑i + 5 →
    have p := 6 * ↑i + 5;
    fortyTest p 133 = true ∧
      fortyTest p 141 = true ∧
        fortyTest p 399 = true ∧ fortyTest p 423 = true ∧ fortyTest p 1197 = true ∧ fortyTest p 3591 = true
```

- `A268298.forty_window_fail` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.forty_window_fail {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (ho : Odd r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) : fortyTest p r ≠ true
```

### [`Fourteenth.lean`](lean/Fourteenth.lean)

**verified (not standalone, imports `ShiftSquare.lean`).**

- `A268298.lower_twelve` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lower_twelve {p k : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3]) (ht : 3 ^ (k + 1) < p ^ 12)
  (hl : 2 * p ^ 12 < 3 * 3 ^ (k + 1)) : a (3 ^ k * p ^ 14) ≠ 1
```

- `A268298.cofactor_fourteenth` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_fourteenth {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℕ) : a (3 ^ k * p ^ 14) ≠ 1
```

### [`FourthBand.lean`](lean/FourthBand.lean)

**verified (not standalone, imports `Band.lean`).**

- `A268298.fourth_band_arith` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fourth_band_arith {p s v t e : ℕ} (hp : 256 ≤ p) (hs : 6 ≤ s) (hv : t = 1 + p ^ s * v) (he : e ≤ 1)
  (hmod : v + 1 ≡ p + p ^ 2 * e [MOD p ^ 3]) (hl : 2 * p ^ (s + 4) < 3 * t)
  (h :
    t + 2 * p ^ (s + 3) < p ^ (s + 4) ∧ 2 * p ^ (s + 4) < 2 * t + 5 * p ^ (s + 3) ∨
      p ^ (s + 4) + 2 * p ^ (s + 3) + 3 * p ^ (s + 2) < t ∧ t < p ^ (s + 4) + 3 * p ^ (s + 3)) :
  False
```

- `A268298.even_refined_four` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_refined_four {p k s : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 0 < s) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  6 ≤ s ∧ 16389 ≤ p ∧ ∃ b m, 2 * s = b + 2 * m ∧ s + 5 ≤ b ∧ 2 * 3 ^ (k + 1) < 3 * p ^ b ∧ 2 * p ^ b < 3 * 3 ^ (k + 1)
```

- `A268298.cofactor_twelfth` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_twelfth {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℕ) : a (3 ^ k * p ^ 12) ≠ 1
```

### [`Gap.lean`](lean/Gap.lean)

**verified (not standalone, imports `Sparse.lean`).**

- `A268298.five_ratio_big` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_ratio_big {d : ℕ} (hd : 160 ≤ d) : 6 * (U d (5 * d) + d * (5 * d)) ≤ V d (5 * d)
```

- `A268298.five_test` · line 39 · verified · axioms none

```lean
A268298.five_test (i : Fin 157) :
  have d := ↑i + 3;
  6 * (fastC (2 * (5 * d)) (d - 1) + d * (5 * d)) ≤ fastC (5 * d) (2 * d - 1)
```

- `A268298.five_ratio` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_ratio {d l : ℕ} (hd : 3 ≤ d) (hl : 5 * d ≤ l) : 6 * U d l ≤ V d l
```

- `A268298.last_term` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.last_term {D l : ℕ} (hd : 2 ≤ D) (hl : 5 * D ≤ 2 * l) : 2 * mag (D * l) (D / 2) ≤ mag (D * l) D
```

- `A268298.last_abs` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.last_abs {D l x y : ℕ} (hd : 2 ≤ D) (hl : 5 * D ≤ 2 * l) (hp : x * y = D * l) (h : min x y = D) :
  |B x y| = ↑(mag (D * l) D)
```

- `A268298.gap_sum` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_sum.{u_1} {α : Type u_1} [DecidableEq α] {D l : ℕ} (S : Finset α) (z : α → ℕ) (w : α → ℤ) {j : α}
  (hj : j ∈ S) (hj' : z j = D) (hd : 2 ≤ D) (hl : 5 * D ≤ 2 * l) (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
  (hsmall : ∀ i ∈ S, z i = D ∨ z i ≤ D / 2) (hmag : ∀ i ∈ S, |w i| = ↑(mag (D * l) (z i))) : ∑ i ∈ S, w i ≠ 0
```

- `A268298.factor_gap` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.factor_gap {k M D l a₀ b₀ : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (hd : 2 ≤ D) (hP : 3 ^ (k + 1) * M = D * l)
  (hgap : 5 * D ≤ 2 * l) (ha : 1 < a₀) (hab : a₀ * b₀ = M) (htop : min (3 ^ (k + 1) * b₀) a₀ = D)
  (h : ∀ (f g : ℕ), f * g = M → 1 < f → min (3 ^ (k + 1) * g) f = D ∨ min (3 ^ (k + 1) * g) f ≤ D / 2) :
  a (3 ^ k * M) ≠ 1
```

- `A268298.dvd_small` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.dvd_small {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : a = b ∨ a ≤ b / 2
```

- `A268298.high_cofactor_gap` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_cofactor_gap {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (h : 5 * M ≤ 2 * 3 ^ (k + 1)) : a (3 ^ k * M) ≠ 1
```

- `A268298.large_prime_gap` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_prime_gap {k L p : ℕ} (hp : Nat.Prime p) (hL : 0 < L) (h3 : ¬3 ∣ L * p)
  (h : 5 * (3 ^ (k + 1) * L) ≤ 2 * p) : a (3 ^ k * (L * p)) ≠ 1
```

### [`GapFive.lean`](lean/GapFive.lean)

**verified (not standalone, imports `OddBand.lean`).**

- `A268298.five_adjacent` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.five_adjacent {g : ℕ} (hg : 2 ≤ g) : (5 * g).choose (3 * g - 1) ≤ 4 * (5 * g).choose (2 * g - 1)
```

- `A268298.fifteen_adjacent` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.fifteen_adjacent {g : ℕ} (hg : 4 ≤ g) : (15 * g).choose (g - 1) ≤ 20 * (15 * g).choose (g - 2)
```

- `A268298.gap_five_compare` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_five_compare {g : ℕ} (hg : 19 ≤ g) : (5 * g).choose (3 * g - 1) ≤ (15 * g).choose (g - 2)
```

- `A268298.gap_seven_compare` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_seven_compare {g : ℕ} (hg : 0 < g) : 3 * (21 * g).choose (g - 1) < (7 * g).choose (3 * g - 1)
```

### [`GapOdd.lean`](lean/GapOdd.lean)

**verified (not standalone, imports `GapFive.lean`).**

- `A268298.gap_five_mag` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_five_mag {g : ℕ} (hg : 19 ≤ g) : |G (5 * g) (3 * g)| ≤ ↑(mag (5 * g * (3 * g)) (g - 1))
```

- `A268298.gap_five` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_five {M g : ℕ} (h3 : ¬3 ∣ M) (heq : 5 * g * g = M) (hg : 19 ≤ g) (h1 : ∀ (x : ℕ), x ∣ M → x < 5 * g → x ≤ g)
  (h2 : ∀ (x : ℕ), x ∣ M → x < g → 5 * x ≤ g) : a M ≠ 1
```

- `A268298.gap_negative` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_negative {q g : ℕ} (hg : 0 < g) (hq : 7 ≤ q) :
  8 * g ^ 2 ≤ 3 * g * (q * g) ∧ ∑ i ∈ Ico 1 (g + 1), mag (3 * g * (q * g)) i < mag (3 * g * (q * g)) (3 * g)
```

- `A268298.gap_seven` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.gap_seven {M q g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (heq : q * g * g = M) (hg : 0 < g) (hq : 7 ≤ q)
  (hgap : ∀ (x : ℕ), x ∣ M → x < q * g → x ≤ g) : a M ≠ 1
```

### [`General.lean`](lean/General.lean)

**verified (not standalone, imports `Square.lean`).**

- `A268298.split_boundary` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.split_boundary {p k L : ℕ} (hp : Nat.Prime p) (hc : L.Coprime p) (hL : 0 < L) (r : ℕ)
  (h3 : ¬3 ∣ L * p ^ (r + 2)) :
  a (3 ^ k * (L * p ^ (r + 2))) - 1 = interior p r (3 ^ (k + 1)) L + boundary p (r + 2) (3 ^ (k + 1)) L
```

- `A268298.interior_iter` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.interior_iter {p t : ℕ} (hp : Nat.Prime p) (ht : 0 < t) (L h i : ℕ) :
  interior p (h + 2 * i) t L ≡ ↑p ^ i * interior p h t L [ZMOD ↑p ^ (h + 2 + i)]
```

- `A268298.boundary_obstruction` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.boundary_obstruction {p k L h i : ℕ} (hp : Nat.Prime p) (hc : L.Coprime p) (hL : 0 < L)
  (h3 : ¬3 ∣ L * p ^ (h + 2 * i + 2)) (he : a (3 ^ k * (L * p ^ (h + 2 * i + 2))) = 1) :
  ↑p ^ (h + 2 + i) ∣ ↑p ^ i * interior p h (3 ^ (k + 1)) L + boundary p (h + 2 * i + 2) (3 ^ (k + 1)) L
```

- `A268298.choose_front` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_front {p x y b m : ℕ} (hp : Nat.Prime p) (hd : p ^ (b + m) ∣ x) (hx : 0 < x) (h1 : 1 < y)
  (hy : ¬p ^ b ∣ y - 1) : ↑p ^ (m + 1) ∣ F x y
```

- `A268298.choose_back` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_back {p x y b m : ℕ} (hp : Nat.Prime p) (hd : p ^ (b + m) ∣ x) (hx : 0 < x) (hy : ¬p ^ b ∣ y + 1) :
  ↑p ^ (m + 1) ∣ F y x
```

- `A268298.avoid_end` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.avoid_end {p x y b m : ℕ} (hp : Nat.Prime p) (hd : p ^ (b + m) ∣ x) (hx : 2 < x) (hy : 0 < y)
  (h : avoids p b y) : G x y ≡ 0 [ZMOD ↑p ^ (m + 1)]
```

- `A268298.boundary_vanish` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.boundary_vanish {p t L b m r : ℕ} (hp : Nat.Prime p) (ht : 0 < t) (hr : b + m ≤ r) (hp' : 2 < p ^ r)
  (ha : ∀ f ∈ L.divisors, avoids p b f ∧ avoids p b (t * f)) : boundary p r t L ≡ 0 [ZMOD ↑p ^ (m + 1)]
```

- `A268298.interior_zero` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.interior_zero {p t : ℕ} (hp : Nat.Prime p) (ht : 0 < t) (L : ℕ) :
  interior p 0 t L ≡ ↑p * central t L [ZMOD ↑p ^ 2]
```

- `A268298.interior_even` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.interior_even {p t s : ℕ} (hp : Nat.Prime p) (ht : 0 < t) (L : ℕ) (hs : 0 < s) :
  interior p (2 * s - 2) t L ≡ ↑p ^ s * central t L [ZMOD ↑p ^ (s + 1)]
```

- `A268298.even_general` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_general {p k L s : ℕ} (hp : Nat.Prime p) (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L * p ^ (2 * s))
  (hs : 0 < s) (ha : ∀ f ∈ L.divisors, avoids p s f ∧ avoids p s (3 ^ (k + 1) * f))
  (he : a (3 ^ k * (L * p ^ (2 * s))) = 1) : ↑p ∣ central (3 ^ (k + 1)) L
```

### [`GeoBoth.lean`](lean/GeoBoth.lean)

**verified (not standalone, imports `GeoLift.lean`).**

- `A268298.geom_two_expand` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_two_expand (x : ℤ) (n : ℕ) : ∑ i ∈ range (2 * n), x ^ i = (1 + x) * ∑ i ∈ range n, (x ^ 2) ^ i
```

- `A268298.geo_product_lift` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_product_lift {x y X Y : ℤ} {d b : ℕ} (h : x ≡ y [ZMOD 3 ^ d]) (hd : 3 ^ b ∣ X)
  (h' : X ≡ Y [ZMOD 3 ^ (d + b)]) : x * X ≡ y * Y [ZMOD 3 ^ (d + b)]
```

- `A268298.geom_lift_even` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_lift_even {x y : ℤ} {m b d : ℕ} (hx : x ^ 2 ≡ 1 [ZMOD 3]) (hy : y ^ 2 ≡ 1 [ZMOD 3])
  (h : x ≡ y [ZMOD 3 ^ d]) (hm : 3 ^ b ∣ m) (he : Even m) :
  3 ^ b ∣ ∑ i ∈ range m, x ^ i ∧ ∑ i ∈ range m, x ^ i ≡ ∑ i ∈ range m, y ^ i [ZMOD 3 ^ (d + b)]
```

- `A268298.geo_weight_lift` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_weight_lift {p q W i j d : ℕ} (hp : ↑p ^ 2 ≡ 1 [ZMOD 3]) (hq : ↑q ^ 2 ≡ 1 [ZMOD 3])
  (h : ↑p ≡ ↑q [ZMOD 3 ^ d]) (hd : 0 < d) (hw : 0 < W) (hW : 3 ^ j ∣ W) (he : Even W) (hi : i ∣ W) {X Y : ℤ}
  (hxy : X ≡ Y [ZMOD 3 ^ (d + padicValNat 3 i)]) : X * geoWeight p W i ≡ Y * geoWeight q W i [ZMOD 3 ^ (j + d)]
```

### [`GeoCalc.lean`](lean/GeoCalc.lean)

**verified (not standalone, imports `BoundFamily.lean`).**

- `A268298.geom_unit_test` · line 10 · verified · axioms `propext`

```lean
A268298.geom_unit_test (x : Fin 243) : ↑x % 3 ≠ 0 → quotientGeom (↑x) 486 % 243 = 0
```

- `A268298.geom_test_23` · line 22 · verified · axioms `propext`

```lean
A268298.geom_test_23 (x : Fin 243) : ↑x % 3 = 1 → geoValue (↑x + 243) 232792560 23 % 243 ≠ 0
```

- `A268298.geom_test_46` · line 28 · verified · axioms `propext`

```lean
A268298.geom_test_46 (x : Fin 243) : ↑x % 3 = 2 → geoValue (↑x + 243) 9419588158802421600 46 % 243 ≠ 0
```

### [`GeoEnd.lean`](lean/GeoEnd.lean)

**verified (not standalone, imports `GeoPeriod.lean`).**

- `A268298.geo_end` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_end {M t b : ℕ} (ht : t = 3 ^ (b + 2)) (hm : t ≤ M + 1) (hh : 9 * (M + 1 - t) ≤ t) :
  F M t * (↑M + 1) ≡ ↑t [ZMOD ↑t * 9]
```

- `A268298.geo_end_mod` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_end_mod {M t b p W : ℕ} (ht : t = 3 ^ (b + 2)) (hm : t ≤ M + 1) (hh : 9 * (M + 1 - t) ≤ t) (hp : ¬3 ∣ p)
  (hw : 18 ∣ W) : F M t * (↑M + 1) * (↑p ^ W - 1) ≡ ↑t * (↑p ^ W - 1) [ZMOD ↑t * 243]
```

### [`GeoFinish.lean`](lean/GeoFinish.lean)

**verified (not standalone, imports `GeoFront.lean`).**

- `A268298.small_23_test` · line 7 · verified · axioms `propext`

```lean
A268298.small_23_test (i : Fin 256) :
  have p := ↑i;
  5 ≤ p →
    p % 2 = 1 →
      p % 3 = 1 →
        ∀ (j : Fin 120),
          have t := 3 ^ ↑j;
          2 * p ^ 23 < 3 * t → t < p ^ 23 → ¬(p ∣ t + t / p ∨ p ^ 11 ∣ t - 1)
```

- `A268298.top_23` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.top_23 {p k : ℕ} (hp : Nat.Prime p) (hp' : 5 ≤ p) (hc : p ≡ 1 [MOD 3]) (hl : 2 * p ^ 23 < 3 * 3 ^ (k + 1)) :
  a (3 ^ k * p ^ 23) ≠ 1
```

- `A268298.top_46` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.top_46 {p k : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hc : p ≡ 2 [MOD 3]) (hl : 2 * p ^ 46 < 3 * 3 ^ (k + 1)) :
  a (3 ^ k * p ^ 46) ≠ 1
```

### [`GeoFront.lean`](lean/GeoFront.lean)

**verified (not standalone, imports `GeoEnd.lean`).**

- `A268298.geo_term` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_term {p b W t i m : ℕ} (hp : 1 < p) (hi : 0 < i) (hw : i ∣ W) (ht : t = 3 ^ (b + 4)) (hl : p ^ i ≤ 3 ^ b) :
  G (t * p ^ m) (p ^ i) * (↑p ^ W - 1) ≡ -(↑t * (↑p ^ m * geoWeight p W i)) [ZMOD ↑t * 243]
```

- `A268298.geo_front` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_front {p b W t r : ℕ} (hp : 1 < p) (ht : t = 3 ^ (b + 4)) (hl : p ^ (r + 1) ≤ 3 ^ b)
  (hw : ∀ (i : ℕ), 0 < i → i ≤ r + 1 → i ∣ W) :
  inner p r t 1 * (↑p ^ W - 1) ≡ -(↑t * ∑ j ∈ range (r + 1), ↑p ^ (r + 2 - (j + 1)) * geoWeight p W (j + 1)) [ZMOD
    ↑t * 243]
```

- `A268298.geo_join` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_join {t F' P W S : ℤ} (ht : t ≠ 0) (h1 : F' * P * W ≡ t * W [ZMOD t * 243])
  (h2 : F' * W ≡ -(t * S) [ZMOD t * 243]) : P * S + W ≡ 0 [ZMOD 243]
```

- `A268298.geo_result` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_result {p k r W : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hl : 2 * p ^ (r + 2) < 3 * 3 ^ (k + 1))
  (hw : ∀ (i : ℕ), 0 < i → i ≤ r + 1 → i ∣ W) (hw' : 18 ∣ W) (he : a (3 ^ k * p ^ (r + 2)) = 1) :
  geoExact p W (r + 2) ≡ 0 [ZMOD 243]
```

### [`GeoLift.lean`](lean/GeoLift.lean)

**verified (not standalone, imports `Long1197.lean`).**

- `A268298.three_lift_diff` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.three_lift_diff {x y : ℤ} {d : ℕ} (hd : 0 < d) (h : x ≡ y [ZMOD 3 ^ d]) : x ^ 3 ≡ y ^ 3 [ZMOD 3 ^ (d + 1)]
```

- `A268298.three_power_diff` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.three_power_diff {x y : ℤ} {d i a : ℕ} (hd : 0 < d) (h : x ≡ y [ZMOD 3 ^ d]) (hi : 3 ^ a ∣ i) :
  x ^ i ≡ y ^ i [ZMOD 3 ^ (d + a)]
```

- `A268298.geom_triple_diff` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_triple_diff {x y : ℤ} {d : ℕ} (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3]) (h : x ≡ y [ZMOD 3 ^ d]) :
  3 ∣ 1 + x + x ^ 2 ∧ 1 + x + x ^ 2 ≡ 1 + y + y ^ 2 [ZMOD 3 ^ (d + 1)]
```

- `A268298.geom_lift` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_lift {x y : ℤ} {m b d : ℕ} (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3]) (h : x ≡ y [ZMOD 3 ^ d])
  (hm : 3 ^ b ∣ m) : 3 ^ b ∣ ∑ i ∈ range m, x ^ i ∧ ∑ i ∈ range m, x ^ i ≡ ∑ i ∈ range m, y ^ i [ZMOD 3 ^ (d + b)]
```

### [`GeoPeriod.lean`](lean/GeoPeriod.lean)

**verified (not standalone, imports `GeoCalc.lean`).**

- `A268298.quotient_geom_eq` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.quotient_geom_eq (x n : ℕ) : quotientGeom x n = geom243 (x + 243) n
```

- `A268298.quotient_geom_mod` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.quotient_geom_mod {x y : ℕ} (h : x ≡ y [MOD 243]) (n : ℕ) : quotientGeom (x % 243) n ≡ geom243 y n [MOD 243]
```

- `A268298.geom243_period` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom243_period {x : ℕ} (h : ¬3 ∣ x) (n k : ℕ) : geom243 x (n + 486 * k) ≡ geom243 x n [MOD 243]
```

- `A268298.short_geom` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.short_geom {x y : ℕ} (h : ¬3 ∣ y) (hx : x ≡ y [MOD 243]) (n : ℕ) : shortGeom x n ≡ geom243 y n [MOD 243]
```

- `A268298.geoWeight_eq` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geoWeight_eq {W i : ℕ} (hi : i ∣ W) (p : ℕ) : geoWeight p W i * (↑p ^ i - 1) = ↑p ^ W - 1
```

- `A268298.geoWeight_mod` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geoWeight_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (W i : ℕ) :
  ↑(shortGeom (x ^ i) (W / i)) ≡ geoWeight p W i [ZMOD 243]
```

- `A268298.geoTable_mod` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geoTable_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (W r n : ℕ) :
  ↑(geoTable x W r n) ≡ ∑ j ∈ range n, ↑p ^ (r - (j + 1)) * geoWeight p W (j + 1) [ZMOD 243]
```

- `A268298.geoValue_mod` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geoValue_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (hx' : 0 < x) (W r : ℕ) :
  ↑(geoValue x W r) ≡ geoExact p W r [ZMOD 243]
```

- `A268298.geo_nonzero` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_nonzero {p W r c : ℕ} (h : ¬3 ∣ p) (hc : p % 3 = c)
  (ht : ∀ (x : Fin 243), ↑x % 3 = c → geoValue (↑x + 243) W r % 243 ≠ 0) : ¬geoExact p W r ≡ 0 [ZMOD 243]
```

### [`GeoTransfer.lean`](lean/GeoTransfer.lean)

**verified (not standalone, imports `GeoBoth.lean`).**

- `A268298.geo_transfer` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geo_transfer {p q W j d r : ℕ} (hp : ↑p ^ 2 ≡ 1 [ZMOD 3]) (hq : ↑q ^ 2 ≡ 1 [ZMOD 3]) (h : ↑p ≡ ↑q [ZMOD 3 ^ d])
  (hd : 0 < d) (hw : 0 < W) (hW : 3 ^ j ∣ W) (hi : ∀ (i : ℕ), 0 < i → i < r → i ∣ W) (hr : 2 * r ∣ W) :
  ↑q ^ r * geoOddExact p W r ≡ ↑p ^ r * geoOddExact q W r [ZMOD 3 ^ (j + d)]
```

### [`GeomTower.lean`](lean/GeomTower.lean)

**verified (not standalone, imports `Fourteenth.lean`).**

- `A268298.geom_three` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_three (x : ℤ) (n : ℕ) : ∑ i ∈ range (3 * n), x ^ i = (∑ i ∈ range n, x ^ i) * (1 + x ^ n + x ^ (2 * n))
```

- `A268298.geom_tower` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_tower {a b n : ℕ} {x : ℤ} (ha : 0 < a) (hx : 3 ^ a ∣ x - 1) (hn : 3 ^ b ∣ n) :
  ∑ i ∈ range n, x ^ i ≡ ↑n [ZMOD 3 ^ (a + b)]
```

### [`GroupOdd.lean`](lean/GroupOdd.lean)

**verified (not standalone, imports `Groups.lean`).**

- `A268298.group_odd` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.group_odd {p q i s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h5 : 5 ≤ q) (hl : q ^ (2 * i + 1) < p)
  (hi : 0 < i) (hs : 0 < s) : a (q ^ (2 * i + 1) * p ^ (2 * s)) ≠ 1
```

- `A268298.separated_powers` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.separated_powers {p q b r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h5 : 5 ≤ q) (hb : 0 < b) (hr : 2 ≤ r)
  (hl : q ^ b < p) : a (q ^ b * p ^ r) ≠ 1
```

### [`Groups.lean`](lean/Groups.lean)

**verified (not standalone, imports `GapOdd.lean`).**

- `A268298.group_previous` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.group_previous {p q a r i s x : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q ^ a < p) (hi : 0 < i)
  (hia : i ≤ a) (hd : x ∣ q ^ a * p ^ r) (hx : x < q ^ i * p ^ s) : q * x ≤ q ^ i * p ^ s
```

- `A268298.group_square` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.group_square {p q i s k : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hl : q ^ (2 * i) < p) (hi : 0 < i)
  (ht : 3 ^ (k + 1) < q) : a (3 ^ k * (q ^ (2 * i) * p ^ (2 * s))) ≠ 1
```

### [`Half.lean`](lean/Half.lean)

**verified (not standalone, imports `Second.lean`).**

- `A268298.interior_half` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.interior_half {p t s r : ℕ} (hp : Nat.Prime p) (ht : 0 < t) (hs : 0 < s) (hr : 2 * s ≤ r + 3) (L : ℕ) :
  ↑p ^ s ∣ interior p r t L
```

- `A268298.endpoint_half` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.endpoint_half {p k L s r : ℕ} (hp : Nat.Prime p) (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L * p ^ (r + 2))
  (hs : 0 < s) (hr : 2 * s ≤ r + 3) (he : a (3 ^ k * (L * p ^ (r + 2))) = 1) :
  ↑p ^ s ∣ boundary p (r + 2) (3 ^ (k + 1)) L
```

### [`Harmonic.lean`](lean/Harmonic.lean)

**verified (not standalone, imports `GeomTower.lean`).**

- `A268298.harmonic_dvd` · line 7 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.harmonic_dvd {l : ℕ} (hl : 0 < l) (hu : l ≤ 68) : l ∣ harmonicBase
```

- `A268298.harmonic_check` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_check {L : ℕ} (hl : 0 < L) (hu : L ≤ 68) (h : L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) :
  ¬81 ∣ ∑ i ∈ range L, harmonicBase / (i + 1)
```

- `A268298.geom_power_dvd` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_power_dvd {l a : ℕ} {x : ℤ} (hx : 3 ∣ x - 1) (ha : 3 ^ a ∣ l) : 3 ^ (1 + a) ∣ x ^ l - 1
```

- `A268298.geom_harmonic` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.geom_harmonic {x : ℤ} {l n : ℕ} (hx : 3 ∣ x - 1) (hn : l * n = harmonicBase) :
  ∑ i ∈ range n, (x ^ l) ^ i ≡ ↑n * x ^ l [ZMOD 81]
```

### [`HarmonicAlg.lean`](lean/HarmonicAlg.lean)

**verified (not standalone, imports `HarmonicCheckOdd.lean`).**

- `A268298.odd_endpoint_algebra` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_endpoint_algebra {y f z t : ℤ} {n H : ℕ} (hn : 0 < n) (hy : y ≡ 1 [ZMOD 3]) (hy' : y ≠ 1) (ht : t ≠ 0)
  (hz : z ≡ 1 [ZMOD 3]) (hf : f * (1 - y ^ n) = t * z)
  (hh : ((y ^ 2) ^ harmonicBase - 1) * f ≡ t * y ^ n * ↑H [ZMOD 81 * t]) : 81 ∣ n * H + 2 * harmonicBase
```

### [`HarmonicCheckOdd.lean`](lean/HarmonicCheckOdd.lean)

**verified (not standalone, imports `HarmonicFront.lean`).**

- `A268298.odd_harmonic_check` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_harmonic_check {L : ℕ} (hL : 0 < L) (hu : L ≤ 68)
  (h : 81 ∣ (2 * L + 1) * harmonicNat L + 2 * harmonicBase) : L = 8 ∨ L = 23 ∨ L = 25 ∨ L = 66
```

- `A268298.harmonic_transfer` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_transfer {n H : ℕ} {z : ℤ} (hn : 0 < n) (hz : z ≡ -↑n [ZMOD 3 ^ (1 + padicValNat 3 n)])
  (hh : z * ↑H ≡ 2 * ↑harmonicBase [ZMOD 81]) : 81 ∣ n * H + 2 * harmonicBase
```

### [`HarmonicForce.lean`](lean/HarmonicForce.lean)

**verified (not standalone, imports `HarmonicOdd.lean`).**

- `A268298.period_plus` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.period_plus {p d w i : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hd : 0 < d) (hd1 : 3 ∣ p ^ d - 1)
  (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (hi : 0 < i) (h : 3 ^ (padicValNat 3 (p ^ d - 1) + w) ∣ p ^ i + 1) :
  d * 3 ^ w ∣ 2 * i
```

- `A268298.odd_harmonic_force` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_harmonic_force {p k r w L : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (ho : Odd p) (hc : p ≡ 2 [MOD 3])
  (hr : Odd r) (ht : 27 * p ^ (r - 1) ≤ 3 ^ (k + 1)) (hu : 3 ^ (k + 1) < p ^ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) (hL : 23 ≤ L) (hL' : L ≤ 68) (hlo : 2 * 3 ^ w * L ≤ r - 1)
  (hhi : r - 1 < 2 * 3 ^ w * (L + 1)) : r = 3 ^ w * (2 * L + 1)
```

### [`HarmonicFront.lean`](lean/HarmonicFront.lean)

**verified (not standalone, imports `HarmonicPure.lean`).**

- `A268298.harmonic_front` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_front {p k r u L d w : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (ho : Odd p) (hd : 0 < d)
  (hd1 : 3 ∣ p ^ d - 1) (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (he : u = d * 3 ^ w) (hL : 0 < L) (hL' : L ≤ 68)
  (hr : u * L ≤ r - 1) (ht : 27 * p ^ (r - 1) ≤ 3 ^ (k + 1)) (hr' : r - 1 < u * (L + 1)) (hr0 : 1 < r)
  (ha : a (3 ^ k * p ^ r) = 1) :
  (↑p ^ (u * harmonicBase) - 1) * F (p ^ r) (3 ^ (k + 1)) ≡
    -↑(3 ^ (k + 1)) * ↑p ^ r * ↑(∑ j ∈ range L, harmonicBase / (j + 1)) [ZMOD 81 * ↑(3 ^ (k + 1))]
```

### [`HarmonicOdd.lean`](lean/HarmonicOdd.lean)

**verified (not standalone, imports `HarmonicAlg.lean`).**

- `A268298.odd_top_length` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.odd_top_length {p k r w L : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (ho : Odd p) (hc : p ≡ 2 [MOD 3]) (hr : 1 < r)
  (ht : 27 * p ^ (r - 1) ≤ 3 ^ (k + 1)) (hu : 3 ^ (k + 1) < p ^ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) (hL : 0 < L) (hL' : L ≤ 68) (hn : r = 3 ^ w * (2 * L + 1)) :
  L = 8 ∨ L = 23 ∨ L = 25 ∨ L = 66
```

### [`HarmonicPeriod.lean`](lean/HarmonicPeriod.lean)

**verified (not standalone, imports `HarmonicSum.lean`).**

- `A268298.harmonic_period` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_period {p k r u L d w : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (ho : Odd p) (hd : 0 < d)
  (hd1 : 3 ∣ p ^ d - 1) (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (he : u = d * 3 ^ w) (hL : 0 < L) (hL' : L ≤ 68)
  (hgood : L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) (hr : u * L ≤ r) (ht : 27 * p ^ (u * L) ≤ 3 ^ (k + 1))
  (h1 : ∀ (i : ℕ), u * (L + 1) ≤ i → i ≤ r → 3 ^ (k + 1) * p ^ (r - i) + 1 < p ^ i)
  (h2 :
    ∀ (i : ℕ),
      u * L < i → i ≤ r → p ^ i + 1 < 3 ^ (k + 1) * p ^ (r - i) ∨ ¬3 ^ (padicValNat 3 (p ^ d - 1) + w) ∣ p ^ i + 1) :
  a (3 ^ k * p ^ r) ≠ 1
```

### [`HarmonicPure.lean`](lean/HarmonicPure.lean)

**verified (not standalone, imports `HarmonicTop.lean`).**

- `A268298.harmonic_pure` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_pure {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) : p ≡ 1 [MOD 3] ∧ (r = 8 ∨ r = 23) ∨ p ≡ 2 [MOD 3] ∧ (Odd r ∨ r = 16 ∨ r = 46)
```

### [`HarmonicScale.lean`](lean/HarmonicScale.lean)

**verified (not standalone, imports `Harmonic.lean`).**

- `A268298.harmonic_good` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_good {t g y n : ℕ} (hy : 1 < y) (hu : y + 1 < t * g) (hz : F (t * g - 1) (y - 1) ≡ 1 [ZMOD 81])
  (hgeom : ∑ i ∈ range n, ↑y ^ i ≡ ↑n * ↑y [ZMOD 81]) : (↑y ^ n - 1) * G (t * g) y ≡ -↑t * ↑g * ↑y * ↑n [ZMOD 81 * ↑t]
```

- `A268298.harmonic_weight` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_weight {p k u l r n : ℕ} (hp : 1 < p) (ho : Odd p) (hu : 0 < u) (hd : 3 ∣ p ^ u - 1) (hl : 0 < l)
  (hr : u * l ≤ r) (hn : l * n = harmonicBase) (ht : 27 * p ^ (u * l) ≤ 3 ^ (k + 1)) :
  (↑p ^ (u * harmonicBase) - 1) * G (3 ^ (k + 1) * p ^ (r - u * l)) (p ^ (u * l)) ≡ -↑(3 ^ (k + 1)) * ↑p ^ r * ↑n [ZMOD
    81 * ↑(3 ^ (k + 1))]
```

### [`HarmonicSum.lean`](lean/HarmonicSum.lean)

**verified (not standalone, imports `HarmonicScale.lean`).**

- `A268298.harmonic_other` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_other {k b g y : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g) (hd : 3 ^ (b + 3) ∣ D)
  (h1 : 3 ^ (k + 1) * g + 1 < y ∨ ¬3 ^ b ∣ y - 1) (h2 : y + 1 < 3 ^ (k + 1) * g ∨ ¬3 ^ b ∣ y + 1) :
  D * G (3 ^ (k + 1) * g) y ≡ 0 [ZMOD 81 * ↑(3 ^ (k + 1))]
```

- `A268298.harmonic_factor` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_factor {p d w u : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hd : 0 < d) (hd1 : 3 ∣ p ^ d - 1)
  (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (h : u = d * 3 ^ w) :
  3 ^ (padicValNat 3 (p ^ d - 1) + w + 3) ∣ ↑p ^ (u * harmonicBase) - 1
```

- `A268298.harmonic_sum` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_sum {f : ℕ → ℤ} {r u L : ℕ} {c z : ℤ} (hu : 0 < u) (hr : u * L ≤ r)
  (h0 : ∀ i ≤ r, (∀ j < L, i ≠ u * (j + 1)) → f i ≡ 0 [ZMOD z])
  (h1 : ∀ j < L, f (u * (j + 1)) ≡ c * ↑(harmonicBase / (j + 1)) [ZMOD z]) :
  ∑ i ∈ range (r + 1), f i ≡ c * ↑(∑ j ∈ range L, harmonicBase / (j + 1)) [ZMOD z]
```

### [`HarmonicTop.lean`](lean/HarmonicTop.lean)

**verified (not standalone, imports `HarmonicPeriod.lean`).**

- `A268298.harmonic_length` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_length (N : ℕ) (hN : 23 ≤ N) : ∃ w L, 23 ≤ L ∧ L ≤ 68 ∧ 3 ^ w * L ≤ N ∧ N < 3 ^ w * (L + 1)
```

- `A268298.harmonic_top` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.harmonic_top {p k r d : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (ho : Odd p) (hd : 0 < d) (hd1 : 3 ∣ p ^ d - 1)
  (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (hr : d < r) (ht : 27 * p ^ (r - 1) ≤ 3 ^ (k + 1)) (hu : 3 ^ (k + 1) < p ^ r)
  (he : ¬3 ∣ p ^ r + 1) (ha : (r - 1) / d ≠ 2 ∧ (r - 1) / d ≠ 7 ∧ (r - 1) / d ≠ 22) : a (3 ^ k * p ^ r) ≠ 1
```

### [`HighPower.lean`](lean/HighPower.lean)

**verified (not standalone, imports `Unique.lean`).**

- `A268298.three_period` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.three_period {p d i a : ℕ} (hp : 1 < p) (hp3 : ¬3 ∣ p) (hd : 0 < d) (hd1 : 3 ∣ p ^ d - 1)
  (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (hi : 0 < i) :
  3 ^ (padicValNat 3 (p ^ d - 1) + a) ∣ p ^ i - 1 ↔ d * 3 ^ a ∣ i
```

- `A268298.high_power_gap` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.high_power_gap {p k r d a : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (ho : Odd p) (hd : 0 < d) (hd1 : 3 ∣ p ^ d - 1)
  (hd2 : ∀ (n : ℕ), 3 ∣ p ^ n - 1 → d ∣ n) (hj : d * 3 ^ a < r) (hj' : r ≤ 2 * (d * 3 ^ a)) (he : ¬3 ∣ p ^ r + 1)
  (ht : p ^ (r - 1) < 3 ^ (k + 1)) (hm : 3 ^ (k + 1) < p ^ r) : OMA.S_oeis_a268298.a (3 ^ k * p ^ r) ≠ 1
```

- `A268298.three_two_period` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.three_two_period {p : ℕ} (hp : 1 < p) (hm : p ≡ 2 [MOD 3]) : 3 ∣ p ^ 2 - 1 ∧ ∀ (n : ℕ), 3 ∣ p ^ n - 1 → 2 ∣ n
```

- `A268298.three_classes` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.three_classes {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) : p ≡ 1 [MOD 3] ∨ p ≡ 2 [MOD 3]
```

- `A268298.cofactor_fourth` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.cofactor_fourth {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℕ) : a (3 ^ k * p ^ 4) ≠ 1
```

### [`Ineq.lean`](lean/unverified/Ineq.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

- `semi_ineq` · line 1 · unverified · axioms unavailable

```lean
lemma semi_ineq {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime)
    (hl : 3*p < q) :
    A p q ≠ B' p q + (p*q).choose 2
```

### [`InteriorEven.lean`](lean/InteriorEven.lean)

**verified (not standalone, imports `Sixth.lean`).**

- `A268298.even_second_digit` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_second_digit {p k s v : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 3 ≤ s)
  (ht : 3 ^ (k + 1) < p ^ (2 * s - 1)) (hv : 3 ^ (k + 1) = 1 + p ^ s * v) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  v + 1 ≡ p [MOD p ^ 2]
```

- `A268298.even_middle_exclude` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_middle_exclude {p k s m : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (hs : 4 ≤ s) (hm : 2 * s = s + 2 + 2 * m)
  (hl : 2 * p ^ (s + 2) < 3 * 3 ^ (k + 1)) (hu : 2 * 3 ^ (k + 1) < 3 * p ^ (s + 2)) (he : a (3 ^ k * p ^ (2 * s)) = 1) :
  False
```

### [`Isolated.lean`](lean/Isolated.lean)

**verified (not standalone, imports `Lucas.lean`).**

- `A268298.avoid_product` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.avoid_product {q u v : ℕ} (hu : 1 < u) (hv : 1 < v) (hd : q ∣ u * v + 1) (h : u * v + 1 < q ^ 2) : ¬q ∣ v - 1
```

- `A268298.avoid_product'` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.avoid_product' {q u v : ℕ} (hu : 1 < u) (hv : 1 < v) (hd : q ∣ u * v + 1) (h : u * v + 1 < q ^ 2) : ¬q ∣ v + 1
```

- `A268298.reduced_unit` · line 27 · verified · axioms `propext`

```lean
A268298.reduced_unit {q u : ℕ} (hq : 2 < q) : reducedG q u 1 = 0
```

- `A268298.isolatedG` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.isolatedG {q u v : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 0 < v) (hd : q ∣ u * v + 1) (h : u * v + 1 < q ^ 2) :
  reducedG q u v = if u = 1 then -1 else 0
```

- `A268298.isolated_three` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.isolated_three {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 3 ^ (k + 1) ∣ M + 1) (h : M + 1 < (3 ^ (k + 1)) ^ 2) :
  a (3 ^ k * M) ≡ 0 [ZMOD 3]
```

- `A268298.reduced_single` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.reduced_single {q t L : ℕ} (hq : 2 < q) (ht : 1 < t) (hL : 0 < L) (hd : q ∣ t * L + 1) (h : t * L + 1 < q ^ 2) :
  reduced q t L = 1
```

- `A268298.isolated_prime` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.isolated_prime {p r k L : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hc : L.Coprime p) (hL : 0 < L)
  (h3 : ¬3 ∣ L * p ^ r) (hr : 0 < r) (hd : p ^ r ∣ 3 ^ (k + 1) * L + 1) (h : 3 ^ (k + 1) * L + 1 < (p ^ r) ^ 2) :
  a (3 ^ k * (L * p ^ r)) ≡ 2 [ZMOD ↑p]
```

### [`LargeEven.lean`](lean/LargeEven.lean)

**verified (not standalone, imports `OneTail.lean`).**

- `A268298.even_twice_general` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_twice_general {p d k : ℕ} (hp : 0 < p) (hd : 5 ≤ d) (h3 : ¬3 ∣ 2 * d * p) (hl : 3 ^ (k + 1) * (2 * d) < p)
  (hu : p ≤ 2 * (3 ^ (k + 1) * (2 * d)))
  (hsml : ∀ (x y : ℕ), x * y = 2 * d * p → x ≠ p → x ≠ 2 * p → x ≤ 2 * d ∨ 3 * y ≤ 2 * d) : a (3 ^ k * (2 * d * p)) ≠ 1
```

- `A268298.large_even_twice` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_even_twice {p d k : ℕ} (hp : Nat.Prime p) (hd : 5 ≤ d) (h3 : ¬3 ∣ 2 * d * p)
  (hl : 3 ^ (k + 1) * (2 * d) < p) (hu : p ≤ 2 * (3 ^ (k + 1) * (2 * d))) : a (3 ^ k * (2 * d * p)) ≠ 1
```

### [`LargeOdd.lean`](lean/LargeOdd.lean)

**verified (not standalone, imports `Middle.lean`).**

- `A268298.prime_cofactor_pair` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.prime_cofactor_pair {p x y L : ℕ} (hp : Nat.Prime p) (hxy : x * y = L * p) : p ∣ x ∧ y ∣ L ∨ p ∣ y ∧ x ∣ L
```

- `A268298.larger_minFac` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.larger_minFac {p L k : ℕ} (hp : Nat.Prime p) (hL : 1 < L) (ho : Odd L) (h3 : ¬3 ∣ L) (hu : 3 ^ (k + 1) * L < p)
  (he : a (3 ^ k * (L * p)) = 1) : 3 ^ (k + 1) < L.minFac
```

### [`LargeWindow.lean`](lean/LargeWindow.lean)

**verified (not standalone, imports `UniversalWindow.lean`).**

- `A268298.large_factor_rest` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_factor_rest {p L t x y : ℕ} (hp : Nat.Prime p) (hL : 1 < L) (ht : t < L.minFac) (hxy : x * y = L * p)
  (hx : x ≠ p) (hx' : x ≠ L) : min (t * y) x < L
```

- `A268298.large_factor_window` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_factor_window {k p L : ℕ} (hp : Nat.Prime p) (hL : 1 < L) (ho : Odd L) (h3 : ¬3 ∣ L)
  (ht : 256 ≤ 3 ^ (k + 1)) (hu : 3 ^ (k + 1) * L < p) (he : a (3 ^ k * (L * p)) = 1) :
  2 * L < p + 1 - 3 ^ (k + 1) * L ∧ 2 * (p + 1 - 3 ^ (k + 1) * L) < 5 * L
```

### [`Larger.lean`](lean/Larger.lean)

**verified (not standalone, imports `Mixed.lean`).**

- `A268298.central_prime` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_prime {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) : 2 * central 3 q = -↑q * (↑q - 4) * (↑q + 1)
```

- `A268298.central_unit` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.central_unit {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p) : ¬↑p ∣ central 3 q
```

- `A268298.pair_v` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.pair_v {p q v s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p) (hs : 0 < s)
  (he : 3 * q - 1 = p ^ s * v) : v = 2 ∧ 3 * q = 2 * p + 1
```

- `A268298.mixed_even_done` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mixed_even_done {p q s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p) (hs : 0 < s) :
  a (q * p ^ (2 * s)) ≠ 1
```

- `A268298.odd_unit` · line 80 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.odd_unit {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p) (hlt : p < 3 * q) :
  ¬↑p ∣ 3 * ↑q + ↑(3 * q / p) + 3 - ↑q
```

- `A268298.mixed_odd_done` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mixed_odd_done {p q s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hqp : q < p) (hs : 0 < s) :
  a (q * p ^ (2 * s + 1)) ≠ 1
```

- `A268298.larger_power` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.larger_power {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hqp : q < p) (r : ℕ) :
  a (q * p ^ r) ≠ 1
```

### [`LastLucas.lean`](lean/LastLucas.lean)

**verified (not standalone, imports `NullPower.lean`).**

- `A268298.last_floor` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.last_floor {p t b : ℕ} (hp : 5 ≤ p) (hb : 0 < b) (hl : p ^ b * p + 2 * t ≤ t * p)
  (hu : 2 * (t * p) < 2 * (p ^ b * p) + 5 * t) : (p ^ (b + 1) - 2) / t = p - 3
```

- `A268298.last_lucas` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.last_lucas {p k b : ℕ} (hp : 5 ≤ p) (hb : 0 < b) (hl : p ^ b * p + 2 * 3 ^ (k + 1) ≤ 3 ^ (k + 1) * p)
  (hu : 2 * (3 ^ (k + 1) * p) < 2 * (p ^ b * p) + 5 * 3 ^ (k + 1)) (hc : ¬3 ∣ p) :
  3 ∣ F (3 ^ (k + 1) * p - 1) (p ^ (b + 1) - 1)
```

### [`LeaderNear.lean`](lean/LeaderNear.lean)

**verified (not standalone, imports `QuadWeight.lean`).**

- `A268298.Leader.eight` · line 5 · verified · axioms `propext`

```lean
A268298.Leader.eight {P w a : ℕ} {n : ℤ} (h : Leader P 3 w a n) : 8 ∣ a
```

- `A268298.Leader.near` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.Leader.near {P w v a c L : ℕ} {n m : ℤ} (h : Leader P 3 w a n) (g : Leader P 3 v c m) (hs : 11520000 ≤ P)
  (hl : 512 * L ^ 2 ≤ P) (hn : n ≤ ↑L * m) : 3 * a < 4 * c
```

### [`LengthEven.lean`](lean/LengthEven.lean)

**verified (not standalone, imports `LengthRange.lean`).**

- `A268298.even_length_bound` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.even_length_bound {k M A B s : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M) (hA : 0 < A) (hB : A ≤ B)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ M → A ≤ q ∧ q ≤ B) (hn : M.primeFactorsList.length = 2 * s + 2)
  (hg : 9 * B ^ s ≤ A ^ (s + 1)) (hc : B ^ (s + 1) ≤ 2 * A ^ (s + 1)) (he : a (3 ^ k * M) = 1) :
  2 * A ^ (s + 2) < 3 * (3 ^ (k + 1) * B ^ s)
```

- `A268298.balanced_length` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.balanced_length {k M A B n : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M) (hA : 18 ≤ A) (hB : A ≤ B)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ M → A ≤ q ∧ q ≤ B) (hn : M.primeFactorsList.length = n)
  (hc : B ^ (n / 2) ≤ 2 * A ^ (n / 2)) (he : a (3 ^ k * M) = 1) : A ^ (2 - n % 2) < 3 * 3 ^ (k + 1)
```

### [`LengthNine.lean`](lean/LengthNine.lean)

**verified (not standalone, imports `CrossNine.lean`).**

- `A268298.factor_lengths` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.factor_lengths {M A B x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x * y = M)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ M → A ≤ q ∧ q ≤ B) :
  x.primeFactorsList.length + y.primeFactorsList.length = M.primeFactorsList.length ∧
    A ^ x.primeFactorsList.length ≤ x ∧
      x ≤ B ^ x.primeFactorsList.length ∧ A ^ y.primeFactorsList.length ≤ y ∧ y ≤ B ^ y.primeFactorsList.length
```

- `A268298.length_spacing` · line 20 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.length_spacing {A B s i j : ℕ} (hA : 0 < A) (hB : A ≤ B) (hg : 9 * B ^ s ≤ A ^ (s + 1)) (hi : i ≤ s)
  (hj : i < j) : 9 * B ^ i ≤ A ^ j
```

- `A268298.close_lengths` · line 28 · verified · axioms `Quot.sound`, `propext`

```lean
A268298.close_lengths {A B s i j u v x y z w : ℕ} (hA : 0 < A) (hB : A ≤ B) (hg : 9 * B ^ s ≤ A ^ (s + 1))
  (hn : i + j ≤ 2 * s + 2) (hn' : i + j = u + v) (hx : A ^ i ≤ x) (hx' : x ≤ B ^ i) (hy : A ^ j ≤ y) (hy' : y ≤ B ^ j)
  (hz : A ^ u ≤ z) (hz' : z ≤ B ^ u) (hw : A ^ v ≤ w) (hw' : w ≤ B ^ v) (hxz : x < 9 * z) (hzx : z < 9 * x)
  (hyw : y < 9 * w) (hwy : w < 9 * y) : i = u
```

### [`LengthRange.lean`](lean/LengthRange.lean)

**verified (not standalone, imports `LengthNine.lean`).**

- `A268298.length_window` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.length_window {k M A B s : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M) (hA : 0 < A) (hB : A ≤ B)
  (h : ∀ (q : ℕ), Nat.Prime q → q ∣ M → A ≤ q ∧ q ≤ B) (hn : M.primeFactorsList.length ≤ 2 * s + 2)
  (hg : 9 * B ^ s ≤ A ^ (s + 1)) (he : a (3 ^ k * M) = 1) :
  ∃ i j,
    i + j = M.primeFactorsList.length ∧ 2 * A ^ i < 3 * (3 ^ (k + 1) * B ^ j) ∧ 2 * (3 ^ (k + 1) * A ^ j) < 3 * B ^ i
```

### [`Lift.lean`](lean/Lift.lean)

**verified (not standalone, imports `Half.lean`).**

- `A268298.choose_tail` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_tail {p a x i : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hx : p ^ a ∣ x) (hi : 2 ≤ i) :
  p ^ (a + 2) ∣ p ^ i * x.choose i
```

- `A268298.frob_err_zero` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.frob_err_zero {p : ℕ} (hp : Nat.Prime p) (A : ℤ[X]) (y : ℕ) :
  (((X + 1) ^ p - (X ^ p + 1)) * (expand ℤ p) A).coeff (y * p) = 0
```

- `A268298.choose_lift_strong` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.choose_lift_strong {p x a : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hx : p ^ a ∣ x) (y : ℕ) :
  ↑((x * p).choose (y * p)) ≡ ↑(x.choose y) [ZMOD ↑p ^ (a + 2)]
```

### [`LimitTry.lean`](lean/LimitTry.lean)

**verified (not standalone, imports `FortyFinish.lean`).**

- `A268298.large_window_fail` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_window_fail {p k r : ℕ} (hp : Nat.Prime p) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) (he : a (3 ^ k * p ^ r) = 1) : largeWindowTest p r ≠ true
```

- `A268298.top_limit` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.top_limit
  (large_check_16 :
    ∀ (i : Fin 729), largeWindowTest (19683 * ↑i + 275) 16 = true ∧ largeWindowTest (19683 * ↑i + 13826) 16 = true)
  (large_check_423 :
    ∀ (u : Fin 27) (i : Fin 729),
      have v := ↑u * 729 + ↑i;
      largeWindowTest (729 * v + 155) 423 = true ∧ largeWindowTest (729 * v + 359) 423 = true)
  {p k r : ℕ} (hp : Nat.Prime p) (hp' : 41 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) :
  14348907 ≤ p ∧ (r = 16 ∧ (p % 19683 = 275 ∨ p % 19683 = 13826) ∨ r = 423 ∧ (p % 729 = 155 ∨ p % 729 = 359))
```

### [`LocalBound.lean`](lean/LocalBound.lean)

**verified (not standalone, imports `LocalRaw.lean`).**

- `A268298.local_estimate` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R) (hc : ∀ n ∈ S, localCases R (localLog R) n) :
  ↑(#S) ≤ 800000000 * ↑R ^ 36 * localLog R ^ 6
```

### [`LocalBranch.lean`](lean/LocalBranch.lean)

**verified (not standalone, imports `LocalWeight.lean`).**

- `A268298.local_branch` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_branch {R g h x y : ℕ} {L : ℝ} (hR : 0 < R) (e : EntPair (R ^ 48) L g h x y) (hne : y ≤ 2 * x)
  (hn : ¬localBox (↑g) (↑h) L (↑g * ↑R ^ 12) ↑y ↑x) :
  ∃ D, ↑g * ↑R ^ 12 ≤ D ∧ g ≤ (R ^ 2) ^ 2 ∧ (↑(g * y) - ↑(g * x)) * D ^ 2 ≤ ↑R ^ 48 ∧ LocalWing (↑g) (↑h) L D ↑x ↑y
```

### [`LocalCard.lean`](lean/LocalCard.lean)

**verified (not standalone, imports `LocalRise.lean`).**

- `A268298.local_card` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_card {g r L B : ℝ} {T : Finset ℕ} (hg : 0 < g) (hr : 0 < r) (hl : 1 ≤ L) (hb : g * r ≤ B)
  (ht : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → g * (r * ↑j - r * ↑i) ≤ 3888 * L * B) : ↑(#T) ≤ 3889 * L * B / (g * r)
```

- `A268298.local_count` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_count {g h L B r y : ℝ} {T : Finset ℕ} (hg : 0 < g) (hr : 0 < r) (hl : 1 ≤ L) (hb : g * r ≤ B)
  (ht : ∀ i ∈ T, localBox g h L B (r * ↑i) y) : ↑(#T) ≤ 15556 * L * B / (g * r)
```

### [`LocalCases.lean`](lean/LocalCases.lean)

**verified (not standalone, imports `LocalClose.lean`).**

- `A268298.local_count_short` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_count_short {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L) (hc : ∀ n ∈ S, localShort R L n) :
  ↑(#S) ≤ ↑(R ^ 36) * (72 * L + 1) * (1 + Real.log ↑(R ^ 36)) * (1 + Real.log ↑(R ^ 36))
```

- `A268298.local_short_choice` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_short_choice {R g h x y : ℕ} {L : ℝ} (hr : 0 < R) (e : EntPair (R ^ 48) L g h x y)
  (hu : R ^ 12 ≤ g ∨ g * (y - x) ≤ R ^ 12) : g * (x * (y - x)) ≤ R ^ 36
```

### [`LocalClose.lean`](lean/LocalClose.lean)

**verified (not standalone, imports `LocalBranch.lean`).**

- `A268298.local_close` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_close {R g h x y n c : ℕ} {L : ℝ} (hr : 0 < R) (hl : 1 ≤ L) (hp : 0 < 3 * n) (hu : 3 * n ≤ R ^ 48)
  (hl' : Real.log (2 * ↑(3 * n)) ≤ L) (he : 3 * n = g * y * (h * x)) (e : EntPair (R ^ 48) L g h x y)
  (hm : magClose (3 * n) (g * x) (g * y)) (hh : magThird (3 * n) (g * x) (g * y) c) (hd : R ^ 12 < g * (y - x))
  (hne : y ≤ 2 * x) (ht : Tight (R ^ 3) L (↑h / ↑g)) (hn : ¬localBox (↑g) (↑h) L (↑g * ↑R ^ 12) ↑y ↑x) :
  localCluster R L n
```

### [`LocalEnt.lean`](lean/LocalEnt.lean)

**verified (not standalone, imports `DyThAll.lean`).**

- `A268298.bin_entropy_scale` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.bin_entropy_scale {a b t : ℝ} (ha : 0 < a) (hb : a < b) (ht : 0 < t) :
  binEntropy (t * a) (t * b) = t * binEntropy a b
```

- `A268298.ent_diff_scale` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.ent_diff_scale {g h x y t : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y) (hl : g * y < h * x) (ht : 0 < t) :
  entDiff g h (t * x) (t * y) = t * entDiff g h x y
```

- `A268298.local_ent_y` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_ent_y {g h x u y L B : ℝ} (hg : 0 < g) (hx : 0 < x) (hu : x < u) (huy : u ≤ y) (hy : g * y < h * x)
  (hy' : y ≤ 18 * u) (h1 : |entDiff g h x u| ≤ L) (h2 : |entDiff g h x y| ≤ L) (hu' : u ^ 2 ≤ B * (u - x) ^ 2) :
  g * (y - u) ≤ 3888 * L * B
```

### [`LocalFar.lean`](lean/LocalFar.lean)

**verified (not standalone, imports `LocalRoute.lean`).**

- `A268298.local_far_y` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_far_y {R g h x u y : ℕ} {L : ℝ} (e : EntPair (R ^ 48) L g h x u) (e' : EntPair (R ^ 48) L g h x y)
  (huy : u ≤ y) (hr : 0 < R) (hu : x ≤ R ^ 6 * (u - x)) : ↑y ≤ ↑u + 15552 * L * ↑R ^ 12 / ↑g
```

- `A268298.local_far_card` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_far_card {R g h x : ℕ} {L : ℝ} (hr : 0 < R) (hl : 0 ≤ L) (hg : 1 ≤ g) (hgr : g ≤ R ^ 12) (T : Finset ℕ)
  (ht : ∀ i ∈ T, EntPair (R ^ 48) L g h x i ∧ x ≤ R ^ 6 * (i - x)) : ↑(#T) ≤ (15552 * L + 1) * ↑R ^ 12 / ↑g
```

### [`LocalLeaf.lean`](lean/LocalLeaf.lean)

**verified (not standalone, imports `LocalCard.lean`).**

- `A268298.local_leaf_card` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_leaf_card {R g h z r s l : ℕ} {L : ℝ} {S : Finset ℕ} (hl : 1 ≤ L) (hg : 0 < g) (hr : 0 < r)
  (hc : ∀ n ∈ S, localLeaf R L g h z r s l n) : ↑(#S) ≤ 435568 * L ^ 2 * ↑R ^ 36 / ↑g / ↑r / ↑s / ↑l
```

### [`LocalLevel.lean`](lean/LocalLevel.lean)

**verified (not standalone, imports `LocalBound.lean`).**

- `A268298.local_square_card` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_square_card {R : ℕ} {S : Finset ℕ} (hc : ∀ n ∈ S, n ≤ R ^ 48 ∧ squareOrTriple n) :
  ↑(#S) ≤ 2 * (↑R ^ 24 + 1)
```

- `A268298.local_level` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_level {n R : ℕ} (hr : 2 ≤ R) (hR : localLog R < ↑R ^ 12) (hu : 3 * n ≤ R ^ 48) (he : a n = 1) :
  localCases R (localLog R) n ∨ squareOrTriple n
```

- `A268298.level_three_quarters` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.level_three_quarters {N R : ℕ} (hr : 2 ≤ R) (hn : 3 * N ≤ R ^ 48) :
  ↑(#({n ∈ range N | a n = 1})) ≤ 800000004 * ↑R ^ 36 * (16 + 4 * Real.log (18 * ↑R ^ 48)) ^ 6
```

### [`LocalLong.lean`](lean/LocalLong.lean)

**verified (not standalone, imports `LocalFar.lean`).**

- `A268298.local_long_card` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_long_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L) (hc : ∀ n ∈ S, localLong R L n) :
  ↑(#S) ≤ 18 * ↑R ^ 24 * ((15552 * L + 1) * ↑R ^ 12) * (1 + Real.log (18 * ↑R ^ 24)) * (1 + Real.log (↑R ^ 12))
```

### [`LocalMake.lean`](lean/LocalMake.lean)

**verified (not standalone, imports `LocalSum.lean`).**

- `A268298.LocalWing.enlarge` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.enlarge {g h L B D x y : ℝ} (w : LocalWing g h L D x y) (hD : D ≤ B) : LocalWing g h L B x y
```

- `A268298.local_ordered` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_ordered {R g h x y n c z r s : ℕ} {L D : ℝ} (he : 3 * n = g * h * x * y) (hz : z ∣ g * h) (hp : 0 < g * h)
  (hc : c = z * r * s) (hl : r ≤ s) (hx : r ∣ x) (hy : s ∣ y) (hd : 0 < c) (hu : c ≤ R ^ 24) (hn : c ≠ g * y)
  (hgy : g * y ≤ R ^ 24) (hw : |↑c - ↑g * ↑y| * D ≤ 14 * L * ↑R ^ 36) (hD : ↑g * ↑R ^ 12 ≤ D)
  (ha : localBox (↑g) (↑h) L D ↑x ↑y) : localGroup R L g h n
```

- `A268298.local_from` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_from {R g h x y n c : ℕ} {L D : ℝ} (he : 3 * n = g * h * x * y) (hp : 0 < g * h) (hc : c ∣ 3 * n)
  (hd : 0 < c) (hu : c ≤ R ^ 24) (h1 : c ≠ g * x) (h2 : c ≠ g * y) (hx : g * x ≤ R ^ 24) (hy : g * y ≤ R ^ 24)
  (hw : |↑c - ↑g * ↑x| * D ≤ 14 * L * ↑R ^ 36) (hw' : |↑c - ↑g * ↑y| * D ≤ 14 * L * ↑R ^ 36) (hD : ↑g * ↑R ^ 12 ≤ D)
  (ha : LocalWing (↑g) (↑h) L D ↑x ↑y) : localGroup R L g h n
```

### [`LocalNarrow.lean`](lean/LocalNarrow.lean)

**verified (not standalone, imports `LocalLong.lean`).**

- `A268298.local_narrow_row` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_narrow_row {R g x : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L) (hg : 0 < g) (hg' : g ≤ R ^ 12)
  (hc :
    ∀ n ∈ S, ∃ h y, 3 * n = g * y * (h * x) ∧ Tight (R ^ 3) L (↑h / ↑g) ∧ localBox (↑g) (↑h) L (↑g * ↑R ^ 12) ↑y ↑x) :
  ↑(#S) ≤ (72 * (L + 16) + 1) * (15556 * L * ↑R ^ 12)
```

- `A268298.local_narrow_card` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_narrow_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L) (hc : ∀ n ∈ S, localNarrow R L n) :
  ↑(#S) ≤ ↑(R ^ 24) * ((72 * (L + 16) + 1) * (15556 * L * ↑R ^ 12)) * (1 + Real.log ↑(R ^ 24))
```

### [`LocalRaw.lean`](lean/LocalRaw.lean)

**verified (not standalone, imports `LocalNarrow.lean`).**

- `A268298.local_raw` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_raw {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L) (hc : ∀ n ∈ S, localCases R L n) :
  ↑(#S) ≤
    ↑R ^ 36 * (72 * L + 1) * (1 + Real.log (↑R ^ 36)) * (1 + Real.log (↑R ^ 36)) +
      (18 * ↑R ^ 24 * ((15552 * L + 1) * ↑R ^ 12) * (1 + Real.log (18 * ↑R ^ 24)) * (1 + Real.log (↑R ^ 12)) +
        (↑R ^ 24 * ((72 * (L + 16) + 1) * (15556 * L * ↑R ^ 12)) * (1 + Real.log (↑R ^ 24)) +
          (72 * (L + 16) + 2) * (5226816 * L ^ 2 * ↑R ^ 36 * (1 + Real.log (↑R ^ 24)) ^ 3)))
```

- `A268298.localLog_bound` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.localLog_bound {R : ℕ} (hr : 0 < R) : 16 ≤ localLog R
```

### [`LocalReduce.lean`](lean/LocalReduce.lean)

**verified (not standalone, imports `LocalMake.lean`).**

- `A268298.LocalWing.scale` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.scale {g h L B x y m : ℝ} (hm : 0 < m) (w : LocalWing (g * m) (h * m) L B x y) :
  LocalWing g h L B (m * x) (m * y)
```

- `A268298.local_reduce` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_reduce {R g h x y n c : ℕ} {L D : ℝ} (he : 3 * n = g * y * (h * x)) (hg : 0 < g) (hh : g < h)
  (hs : g ≤ (R ^ 2) ^ 2) (ht : Tight (R ^ 2) L (↑h / ↑g)) (hc : c ∣ 3 * n) (hd : 0 < c) (hu : c ≤ R ^ 24)
  (h1 : c ≠ g * x) (h2 : c ≠ g * y) (hx : g * x ≤ R ^ 24) (hy : g * y ≤ R ^ 24)
  (hw : |↑c - ↑(g * x)| * D ≤ 14 * L * ↑R ^ 36) (hw' : |↑c - ↑(g * y)| * D ≤ 14 * L * ↑R ^ 36) (hD : ↑g * ↑R ^ 12 ≤ D)
  (ha : LocalWing (↑g) (↑h) L D ↑x ↑y) : localCluster R L n
```

### [`LocalRise.lean`](lean/LocalRise.lean)

**verified (not standalone, imports `LocalEnt.lean`).**

- `A268298.local_ent_x` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_ent_x {g h x v y L B : ℝ} (hg : 0 < g) (hx : 0 < x) (hu : v < y) (hxv : x ≤ v) (hy : g * y < h * x)
  (hy' : y ≤ 2 * x) (h1 : |entDiff g h x y| ≤ L) (h2 : |entDiff g h v y| ≤ L) (hu' : y ^ 2 ≤ B * (y - v) ^ 2) :
  g * (v - x) ≤ 3888 * L * B
```

- `A268298.LocalWing.pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.pos {g h L B x y : ℝ} (self : LocalWing g h L B x y) : 0 < x
```

- `A268298.LocalWing.lt` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.lt {g h L B x y : ℝ} (self : LocalWing g h L B x y) : x < y
```

- `A268298.LocalWing.near` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.near {g h L B x y : ℝ} (self : LocalWing g h L B x y) : y ≤ 2 * x
```

- `A268298.LocalWing.room` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.room {g h L B x y : ℝ} (self : LocalWing g h L B x y) : g * y < h * x
```

- `A268298.LocalWing.err` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.err {g h L B x y : ℝ} (self : LocalWing g h L B x y) : |entDiff g h x y| ≤ L
```

- `A268298.LocalWing.gap` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.LocalWing.gap {g h L B x y : ℝ} (self : LocalWing g h L B x y) : g * (y - x) ≤ B ∨ y ^ 2 ≤ B * (y - x) ^ 2
```

### [`LocalRoute.lean`](lean/LocalRoute.lean)

**verified (not standalone, imports `LocalCases.lean`).**

- `A268298.local_route` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_route {R n a b : ℕ} {L : ℝ} (hr : 2 ≤ R) (hp : 0 < 3 * n) (hu : 3 * n ≤ R ^ 48) (hl : 1 ≤ L)
  (hl' : L < ↑R ^ 12) (hlog : 4 * Real.log (2 * ↑(3 * n)) ≤ L) (hm : magClose (3 * n) a b)
  (ht : b ≤ 2 * a → ∃ c, magThird (3 * n) a b c) : localCases R L n
```

### [`LocalSum.lean`](lean/LocalSum.lean)

**verified (not standalone, imports `LocalLeaf.lean`).**

- `A268298.local_sum` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_sum {R g h z : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 1 ≤ L) (hg : 0 < g)
  (hc : ∀ n ∈ S, ∃ r ∈ Icc 1 (R ^ 24), ∃ s ∈ Icc 1 (R ^ 24), ∃ l ∈ Icc 1 (R ^ 24), localLeaf R L g h z r s l n) :
  ↑(#S) ≤ 435568 * L ^ 2 * ↑R ^ 36 / ↑g * (1 + Real.log ↑(R ^ 24)) ^ 3
```

- `A268298.local_group_card` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_group_card {R g h : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 1 ≤ L) (hs : SmallRatio (R ^ 2) L g h)
  (hc : ∀ n ∈ S, localGroup R L g h n) : ↑(#S) ≤ 5226816 * L ^ 2 * ↑R ^ 36 * (1 + Real.log ↑(R ^ 24)) ^ 3
```

- `A268298.local_cluster_card` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_cluster_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0 < R) (hL : 1 ≤ L) (hc : ∀ n ∈ S, localCluster R L n) :
  ↑(#S) ≤ (72 * (L + 16) + 2) * (5226816 * L ^ 2 * ↑R ^ 36 * (1 + Real.log ↑(R ^ 24)) ^ 3)
```

### [`LocalWeight.lean`](lean/LocalWeight.lean)

**verified (not standalone, imports `LocalReduce.lean`).**

- `A268298.local_weight` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_weight {R d b A : ℝ} (hA : 0 < A) (hd : A < d) (hb : A * d ^ 2 < b ^ 2) (hb' : b ^ 2 ≤ R ^ 48) :
  ∃ D, A ≤ D ∧ D ≤ R ^ 16 ∧ d * D ^ 2 ≤ R ^ 48 ∧ (d ≤ D ∨ b ^ 2 ≤ D * d ^ 2)
```

- `A268298.local_spread_radius` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.local_spread_radius {R d D L : ℝ} (hR : 0 < R) (hl : 1 ≤ L) (hd0 : 0 < d) (hd : d ≤ R ^ 24) (hD : 0 < D)
  (hh : d * D ^ 2 ≤ R ^ 48) : d ≤ 7 * L * R ^ 36 / D ∧ R ^ 24 * (49 * d * L) ≤ (7 * L * R ^ 36 / D) ^ 2
```

### [`Long1197.lean`](lean/Long1197.lean)

**verified (not standalone, imports `Long399.lean`).**

- `A268298.long_factor_1197` · line 9 · verified · axioms `propext`

```lean
A268298.long_factor_1197 (l : Fin 1197) : 0 < ↑l → ↑l ∣ longW1197
```

- `A268298.long_test_1197` · line 14 · verified · axioms `propext`

```lean
A268298.long_test_1197 (x : Fin 9) : ↑x % 3 = 2 → longValue (3 ^ (6 + 2)) (↑x) longW1197 1197 % 3 ^ (6 + 2) ≠ 0
```

### [`Long133.lean`](lean/Long133.lean)

**verified (not standalone, imports `TopShort.lean`).**

- `A268298.long_factor_133` · line 21 · verified · axioms `propext`

```lean
A268298.long_factor_133 (l : Fin 133) : 0 < ↑l → ↑l ∣ longW133
```

- `A268298.long_test_133` · line 26 · verified · axioms `propext`

```lean
A268298.long_test_133 (x : Fin 9) : ↑x % 3 = 2 → longValue (3 ^ (4 + 2)) (↑x) longW133 133 % 3 ^ (4 + 2) ≠ 0
```

### [`Long141.lean`](lean/Long141.lean)

**verified (not standalone, imports `Long133.lean`).**

- `A268298.long_factor_141` · line 9 · verified · axioms `propext`

```lean
A268298.long_factor_141 (l : Fin 141) : 0 < ↑l → ↑l ∣ longW141
```

- `A268298.long_test_141` · line 14 · verified · axioms `propext`

```lean
A268298.long_test_141 (x : Fin 9) : ↑x % 3 = 2 → longValue (3 ^ (4 + 2)) (↑x) longW141 141 % 3 ^ (4 + 2) ≠ 0
```

### [`Long399.lean`](lean/Long399.lean)

**verified (not standalone, imports `Long141.lean`).**

- `A268298.long_factor_399` · line 9 · verified · axioms `propext`

```lean
A268298.long_factor_399 (l : Fin 399) : 0 < ↑l → ↑l ∣ longW399
```

- `A268298.long_test_399` · line 14 · verified · axioms `propext`

```lean
A268298.long_test_399 (x : Fin 9) : ↑x % 3 = 2 → longValue (3 ^ (5 + 2)) (↑x) longW399 399 % 3 ^ (5 + 2) ≠ 0
```

### [`LongCheck.lean`](lean/LongCheck.lean)

**verified (not standalone, imports `TestGeom.lean`).**

- `A268298.long_nonzero` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.long_nonzero {p W j r : ℕ} (hp : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3 ^ j ∣ W)
  (hi : ∀ (i : ℕ), 0 < i → i < r → i ∣ W) (hr : 2 * r ∣ W)
  (ht : ∀ (x : Fin 9), ↑x % 3 = 2 → longValue (3 ^ (j + 2)) (↑x) W r % 3 ^ (j + 2) ≠ 0) :
  ¬geoOddExact p W r ≡ 0 [ZMOD 3 ^ (j + 2)]
```

- `A268298.long_geo_term` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.long_geo_term {p b W t i m j : ℕ} (hj : 0 < j) (hp : 1 < p) (hi : 0 < i) (hw : i ∣ W) (ht : t = 3 ^ (b + j))
  (hl : p ^ i ≤ 3 ^ b) :
  G (t * p ^ m) (p ^ i) * (↑p ^ W - 1) ≡ -(↑t * (↑p ^ m * geoWeight p W i)) [ZMOD ↑t * 3 ^ (j + 1)]
```

- `A268298.long_front` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.long_front {p b W t r j : ℕ} (hp : 1 < p) (hj : 0 < j) (ht : t = 3 ^ (b + j)) (hr : 2 ≤ r)
  (hl : p ^ (r - 1) ≤ 3 ^ b) (hw : ∀ (i : ℕ), 0 < i → i < r → i ∣ W) :
  inner p (r - 2) t 1 * (↑p ^ W - 1) ≡ -(↑t * ∑ i ∈ range (r - 1), ↑p ^ (r - (i + 1)) * geoWeight p W (i + 1)) [ZMOD
    ↑t * 3 ^ (j + 1)]
```

### [`LongFinish.lean`](lean/LongFinish.lean)

**verified (not standalone, imports `LongCheck.lean`).**

- `A268298.long_top` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.long_top {p k W j r : ℕ} (hp : Nat.Prime p) (hp' : 256 ≤ p) (hpj : 3 ^ (j + 2) ≤ p) (hj : 5 ≤ 3 ^ (j + 1))
  (hr' : 2 ≤ r) (hc : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3 ^ j ∣ W) (hi : ∀ (i : ℕ), 0 < i → i < r → i ∣ W)
  (hr : 2 * r ∣ W) (hd : 9 ∣ W / (2 * r))
  (ht : ∀ (x : Fin 9), ↑x % 3 = 2 → longValue (3 ^ (j + 2)) (↑x) W r % 3 ^ (j + 2) ≠ 0)
  (hl : 2 * p ^ r < 3 * 3 ^ (k + 1)) : a (3 ^ k * p ^ r) ≠ 1
```

- `A268298.top_three_left` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.top_three_left {p k r : ℕ} (hp : Nat.Prime p) (hp' : 6561 ≤ p) (hr : 7 ≤ r) (hl : 2 * p ^ r < 3 * 3 ^ (k + 1))
  (he : a (3 ^ k * p ^ r) = 1) : p ≡ 2 [MOD 3] ∧ (r = 16 ∨ r = 423 ∨ r = 3591)
```

### [`LongPrefix.lean`](lean/LongPrefix.lean)

**verified (not standalone, imports `BlockEnd.lean`).**

- `A268298.long_prefix` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.long_prefix {u v s : ℕ} (hu : 0 < u) (hl : u * 2 ^ (s + 2) < 2 * v) :
  ∑ j ∈ range (s + 2), G (v * 2 ^ (s + 5 - j)) (u * 2 ^ j) < 0
```

### [`Look4.lean`](lean/unverified/Look4.lean)

**unverified (not standalone, imports `ShortForce.lean`) — fails.**

First error

> Unknown constant `Nat.ModEq.of_mul_left_cancel`

No named theorems or lemmas found.

### [`LookG.lean`](lean/LookG.lean)

**verified (not standalone, imports `SquareGap.lean`).**

No named theorems or lemmas found.

### [`Lucas.lean`](lean/Lucas.lean)

**verified (not standalone, imports `General.lean`).**

- `A268298.lucas_prev` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucas_prev {p r : ℕ} (hp : Nat.Prime p) (x y : ℕ) :
  ↑((x * p ^ r + (p ^ r - 1)).choose (y * p ^ r + (p ^ r - 1))) ≡ ↑(x.choose y) [ZMOD ↑p]
```

- `A268298.F_front_lucas` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_front_lucas {p r u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (hv : 0 < v) :
  F (u * p ^ r) v ≡ if p ^ r ∣ v - 1 then F u ((v - 1) / p ^ r + 1) else 0 [ZMOD ↑p]
```

- `A268298.F_back_lucas` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.F_back_lucas {p r u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) :
  F v (u * p ^ r) ≡ if p ^ r ∣ v + 1 then F ((v + 1) / p ^ r - 1) u else 0 [ZMOD ↑p]
```

- `A268298.G_lucas` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.G_lucas {p r u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) :
  G (u * p ^ r) v ≡ reducedG (p ^ r) u v [ZMOD ↑p]
```

- `A268298.reduced_block` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.reduced_block {p r u v : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) :
  ∑ j ∈ range (r + 1), G (u * p ^ (r - j)) (v * p ^ j) ≡ reducedG (p ^ r) u v - reducedG (p ^ r) v u [ZMOD ↑p]
```

- `A268298.reduced_congruence` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.reduced_congruence {p r k L : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hc : L.Coprime p) (hL : 0 < L)
  (h3 : ¬3 ∣ L * p ^ r) (hr : 0 < r) : a (3 ^ k * (L * p ^ r)) - 1 ≡ reduced (p ^ r) (3 ^ (k + 1)) L [ZMOD ↑p]
```

- `A268298.lucas_obstruction` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.lucas_obstruction {p r k L : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hc : L.Coprime p) (hL : 0 < L)
  (h3 : ¬3 ∣ L * p ^ r) (hr : 0 < r) (he : a (3 ^ k * (L * p ^ r)) = 1) : ↑p ∣ reduced (p ^ r) (3 ^ (k + 1)) L
```

### [`MagAsym.lean`](lean/MagAsym.lean)

**verified (not standalone, imports `MagPair.lean`).**

- `A268298.mag_unequal` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_unequal {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (heq : P = d * e) (hne : d ≠ e) :
  have x := min d e;
  x ∣ P ∧ x < P / x ∧ 0 < mag P x ∧ ↑(mag P x) ≤ |B d e| ∧ |B d e| ≤ 2 * ↑(mag P x)
```

### [`MagFour.lean`](lean/MagFour.lean)

**verified (not standalone, imports `EDeep.lean`).**

- `A268298.mag_four` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_four {P j : ℕ} (hj : 0 < j) (h : 18 * (j + 1) ^ 2 ≤ P) : 4 * mag P j ≤ mag P (j + 1)
```

- `A268298.mag_total_four` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_total_four {P d : ℕ} (hd : 0 < d) (h : 18 * d ^ 2 ≤ P) : 2 * ∑ i ∈ Ico 1 d, mag P i < mag P d
```

### [`MagNeed.lean`](lean/MagNeed.lean)

**verified (not standalone, imports `MagAsym.lean`).**

- `A268298.mag_needed` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_needed {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (he : a (3 ^ k * M) = 1) : ∃ i j, magClose (3 * (3 ^ k * M)) i j
```

### [`MagPair.lean`](lean/MagPair.lean)

**verified (not standalone, imports `MagFour.lean`).**

- `A268298.mag_asc` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_asc {a b P : ℕ} (ha : 0 < a) (hab : a < b) (hb : 18 * b ^ 2 ≤ P) : mag P a < mag P b
```

- `A268298.mag_leader` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.mag_leader.{u_1} {α : Type u_1} [DecidableEq α] {P : ℕ} (S : Finset α) (z : α → ℕ) (w : α → ℤ)
  (hne : S.Nonempty) (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i ∧ z i ≤ P ∧ 0 < |w i|)
  (hmag : ∀ i ∈ S, 18 * z i ^ 2 ≤ P → |w i| = ↑(mag P (z i))) (he : ∑ i ∈ S, w i = 0) :
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ P < 18 * max (z i) (z j) ^ 2 ∧ |w j| ≤ |w i| ∧ |w i| ≤ 2 * ↑P * |w j|
```

### [`Middle.lean`](lean/Middle.lean)

**verified (not standalone, imports `InteriorEven.lean`).**

- `A268298.middle_odd_gap` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.middle_odd_gap {k M D R : ℕ} (hk : 1 ≤ k) (ho : Odd M) (h3 : ¬3 ∣ M) (hM : D * R = M) (hd : 3 ≤ D) (hr : D ≤ R)
  (hr' : R < 3 ^ (k + 1) * D) (he : a (3 ^ k * M) = 1) : ∃ y, y ∣ M ∧ y < D ∧ D ≤ 3 ^ (k + 1) * y
```

- `A268298.large_odd_coprime` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.large_odd_coprime {p L : ℕ} (hp : Nat.Prime p) (hL : 1 < L) (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (r : ℕ) :
  Odd (L * p ^ r) ∧ ¬3 ∣ L * p ^ r
```

- `A268298.middle_odd_factor` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268298.middle_odd_factor {p L k s : ℕ} (hp : Nat.Prime p) (hL : 1 < L) (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p)
  (hu : p < 3 ^ (k + 1) * L) (he : a (3 ^ k * (L * p ^ (2 * s + 1))) = 1) : L.minFac ≤ 3 ^ (k + 1)
```

### [`MiddleArb.lean`](lean/MiddleArb.lean)

**verified (not standalone, imports `MiddleTail.lean`).**

1 declarations are in [`MiddleArb.lean`](lean/MiddleArb.lean).

### [`MiddleCommon.lean`](lean/MiddleCommon.lean)

**verified (not standalone, imports `StrongGap.lean`).**

3 declarations are in [`MiddleCommon.lean`](lean/MiddleCommon.lean).

### [`MiddleForce.lean`](lean/MiddleForce.lean)

**verified (not standalone, imports `MiddleArb.lean`).**

3 declarations are in [`MiddleForce.lean`](lean/MiddleForce.lean).

### [`MiddleNarrow.lean`](lean/MiddleNarrow.lean)

**verified (not standalone, imports `SquareFactors.lean`).**

2 declarations are in [`MiddleNarrow.lean`](lean/MiddleNarrow.lean).

### [`MiddleSize.lean`](lean/MiddleSize.lean)

**verified (not standalone, imports `OddLength.lean`).**

2 declarations are in [`MiddleSize.lean`](lean/MiddleSize.lean).

### [`MiddleTail.lean`](lean/MiddleTail.lean)

**verified (not standalone, imports `MiddleCommon.lean`).**

2 declarations are in [`MiddleTail.lean`](lean/MiddleTail.lean).

### [`MiddleTriple.lean`](lean/MiddleTriple.lean)

**verified (not standalone, imports `MiddleForce.lean`).**

3 declarations are in [`MiddleTriple.lean`](lean/MiddleTriple.lean).

### [`MiddleWide.lean`](lean/MiddleWide.lean)

**verified (not standalone, imports `MiddleTriple.lean`).**

2 declarations are in [`MiddleWide.lean`](lean/MiddleWide.lean).

### [`Mixed.lean`](lean/Mixed.lean)

**verified (not standalone, imports `Wieferich.lean`).**

7 declarations are in [`Mixed.lean`](lean/Mixed.lean).

### [`Near.lean`](lean/Near.lean)

**verified (not standalone, imports `Alt.lean`).**

4 declarations are in [`Near.lean`](lean/Near.lean).

### [`NearPower.lean`](lean/NearPower.lean)

**verified (not standalone, imports `Near.lean`).**

4 declarations are in [`NearPower.lean`](lean/NearPower.lean).

### [`NegBase.lean`](lean/NegBase.lean)

**verified (not standalone, imports `EntLevel.lean`).**

3 declarations are in [`NegBase.lean`](lean/NegBase.lean).

### [`NegCheck.lean`](lean/unverified/NegCheck.lean)

**unverified (not standalone, imports `EntLevel.lean`) — fails.**

First error

> Unknown constant `Int.negOnePow_natCast`

No named theorems or lemmas found.

### [`NegDigits.lean`](lean/NegDigits.lean)

**verified (not standalone, imports `NegParity.lean`).**

2 declarations are in [`NegDigits.lean`](lean/NegDigits.lean).

### [`NegEdge.lean`](lean/NegEdge.lean)

**verified (not standalone, imports `NegInterior.lean`).**

1 declarations are in [`NegEdge.lean`](lean/NegEdge.lean).

### [`NegExcept.lean`](lean/NegExcept.lean)

**verified (not standalone, imports `NegShift.lean`).**

1 declarations are in [`NegExcept.lean`](lean/NegExcept.lean).

### [`NegFront.lean`](lean/NegFront.lean)

**verified (not standalone, imports `NegSum.lean`).**

1 declarations are in [`NegFront.lean`](lean/NegFront.lean).

### [`NegInterior.lean`](lean/NegInterior.lean)

**verified (not standalone, imports `NegFront.lean`).**

2 declarations are in [`NegInterior.lean`](lean/NegInterior.lean).

### [`NegLink.lean`](lean/NegLink.lean)

**verified (not standalone, imports `NegEdge.lean`).**

2 declarations are in [`NegLink.lean`](lean/NegLink.lean).

### [`NegParity.lean`](lean/NegParity.lean)

**verified (not standalone, imports `NegExcept.lean`).**

2 declarations are in [`NegParity.lean`](lean/NegParity.lean).

### [`NegShift.lean`](lean/NegShift.lean)

**verified (not standalone, imports `NegBase.lean`).**

3 declarations are in [`NegShift.lean`](lean/NegShift.lean).

### [`NegSum.lean`](lean/NegSum.lean)

**verified (not standalone, imports `NegZero.lean`).**

2 declarations are in [`NegSum.lean`](lean/NegSum.lean).

### [`NegZero.lean`](lean/NegZero.lean)

**verified (not standalone, imports `NegDigits.lean`).**

3 declarations are in [`NegZero.lean`](lean/NegZero.lean).

### [`NextDigit.lean`](lean/NextDigit.lean)

**verified (not standalone, imports `Even.lean`).**

14 declarations are in [`NextDigit.lean`](lean/NextDigit.lean).

### [`Nine.lean`](lean/Nine.lean)

**verified (not standalone, imports `Eleven.lean`).**

6 declarations are in [`Nine.lean`](lean/Nine.lean).

### [`NineFar.lean`](lean/NineFar.lean)

**verified (not standalone, imports `TopPattern.lean`).**

2 declarations are in [`NineFar.lean`](lean/NineFar.lean).

### [`NineRatio.lean`](lean/NineRatio.lean)

**verified (not standalone, imports `NineStep.lean`).**

3 declarations are in [`NineRatio.lean`](lean/NineRatio.lean).

### [`NineStep.lean`](lean/NineStep.lean)

**verified (not standalone, imports `NineFar.lean`).**

4 declarations are in [`NineStep.lean`](lean/NineStep.lean).

### [`NullPower.lean`](lean/NullPower.lean)

**verified (not standalone, imports `NullShift.lean`).**

1 declarations are in [`NullPower.lean`](lean/NullPower.lean).

### [`NullShift.lean`](lean/NullShift.lean)

**verified (not standalone, imports `BlockFinish.lean`).**

2 declarations are in [`NullShift.lean`](lean/NullShift.lean).

### [`Obstruct.lean`](lean/Obstruct.lean)

**verified (not standalone, imports `FinishDyad.lean`).**

8 declarations are in [`Obstruct.lean`](lean/Obstruct.lean).

### [`OddAny.lean`](lean/OddAny.lean)

**verified (not standalone, imports `AnyLength.lean`).**

1 declarations are in [`OddAny.lean`](lean/OddAny.lean).

### [`OddBand.lean`](lean/OddBand.lean)

**verified (not standalone, imports `FourthBand.lean`).**

5 declarations are in [`OddBand.lean`](lean/OddBand.lean).

### [`OddCubeH.lean`](lean/OddCubeH.lean)

**verified (not standalone, imports `OddPartial.lean`).**

2 declarations are in [`OddCubeH.lean`](lean/OddCubeH.lean).

### [`OddDeeper.lean`](lean/OddDeeper.lean)

**verified (not standalone, imports `SemiMix.lean`).**

3 declarations are in [`OddDeeper.lean`](lean/OddDeeper.lean).

### [`OddDigit.lean`](lean/OddDigit.lean)

**verified (not standalone, imports `Isolated.lean`).**

5 declarations are in [`OddDigit.lean`](lean/OddDigit.lean).

### [`OddDigits.lean`](lean/OddDigits.lean)

**verified (not standalone, imports `DyClass.lean`).**

2 declarations are in [`OddDigits.lean`](lean/OddDigits.lean).

### [`OddFew.lean`](lean/OddFew.lean)

**verified (not standalone, imports `OddLow.lean`).**

5 declarations are in [`OddFew.lean`](lean/OddFew.lean).

### [`OddGap.lean`](lean/OddGap.lean)

**verified (not standalone, imports `ThreeFive.lean`).**

4 declarations are in [`OddGap.lean`](lean/OddGap.lean).

### [`OddGeo.lean`](lean/OddGeo.lean)

**verified (not standalone, imports `OddGeoCalc.lean`).**

5 declarations are in [`OddGeo.lean`](lean/OddGeo.lean).

### [`OddGeoCalc.lean`](lean/OddGeoCalc.lean)

**verified (not standalone, imports `GeoFinish.lean`).**

3 declarations are in [`OddGeoCalc.lean`](lean/OddGeoCalc.lean).

### [`OddHarm.lean`](lean/OddHarm.lean)

**verified (not standalone, imports `OddResult.lean`).**

3 declarations are in [`OddHarm.lean`](lean/OddHarm.lean).

### [`OddLength.lean`](lean/OddLength.lean)

**verified (not standalone, imports `MiddleWide.lean`).**

2 declarations are in [`OddLength.lean`](lean/OddLength.lean).

### [`OddLow.lean`](lean/OddLow.lean)

**verified (not standalone, imports `OddRateTest.lean`).**

1 declarations are in [`OddLow.lean`](lean/OddLow.lean).

### [`OddLowEnd.lean`](lean/OddLowEnd.lean)

**verified (not standalone, imports `OddFew.lean`).**

2 declarations are in [`OddLowEnd.lean`](lean/OddLowEnd.lean).

### [`OddMiddle.lean`](lean/OddMiddle.lean)

**verified (not standalone, imports `OddLowEnd.lean`).**

3 declarations are in [`OddMiddle.lean`](lean/OddMiddle.lean).

### [`OddPartial.lean`](lean/OddPartial.lean)

**verified (not standalone, imports `OddHarm.lean`).**

2 declarations are in [`OddPartial.lean`](lean/OddPartial.lean).

### [`OddRate.lean`](lean/OddRate.lean)

**verified (not standalone, imports `OddDigits.lean`).**

3 declarations are in [`OddRate.lean`](lean/OddRate.lean).

### [`OddRateTest.lean`](lean/OddRateTest.lean)

**verified (not standalone, imports `OddRate.lean`).**

1 declarations are in [`OddRateTest.lean`](lean/OddRateTest.lean).

### [`OddResult.lean`](lean/OddResult.lean)

**verified (not standalone, imports `OddSeed.lean`).**

3 declarations are in [`OddResult.lean`](lean/OddResult.lean).

### [`OddSeed.lean`](lean/OddSeed.lean)

**verified (not standalone, imports `OddDeeper.lean`).**

3 declarations are in [`OddSeed.lean`](lean/OddSeed.lean).

### [`OddSeven.lean`](lean/OddSeven.lean)

**verified (not standalone, imports `OddMiddle.lean`).**

2 declarations are in [`OddSeven.lean`](lean/OddSeven.lean).

### [`OddThree.lean`](lean/OddThree.lean)

**verified (not standalone, imports `OddSeven.lean`).**

6 declarations are in [`OddThree.lean`](lean/OddThree.lean).

### [`OneTail.lean`](lean/OneTail.lean)

**verified (not standalone, imports `TwiceRange.lean`).**

3 declarations are in [`OneTail.lean`](lean/OneTail.lean).

### [`Oppose.lean`](lean/Oppose.lean)

**verified (not standalone, imports `Cube.lean`).**

11 declarations are in [`Oppose.lean`](lean/Oppose.lean).

### [`Oppose1.lean`](lean/Oppose1.lean)

**verified (not standalone, imports `Cube.lean`).**

9 declarations are in [`Oppose1.lean`](lean/Oppose1.lean).

### [`Order.lean`](lean/Order.lean)

**verified (not standalone, imports `EvenBound.lean`).**

4 declarations are in [`Order.lean`](lean/Order.lean).

### [`PCClose.lean`](lean/PCClose.lean)

**verified (not standalone, imports `FCSemi.lean`).**

1 declarations are in [`PCClose.lean`](lean/PCClose.lean).

### [`PCCount.lean`](lean/PCCount.lean)

**verified (not standalone, imports `PCSpan.lean`).**

1 declarations are in [`PCCount.lean`](lean/PCCount.lean).

### [`PCSpan.lean`](lean/PCSpan.lean)

**verified (not standalone, imports `PCClose.lean`).**

2 declarations are in [`PCSpan.lean`](lean/PCSpan.lean).

### [`PQAlgebra.lean`](lean/PQAlgebra.lean)

**verified (not standalone, imports `PQFourth.lean`).**

1 declarations are in [`PQAlgebra.lean`](lean/PQAlgebra.lean).

### [`PQAllJoin.lean`](lean/PQAllJoin.lean)

**verified (not standalone, imports `PQEvenFinite.lean`, `PQFront.lean`).**

No named theorems or lemmas found.

### [`PQBase.lean`](lean/PQBase.lean)

**verified (not standalone, imports `MiddleNarrow.lean`).**

3 declarations are in [`PQBase.lean`](lean/PQBase.lean).

### [`PQDigits.lean`](lean/PQDigits.lean)

**verified (not standalone, imports `PQBase.lean`).**

3 declarations are in [`PQDigits.lean`](lean/PQDigits.lean).

### [`PQEight.lean`](lean/PQEight.lean)

**verified (not standalone, imports `PQFinish.lean`).**

1 declarations are in [`PQEight.lean`](lean/PQEight.lean).

### [`PQEnd.lean`](lean/PQEnd.lean)

**verified (not standalone, imports `PQEval.lean`, `PQMain.lean`).**

No named theorems or lemmas found.

### [`PQEval.lean`](lean/PQEval.lean)

**verified (not standalone, imports `PQTable.lean`).**

6 declarations are in [`PQEval.lean`](lean/PQEval.lean).

### [`PQEvenAdj.lean`](lean/PQEvenAdj.lean)

**verified (not standalone, imports `PQOddDone.lean`).**

2 declarations are in [`PQEvenAdj.lean`](lean/PQEvenAdj.lean).

### [`PQEvenFinite.lean`](lean/PQEvenFinite.lean)

**verified (not standalone, imports `PQEvenAdj.lean`).**

1 declarations are in [`PQEvenFinite.lean`](lean/PQEvenFinite.lean).

### [`PQEvenLow.lean`](lean/PQEvenLow.lean)

**verified (not standalone, imports `PQAllJoin.lean`).**

1 declarations are in [`PQEvenLow.lean`](lean/PQEvenLow.lean).

### [`PQExtract.lean`](lean/PQExtract.lean)

**verified (not standalone, imports `PQResidue.lean`).**

3 declarations are in [`PQExtract.lean`](lean/PQExtract.lean).

### [`PQFinish.lean`](lean/PQFinish.lean)

**verified (not standalone, imports `PQEnd.lean`).**

2 declarations are in [`PQFinish.lean`](lean/PQFinish.lean).

### [`PQFinite.lean`](lean/PQFinite.lean)

**verified (not standalone, imports `PQTest.lean`).**

2 declarations are in [`PQFinite.lean`](lean/PQFinite.lean).

### [`PQFourth.lean`](lean/PQFourth.lean)

**verified (not standalone, imports `PQSeed.lean`).**

4 declarations are in [`PQFourth.lean`](lean/PQFourth.lean).

### [`PQFront.lean`](lean/PQFront.lean)

**verified (not standalone, imports `PQAlgebra.lean`).**

2 declarations are in [`PQFront.lean`](lean/PQFront.lean).

### [`PQGap.lean`](lean/PQGap.lean)

**verified (not standalone, imports `PQJoin.lean`).**

2 declarations are in [`PQGap.lean`](lean/PQGap.lean).

### [`PQGlue.lean`](lean/PQGlue.lean)

**verified (not standalone, imports `PQGap.lean`, `PQUse.lean`).**

No named theorems or lemmas found.

### [`PQJoin.lean`](lean/PQJoin.lean)

**verified (not standalone, imports `PQExtract.lean`, `PQShort.lean`, `PQSmall.lean`).**

No named theorems or lemmas found.

### [`PQMain.lean`](lean/PQMain.lean)

**verified (not standalone, imports `PQGlue.lean`).**

2 declarations are in [`PQMain.lean`](lean/PQMain.lean).

### [`PQOddBig.lean`](lean/PQOddBig.lean)

**verified (not standalone, imports `PQOddLead.lean`).**

2 declarations are in [`PQOddBig.lean`](lean/PQOddBig.lean).

### [`PQOddDone.lean`](lean/PQOddDone.lean)

**verified (not standalone, imports `PQRJoin.lean`).**

1 declarations are in [`PQOddDone.lean`](lean/PQOddDone.lean).

### [`PQOddFinite.lean`](lean/PQOddFinite.lean)

**verified (not standalone, imports `PQOddLead.lean`).**

2 declarations are in [`PQOddFinite.lean`](lean/PQOddFinite.lean).

### [`PQOddGap.lean`](lean/PQOddGap.lean)

**verified (not standalone, imports `PQThird.lean`).**

2 declarations are in [`PQOddGap.lean`](lean/PQOddGap.lean).

### [`PQOddLead.lean`](lean/PQOddLead.lean)

**verified (not standalone, imports `PQSeed.lean`).**

3 declarations are in [`PQOddLead.lean`](lean/PQOddLead.lean).

### [`PQPower.lean`](lean/PQPower.lean)

**verified (not standalone, imports `PQEvenLow.lean`).**

2 declarations are in [`PQPower.lean`](lean/PQPower.lean).

### [`PQRJoin.lean`](lean/PQRJoin.lean)

**verified (not standalone, imports `PQEight.lean`, `PQFinite.lean`, `PQOddBig.lean`, `PQOddFinite.lean`, `PQOddGap.lean`).**

No named theorems or lemmas found.

### [`PQResidue.lean`](lean/PQResidue.lean)

**verified (not standalone, imports `PQTable.lean`).**

1 declarations are in [`PQResidue.lean`](lean/PQResidue.lean).

### [`PQSeed.lean`](lean/PQSeed.lean)

**verified (not standalone, imports `PQFinish.lean`).**

5 declarations are in [`PQSeed.lean`](lean/PQSeed.lean).

### [`PQShort.lean`](lean/PQShort.lean)

**verified (not standalone, imports `PQTable.lean`).**

1 declarations are in [`PQShort.lean`](lean/PQShort.lean).

### [`PQSmall.lean`](lean/PQSmall.lean)

**verified (not standalone, imports `PQBase.lean`).**

2 declarations are in [`PQSmall.lean`](lean/PQSmall.lean).

### [`PQTable.lean`](lean/PQTable.lean)

**verified (not standalone, imports `PQDigits.lean`).**

No named theorems or lemmas found.

### [`PQTest.lean`](lean/PQTest.lean)

**verified (not standalone, imports `PQSeed.lean`).**

2 declarations are in [`PQTest.lean`](lean/PQTest.lean).

### [`PQThird.lean`](lean/PQThird.lean)

**verified (not standalone, imports `PQSeed.lean`).**

1 declarations are in [`PQThird.lean`](lean/PQThird.lean).

### [`PQUse.lean`](lean/PQUse.lean)

**verified (not standalone, imports `PQJoin.lean`).**

3 declarations are in [`PQUse.lean`](lean/PQUse.lean).

### [`PairCalc.lean`](lean/PairCalc.lean)

**verified (not standalone, imports `UpperRange.lean`).**

4 declarations are in [`PairCalc.lean`](lean/PairCalc.lean).

### [`PairCheck.lean`](lean/PairCheck.lean)

**verified (not standalone, imports `PairCalc.lean`).**

12 declarations are in [`PairCheck.lean`](lean/PairCheck.lean).

### [`PairFinish.lean`](lean/PairFinish.lean)

**verified (not standalone, imports `PairFront.lean`).**

2 declarations are in [`PairFinish.lean`](lean/PairFinish.lean).

### [`PairFront.lean`](lean/PairFront.lean)

**verified (not standalone, imports `PairWeights.lean`).**

2 declarations are in [`PairFront.lean`](lean/PairFront.lean).

### [`PairWeights.lean`](lean/PairWeights.lean)

**verified (not standalone, imports `PairCheck.lean`).**

3 declarations are in [`PairWeights.lean`](lean/PairWeights.lean).

### [`PeriodBand.lean`](lean/PeriodBand.lean)

**verified (not standalone, imports `BandSides.lean`).**

1 declarations are in [`PeriodBand.lean`](lean/PeriodBand.lean).

### [`PeriodNull.lean`](lean/PeriodNull.lean)

**verified (not standalone, imports `LastLucas.lean`).**

1 declarations are in [`PeriodNull.lean`](lean/PeriodNull.lean).

### [`Prefix.lean`](lean/Prefix.lean)

**verified (not standalone, imports `Eval.lean`).**

4 declarations are in [`Prefix.lean`](lean/Prefix.lean).

### [`PrimeAudit.lean`](lean/PrimeAudit.lean)

**verified (not standalone, imports `Isolated.lean`).**

No named theorems or lemmas found.

### [`PrimeScale.lean`](lean/PrimeScale.lean)

**verified (not standalone, imports `ScaleCriterion.lean`).**

3 declarations are in [`PrimeScale.lean`](lean/PrimeScale.lean).

### [`Proper.lean`](lean/Proper.lean)

**verified (not standalone, imports `Oppose.lean`).**

8 declarations are in [`Proper.lean`](lean/Proper.lean).

### [`QuadWeight.lean`](lean/QuadWeight.lean)

**verified (not standalone, imports `ChainSmall.lean`).**

5 declarations are in [`QuadWeight.lean`](lean/QuadWeight.lean).

### [`Query.lean`](lean/unverified/Query.lean)

**unverified — fails.**

First error

> Unknown constant `Int.ModEq.mul_left_cancel_iff`

No named theorems or lemmas found.

### [`RBase.lean`](lean/RBase.lean)

**verified.**

13 declarations are in [`RBase.lean`](lean/RBase.lean).

### [`RCheck.lean`](lean/unverified/RCheck.lean)

**unverified (not standalone, imports `ReflectBase.lean`) — fails.**

First error

> Unknown constant `Set.InjOn.bijOn_of_mapsTo`

No named theorems or lemmas found.

### [`Rassemble.lean`](lean/unverified/Rassemble.lean)

**unverified — fails.**

First error

> Expected type must not contain free variables
>   3 ^ (k + 1) ∈ {3, 9}
> 
> Hint: Use the `+revert` option to automatically clean up and revert free variables

26 declarations are in [`Rassemble.lean`](lean/unverified/Rassemble.lean).

### [`Rate.lean`](lean/Rate.lean)

**verified (not standalone, imports `ChainNear.lean`).**

5 declarations are in [`Rate.lean`](lean/Rate.lean).

### [`RateCases.lean`](lean/RateCases.lean)

**verified (not standalone, imports `RateGap.lean`).**

3 declarations are in [`RateCases.lean`](lean/RateCases.lean).

### [`RateGap.lean`](lean/RateGap.lean)

**verified (not standalone, imports `RateTrim.lean`).**

2 declarations are in [`RateGap.lean`](lean/RateGap.lean).

### [`RateSep.lean`](lean/RateSep.lean)

**verified (not standalone, imports `Rate.lean`).**

4 declarations are in [`RateSep.lean`](lean/RateSep.lean).

### [`RateTrim.lean`](lean/RateTrim.lean)

**verified (not standalone, imports `UniqueNext.lean`).**

3 declarations are in [`RateTrim.lean`](lean/RateTrim.lean).

### [`RateTrim6.lean`](lean/RateTrim6.lean)

**verified (not standalone, imports `DyMiddle.lean`).**

3 declarations are in [`RateTrim6.lean`](lean/RateTrim6.lean).

### [`RateVal.lean`](lean/RateVal.lean)

**verified (not standalone, imports `RateSep.lean`).**

4 declarations are in [`RateVal.lean`](lean/RateVal.lean).

### [`Ratio43.lean`](lean/Ratio43.lean)

**verified (not standalone, imports `SplitPair.lean`).**

4 declarations are in [`Ratio43.lean`](lean/Ratio43.lean).

### [`Reduction.lean`](lean/Reduction.lean)

**verified (not standalone, imports `TvFourth.lean`).**

102 declarations are in [`Reduction.lean`](lean/Reduction.lean).

### [`Reduction1.lean`](lean/Reduction1.lean)

**verified (not standalone, imports `Half.lean`).**

30 declarations are in [`Reduction1.lean`](lean/Reduction1.lean).

### [`Reduction4a.lean`](lean/Reduction4a.lean)

**verified (not standalone, imports `FiveFinish.lean`).**

87 declarations are in [`Reduction4a.lean`](lean/Reduction4a.lean).

### [`ReflectBase.lean`](lean/ReflectBase.lean)

**verified (not standalone, imports `EFiveBound.lean`).**

2 declarations are in [`ReflectBase.lean`](lean/ReflectBase.lean).

### [`ReflectDouble.lean`](lean/ReflectDouble.lean)

**verified (not standalone, imports `ReflectStep.lean`).**

2 declarations are in [`ReflectDouble.lean`](lean/ReflectDouble.lean).

### [`ReflectMain.lean`](lean/ReflectMain.lean)

**verified (not standalone, imports `ReflectSum.lean`).**

2 declarations are in [`ReflectMain.lean`](lean/ReflectMain.lean).

### [`ReflectStep.lean`](lean/ReflectStep.lean)

**verified (not standalone, imports `ReflectBase.lean`).**

1 declarations are in [`ReflectStep.lean`](lean/ReflectStep.lean).

### [`ReflectSum.lean`](lean/ReflectSum.lean)

**verified (not standalone, imports `ReflectDouble.lean`).**

3 declarations are in [`ReflectSum.lean`](lean/ReflectSum.lean).

### [`RelClasses.lean`](lean/RelClasses.lean)

**verified (not standalone, imports `RelMiddle.lean`).**

5 declarations are in [`RelClasses.lean`](lean/RelClasses.lean).

### [`RelDual.lean`](lean/RelDual.lean)

**verified (not standalone, imports `CountMain.lean`).**

4 declarations are in [`RelDual.lean`](lean/RelDual.lean).

### [`RelMiddle.lean`](lean/RelMiddle.lean)

**verified (not standalone, imports `RelPair.lean`).**

2 declarations are in [`RelMiddle.lean`](lean/RelMiddle.lean).

### [`RelOrder.lean`](lean/RelOrder.lean)

**verified (not standalone, imports `RelOther.lean`).**

1 declarations are in [`RelOrder.lean`](lean/RelOrder.lean).

### [`RelOther.lean`](lean/RelOther.lean)

**verified (not standalone, imports `SevDigit.lean`).**

1 declarations are in [`RelOther.lean`](lean/RelOther.lean).

### [`RelPair.lean`](lean/RelPair.lean)

**verified (not standalone, imports `RelTotal.lean`).**

3 declarations are in [`RelPair.lean`](lean/RelPair.lean).

### [`RelPower.lean`](lean/RelPower.lean)

**verified (not standalone, imports `RelShift.lean`).**

4 declarations are in [`RelPower.lean`](lean/RelPower.lean).

### [`RelRow.lean`](lean/RelRow.lean)

**verified (not standalone, imports `RelTable.lean`).**

2 declarations are in [`RelRow.lean`](lean/RelRow.lean).

### [`RelShift.lean`](lean/RelShift.lean)

**verified (not standalone, imports `RelUnits.lean`).**

4 declarations are in [`RelShift.lean`](lean/RelShift.lean).

### [`RelTable.lean`](lean/RelTable.lean)

**verified (not standalone, imports `RelOrder.lean`).**

1 declarations are in [`RelTable.lean`](lean/RelTable.lean).

### [`RelTerms.lean`](lean/RelTerms.lean)

**verified (not standalone, imports `RelPower.lean`).**

2 declarations are in [`RelTerms.lean`](lean/RelTerms.lean).

### [`RelTotal.lean`](lean/RelTotal.lean)

**verified (not standalone, imports `RelTerms.lean`).**

3 declarations are in [`RelTotal.lean`](lean/RelTotal.lean).

### [`RelUnits.lean`](lean/RelUnits.lean)

**verified (not standalone, imports `ChainRough.lean`).**

8 declarations are in [`RelUnits.lean`](lean/RelUnits.lean).

### [`RoughTop.lean`](lean/RoughTop.lean)

**verified (not standalone, imports `LargeWindow.lean`).**

1 declarations are in [`RoughTop.lean`](lean/RoughTop.lean).

### [`RoughTwice.lean`](lean/RoughTwice.lean)

**verified (not standalone, imports `ClosePair.lean`).**

5 declarations are in [`RoughTwice.lean`](lean/RoughTwice.lean).

### [`SRBits.lean`](lean/SRBits.lean)

**verified (not standalone, imports `SRFront.lean`).**

5 declarations are in [`SRBits.lean`](lean/SRBits.lean).

### [`SRBitsEnt.lean`](lean/SRBitsEnt.lean)

**verified (not standalone, imports `SRBits.lean`).**

6 declarations are in [`SRBitsEnt.lean`](lean/SRBitsEnt.lean).

### [`SRCompare.lean`](lean/SRCompare.lean)

**verified (not standalone, imports `SRBitsEnt.lean`).**

2 declarations are in [`SRCompare.lean`](lean/SRCompare.lean).

### [`SRDelta.lean`](lean/SRDelta.lean)

**verified (not standalone, imports `SRScale.lean`).**

5 declarations are in [`SRDelta.lean`](lean/SRDelta.lean).

### [`SREdge.lean`](lean/SREdge.lean)

**verified (not standalone, imports `SRQDigit.lean`).**

3 declarations are in [`SREdge.lean`](lean/SREdge.lean).

### [`SRFront.lean`](lean/SRFront.lean)

**verified (not standalone, imports `SREdge.lean`).**

2 declarations are in [`SRFront.lean`](lean/SRFront.lean).

### [`SRMore.lean`](lean/SRMore.lean)

**verified (not standalone, imports `SixRows.lean`).**

2 declarations are in [`SRMore.lean`](lean/SRMore.lean).

### [`SRProbe.lean`](lean/SRProbe.lean)

**verified (not standalone, imports `SRFront.lean`).**

No named theorems or lemmas found.

### [`SRQDigit.lean`](lean/SRQDigit.lean)

**verified (not standalone, imports `SRMore.lean`).**

1 declarations are in [`SRQDigit.lean`](lean/SRQDigit.lean).

### [`SRRange.lean`](lean/SRRange.lean)

**verified (not standalone, imports `SRDelta.lean`).**

3 declarations are in [`SRRange.lean`](lean/SRRange.lean).

### [`SRScale.lean`](lean/SRScale.lean)

**verified (not standalone, imports `SRSlope.lean`).**

4 declarations are in [`SRScale.lean`](lean/SRScale.lean).

### [`SRSlope.lean`](lean/SRSlope.lean)

**verified (not standalone, imports `SRCompare.lean`).**

3 declarations are in [`SRSlope.lean`](lean/SRSlope.lean).

### [`ScaleCriterion.lean`](lean/ScaleCriterion.lean)

**verified (not standalone, imports `ScaledSum.lean`).**

3 declarations are in [`ScaleCriterion.lean`](lean/ScaleCriterion.lean).

### [`Scaled.lean`](lean/Scaled.lean)

**verified (not standalone, imports `RateVal.lean`).**

3 declarations are in [`Scaled.lean`](lean/Scaled.lean).

### [`ScaledSum.lean`](lean/ScaledSum.lean)

**verified (not standalone, imports `Scaled.lean`).**

3 declarations are in [`ScaledSum.lean`](lean/ScaledSum.lean).

### [`Scratch.lean`](lean/unverified/Scratch.lean)

**unverified (not standalone, imports `ChainRough.lean`) — fails.**

First error

> Unknown constant `Nat.succ_mul_choose_eq`

No named theorems or lemmas found.

### [`Second.lean`](lean/Second.lean)

**verified (not standalone, imports `SmallL.lean`).**

10 declarations are in [`Second.lean`](lean/Second.lean).

### [`SemiAux.lean`](lean/unverified/SemiAux.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

3 declarations are in [`SemiAux.lean`](lean/unverified/SemiAux.lean).

### [`SemiDigit.lean`](lean/SemiDigit.lean)

**verified (not standalone, imports `SemiVariable.lean`).**

2 declarations are in [`SemiDigit.lean`](lean/SemiDigit.lean).

### [`SemiEnd.lean`](lean/unverified/SemiEnd.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

2 declarations are in [`SemiEnd.lean`](lean/unverified/SemiEnd.lean).

### [`SemiMix.lean`](lean/SemiMix.lean)

**verified (not standalone, imports `FortySafe.lean`, `SemiDigit.lean`).**

No named theorems or lemmas found.

### [`SemiTight.lean`](lean/SemiTight.lean)

**verified (not standalone, imports `RoughTop.lean`).**

2 declarations are in [`SemiTight.lean`](lean/SemiTight.lean).

### [`SemiVariable.lean`](lean/SemiVariable.lean)

**verified (not standalone, imports `FortyFinish.lean`).**

2 declarations are in [`SemiVariable.lean`](lean/SemiVariable.lean).

### [`SemiWindow.lean`](lean/SemiWindow.lean)

**verified (not standalone, imports `Cross.lean`).**

3 declarations are in [`SemiWindow.lean`](lean/SemiWindow.lean).

### [`SevAlg.lean`](lean/SevAlg.lean)

**verified (not standalone, imports `SevSum.lean`).**

3 declarations are in [`SevAlg.lean`](lean/SevAlg.lean).

### [`SevDigit.lean`](lean/SevDigit.lean)

**verified (not standalone, imports `SevLower.lean`).**

1 declarations are in [`SevDigit.lean`](lean/SevDigit.lean).

### [`SevEarly.lean`](lean/SevEarly.lean)

**verified (not standalone, imports `SevStart.lean`).**

2 declarations are in [`SevEarly.lean`](lean/SevEarly.lean).

### [`SevLower.lean`](lean/SevLower.lean)

**verified (not standalone, imports `SevUpper.lean`).**

1 declarations are in [`SevLower.lean`](lean/SevLower.lean).

### [`SevStart.lean`](lean/SevStart.lean)

**verified (not standalone, imports `ElevenFinish.lean`).**

1 declarations are in [`SevStart.lean`](lean/SevStart.lean).

### [`SevSum.lean`](lean/SevSum.lean)

**verified (not standalone, imports `SevEarly.lean`).**

2 declarations are in [`SevSum.lean`](lean/SevSum.lean).

### [`SevUpper.lean`](lean/SevUpper.lean)

**verified (not standalone, imports `SevAlg.lean`).**

1 declarations are in [`SevUpper.lean`](lean/SevUpper.lean).

### [`SeventhClass.lean`](lean/SeventhClass.lean)

**verified (not standalone, imports `PeriodBand.lean`).**

2 declarations are in [`SeventhClass.lean`](lean/SeventhClass.lean).

### [`SeventhSmall.lean`](lean/SeventhSmall.lean)

**verified (not standalone, imports `EvenStrong.lean`).**

2 declarations are in [`SeventhSmall.lean`](lean/SeventhSmall.lean).

### [`ShiftSquare.lean`](lean/ShiftSquare.lean)

**verified (not standalone, imports `WeightPeriod.lean`).**

2 declarations are in [`ShiftSquare.lean`](lean/ShiftSquare.lean).

### [`Short.lean`](lean/Short.lean)

**verified.**

727 declarations are in [`Short.lean`](lean/Short.lean).

### [`Short4a.lean`](lean/Short4a.lean)

**verified.**

652 declarations are in [`Short4a.lean`](lean/Short4a.lean).

### [`Short5a.lean`](lean/Short5a.lean)

**verified.**

695 declarations are in [`Short5a.lean`](lean/Short5a.lean).

### [`Short5b.lean`](lean/Short5b.lean)

**verified.**

701 declarations are in [`Short5b.lean`](lean/Short5b.lean).

### [`Short6d.lean`](lean/Short6d.lean)

**verified.**

727 declarations are in [`Short6d.lean`](lean/Short6d.lean).

### [`ShortChecked.lean`](lean/ShortChecked.lean)

**verified.**

641 declarations are in [`ShortChecked.lean`](lean/ShortChecked.lean).

### [`ShortForce.lean`](lean/ShortForce.lean)

**verified (not standalone, imports `ShortFront.lean`).**

1 declarations are in [`ShortForce.lean`](lean/ShortForce.lean).

### [`ShortFront.lean`](lean/ShortFront.lean)

**verified (not standalone, imports `ShortPeriod.lean`).**

2 declarations are in [`ShortFront.lean`](lean/ShortFront.lean).

### [`ShortInner.lean`](lean/ShortInner.lean)

**verified (not standalone, imports `ShortForce.lean`).**

3 declarations are in [`ShortInner.lean`](lean/ShortInner.lean).

### [`ShortMod.lean`](lean/ShortMod.lean)

**verified (not standalone, imports `ShortScale.lean`).**

2 declarations are in [`ShortMod.lean`](lean/ShortMod.lean).

### [`ShortPeriod.lean`](lean/ShortPeriod.lean)

**verified (not standalone, imports `ShortMod.lean`).**

1 declarations are in [`ShortPeriod.lean`](lean/ShortPeriod.lean).

### [`ShortScale.lean`](lean/ShortScale.lean)

**verified (not standalone, imports `TableDensity.lean`).**

2 declarations are in [`ShortScale.lean`](lean/ShortScale.lean).

### [`Sigma.lean`](lean/Sigma.lean)

**verified (not standalone, imports `FinishNine.lean`).**

5 declarations are in [`Sigma.lean`](lean/Sigma.lean).

### [`SixRows.lean`](lean/SixRows.lean)

**verified (not standalone, imports `PCCount.lean`).**

2 declarations are in [`SixRows.lean`](lean/SixRows.lean).

### [`Sixth.lean`](lean/Sixth.lean)

**verified (not standalone, imports `EvenTop.lean`).**

3 declarations are in [`Sixth.lean`](lean/Sixth.lean).

### [`Size.lean`](lean/Size.lean)

**verified.**

20 declarations are in [`Size.lean`](lean/Size.lean).

### [`SizePower.lean`](lean/SizePower.lean)

**verified (not standalone, imports `SizeTwo.lean`).**

3 declarations are in [`SizePower.lean`](lean/SizePower.lean).

### [`SizeTwo.lean`](lean/SizeTwo.lean)

**verified (not standalone, imports `FinishCube.lean`).**

3 declarations are in [`SizeTwo.lean`](lean/SizeTwo.lean).

### [`SmallBand.lean`](lean/SmallBand.lean)

**verified (not standalone, imports `EFour.lean`).**

1 declarations are in [`SmallBand.lean`](lean/SmallBand.lean).

### [`SmallL.lean`](lean/SmallL.lean)

**verified (not standalone, imports `Prefix.lean`).**

13 declarations are in [`SmallL.lean`](lean/SmallL.lean).

### [`Sparse.lean`](lean/Sparse.lean)

**verified (not standalone, imports `Obstruct.lean`).**

11 declarations are in [`Sparse.lean`](lean/Sparse.lean).

### [`Special.lean`](lean/Special.lean)

**verified (not standalone, imports `Adjacent.lean`).**

2 declarations are in [`Special.lean`](lean/Special.lean).

### [`Special1.lean`](lean/Special1.lean)

**verified (not standalone, imports `Adjacent.lean`).**

2 declarations are in [`Special1.lean`](lean/Special1.lean).

### [`SplitPair.lean`](lean/SplitPair.lean)

**verified (not standalone, imports `ChainValue.lean`).**

14 declarations are in [`SplitPair.lean`](lean/SplitPair.lean).

### [`Square.lean`](lean/Square.lean)

**verified (not standalone, imports `Transfer.lean`).**

6 declarations are in [`Square.lean`](lean/Square.lean).

### [`SquareBin.lean`](lean/SquareBin.lean)

**verified (not standalone, imports `AnyFinish.lean`).**

4 declarations are in [`SquareBin.lean`](lean/SquareBin.lean).

### [`SquareDrop.lean`](lean/SquareDrop.lean)

**verified (not standalone, imports `SquareBin.lean`).**

5 declarations are in [`SquareDrop.lean`](lean/SquareDrop.lean).

### [`SquareFactors.lean`](lean/SquareFactors.lean)

**verified (not standalone, imports `SquareRatio.lean`).**

2 declarations are in [`SquareFactors.lean`](lean/SquareFactors.lean).

### [`SquareFinish.lean`](lean/SquareFinish.lean)

**verified (not standalone, imports `SquareTest.lean`, `SquareTotal.lean`).**

No named theorems or lemmas found.

### [`SquareGap.lean`](lean/SquareGap.lean)

**verified (not standalone, imports `SquareFinish.lean`).**

1 declarations are in [`SquareGap.lean`](lean/SquareGap.lean).

### [`SquareMass.lean`](lean/SquareMass.lean)

**verified (not standalone, imports `SquareDrop.lean`).**

3 declarations are in [`SquareMass.lean`](lean/SquareMass.lean).

### [`SquareRatio.lean`](lean/SquareRatio.lean)

**verified (not standalone, imports `SquareGap.lean`).**

2 declarations are in [`SquareRatio.lean`](lean/SquareRatio.lean).

### [`SquareTest.lean`](lean/SquareTest.lean)

**verified (not standalone, imports `AnyFinish.lean`).**

1 declarations are in [`SquareTest.lean`](lean/SquareTest.lean).

### [`SquareTotal.lean`](lean/SquareTotal.lean)

**verified (not standalone, imports `SquareMass.lean`).**

2 declarations are in [`SquareTotal.lean`](lean/SquareTotal.lean).

### [`StepCheck.lean`](lean/StepCheck.lean)

**verified (not standalone, imports `FortyGap.lean`).**

No named theorems or lemmas found.

### [`Stride.lean`](lean/Stride.lean)

**verified (not standalone, imports `OddGeo.lean`).**

3 declarations are in [`Stride.lean`](lean/Stride.lean).

### [`StrideFront.lean`](lean/StrideFront.lean)

**verified (not standalone, imports `Stride.lean`).**

4 declarations are in [`StrideFront.lean`](lean/StrideFront.lean).

### [`StrideOff.lean`](lean/StrideOff.lean)

**verified (not standalone, imports `StrideFront.lean`).**

2 declarations are in [`StrideOff.lean`](lean/StrideOff.lean).

### [`Strip.lean`](lean/Strip.lean)

**verified (not standalone, imports `FiveNine.lean`).**

5 declarations are in [`Strip.lean`](lean/Strip.lean).

### [`StrongGap.lean`](lean/StrongGap.lean)

**verified (not standalone, imports `FifthSmall.lean`).**

3 declarations are in [`StrongGap.lean`](lean/StrongGap.lean).

### [`T.lean`](lean/T.lean)

**verified.**

49 declarations are in [`T.lean`](lean/T.lean).

### [`TA.lean`](lean/TA.lean)

**verified.**

52 declarations are in [`TA.lean`](lean/TA.lean).

### [`TD.lean`](lean/unverified/TD.lean)

**unverified (not standalone, imports `OddSeed.lean`) — fails.**

First error

> Function expected at
>   exactTwo
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   (boundary 2 (2 * s + 1) 3 p)
> 
> Hint: The identifier `exactTwo` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

1 declarations are in [`TD.lean`](lean/unverified/TD.lean).

### [`TaAux.lean`](lean/TaAux.lean)

**verified (not standalone, imports `TaWave.lean`).**

3 declarations are in [`TaAux.lean`](lean/TaAux.lean).

### [`TaBounds.lean`](lean/TaBounds.lean)

**verified (not standalone, imports `TaPole.lean`).**

3 declarations are in [`TaBounds.lean`](lean/TaBounds.lean).

### [`TaCarry.lean`](lean/TaCarry.lean)

**verified (not standalone, imports `TaRel.lean`).**

1 declarations are in [`TaCarry.lean`](lean/TaCarry.lean).

### [`TaDouble.lean`](lean/TaDouble.lean)

**verified (not standalone, imports `TaPick.lean`).**

1 declarations are in [`TaDouble.lean`](lean/TaDouble.lean).

### [`TaExtra.lean`](lean/TaExtra.lean)

**verified (not standalone, imports `TaSwap.lean`).**

8 declarations are in [`TaExtra.lean`](lean/TaExtra.lean).

### [`TaForce.lean`](lean/TaForce.lean)

**verified (not standalone, imports `TaPrime.lean`).**

2 declarations are in [`TaForce.lean`](lean/TaForce.lean).

### [`TaGrow.lean`](lean/TaGrow.lean)

**verified (not standalone, imports `TaDouble.lean`).**

3 declarations are in [`TaGrow.lean`](lean/TaGrow.lean).

### [`TaKernel.lean`](lean/TaKernel.lean)

**verified (not standalone, imports `SRRange.lean`).**

7 declarations are in [`TaKernel.lean`](lean/TaKernel.lean).

### [`TaPick.lean`](lean/TaPick.lean)

**verified (not standalone, imports `TaCarry.lean`).**

2 declarations are in [`TaPick.lean`](lean/TaPick.lean).

### [`TaPole.lean`](lean/TaPole.lean)

**verified (not standalone, imports `TaAux.lean`).**

5 declarations are in [`TaPole.lean`](lean/TaPole.lean).

### [`TaPrime.lean`](lean/TaPrime.lean)

**verified (not standalone, imports `TaExtra.lean`).**

3 declarations are in [`TaPrime.lean`](lean/TaPrime.lean).

### [`TaProbe.lean`](lean/unverified/TaProbe.lean)

**unverified (not standalone, imports `SRRange.lean`) — fails.**

First error

> Unknown constant `Nat.exists_eq_pow_of_card_primeFactors_eq_one`

No named theorems or lemmas found.

### [`TaRel.lean`](lean/TaRel.lean)

**verified (not standalone, imports `TaForce.lean`).**

2 declarations are in [`TaRel.lean`](lean/TaRel.lean).

### [`TaSemi.lean`](lean/TaSemi.lean)

**verified (not standalone, imports `TaGrow.lean`).**

2 declarations are in [`TaSemi.lean`](lean/TaSemi.lean).

### [`TaSeries.lean`](lean/TaSeries.lean)

**verified (not standalone, imports `TaBounds.lean`).**

7 declarations are in [`TaSeries.lean`](lean/TaSeries.lean).

### [`TaSwap.lean`](lean/TaSwap.lean)

**verified (not standalone, imports `TaSeries.lean`).**

4 declarations are in [`TaSwap.lean`](lean/TaSwap.lean).

### [`TaWave.lean`](lean/TaWave.lean)

**verified (not standalone, imports `TaKernel.lean`).**

5 declarations are in [`TaWave.lean`](lean/TaWave.lean).

### [`TableBlock.lean`](lean/TableBlock.lean)

**verified (not standalone, imports `OddCubeH.lean`).**

6 declarations are in [`TableBlock.lean`](lean/TableBlock.lean).

### [`TableCauchy.lean`](lean/TableCauchy.lean)

**verified (not standalone, imports `TableMean.lean`).**

4 declarations are in [`TableCauchy.lean`](lean/TableCauchy.lean).

### [`TableCheck.lean`](lean/unverified/TableCheck.lean)

**unverified (not standalone, imports `OddCubeH.lean`) — fails.**

First error

> Unknown constant `Finset.sum_image_le`

No named theorems or lemmas found.

### [`TableCount.lean`](lean/TableCount.lean)

**verified (not standalone, imports `TableFactor.lean`).**

3 declarations are in [`TableCount.lean`](lean/TableCount.lean).

### [`TableDecay.lean`](lean/TableDecay.lean)

**verified (not standalone, imports `TableEstimate.lean`).**

2 declarations are in [`TableDecay.lean`](lean/TableDecay.lean).

### [`TableDensity.lean`](lean/TableDensity.lean)

**verified (not standalone, imports `TableCount.lean`).**

2 declarations are in [`TableDensity.lean`](lean/TableDensity.lean).

### [`TableEstimate.lean`](lean/TableEstimate.lean)

**verified (not standalone, imports `TableCauchy.lean`).**

3 declarations are in [`TableEstimate.lean`](lean/TableEstimate.lean).

### [`TableFactor.lean`](lean/TableFactor.lean)

**verified (not standalone, imports `TableDecay.lean`).**

3 declarations are in [`TableFactor.lean`](lean/TableFactor.lean).

### [`TableMean.lean`](lean/TableMean.lean)

**verified (not standalone, imports `TableBlock.lean`).**

5 declarations are in [`TableMean.lean`](lean/TableMean.lean).

### [`TailThree.lean`](lean/TailThree.lean)

**verified (not standalone, imports `DoubleRatio.lean`).**

2 declarations are in [`TailThree.lean`](lean/TailThree.lean).

### [`TallEnd.lean`](lean/TallEnd.lean)

**verified (not standalone, imports `TallGeom.lean`).**

2 declarations are in [`TallEnd.lean`](lean/TallEnd.lean).

### [`TallFinish.lean`](lean/TallFinish.lean)

**verified (not standalone, imports `TallSum.lean`).**

3 declarations are in [`TallFinish.lean`](lean/TallFinish.lean).

### [`TallFront.lean`](lean/TallFront.lean)

**verified (not standalone, imports `TallOff.lean`).**

2 declarations are in [`TallFront.lean`](lean/TallFront.lean).

### [`TallGeom.lean`](lean/TallGeom.lean)

**verified (not standalone, imports `TallTwo.lean`).**

3 declarations are in [`TallGeom.lean`](lean/TallGeom.lean).

### [`TallOdd.lean`](lean/unverified/TallOdd.lean)

**unverified (not standalone, imports `OddSeed.lean`) — fails.**

First error

> Function expected at
>   exactTwo
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   (boundary 2 (2 * s + 1) 3 p)
> 
> Hint: The identifier `exactTwo` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

3 declarations are in [`TallOdd.lean`](lean/unverified/TallOdd.lean).

### [`TallOff.lean`](lean/TallOff.lean)

**verified (not standalone, imports `TallEnd.lean`).**

2 declarations are in [`TallOff.lean`](lean/TallOff.lean).

### [`TallOne.lean`](lean/TallOne.lean)

**verified (not standalone, imports `TopOddFinish.lean`).**

3 declarations are in [`TallOne.lean`](lean/TallOne.lean).

### [`TallSum.lean`](lean/TallSum.lean)

**verified (not standalone, imports `TallFront.lean`).**

2 declarations are in [`TallSum.lean`](lean/TallSum.lean).

### [`TallTwo.lean`](lean/TallTwo.lean)

**verified (not standalone, imports `TallOne.lean`).**

2 declarations are in [`TallTwo.lean`](lean/TallTwo.lean).

### [`Tenth.lean`](lean/Tenth.lean)

**verified (not standalone, imports `ThirdWindow.lean`).**

2 declarations are in [`Tenth.lean`](lean/Tenth.lean).

### [`TestGeom.lean`](lean/TestGeom.lean)

**verified (not standalone, imports `GeoTransfer.lean`).**

5 declarations are in [`TestGeom.lean`](lean/TestGeom.lean).

### [`TestMvt.lean`](lean/unverified/TestMvt.lean)

**unverified (not standalone, imports `BellMain.lean`) — fails.**

First error

> Unknown constant `Nat.Coprime.eq_of_mul_eq_mul`

No named theorems or lemmas found.

### [`TfBase.lean`](lean/TfBase.lean)

**verified (not standalone, imports `TfLimit.lean`).**

3 declarations are in [`TfBase.lean`](lean/TfBase.lean).

### [`TfBetween.lean`](lean/TfBetween.lean)

**verified (not standalone, imports `TfScale.lean`).**

1 declarations are in [`TfBetween.lean`](lean/TfBetween.lean).

### [`TfCross.lean`](lean/TfCross.lean)

**verified (not standalone, imports `TfSelect.lean`).**

5 declarations are in [`TfCross.lean`](lean/TfCross.lean).

### [`TfFinish.lean`](lean/TfFinish.lean)

**verified (not standalone, imports `TfPoint.lean`).**

3 declarations are in [`TfFinish.lean`](lean/TfFinish.lean).

### [`TfFixed.lean`](lean/TfFixed.lean)

**verified (not standalone, imports `TfFinish.lean`).**

2 declarations are in [`TfFixed.lean`](lean/TfFixed.lean).

### [`TfHole.lean`](lean/TfHole.lean)

**verified (not standalone, imports `TfBase.lean`).**

5 declarations are in [`TfHole.lean`](lean/TfHole.lean).

### [`TfLimit.lean`](lean/TfLimit.lean)

**verified (not standalone, imports `TaSemi.lean`).**

3 declarations are in [`TfLimit.lean`](lean/TfLimit.lean).

### [`TfNonzero.lean`](lean/TfNonzero.lean)

**verified (not standalone, imports `TfBetween.lean`).**

8 declarations are in [`TfNonzero.lean`](lean/TfNonzero.lean).

### [`TfPoint.lean`](lean/TfPoint.lean)

**verified (not standalone, imports `TfShift.lean`).**

3 declarations are in [`TfPoint.lean`](lean/TfPoint.lean).

### [`TfScale.lean`](lean/TfScale.lean)

**verified (not standalone, imports `TfHole.lean`).**

4 declarations are in [`TfScale.lean`](lean/TfScale.lean).

### [`TfSelect.lean`](lean/TfSelect.lean)

**verified (not standalone, imports `TfWeight.lean`).**

4 declarations are in [`TfSelect.lean`](lean/TfSelect.lean).

### [`TfShift.lean`](lean/TfShift.lean)

**verified (not standalone, imports `TfCross.lean`).**

3 declarations are in [`TfShift.lean`](lean/TfShift.lean).

### [`TfThin.lean`](lean/TfThin.lean)

**verified (not standalone, imports `TfNonzero.lean`).**

4 declarations are in [`TfThin.lean`](lean/TfThin.lean).

### [`TfWeight.lean`](lean/TfWeight.lean)

**verified (not standalone, imports `TfThin.lean`).**

5 declarations are in [`TfWeight.lean`](lean/TfWeight.lean).

### [`TgBound.lean`](lean/TgBound.lean)

**verified (not standalone, imports `TgSize.lean`).**

2 declarations are in [`TgBound.lean`](lean/TgBound.lean).

### [`TgClose.lean`](lean/TgClose.lean)

**verified (not standalone, imports `TgTable.lean`).**

2 declarations are in [`TgClose.lean`](lean/TgClose.lean).

### [`TgGap.lean`](lean/TgGap.lean)

**verified (not standalone, imports `TgBound.lean`).**

3 declarations are in [`TgGap.lean`](lean/TgGap.lean).

### [`TgPoly.lean`](lean/TgPoly.lean)

**verified (not standalone, imports `TwPowers.lean`).**

2 declarations are in [`TgPoly.lean`](lean/TgPoly.lean).

### [`TgSize.lean`](lean/TgSize.lean)

**verified (not standalone, imports `TgPoly.lean`).**

3 declarations are in [`TgSize.lean`](lean/TgSize.lean).

### [`TgTable.lean`](lean/TgTable.lean)

**verified (not standalone, imports `TgGap.lean`).**

1 declarations are in [`TgTable.lean`](lean/TgTable.lean).

### [`TgTwin.lean`](lean/TgTwin.lean)

**verified (not standalone, imports `TgClose.lean`).**

3 declarations are in [`TgTwin.lean`](lean/TgTwin.lean).

### [`ThCompare.lean`](lean/ThCompare.lean)

**verified (not standalone, imports `TmFactors.lean`).**

5 declarations are in [`ThCompare.lean`](lean/ThCompare.lean).

### [`ThFixed.lean`](lean/ThFixed.lean)

**verified (not standalone, imports `ThRows.lean`).**

3 declarations are in [`ThFixed.lean`](lean/ThFixed.lean).

### [`ThIsolate.lean`](lean/ThIsolate.lean)

**verified (not standalone, imports `ThLimit.lean`).**

2 declarations are in [`ThIsolate.lean`](lean/ThIsolate.lean).

### [`ThLimit.lean`](lean/ThLimit.lean)

**verified (not standalone, imports `ThSparse.lean`).**

2 declarations are in [`ThLimit.lean`](lean/ThLimit.lean).

### [`ThMate.lean`](lean/ThMate.lean)

**verified (not standalone, imports `ThMove.lean`).**

2 declarations are in [`ThMate.lean`](lean/ThMate.lean).

### [`ThMove.lean`](lean/ThMove.lean)

**verified (not standalone, imports `ThIsolate.lean`).**

2 declarations are in [`ThMove.lean`](lean/ThMove.lean).

### [`ThRows.lean`](lean/ThRows.lean)

**verified (not standalone, imports `ThMate.lean`).**

2 declarations are in [`ThRows.lean`](lean/ThRows.lean).

### [`ThSparse.lean`](lean/ThSparse.lean)

**verified (not standalone, imports `ThCompare.lean`).**

2 declarations are in [`ThSparse.lean`](lean/ThSparse.lean).

### [`ThirdBlock.lean`](lean/ThirdBlock.lean)

**verified (not standalone, imports `SeventhClass.lean`).**

3 declarations are in [`ThirdBlock.lean`](lean/ThirdBlock.lean).

### [`ThirdDigit.lean`](lean/ThirdDigit.lean)

**verified (not standalone, imports `Vander.lean`).**

4 declarations are in [`ThirdDigit.lean`](lean/ThirdDigit.lean).

### [`ThirdWindow.lean`](lean/ThirdWindow.lean)

**verified (not standalone, imports `ThirdDigit.lean`).**

3 declarations are in [`ThirdWindow.lean`](lean/ThirdWindow.lean).

### [`ThreeFive.lean`](lean/ThreeFive.lean)

**verified (not standalone, imports `Eight.lean`).**

3 declarations are in [`ThreeFive.lean`](lean/ThreeFive.lean).

### [`TinySum.lean`](lean/TinySum.lean)

**verified (not standalone, imports `LengthEven.lean`).**

2 declarations are in [`TinySum.lean`](lean/TinySum.lean).

### [`TmCluster.lean`](lean/TmCluster.lean)

**verified (not standalone, imports `TmInside.lean`).**

2 declarations are in [`TmCluster.lean`](lean/TmCluster.lean).

### [`TmEnd.lean`](lean/TmEnd.lean)

**verified (not standalone, imports `TmSystem.lean`).**

3 declarations are in [`TmEnd.lean`](lean/TmEnd.lean).

### [`TmFactors.lean`](lean/TmFactors.lean)

**verified (not standalone, imports `TmFixed.lean`).**

4 declarations are in [`TmFactors.lean`](lean/TmFactors.lean).

### [`TmFixed.lean`](lean/TmFixed.lean)

**verified (not standalone, imports `TmRows.lean`).**

3 declarations are in [`TmFixed.lean`](lean/TmFixed.lean).

### [`TmInside.lean`](lean/TmInside.lean)

**verified (not standalone, imports `TmEnd.lean`).**

2 declarations are in [`TmInside.lean`](lean/TmInside.lean).

### [`TmInterval.lean`](lean/TmInterval.lean)

**verified (not standalone, imports `TmRepeat.lean`).**

4 declarations are in [`TmInterval.lean`](lean/TmInterval.lean).

### [`TmIsolate.lean`](lean/TmIsolate.lean)

**verified (not standalone, imports `TmCluster.lean`).**

4 declarations are in [`TmIsolate.lean`](lean/TmIsolate.lean).

### [`TmLim.lean`](lean/TmLim.lean)

**verified (not standalone, imports `TmRatio.lean`).**

7 declarations are in [`TmLim.lean`](lean/TmLim.lean).

### [`TmMate.lean`](lean/TmMate.lean)

**verified (not standalone, imports `TmRowLim.lean`).**

1 declarations are in [`TmMate.lean`](lean/TmMate.lean).

### [`TmRatio.lean`](lean/TmRatio.lean)

**verified (not standalone, imports `TmSmall.lean`).**

5 declarations are in [`TmRatio.lean`](lean/TmRatio.lean).

### [`TmRepeat.lean`](lean/TmRepeat.lean)

**verified (not standalone, imports `TmLim.lean`).**

4 declarations are in [`TmRepeat.lean`](lean/TmRepeat.lean).

### [`TmRow.lean`](lean/TmRow.lean)

**verified (not standalone, imports `TmIsolate.lean`).**

12 declarations are in [`TmRow.lean`](lean/TmRow.lean).

### [`TmRowLim.lean`](lean/TmRowLim.lean)

**verified (not standalone, imports `TmRow.lean`).**

4 declarations are in [`TmRowLim.lean`](lean/TmRowLim.lean).

### [`TmRows.lean`](lean/TmRows.lean)

**verified (not standalone, imports `TmMate.lean`).**

2 declarations are in [`TmRows.lean`](lean/TmRows.lean).

### [`TmSmall.lean`](lean/TmSmall.lean)

**verified (not standalone, imports `TmThin.lean`).**

4 declarations are in [`TmSmall.lean`](lean/TmSmall.lean).

### [`TmStep.lean`](lean/TmStep.lean)

**verified (not standalone, imports `TfFixed.lean`).**

6 declarations are in [`TmStep.lean`](lean/TmStep.lean).

### [`TmSystem.lean`](lean/TmSystem.lean)

**verified (not standalone, imports `TmInterval.lean`).**

18 declarations are in [`TmSystem.lean`](lean/TmSystem.lean).

### [`TmThin.lean`](lean/TmThin.lean)

**verified (not standalone, imports `TmStep.lean`).**

5 declarations are in [`TmThin.lean`](lean/TmThin.lean).

### [`TopBlock.lean`](lean/TopBlock.lean)

**verified (not standalone, imports `SizePower.lean`).**

2 declarations are in [`TopBlock.lean`](lean/TopBlock.lean).

### [`TopOdd.lean`](lean/TopOdd.lean)

**verified (not standalone, imports `WeightFive.lean`).**

5 declarations are in [`TopOdd.lean`](lean/TopOdd.lean).

### [`TopOddFinish.lean`](lean/TopOddFinish.lean)

**verified (not standalone, imports `TopOddTests.lean`).**

2 declarations are in [`TopOddFinish.lean`](lean/TopOddFinish.lean).

### [`TopOddTests.lean`](lean/TopOddTests.lean)

**verified (not standalone, imports `StrideOff.lean`).**

2 declarations are in [`TopOddTests.lean`](lean/TopOddTests.lean).

### [`TopPair.lean`](lean/TopPair.lean)

**verified (not standalone, imports `BigFront.lean`).**

3 declarations are in [`TopPair.lean`](lean/TopPair.lean).

### [`TopPattern.lean`](lean/TopPattern.lean)

**verified (not standalone, imports `HarmonicForce.lean`).**

1 declarations are in [`TopPattern.lean`](lean/TopPattern.lean).

### [`TopShort.lean`](lean/TopShort.lean)

**verified (not standalone, imports `TallFinish.lean`).**

2 declarations are in [`TopShort.lean`](lean/TopShort.lean).

### [`TopThree.lean`](lean/TopThree.lean)

**verified (not standalone, imports `LargeEven.lean`).**

2 declarations are in [`TopThree.lean`](lean/TopThree.lean).

### [`TopWeightShift.lean`](lean/TopWeightShift.lean)

**verified (not standalone, imports `TopPair.lean`).**

2 declarations are in [`TopWeightShift.lean`](lean/TopWeightShift.lean).

### [`Transfer.lean`](lean/Transfer.lean)

**verified (not standalone, imports `NextDigit.lean`).**

14 declarations are in [`Transfer.lean`](lean/Transfer.lean).

### [`TriFac.lean`](lean/TriFac.lean)

**verified (not standalone, imports `TriOdd.lean`).**

3 declarations are in [`TriFac.lean`](lean/TriFac.lean).

### [`TriNeed.lean`](lean/TriNeed.lean)

**verified (not standalone, imports `TriThird.lean`).**

1 declarations are in [`TriNeed.lean`](lean/TriNeed.lean).

### [`TriOdd.lean`](lean/TriOdd.lean)

**verified (not standalone, imports `DySeven.lean`).**

2 declarations are in [`TriOdd.lean`](lean/TriOdd.lean).

### [`TriPair.lean`](lean/TriPair.lean)

**verified (not standalone, imports `TriFac.lean`).**

2 declarations are in [`TriPair.lean`](lean/TriPair.lean).

### [`TriThird.lean`](lean/TriThird.lean)

**verified (not standalone, imports `TriPair.lean`).**

2 declarations are in [`TriThird.lean`](lean/TriThird.lean).

### [`TripleGeom.lean`](lean/TripleGeom.lean)

**verified (not standalone, imports `ThirdBlock.lean`).**

3 declarations are in [`TripleGeom.lean`](lean/TripleGeom.lean).

### [`TuCompare.lean`](lean/TuCompare.lean)

**verified (not standalone, imports `TuHeight.lean`).**

1 declarations are in [`TuCompare.lean`](lean/TuCompare.lean).

### [`TuHeight.lean`](lean/TuHeight.lean)

**verified (not standalone, imports `TuStep.lean`).**

3 declarations are in [`TuHeight.lean`](lean/TuHeight.lean).

### [`TuLevel.lean`](lean/TuLevel.lean)

**verified (not standalone, imports `TuUniform.lean`).**

2 declarations are in [`TuLevel.lean`](lean/TuLevel.lean).

### [`TuRough.lean`](lean/TuRough.lean)

**verified (not standalone, imports `TuCompare.lean`).**

2 declarations are in [`TuRough.lean`](lean/TuRough.lean).

### [`TuStep.lean`](lean/TuStep.lean)

**verified (not standalone, imports `TzDyadic.lean`).**

8 declarations are in [`TuStep.lean`](lean/TuStep.lean).

### [`TuUniform.lean`](lean/TuUniform.lean)

**verified (not standalone, imports `TuRough.lean`).**

1 declarations are in [`TuUniform.lean`](lean/TuUniform.lean).

### [`TuneBell.lean`](lean/TuneBell.lean)

**verified (not standalone, imports `BellMain.lean`).**

3 declarations are in [`TuneBell.lean`](lean/TuneBell.lean).

### [`TuneCard.lean`](lean/TuneCard.lean)

**verified (not standalone, imports `TuneCount.lean`).**

2 declarations are in [`TuneCard.lean`](lean/TuneCard.lean).

### [`TuneCount.lean`](lean/TuneCount.lean)

**verified (not standalone, imports `CountLayer.lean`).**

7 declarations are in [`TuneCount.lean`](lean/TuneCount.lean).

### [`TuneCurve.lean`](lean/TuneCurve.lean)

**verified (not standalone, imports `TuneBell.lean`).**

2 declarations are in [`TuneCurve.lean`](lean/TuneCurve.lean).

### [`TuneMain.lean`](lean/TuneMain.lean)

**verified (not standalone, imports `TuneCurve.lean`).**

1 declarations are in [`TuneMain.lean`](lean/TuneMain.lean).

### [`TuneRatio.lean`](lean/TuneRatio.lean)

**verified (not standalone, imports `TuneMain.lean`).**

5 declarations are in [`TuneRatio.lean`](lean/TuneRatio.lean).

### [`TvArch.lean`](lean/TvArch.lean)

**verified (not standalone, imports `TvSize.lean`).**

7 declarations are in [`TvArch.lean`](lean/TvArch.lean).

### [`TvCount.lean`](lean/TvCount.lean)

**verified (not standalone, imports `TvDir.lean`).**

1 declarations are in [`TvCount.lean`](lean/TvCount.lean).

### [`TvCubic.lean`](lean/TvCubic.lean)

**verified (not standalone, imports `TvSign.lean`).**

3 declarations are in [`TvCubic.lean`](lean/TvCubic.lean).

### [`TvDir.lean`](lean/TvDir.lean)

**verified (not standalone, imports `TvSpan.lean`).**

2 declarations are in [`TvDir.lean`](lean/TvDir.lean).

### [`TvEnt.lean`](lean/TvEnt.lean)

**verified (not standalone, imports `TvArch.lean`).**

1 declarations are in [`TvEnt.lean`](lean/TvEnt.lean).

### [`TvFourth.lean`](lean/TvFourth.lean)

**verified (not standalone, imports `TvPure.lean`).**

1 declarations are in [`TvFourth.lean`](lean/TvFourth.lean).

### [`TvLevel.lean`](lean/TvLevel.lean)

**verified (not standalone, imports `TvRows.lean`).**

1 declarations are in [`TvLevel.lean`](lean/TvLevel.lean).

### [`TvPure.lean`](lean/TvPure.lean)

**verified (not standalone, imports `TvLevel.lean`).**

2 declarations are in [`TvPure.lean`](lean/TvPure.lean).

### [`TvRows.lean`](lean/TvRows.lean)

**verified (not standalone, imports `TvTop.lean`).**

2 declarations are in [`TvRows.lean`](lean/TvRows.lean).

### [`TvSign.lean`](lean/TvSign.lean)

**verified (not standalone, imports `TuLevel.lean`).**

1 declarations are in [`TvSign.lean`](lean/TvSign.lean).

### [`TvSize.lean`](lean/TvSize.lean)

**verified (not standalone, imports `TvCubic.lean`).**

2 declarations are in [`TvSize.lean`](lean/TvSize.lean).

### [`TvSpan.lean`](lean/TvSpan.lean)

**verified (not standalone, imports `TvEnt.lean`).**

2 declarations are in [`TvSpan.lean`](lean/TvSpan.lean).

### [`TvTop.lean`](lean/TvTop.lean)

**verified (not standalone, imports `TvCount.lean`).**

9 declarations are in [`TvTop.lean`](lean/TvTop.lean).

### [`TwBand.lean`](lean/TwBand.lean)

**verified (not standalone, imports `TwRows.lean`).**

3 declarations are in [`TwBand.lean`](lean/TwBand.lean).

### [`TwDense.lean`](lean/TwDense.lean)

**verified (not standalone, imports `TwBand.lean`).**

3 declarations are in [`TwDense.lean`](lean/TwDense.lean).

### [`TwFiber.lean`](lean/TwFiber.lean)

**verified (not standalone, imports `TwDense.lean`).**

2 declarations are in [`TwFiber.lean`](lean/TwFiber.lean).

### [`TwMate.lean`](lean/TwMate.lean)

**verified (not standalone, imports `TwMove.lean`).**

1 declarations are in [`TwMate.lean`](lean/TwMate.lean).

### [`TwMove.lean`](lean/TwMove.lean)

**verified (not standalone, imports `TwTail.lean`).**

2 declarations are in [`TwMove.lean`](lean/TwMove.lean).

### [`TwPowers.lean`](lean/TwPowers.lean)

**verified (not standalone, imports `TwFiber.lean`).**

2 declarations are in [`TwPowers.lean`](lean/TwPowers.lean).

### [`TwRow.lean`](lean/TwRow.lean)

**verified (not standalone, imports `TwSparse.lean`).**

8 declarations are in [`TwRow.lean`](lean/TwRow.lean).

### [`TwRows.lean`](lean/TwRows.lean)

**verified (not standalone, imports `TwMate.lean`).**

2 declarations are in [`TwRows.lean`](lean/TwRows.lean).

### [`TwSparse.lean`](lean/TwSparse.lean)

**verified (not standalone, imports `ThFixed.lean`).**

2 declarations are in [`TwSparse.lean`](lean/TwSparse.lean).

### [`TwTail.lean`](lean/TwTail.lean)

**verified (not standalone, imports `TwRow.lean`).**

3 declarations are in [`TwTail.lean`](lean/TwTail.lean).

### [`TwiceRange.lean`](lean/TwiceRange.lean)

**verified (not standalone, imports `EvenOpp.lean`).**

3 declarations are in [`TwiceRange.lean`](lean/TwiceRange.lean).

### [`TwoCases.lean`](lean/TwoCases.lean)

**verified (not standalone, imports `Half.lean`).**

2 declarations are in [`TwoCases.lean`](lean/TwoCases.lean).

### [`TwoPeak.lean`](lean/TwoPeak.lean)

**verified (not standalone, imports `TailThree.lean`).**

1 declarations are in [`TwoPeak.lean`](lean/TwoPeak.lean).

### [`TwoThree.lean`](lean/TwoThree.lean)

**verified (not standalone, imports `SemiTight.lean`).**

3 declarations are in [`TwoThree.lean`](lean/TwoThree.lean).

### [`TzBox.lean`](lean/TzBox.lean)

**verified (not standalone, imports `TzFactor.lean`).**

2 declarations are in [`TzBox.lean`](lean/TzBox.lean).

### [`TzCompare.lean`](lean/TzCompare.lean)

**verified (not standalone, imports `TzEntropy.lean`).**

2 declarations are in [`TzCompare.lean`](lean/TzCompare.lean).

### [`TzDyadic.lean`](lean/TzDyadic.lean)

**verified (not standalone, imports `TzKey.lean`).**

1 declarations are in [`TzDyadic.lean`](lean/TzDyadic.lean).

### [`TzEncode.lean`](lean/TzEncode.lean)

**verified (not standalone, imports `TzBox.lean`).**

1 declarations are in [`TzEncode.lean`](lean/TzEncode.lean).

### [`TzEntropy.lean`](lean/TzEntropy.lean)

**verified (not standalone, imports `TzStirling.lean`).**

2 declarations are in [`TzEntropy.lean`](lean/TzEntropy.lean).

### [`TzFactor.lean`](lean/TzFactor.lean)

**verified (not standalone, imports `TzCompare.lean`).**

2 declarations are in [`TzFactor.lean`](lean/TzFactor.lean).

### [`TzGroup.lean`](lean/TzGroup.lean)

**verified (not standalone, imports `TzWitness.lean`).**

3 declarations are in [`TzGroup.lean`](lean/TzGroup.lean).

### [`TzKey.lean`](lean/TzKey.lean)

**verified (not standalone, imports `TzEncode.lean`).**

2 declarations are in [`TzKey.lean`](lean/TzKey.lean).

### [`TzLeader.lean`](lean/TzLeader.lean)

**verified (not standalone, imports `TzTail.lean`).**

1 declarations are in [`TzLeader.lean`](lean/TzLeader.lean).

### [`TzPair.lean`](lean/TzPair.lean)

**verified (not standalone, imports `TzLeader.lean`).**

1 declarations are in [`TzPair.lean`](lean/TzPair.lean).

### [`TzRow.lean`](lean/TzRow.lean)

**verified (not standalone, imports `TzSmall.lean`).**

3 declarations are in [`TzRow.lean`](lean/TzRow.lean).

### [`TzSmall.lean`](lean/TzSmall.lean)

**verified (not standalone, imports `TgTwin.lean`).**

2 declarations are in [`TzSmall.lean`](lean/TzSmall.lean).

### [`TzStirling.lean`](lean/TzStirling.lean)

**verified (not standalone, imports `TzPair.lean`).**

2 declarations are in [`TzStirling.lean`](lean/TzStirling.lean).

### [`TzTail.lean`](lean/TzTail.lean)

**verified (not standalone, imports `TzGroup.lean`).**

1 declarations are in [`TzTail.lean`](lean/TzTail.lean).

### [`TzWitness.lean`](lean/TzWitness.lean)

**verified (not standalone, imports `TzRow.lean`).**

2 declarations are in [`TzWitness.lean`](lean/TzWitness.lean).

### [`UniformBound.lean`](lean/UniformBound.lean)

**verified (not standalone, imports `UniformFront.lean`).**

1 declarations are in [`UniformBound.lean`](lean/UniformBound.lean).

### [`UniformFamilies.lean`](lean/UniformFamilies.lean)

**verified (not standalone, imports `UniformBound.lean`).**

3 declarations are in [`UniformFamilies.lean`](lean/UniformFamilies.lean).

### [`UniformFront.lean`](lean/UniformFront.lean)

**verified (not standalone, imports `TopWeightShift.lean`).**

3 declarations are in [`UniformFront.lean`](lean/UniformFront.lean).

### [`Unique.lean`](lean/Unique.lean)

**verified (not standalone, imports `Digits.lean`).**

4 declarations are in [`Unique.lean`](lean/Unique.lean).

### [`UniqueDrop.lean`](lean/UniqueDrop.lean)

**verified (not standalone, imports `UniqueSign.lean`).**

2 declarations are in [`UniqueDrop.lean`](lean/UniqueDrop.lean).

### [`UniqueFlip.lean`](lean/UniqueFlip.lean)

**verified (not standalone, imports `UniqueDrop.lean`).**

1 declarations are in [`UniqueFlip.lean`](lean/UniqueFlip.lean).

### [`UniqueMain.lean`](lean/UniqueMain.lean)

**verified (not standalone, imports `UniqueFlip.lean`).**

1 declarations are in [`UniqueMain.lean`](lean/UniqueMain.lean).

### [`UniqueNext.lean`](lean/UniqueNext.lean)

**verified (not standalone, imports `UniqueThree.lean`).**

3 declarations are in [`UniqueNext.lean`](lean/UniqueNext.lean).

### [`UniqueSign.lean`](lean/UniqueSign.lean)

**verified (not standalone, imports `NegLink.lean`).**

5 declarations are in [`UniqueSign.lean`](lean/UniqueSign.lean).

### [`UniqueThree.lean`](lean/UniqueThree.lean)

**verified (not standalone, imports `UniqueMain.lean`).**

1 declarations are in [`UniqueThree.lean`](lean/UniqueThree.lean).

### [`UniversalSize.lean`](lean/UniversalSize.lean)

**verified (not standalone, imports `LargeOdd.lean`).**

4 declarations are in [`UniversalSize.lean`](lean/UniversalSize.lean).

### [`UniversalWindow.lean`](lean/UniversalWindow.lean)

**verified (not standalone, imports `UniversalSize.lean`).**

1 declarations are in [`UniversalWindow.lean`](lean/UniversalWindow.lean).

### [`UpperRange.lean`](lean/UpperRange.lean)

**verified (not standalone, imports `WindowOthers.lean`).**

3 declarations are in [`UpperRange.lean`](lean/UpperRange.lean).

### [`Vander.lean`](lean/Vander.lean)

**verified (not standalone, imports `TopOdd.lean`).**

3 declarations are in [`Vander.lean`](lean/Vander.lean).

### [`WeightDrop.lean`](lean/WeightDrop.lean)

**verified (not standalone, imports `WeightScale.lean`).**

2 declarations are in [`WeightDrop.lean`](lean/WeightDrop.lean).

### [`WeightEight.lean`](lean/WeightEight.lean)

**verified (not standalone, imports `Weights.lean`).**

4 declarations are in [`WeightEight.lean`](lean/WeightEight.lean).

### [`WeightFive.lean`](lean/WeightFive.lean)

**verified (not standalone, imports `WeightEight.lean`).**

6 declarations are in [`WeightFive.lean`](lean/WeightFive.lean).

### [`WeightPeriod.lean`](lean/WeightPeriod.lean)

**verified (not standalone, imports `WeightSum.lean`).**

1 declarations are in [`WeightPeriod.lean`](lean/WeightPeriod.lean).

### [`WeightScale.lean`](lean/WeightScale.lean)

**verified (not standalone, imports `TripleGeom.lean`).**

2 declarations are in [`WeightScale.lean`](lean/WeightScale.lean).

### [`WeightSum.lean`](lean/WeightSum.lean)

**verified (not standalone, imports `WeightDrop.lean`).**

2 declarations are in [`WeightSum.lean`](lean/WeightSum.lean).

### [`Weights.lean`](lean/Weights.lean)

**verified (not standalone, imports `TopThree.lean`).**

2 declarations are in [`Weights.lean`](lean/Weights.lean).

### [`Whole.lean`](lean/unverified/Whole.lean)

**unverified — fails.**

First error

> linarith failed to find a contradiction
> case h₂
> p q : ℕ
> hp : Nat.Prime p
> hp5 : 5 ≤ p
> hq✝ : Nat.Prime q
> hl : 3 * p < q
> he : A p q = B' p q + (p * q).choose 2
> ha : 0 < A p q
> hb : 0 < B' p q
> hAB : B' p q ≤ A p q
> bound : ∀ (r : ℕ), 3 * p ≤ r → r ≤ q → A p r < B' p r → False
> h9 : ¬9 * p ≤ q
> h640 : ¬p < 640
> h5 : ¬28 * p ≤ 5 * q
> h20 : ¬107 * p ≤ 20 * q
> hq : q ^ 4 < A p q
> h : (p * q).choose (1 + 1) * (1 + 1) = p * q * (p * q - 1)
> a✝ : q * q < p * q - 1
> ⊢ False
> failed

96 declarations are in [`Whole.lean`](lean/unverified/Whole.lean).

### [`Wide.lean`](lean/Wide.lean)

**verified (not standalone, imports `OddDigit.lean`).**

6 declarations are in [`Wide.lean`](lean/Wide.lean).

### [`Wieferich.lean`](lean/Wieferich.lean)

**verified (not standalone, imports `Order.lean`).**

3 declarations are in [`Wieferich.lean`](lean/Wieferich.lean).

### [`Window.lean`](lean/Window.lean)

**verified (not standalone, imports `Strip.lean`).**

4 declarations are in [`Window.lean`](lean/Window.lean).

### [`WindowEval.lean`](lean/WindowEval.lean)

**verified (not standalone, imports `UniformFamilies.lean`).**

1 declarations are in [`WindowEval.lean`](lean/WindowEval.lean).

### [`WindowOthers.lean`](lean/WindowOthers.lean)

**verified (not standalone, imports `WindowEval.lean`).**

1 declarations are in [`WindowOthers.lean`](lean/WindowOthers.lean).

### [`beforeSev.lean`](lean/beforeSev.lean)

**verified.**

1,375 declarations are in [`beforeSev.lean`](lean/beforeSev.lean).

### [`pre4_Reduction.lean`](lean/pre4_Reduction.lean)

**verified (not standalone, imports `SemiMix.lean`).**

73 declarations are in [`pre4_Reduction.lean`](lean/pre4_Reduction.lean).

### [`pre4_salvage.lean`](lean/pre4_salvage.lean)

**verified.**

1,096 declarations are in [`pre4_salvage.lean`](lean/pre4_salvage.lean).

### [`pre5_Reduction.lean`](lean/pre5_Reduction.lean)

**verified (not standalone, imports `EvenRelNext.lean`).**

89 declarations are in [`pre5_Reduction.lean`](lean/pre5_Reduction.lean).

### [`pre5_salvage.lean`](lean/pre5_salvage.lean)

**verified.**

1,394 declarations are in [`pre5_salvage.lean`](lean/pre5_salvage.lean).

### [`pre6_Reduction.lean`](lean/pre6_Reduction.lean)

**verified (not standalone, imports `SixRows.lean`).**

98 declarations are in [`pre6_Reduction.lean`](lean/pre6_Reduction.lean).

### [`round1.lean`](lean/round1.lean)

**verified.**

382 declarations are in [`round1.lean`](lean/round1.lean).

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,976 declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

### [`salvage4a.lean`](lean/salvage4a.lean)

**verified.**

1,362 declarations are in [`salvage4a.lean`](lean/salvage4a.lean).

### [`salvage5.lean`](lean/salvage5.lean)

**verified.**

1,757 declarations are in [`salvage5.lean`](lean/salvage5.lean).

### [`salvage639.lean`](lean/salvage639.lean)

**verified.**

686 declarations are in [`salvage639.lean`](lean/salvage639.lean).

### [`salvage6a.lean`](lean/salvage6a.lean)

**verified.**

1,905 declarations are in [`salvage6a.lean`](lean/salvage6a.lean).

### [`salvage6b.lean`](lean/salvage6b.lean)

**verified.**

1,993 declarations are in [`salvage6b.lean`](lean/salvage6b.lean).

### [`salvage6d.lean`](lean/salvage6d.lean)

**verified.**

2,043 declarations are in [`salvage6d.lean`](lean/salvage6d.lean).

### [`salvage6f.lean`](lean/salvage6f.lean)

**verified.**

2,089 declarations are in [`salvage6f.lean`](lean/salvage6f.lean).

## Related problems and steps

- [oeis-a268298.R1](R1/README.md)

## Beaten and unfiled work

- [`oeis-a268298.lean`](unfiled/oeis-a268298.lean) · unfiled · Partial work on A268298: G.f.: Sum_{n=-oo..+oo} x^n * (1 - x^n)^(3*n). · `reduced_iff`, `outside_candidates` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
- [`b63c0c77989e-oeis-a268298.lean`](unfiled/b63c0c77989e-oeis-a268298.lean) · unfiled · Partial work on A268298: G.f.: Sum_{n=-oo..+oo} x^n * (1 - x^n)^(3*n). · `square_close`, `narrow_square` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
- [`oeis-a268298.R1.lean`](unfiled/oeis-a268298.R1.lean) · unfiled · Reduces oeis-a268298 via `H1 → H2 → H3 → type_of% @OMA.S_oeis_a268298.main` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
