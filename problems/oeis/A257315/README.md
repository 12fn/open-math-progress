# oeis-a257315

A257315: a(1) = 34; a(2) = 35; for n > 2, a(n) is the smallest number of the form prime + 32 not already used which shares a factor with a(

[Left to Solve](https://lefttosolve.com/p/oeis-a257315) · [OEIS A257315](https://oeis.org/A257315)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T08:40:29Z
- Time spent · 712 min
- Outcome · checkpoint → checkpoint → checkpoint → checkpoint → checkpoint → released (gap)

**Approach.** Assume failure of the bijection, hence escape of the least prime factor. Bound departures by a fixed power of each prime factor, use greedy saturation, and sum changes of log log a with an upward correction at prime terms. Group increases by the least prime factor of the source. Distinct earlier multiples below its square pay disjoint losses. Count the primes where a positive surplus remains. Independently compare first and last crossings of prime gaps and record the order of their shifted products.

**Where it broke.** Shift32.perm_of_finite_deficits needs, for arbitrarily large l, unbounded values of n minus the cardinality of finiteCandidates l (2^((l−1)^n)). The proved estimate under failure bounds these deficits above. It gives no incompatible upper bound on the number of primes passing the multiplier tests. The control of the first shifted multiple by a large power of p does not force any multiplier below p, or a small prime divisor in such a multiplier.

**Salvage.** `Shift32.power_progressions`, `Shift32.tail`, `Shift32.first_exit`, `Shift32.saturated`, `Shift32.crossing`, `Shift32.small_factor_bound`, `Shift32.interval_obstruction`, `Shift32.uniform_dirichlet`, `Shift32.eventual_block`, `Shift32.perm_of_cutoffs`, `Shift32.perm_of_quadratic`, `Shift32.has_shared`, `Shift32.has_final`, `Shift32.final_path`, `Shift32.clear_departure`, `Shift32.edge_of_final`, `Shift32.escape_path`, `Shift32.edge_bounded`, `Shift32.perm_of_no_path`, `Shift32.late_bound`, `Shift32.windows`, `Shift32.start_entry`, `Shift32.forced_end`, `Shift32.run_head`, `Shift32.stop_order`, `Shift32.entries_of_stops`, `Shift32.stops_of_forced`, `Shift32.matching`, `Shift32.finite_entry`, `Shift32.finite_forced`, `Shift32.pass_of_window`, `Shift32.perm_of_count`, `Shift32.early_cost`, `Shift32.last_low`, `Shift32.separated_edges`, `Shift32.ClearTo.mono`, `Shift32.mutual_obstruction`, `Shift32.perm_of_no_mutual`, `Shift32.perm_of_separation`, `Shift32.last_multiple`, `Shift32.later_ge`, `Shift32.contact_or_prime`, `Shift32.jump_contact`, `Shift32.perm_of_isolated_jumps`, `Shift32.links`, `Shift32.last_small`, `Shift32.link_crossing`, `Shift32.product_bound`, `Shift32.exact_product`, `Shift32.semiprime_obstruction`, `Shift32.perm_of_no_semiprimes`, `Shift32.test_value`, `Shift32.test_step`, `Shift32.scale_alternative`, `Shift32.perm_of_no_chain`, `Shift32.entry_size`, `Shift32.short_forced`, `Shift32.simple_entry`, `Shift32.short_injection`, `Shift32.count_obstruction`, `Shift32.perm_of_counts`, `Shift32.cut_block`, `Shift32.same_shared`, `Shift32.block_step`, `Shift32.consecutive`, `Shift32.test_from_power`, `Shift32.alternatives`, `Shift32.perm_of_alternatives`, `Shift32.regular_tail`, `Shift32.cubic_height`, `Shift32.cross_product`, `Shift32.exists_walk`, `Shift32.active_prime`, `Shift32.drop_of_makes`, `Shift32.final_before`, `Shift32.cross_before`, `Shift32.active_in_band`, `Shift32.same_cross`, `Shift32.same_drop`, `Shift32.drop_injection`, `Shift32.population_bound`, `Shift32.slot_injection`, `Shift32.degree_bound`, `Shift32.growth`, `Shift32.pow_population`, `Shift32.beats_double`, `Shift32.sparse_active`, `Shift32.sparse_primes`, `Shift32.perm_of_short_counts`, `Shift32.large_departure`, `Shift32.no_repeat`, `Shift32.target_injection`, `Shift32.band_decrease`, `Shift32.empty_interval`, `Shift32.empty_ap`, `Shift32.perm_of_one_short`, `Shift32.last_below`, `Shift32.exit_unique`, `Shift32.exit_product`, `Shift32.prior_return`, `Shift32.return_exit`, `Shift32.exit_decay`, `Shift32.empty_scale`, `Shift32.control_of_majorant`, `Shift32.majorant_exists`, `Shift32.leastBound_spec`, `Shift32.arithmetic_gap`, `Shift32.shifted_power`, `Shift32.polynomial_majorant`, `Shift32.polynomial_escape`, `Shift32.empty_power_interval`, `Shift32.perm_of_short_multiplier`, `Shift32.recorded_unique`, `Shift32.finite_records`, `Shift32.launch_record`, `Shift32.before_high_pair`, `Shift32.exit_companion`, `Shift32.choice_before`, `Shift32.choice_centers`, `Shift32.Companions.lower`, `Shift32.Companions.small`, `Shift32.crowd`, `Shift32.sample_band`, `Shift32.collect_bands`, `Shift32.frequent_clusters`, `Shift32.companion_adjacent`, `Shift32.desert_of_no_hit`, `Shift32.desert_clusters`, `Shift32.perm_of_no_clusters`, `Shift32.launch_returns`, `Shift32.centers_of_returns`, `Shift32.return_compare`, `Shift32.compare_eventually`, `Shift32.pow_comparison`, `Shift32.few_returns`, `Shift32.count_dichotomy`, `Shift32.launches_path`, `Shift32.traffic_injection`, `Shift32.path_of_few`, `Shift32.paucity_alternative`, `Shift32.perm_of_few_exceptions`, `Shift32.count_missing`, `Shift32.sample_above`, `Shift32.Launches.lower`, `Shift32.unlimited_of_large`, `Shift32.controlled_path`, `Shift32.gap_blocks`, `Shift32.run_without_hits`, `Shift32.ControlledPath.shift`, `Shift32.runs_of_small`, `Shift32.many_or_runs`, `Shift32.Limitation.capacity`, `Shift32.Limitation.compare`, `Shift32.root_cut`, `Shift32.Limitation.uniform`, `Shift32.Limitation.bounded_crossings`, `Shift32.limitation_or_many`, `Shift32.narrow_or_many`, `Shift32.down_count`, `Shift32.Limitation.thin`, `Shift32.many_or_thin`, `Shift32.FewPerSquare.iterate`, `Shift32.departure_record`, `Shift32.depart_missing`, `Shift32.Limitation.depart_capacity`, `Shift32.Limitation.moderate`, `Shift32.Limitation.few_factors`, `Shift32.thin_gap`, `Shift32.two_arithmetic_obstructions`, `Shift32.Limitation.multiplicity`, `Shift32.factorization_off`, `Shift32.Limitation.few_moderate`, `Shift32.Limitation.few_returns_at`, `Shift32.Limitation.few_charges`, `Shift32.power_slice`, `Shift32.Limitation.charge_one`, `Shift32.Limitation.few_terms`, `Shift32.many_or_few_terms`, `Shift32.limit_of_no_gaps`, `Shift32.PowerLimit.toBound`, `Shift32.floor_scale`, `Shift32.make_ramp`, `Shift32.Climbs.lower`, `Shift32.Ramp.ascending`, `Shift32.Ramp.drop`, `Shift32.Ramp.rise`, `Shift32.Ramp.layer_nonempty`, `Shift32.Ramp.distinct`, `Shift32.Ramp.descent_injection`, `Shift32.Ramp.hit_bound`, `Shift32.Ramp.iter_le`, `Shift32.pow_iter`, `Shift32.small_ratio_aux`, `Shift32.narrow_iter`, `Shift32.Ramp.sample_layers`, `Shift32.Ramp.local_empty`, `Shift32.Ramp.rise_shoulder`, `Shift32.Ramp.supply_pos`, `Shift32.Ramp.falls_injection`, `Shift32.Ramp.sample_bridges`, `Shift32.weak_square_limit`, `Shift32.Ramp.tiny`, `Shift32.small_cofactor`, `Shift32.Ramp.composite_fall`, `Shift32.cofactor_single`, `Shift32.Ramp.few_stained`, `Shift32.Ramp.pure`, `Shift32.Ramp.local_pure`, `Shift32.near_pure`, `Shift32.universal_alternative`, `Shift32.saturated_incl`, `Shift32.return_of_dirty`, `Shift32.count_big_divisors`, `Shift32.count_spoiled`, `Shift32.door_of_exit`, `Shift32.door_inj`, `Shift32.count_doors`, `Shift32.door_witness`, `Shift32.door_rich`, `Shift32.sample_doors`, `Shift32.rich_bands`, `Shift32.clear_unspoiled`, `Shift32.classify_door`, `Shift32.climb_in_band`, `Shift32.sample_climbs`, `Shift32.power_scale`, `Shift32.few_to_square`, `Shift32.many_to_spikes`, `Shift32.square_or_spikes`, `Shift32.first_spill`, `Shift32.spill_prime`, `Shift32.spill_inj`, `Shift32.count_spills`, `Shift32.sample_spills`, `Shift32.entered_before`, `Shift32.prior_multipliers`, `Shift32.classify_spill`, `Shift32.get_ray`, `Shift32.ray_charged`, `Shift32.rays_count`, `Shift32.build_stars`, `Shift32.square_or_stars`, `Shift32.factor_limit`, `Shift32.ratio_before`, `Shift32.ratio_small`, `Shift32.ratio_gate`, `Shift32.ratio_low`, `Shift32.ratio_inj`, `Shift32.count_ratios`, `Shift32.same_return`, `Shift32.count_sq_spoiled`, `Shift32.ratio_clean`, `Shift32.cube_free_square`, `Shift32.cube_of_limit`, `Shift32.cubic_or_square`, `Shift32.count_ratio_positions`, `Shift32.sample_ratios`, `Shift32.ratio_band_unique`, `Shift32.ratio_triple`, `Shift32.triple_fiber`, `Shift32.triples_of_missing`, `Shift32.repeated_obstructions`, `Shift32.Ramp.first_large`, `Shift32.Ramp.small_source`, `Shift32.Ramp.first_up`, `Shift32.Ramp.up_pos`, `Shift32.Ramp.inject_up`, `Shift32.Ramp.charge_up`, `Shift32.Ramp.sample_ups`, `Shift32.Ramp.above_pure`, `Shift32.Ramp.local_above`, `Shift32.near_above`, `Shift32.upward_alternative`, `Shift32.joint_spec`, `Shift32.joint_before`, `Shift32.joint_gate`, `Shift32.count_joint_positions`, `Shift32.sample_joints`, `Shift32.JointBand.spec`, `Shift32.joint_increases`, `Shift32.JointPos.high_repeat`, `Shift32.JointBand.high_repeat`, `Shift32.blemish_count`, `Shift32.last_blemish`, `Shift32.common_gap`, `Shift32.extract_run`, `Shift32.runs_of_missing`, `Shift32.runs_or_square`, `Shift32.blemish_small`, `Shift32.count_small_sum`, `Shift32.fiber_surplus`, `Shift32.concentrated_on`, `Shift32.concentrated`, `Shift32.density_limit`, `Shift32.density_obstruction`, `Shift32.perm_of_density`, `Shift32.clean_subset_all`, `Shift32.RatioBound.charge_one`, `Shift32.RatioBound.charged`, `Shift32.RatioBound.return_bound`, `Shift32.log_double`, `Shift32.RatioBound.log_returns`, `Shift32.small_bound`, `Shift32.RatioBound.log_progressions`, `Shift32.RatioBound.superquadratic`, `Shift32.RatioBound.sparse`, `Shift32.ratio_or_bound`, `Shift32.fixed_density_alternative`, `Shift32.high_abundant`, `Shift32.smallSet_empty_iff`, `Shift32.split_at_power`, `Shift32.arithmetic_split`, `Shift32.Budget.toll`, `Shift32.Budget.low`, `Shift32.Budget.return_bound`, `Shift32.Budget.log_returns`, `Shift32.small_bound_at`, `Shift32.Budget.log_progressions`, `Shift32.Budget.late`, `Shift32.make_budget`, `Shift32.late_alternative`, `Shift32.LateBound.at_power`, `Shift32.LateBound.twelfth`, `Shift32.LateBound.product`, `Shift32.LateBound.ramp`, `Shift32.refined_alternative`, `Shift32.high_transfer`, `Shift32.JointPos.high_source`, `Shift32.JointPos.pair`, `Shift32.PairBudget.toll`, `Shift32.PairBudget.low`, `Shift32.PairBudget.return_bound`, `Shift32.PairBudget.log_returns`, `Shift32.PairBudget.log_progressions`, `Shift32.PairBudget.late`, `Shift32.make_pair_budget`, `Shift32.pair_alternative`, `Shift32.ManyPairs.lower`, `Shift32.fixed_alternatives`, `Shift32.no_extra`, `Shift32.close_extra`, `Shift32.stripped_power`, `Shift32.GateScale.up`, `Shift32.GateScale.source`, `Shift32.GateScale.entry`, `Shift32.GateScale.before`, `Shift32.GateMark.big`, `Shift32.GateMark.distinct`, `Shift32.GateScale.positions`, `Shift32.GateMark.pair`, `Shift32.GateBudget.toll`, `Shift32.GateBudget.low`, `Shift32.GateBudget.return_bound`, `Shift32.GateBudget.log_returns`, `Shift32.GateBudget.log_progressions`, `Shift32.GateBudget.late`, `Shift32.make_gate_budget`, `Shift32.gate_alternative`, `Shift32.ManyGates.lower`, `Shift32.gate_alternatives`, `Shift32.GateScale.tight_entry`, `Shift32.GateScale.tight_before`, `Shift32.TightMark.big`, `Shift32.TightMark.distinct`, `Shift32.GateScale.tight_positions`, `Shift32.TightMark.pair`, `Shift32.TightBudget.toll`, `Shift32.TightBudget.low`, `Shift32.TightBudget.return_bound`, `Shift32.TightBudget.log_returns`, `Shift32.TightBudget.log_progressions`, `Shift32.TightBudget.late`, `Shift32.make_tight_budget`, `Shift32.tight_alternative`, `Shift32.lower_ratio_power`, `Shift32.ManyTight.lower`, `Shift32.tight_alternatives`, `Shift32.back_power`, `Shift32.Quiet.shorten`, `Shift32.first_joint`, `Shift32.GateScale.predecessor`, `Shift32.GateScale.trace`, `Shift32.BackTrace.down`, `Shift32.BackTrace.ne`, `Shift32.BackTrace.simple`, `Shift32.BackTrace.purely_arithmetic`, `Shift32.Seat.start_le`, `Shift32.Seat.shared`, `Shift32.GateScale.seat_before`, `Shift32.GateScale.seats`, `Shift32.Slab.shrink`, `Shift32.Slab.above`, `Shift32.Seat.build`, `Shift32.Seat.trace`, `Shift32.CrossingTrace.slab`, `Shift32.CrossingTrace.edge`, `Shift32.CrossingTrace.out`, `Shift32.CrossingTrace.open_step`, `Shift32.CrossingTrace.path`, `Shift32.CrossingTrace.distinct_two`, `Shift32.CrossingTrace.spoke`, `Shift32.CrossingTrace.charge`, `Shift32.ChargeAt.spoiled`, `Shift32.Seating.cut`, `Shift32.Seating.inj`, `Shift32.Seating.select_inj`, `Shift32.Seating.spoke_inj`, `Shift32.Seating.fiber`, `Shift32.invoice_bound`, `Shift32.Seating.charge`, `Shift32.Seating.bill`, `Shift32.Limited.test`, `Shift32.Limited.powers`, `Shift32.Limited.sample`, `Shift32.Limited.return_bound`, `Shift32.Limited.log_returns`, `Shift32.Limited.log_progressions`, `Shift32.Limited.low_only`, `Shift32.limited_of_no_layout`, `Shift32.spread_exponents`, `Shift32.slab_separate`, `Shift32.sum_invoices`, `Shift32.invoice_impossible`, `Shift32.exists_regime`, `Shift32.layout_at`, `Shift32.trail_alternatives`, `Shift32.height_mono`, `Shift32.height_power`, `Shift32.height_gap`, `Shift32.gain_nonneg`, `Shift32.loss_nonneg`, `Shift32.height_change`, `Shift32.prime_neighbors`, `Shift32.adjusted_bounds`, `Shift32.adjusted_eq`, `Shift32.adjusted_after`, `Shift32.adjusted_ge`, `Shift32.gain_spec`, `Shift32.gain_prime`, `Shift32.gain_other`, `Shift32.total_on_prime`, `Shift32.height_telescope`, `Shift32.Stain.strict`, `Shift32.unique_great_prime`, `Shift32.large_loss`, `Shift32.stain_loss`, `Shift32.total_square_gains`, `Shift32.logStep_pos`, `Shift32.compressed_loss_bound`, `Shift32.prior_drop`, `Shift32.prior_cost`, `Shift32.collect_prior`, `Shift32.energy_exponent`, `Shift32.unclean_loss`, `Shift32.split_prime_gain`, `Shift32.paid_prime_gain`, `Shift32.total_prime_gains`, `Shift32.gain_cap`, `Shift32.RegularAt.large`, `Shift32.late_balance`, `Shift32.regular_height`, `Shift32.escapes_height`, `Shift32.no_regular_tail`, `Shift32.unbalanced_step`, `Shift32.cheap_step_card`, `Shift32.balance_alternatives`, `Shift32.depth_base`, `Shift32.depth_large`, `Shift32.mem_dirty`, `Shift32.dirty_mono`, `Shift32.dirty_pos`, `Shift32.Reaches.sat`, `Shift32.deep_loss`, `Shift32.dirty_loss`, `Shift32.dirty_subset_lossValues`, `Shift32.lossValues_bound`, `Shift32.count_dirty`, `Shift32.allowance_total`, `Shift32.origin_prime`, `Shift32.origin_other`, `Shift32.origin_range`, `Shift32.spike_of_unpaid`, `Shift32.spike_bound`, `Shift32.source_bound`, `Shift32.billable_bound`, `Shift32.aggregate_bound`, `Shift32.tail_origin`, `Shift32.find_shortfall`, `Shift32.source_alternatives`, `Shift32.face_mul`, `Shift32.face_lo`, `Shift32.face_hi`, `Shift32.face_square`, `Shift32.face_mono`, `Shift32.prime_le_face`, `Shift32.climb_nonneg`, `Shift32.fall_nonneg`, `Shift32.entering`, `Shift32.incoming_bounds`, `Shift32.joint_le_incoming`, `Shift32.incoming_next`, `Shift32.climb_spec`, `Shift32.incoming_change`, `Shift32.incoming_telescope`, `Shift32.climb_cap`, `Shift32.switch_shape`, `Shift32.turn_of_switch`, `Shift32.vertical_le`, `Shift32.climb_split`, `Shift32.vertical_turn`, `Shift32.horizontal_spec`, `Shift32.horizontal_total_aux`, `Shift32.horizontal_total`, `Shift32.deep_fall`, `Shift32.fall_loss_compare`, `Shift32.early_loss`, `Shift32.large_loss_fall`, `Shift32.lossValues_fall`, `Shift32.allowance_fall`, `Shift32.vertical_sum`, `Shift32.turn_source_bound`, `Shift32.turn_balance`, `Shift32.escapes_incoming`, `Shift32.tail_joint`, `Shift32.find_turn_shortfall`, `Shift32.turn_alternatives`, `Shift32.back_lt`, `Shift32.back_range`, `Shift32.back_pair`, `Shift32.back_separates`, `Shift32.back_injective`, `Shift32.rise_nonneg`, `Shift32.decline_nonneg`, `Shift32.joint_le_level`, `Shift32.level_gt`, `Shift32.level_upper`, `Shift32.level_step`, `Shift32.rise_at`, `Shift32.RunRise.products`, `Shift32.RunRise.cap`, `Shift32.level_change`, `Shift32.level_telescope`, `Shift32.run_cofactor`, `Shift32.factor_power`, `Shift32.rise_low_exit`, `Shift32.entry_multiplicity`, `Shift32.rise_low_entry`, `Shift32.plain_of_low`, `Shift32.PlainRun.ordered`, `Shift32.plain_sum`, `Shift32.PlainRun.test`, `Shift32.PlainRun.neighbor_cap`, `Shift32.ToHigh.member`, `Shift32.runDepth_large`, `Shift32.run_drop_power`, `Shift32.run_drop`, `Shift32.dirty_subset_dropValues`, `Shift32.dropValues_bound`, `Shift32.count_run_dirty`, `Shift32.drop_total`, `Shift32.make_run_budget`, `Shift32.RunBudget.high_count`, `Shift32.RunBudget.expensive`, `Shift32.RunBudget.ordinary`, `Shift32.RunBudget.net`, `Shift32.tail_run`, `Shift32.level_escape`, `Shift32.run_contradiction`, `Shift32.high_progressions`, `Shift32.PartnerTest.gap`, `Shift32.wide_of_unbounded`, `Shift32.weighted_alternatives`, `Shift32.eventually_level`, `Shift32.downs_finite`, `Shift32.tally_levels`, `Shift32.upward_set`, `Shift32.height_strict`, `Shift32.GoesUp.change`, `Shift32.GoesUp.band`, `Shift32.BandRise.plain`, `Shift32.BandRise.covered`, `Shift32.BandRise.distinct`, `Shift32.sample_hole`, `Shift32.Marked.grow`, `Shift32.Marked.combine`, `Shift32.extent_succ`, `Shift32.extent_base`, `Shift32.sample_bands`, `Shift32.dirty_down`, `Shift32.down_pool`, `Shift32.dirty_in_pool`, `Shift32.down_total`, `Shift32.make_down_budget`, `Shift32.DownBudget.high_count`, `Shift32.DownBudget.low_count`, `Shift32.Marked.upper`, `Shift32.Marked.bound`, `Shift32.covered_band`, `Shift32.make_partner_bands`, `Shift32.high_supply`, `Shift32.coverage_alternative`, `Shift32.spanExp_step`, `Shift32.spoiled_bands`, `Shift32.spoiled_bound`, `Shift32.clear_band_exists`, `Shift32.end_large`, `Shift32.arc_of_levels`, `Shift32.loop_erase`, `Shift32.arc_weight`, `Shift32.bridge_weight`, `Shift32.span_bridge`, `Shift32.no_dip_bound`, `Shift32.low_or_overshoot`, `Shift32.paths_of_bounded`, `Shift32.bridge_alternatives`, `Shift32.perm_of_no_bridges_or_density`, `Shift32.Ramp.shoulder_cut`, `Shift32.Ramp.launch_cut`, `Shift32.Ramp.failed_cut`, `Shift32.make_outer`, `Shift32.Outer.iter`, `Shift32.Outer.bound`, `Shift32.Outer.band`, `Shift32.Ramp.three_bad`, `Shift32.Ramp.good_band`, `Shift32.Ramp.pure_bands`, `Shift32.pure_band_alternative`, `Shift32.lg_pos`, `Shift32.lg_le`, `Shift32.lg_lt`, `Shift32.lt_of_lg`, `Shift32.le_of_lg`, `Shift32.lg_prod`, `Shift32.lg_pow`, `Shift32.lg_pow_le`, `Shift32.fast_of_no_gap`, `Shift32.FastControl.big`, `Shift32.lg_bound`, `Shift32.margin_pos`, `Shift32.margin_le`, `Shift32.double_margin_le`, `Shift32.margin_upper`, `Shift32.FastControl.no_switch`, `Shift32.FastControl.top`, `Shift32.FastControl.peak`, `Shift32.FastControl.sum_climbs`, `Shift32.first_bad`, `Shift32.BadTerm.sizes`, `Shift32.BadTerm.factor`, `Shift32.BadTerm.square`, `Shift32.BadTerm.div`, `Shift32.BadTerm.small`, `Shift32.BadTerm.before`, `Shift32.BadTerm.shrink`, `Shift32.BadTerm.no_out`, `Shift32.BadTerm.lower`, `Shift32.BadTerm.out_size`, `Shift32.BadTerm.drop`, `Shift32.BadTerm.double`, `Shift32.Claim.divides`, `Shift32.Claim.cube`, `Shift32.claims_le_two`, `Shift32.Claim.pair`, `Shift32.claims_loss`, `Shift32.total_claims_loss`, `Shift32.fast_balance`, `Shift32.fast_unbounded`, `Shift32.fast_uncovered`, `Shift32.open_partner`, `Shift32.explicit_alternative`, `Shift32.Mark.le`, `Shift32.Mark.init`, `Shift32.mark_tail`, `Shift32.marks_finite`, `Shift32.mark_tally`, `Shift32.mark_up_set`, `Shift32.LogWindow.base_lt`, `Shift32.MarkDown.of_bound`, `Shift32.LogWindow.fast_down`, `Shift32.LogWindow.bad_down`, `Shift32.MarkUp.pair`, `Shift32.MarkUp.log_floor`, `Shift32.MarkUp.high`, `Shift32.MarkUp.large_factor`, `Shift32.MarkUp.small_term`, `Shift32.MarkUp.distinct`, `Shift32.MarkUp.triple`, `Shift32.MarkUp.straddles`, `Shift32.LargestAt.unique`, `Shift32.BadTerm.largest`, `Shift32.MarkUp.spoil`, `Shift32.MarkUp.cost`, `Shift32.MarkCost.unique`, `Shift32.mark_cost_bound`, `Shift32.mark_excess`, `Shift32.count_minimum`, `Shift32.good_window`, `Shift32.pure_windows`, `Shift32.explicit_windows`, `Shift32.MarkUp.fault`, `Shift32.all_faults`, `Shift32.multi_bound`, `Shift32.MarkUp.nearly`, `Shift32.mark_half`, `Shift32.nearly_of_large`, `Shift32.recurring_minimum`, `Shift32.fault_cases`, `Shift32.explicit_fault_alternatives`, `Shift32.prior_to_single`, `Shift32.sharp_partner`, `Shift32.sharp_alternative`, `Shift32.fast_below_of_short`, `Shift32.FastBelow.localize`, `Shift32.FastBelow.restrict`, `Shift32.FastRange.at_low`, `Shift32.FastRange.at_largest`, `Shift32.BadTerm.factor_local`, `Shift32.BadTerm.square_local`, `Shift32.BadTerm.before_local`, `Shift32.BadTerm.shrink_local`, `Shift32.BadTerm.no_out_local`, `Shift32.LogWindow.fast_down_local`, `Shift32.LogWindow.bad_down_local`, `Shift32.MarkUp.high_local`, `Shift32.MarkUp.large_factor_local`, `Shift32.MarkUp.small_term_local`, `Shift32.MarkUp.distinct_local`, `Shift32.MarkUp.fault_local`, `Shift32.mem_faults`, `Shift32.UpSource.size`, `Shift32.local_sources`, `Shift32.sum_faults_le`, `Shift32.le_floor_exp`, `Shift32.mark_count_crude`, `Shift32.mark_count_cap`, `Shift32.mark_count_lower`, `Shift32.ShortBand.base`, `Shift32.ShortBand.log_base`, `Shift32.ShortBand.at_prime`, `Shift32.ShortBand.fast`, `Shift32.ShortBand.count_bound`, `Shift32.MarkUp.triple_local`, `Shift32.MarkUp.paired_or_return`, `Shift32.Mark.mono`, `Shift32.final_paired`, `Shift32.MarkUp.cost_local`, `Shift32.MarkCost.unique_local`, `Shift32.mark_cost_local`, `Shift32.UpSource.fault_cap`, `Shift32.stretch_zero`, `Shift32.stretch_step`, `Shift32.stretch_lower`, `Shift32.stretch_next`, `Shift32.window_step`, `Shift32.ShortBand.iterate_counts`, `Shift32.ShortBand.sparse_source`, `Shift32.PairedUp.sparse_pair`, `Shift32.ShortBand.find_pair`, `Shift32.finite_obstruction`, `Shift32.power_obstruction`, `Shift32.perm_of_clear_intervals`, `Shift32.seal_exists`, `Shift32.RootHit.lt`, `Shift32.mem_rootHits`, `Shift32.mem_regularHits`, `Shift32.ActiveRoot.used`, `Shift32.RootHit.ratio`, `Shift32.RootRegular.fall`, `Shift32.root_tally`, `Shift32.root_total_loss`, `Shift32.total_gain_on_prime`, `Shift32.TinyGain.prime`, `Shift32.TinyGain.shape`, `Shift32.TinyGain.cube`, `Shift32.rootSource_active`, `Shift32.root_budget`, `Shift32.root_budget_sum`, `Shift32.root_all_gains`, `Shift32.find_root_deficit`, `Shift32.TinySpike.arrow`, `Shift32.ActiveRoot.reach`, `Shift32.RootDeficit.fan`, `Shift32.fan_constant`, `Shift32.root_fan_obstruction`, `Shift32.factor_one`, `Shift32.factor_size`, `Shift32.word_of_bound`, `Shift32.RootReach.avoid`, `Shift32.odd_large_factor`, `Shift32.collect_rare`, `Shift32.root_distribution`, `Shift32.capped_bounds`, `Shift32.capped_pos`, `Shift32.capped_eq`, `Shift32.CapUp.sizes`, `Shift32.CapDown.end_low`, `Shift32.cap_tail`, `Shift32.cap_finite`, `Shift32.cap_tally`, `Shift32.cap_up_set`, `Shift32.cap_uniform`, `Shift32.cap_peak`, `Shift32.divisions_pos`, `Shift32.tick_le`, `Shift32.tick_between`, `Shift32.RootRegular.ratio_cap`, `Shift32.CapSource.prime`, `Shift32.CapSource.big`, `Shift32.CapSource.tick_down`, `Shift32.mesh_upper`, `Shift32.CapSource.mesh_pay`, `Shift32.mesh_total`, `Shift32.CapSource.mesh_cap`, `Shift32.HighEnough.lift`, `Shift32.CapUp.direct`, `Shift32.CapUp.no_repeat`, `Shift32.CapUp.indirect`, `Shift32.CapUp.indirect_source`, `Shift32.CapUp.source`, `Shift32.CapUp.cubic_friend`, `Shift32.cap_multiplicity`, `Shift32.peak_choice`, `Shift32.lg_root_bottom`, `Shift32.lg_root_top`, `Shift32.root_limits`, `Shift32.power_of_terminal`, `Shift32.HighEnough.up`, `Shift32.terminal_choice`, `Shift32.root_choice`, `Shift32.uniform_root_obstruction`, `Shift32.neighbor_power`, `Shift32.RootConclusion.cases`, `Shift32.uniform_root_cases`, `Shift32.perm_of_sparse_neighbors`, `Shift32.SquareFault.lt`, `Shift32.paid_iff`, `Shift32.Regime.at_divisor`, `Shift32.SquareFault.prime_out`, `Shift32.RegularFault.drop_cap`, `Shift32.FullSource.large`, `Shift32.FullSource.used`, `Shift32.FullSource.paid_down`, `Shift32.FullSource.mesh_pay`, `Shift32.full_total`, `Shift32.FullSource.mesh_cap`, `Shift32.CapUp.full_direct`, `Shift32.CapUp.full_indirect`, `Shift32.CapUp.full_indirect_source`, `Shift32.CapUp.square_source`, `Shift32.CapUp.square_friend`, `Shift32.SquareReach.clear`, `Shift32.FullSource.square_bound`, `Shift32.CapUp.square_reach`, `Shift32.SquareFriend.initial_gap`, `Shift32.square_multiplicity`, `Shift32.square_peak_choice`, `Shift32.FullSource.root`, `Shift32.square_terminal_choice`, `Shift32.full_choice`, `Shift32.uniform_full_obstruction`, `Shift32.enlarge_power`, `Shift32.ExcludedFault.avoid`, `Shift32.ExcludedFault.factor_bound`, `Shift32.ExcludedFault.extra_bound`, `Shift32.ExcludedFault.factor_power`, `Shift32.ExcludedFault.long_gap`, `Shift32.ExcludedFault.quartic`, `Shift32.ExcludedFault.link`, `Shift32.mem_squareFaults`, `Shift32.factor_collection`, `Shift32.FullConclusion.cases`, `Shift32.uniform_full_cases`, `Shift32.mem_paySet`, `Shift32.CapUp.from_min`, `Shift32.min_up_family`, `Shift32.FromUp.large`, `Shift32.FromUp.used`, `Shift32.seen_prime_cap`, `Shift32.FromUp.tall_prime`, `Shift32.FromUp.prime_drop`, `Shift32.FromUp.counted_down`, `Shift32.FromUp.mesh_pay`, `Shift32.counted_total`, `Shift32.FromUp.mesh_cap`, `Shift32.owes_count`, `Shift32.small_log_test`, `Shift32.FromUp.owes`, `Shift32.twin_subsets`, `Shift32.choose_counted`, `Shift32.twin_family`, `Shift32.counted_family`, `Shift32.Unmarked.avoid`, `Shift32.FromUp.full_pattern`, `Shift32.FromUp.term_pattern`, `Shift32.peak_arithmetic`, `Shift32.raise_seal`, `Shift32.sealed_height`, `Shift32.IncreasingPeaks.choose`, `Shift32.choose_above`, `Shift32.IncreasingPeaks.packed`, `Shift32.FullSource.small_return`, `Shift32.full_in_interval`, `Shift32.adjacent_squares`, `Shift32.flat_patterns`, `Shift32.peak_alternatives`, `Shift32.WithinTop.logs`, `Shift32.WithinTop.near`, `Shift32.WithinTop.factor`, `Shift32.WithinTop.successor`, `Shift32.WithinTop.all_active`, `Shift32.WithinTop.mesh`, `Shift32.mem_nearPool`, `Shift32.WithinTop.le_square`, `Shift32.mem_wideHits`, `Shift32.WithinTop.word`, `Shift32.WideStep.used`, `Shift32.WideStep.few_to`, `Shift32.WideStep.few`, `Shift32.HighWitness.wide`, `Shift32.CapUp.joint_le_min`, `Shift32.cross_log_transfer`, `Shift32.CapUp.high_direct`, `Shift32.CapUp.high_indirect`, `Shift32.high_or_close`, `Shift32.FullSource.near`, `Shift32.FullSource.pool`, `Shift32.probe_bounds`, `Shift32.probe_separate`, `Shift32.band_high`, `Shift32.high_interval_at`, `Shift32.high_interval`, `Shift32.HighWitness.used_value`, `Shift32.HighWitness.interval_dip`, `Shift32.disjoint_dips`, `Shift32.HighWitness.rare`, `Shift32.LowActivity.rare`, `Shift32.LowActivity.uniform`, `Shift32.ActiveAt.limited`, `Shift32.over_scattered`, `Shift32.not_scattered`, `Shift32.Scattered.range`, `Shift32.Scattered.window`, `Shift32.scattered_low`, `Shift32.maximal_activity`, `Shift32.Tested.positive`, `Shift32.Tested.bound`, `Shift32.ActiveAt.use`, `Shift32.fall_to_mesh`, `Shift32.large_parts`, `Shift32.charge_many`, `Shift32.clear_collection`, `Shift32.Retained.half`, `Shift32.Retained.factor_range`, `Shift32.Retained.partial`, `Shift32.Retained.smooth_rise`, `Shift32.Retained.all_links`, `Shift32.Retained.entered`, `Shift32.ActiveAt.gap`, `Shift32.Retained.gap`, `Shift32.Retained.to_word`, `Shift32.Retained.pattern`, `Shift32.common_activity`, `Shift32.arithmetic_profiles`, `Shift32.mem_desertSet`, `Shift32.exc_le_desert`, `Shift32.recorded_le_returns`, `Shift32.Regime.depart_bound`, `Shift32.Few.add`, `Shift32.Few.power`, `Shift32.Few.const`, `Shift32.Few.smaller`, `Shift32.budget_few`, `Shift32.Regime.moderate`, `Shift32.Regime.mod_bound`, `Shift32.Regime.returns_at`, `Shift32.Regime.charges`, `Shift32.Regime.charge_one`, `Shift32.Few.mul`, `Shift32.pos_few`, `Shift32.square_at`, `Shift32.sparse_square`, `Shift32.add_sparse_power`, `Shift32.SparseIntervals.iter`, `Shift32.sparse_powers`, `Shift32.term_set_finite`, `Shift32.mem_termSet`, `Shift32.term_count_few`, `Shift32.depth_few`, `Shift32.CapUp.locate`, `Shift32.available_probe`, `Shift32.probe_above`, `Shift32.high_by_terms`, `Shift32.mem_allThrough`, `Shift32.HighWitness.through`, `Shift32.HighWitness.excess`, `Shift32.excess_all`, `Shift32.excess_dichotomy`, `Shift32.perm_of_progression_counts`, `Shift32.Few.compose_power`, `Shift32.peakSize_spec`, `Shift32.power_peaks`, `Shift32.mem_active`, `Shift32.beyond_limit`, `Shift32.last_power_activity`, `Shift32.pool_from_activity`, `Shift32.low_estimates`, `Shift32.HighWitness.first`, `Shift32.low_first`, `Shift32.low_excess`, `Shift32.active_abundance`, `Shift32.fall_to_wide_mesh`, `Shift32.waste_few`, `Shift32.large_retained`, `Shift32.power_group`, `Shift32.AllExcess.mono`, `Shift32.Regime.profile`, `Shift32.power_profiles`, `Shift32.last_shared`, `Shift32.LastShared.high`, `Shift32.LastShared.rough`, `Shift32.LastShared.final`, `Shift32.LastShared.bounds`, `Shift32.LastShared.locate`, `Shift32.separate_joints`, `Shift32.joint_rise`, `Shift32.count_through`, `Shift32.test_through`, `Shift32.LastShared.growth`, `Shift32.LastShared.pair`, `Shift32.FewDesertsNear.shrink`, `Shift32.FewDesertsNear.move`, `Shift32.LocalFew.const`, `Shift32.LocalFew.add`, `Shift32.LocalFew.power`, `Shift32.LocalFew.mul`, `Shift32.local_desert`, `Shift32.return_size`, `Shift32.local_return_bound`, `Shift32.local_returns`, `Shift32.local_positions`, `Shift32.LocalFew.rescale`, `Shift32.LocalFew.smaller`, `Shift32.local_square`, `Shift32.local_iter`, `Shift32.local_terms`, `Shift32.LastShared.later`, `Shift32.LastShared.walk`, `Shift32.LastShared.link`, `Shift32.LastShared.rough_walk`, `Shift32.joint_local`, `Shift32.chain_at`, `Shift32.Regime.local_walks`, `Shift32.local_walks`, `Shift32.tail_test`, `Shift32.Regime.one_walk`, `Shift32.LocalWalks.bands`, `Shift32.joint_obstructions`, `Shift32.perm_of_sparse_windows`, `Shift32.Arrives.unique`, `Shift32.Arrives.before`, `Shift32.first_dividing`, `Shift32.Birth.incoming`, `Shift32.Birth.ne`, `Shift32.Birth.prod`, `Shift32.Birth.lower`, `Shift32.Birth.above`, `Shift32.Birth.later`, `Shift32.Birth.available`, `Shift32.Birth.bound`, `Shift32.Birth.previous`, `Shift32.Birth.forbidden`, `Shift32.Birth.simple`, `Shift32.Birth.out_factor`, `Shift32.Birth.singleton`, `Shift32.AfterBirth.time`, `Shift32.after_exists`, `Shift32.Birth.after_factor`, `Shift32.Birth.after_le`, `Shift32.LeastMultiplier.strict`, `Shift32.LeastMultiplier.unique`, `Shift32.Birth.least`, `Shift32.Birth.after_lower`, `Shift32.Birth.least_rule`, `Shift32.Shared.debut`, `Shift32.Debut.unique`, `Shift32.Debut.prime`, `Shift32.Debut.parent`, `Shift32.Debut.earlier`, `Shift32.Debut.unused`, `Shift32.Debut.no_singleton`, `Shift32.Debut.singleton`, `Shift32.Shared.after`, `Shift32.Shared.after_lower`, `Shift32.Shared.after_use`, `Shift32.Debut.forced`, `Shift32.occurrences_arrives`, `Shift32.occurrences_debut`, `Shift32.ChildAt.prior`, `Shift32.ChildAt.bound`, `Shift32.ChildOf.bound`, `Shift32.Occurrences.root`, `Shift32.Occurrences.unbounded`, `Shift32.tall_choice`, `Shift32.Occurrences.tall`, `Shift32.TallTree.step`, `Shift32.Occurrences.ray`, `Shift32.FirstRay.inj`, `Shift32.FirstRay.large`, `Shift32.FirstRay.parent`, `Shift32.FirstRay.birth`, `Shift32.FirstRay.forbidden`, `Shift32.FirstRay.prod`, `Shift32.FirstRay.bound`, `Shift32.FirstRay.entry`, `Shift32.FirstRay.forward`, `Shift32.Participates.prime`, `Shift32.Participates.debut`, `Shift32.Hit.least`, `Shift32.Hit.iff_prime`, `Shift32.Debut.drop`, `Shift32.EarlyHit.ret`, `Shift32.return_separates`, `Shift32.more_exits`, `Shift32.early_count`, `Shift32.ExitPrime.active`, `Shift32.ExitPrime.range`, `Shift32.exit_family`, `Shift32.ExitPrime.witness`, `Shift32.base_minimum`, `Shift32.Hit.desert_of_not`, `Shift32.BaseMinimum.good`, `Shift32.early_exceptions`, `Shift32.BaseMinimum.families`, `Shift32.BaseMinimum.many`, `Shift32.j_finite`, `Shift32.joint_balance`, `Shift32.j_up_set`, `Shift32.JUp.band`, `Shift32.j_minimum`, `Shift32.JChange.product`, `Shift32.JChange.step`, `Shift32.sample_from`, `Shift32.JMinimum.sample`, `Shift32.initial_iff`, `Shift32.initial_pos`, `Shift32.JHigh.used`, `Shift32.hit_joint_down`, `Shift32.joint_fees`, `Shift32.j_down_count`, `Shift32.joint_weighted`, `Shift32.next_change_ex`, `Shift32.following_spec`, `Shift32.following_min`, `Shift32.following_joint`, `Shift32.advance_zero`, `Shift32.advance_step`, `Shift32.advance_joint`, `Shift32.advance_strict`, `Shift32.JChange.advance`, `Shift32.advance_mono`, `Shift32.advance_inj`, `Shift32.advance_bound`, `Shift32.GoodRun.large`, `Shift32.quiet_bound`, `Shift32.stop_bound`, `Shift32.good_subset`, `Shift32.JMinimum.long`, `Shift32.JHigh.link`, `Shift32.JointLink.extra`, `Shift32.joint_order`, `Shift32.Crowded.busy`, `Shift32.GoodRun.string`, `Shift32.run_alternative`, `Shift32.following_interval`, `Shift32.before_advance`, `Shift32.first_stop`, `Shift32.many_before`, `Shift32.earlier_ready`, `Shift32.repair_exists`, `Shift32.Repair.separate`, `Shift32.repair_set`, `Shift32.JMinimum.ready_set`, `Shift32.return_to_joint`, `Shift32.returns_le_joint`, `Shift32.pair_reached`, `Shift32.pair_upper`, `Shift32.pair_cost`, `Shift32.pair_budget`, `Shift32.Ready.bound`, `Shift32.ready_clean`, `Shift32.JMinimum.clear_or_many`, `Shift32.JHigh.large_link`, `Shift32.Overloaded.frequent`, `Shift32.Ready.cleared`, `Shift32.Regime.link_test`, `Shift32.link_test`, `Shift32.cube_band`, `Shift32.CubeBand.raise`, `Shift32.FUp.depart`, `Shift32.FUp.band`, `Shift32.FUp.big_divisor`, `Shift32.FUp.shape`, `Shift32.FUp.arrival`, `Shift32.FUp.distinct`, `Shift32.CubeFee.entry`, `Shift32.cube_low_out`, `Shift32.CubeFee.drop`, `Shift32.tail_incoming`, `Shift32.f_finite`, `Shift32.incoming_balance`, `Shift32.f_up_set`, `Shift32.mem_cubeFees`, `Shift32.cube_sources`, `Shift32.CubeSource.props`, `Shift32.CubeSource.fee`, `Shift32.cube_fees_le`, `Shift32.f_count_le`, `Shift32.CubeSource.fee_le`, `Shift32.cube_descend`, `Shift32.cube_step`, `Shift32.cube_sparse`, `Shift32.mem_cubeBad`, `Shift32.CubeBad.fee`, `Shift32.CubeBad.short`, `Shift32.CubeSource.pair`, `Shift32.cube_local`, `Shift32.Regime.cube_windows`, `Shift32.cube_windows`, `Shift32.f_minimum`, `Shift32.cube_empty`, `Shift32.cubic_alternative`, `Shift32.Ramp.finite_falls`, `Shift32.Ramp.stain_bound`, `Shift32.Ramp.entire`, `Shift32.Ramp.unstained`, `Shift32.exponent_weaken`, `Shift32.double_power`, `Shift32.Ramp.region`, `Shift32.PureRegion.room`, `Shift32.RareFalls.regions`, `Shift32.FirstRay.path`, `Shift32.final_ray`, `Shift32.FinalRay.inj`, `Shift32.FinalRay.path`, `Shift32.Leaves.spec`, `Shift32.Leaves.step`, `Shift32.Leaves.clean`, `Shift32.ChargePath.grows`, `Shift32.ChargePath.pass`, `Shift32.LeastOther.unique`, `Shift32.Birth.other_le`, `Shift32.Birth.other`, `Shift32.Birth.stays`, `Shift32.ConsecutiveBirths.order`, `Shift32.ConsecutiveBirths.direct`, `Shift32.LeastOther.pick`, `Shift32.ExtraStep.dvd`, `Shift32.PureRegion.reached`, `Shift32.ConsecutiveBirths.extra`, `Shift32.FirstRay.turn`, `Shift32.Birth.last_option`, `Shift32.FirstRay.detailed`, `Shift32.RareFalls.common`, `Shift32.CommonRegions.three`, `Shift32.Ramp.larger`, `Shift32.SlowJoint.outer`, `Shift32.falls_minimum`, `Shift32.many_falls`, `Shift32.mem_badPrimes`, `Shift32.Ramp.bad_bound`, `Shift32.bad_split`, `Shift32.bad_lower`, `Shift32.Ramp.five`, `Shift32.SweepBand.ax`, `Shift32.SweepBand.sweep`, `Shift32.SweepAt.separate`, `Shift32.Sweep.between`, `Shift32.Sweep.above`, `Shift32.SweepBand.simple`, `Shift32.SimpleStep.product`, `Shift32.Ramp.iter_mono`, `Shift32.Sweep.row`, `Shift32.Row.where_mark`, `Shift32.Row.order`, `Shift32.Row.distinct`, `Shift32.GoodCenter.cut`, `Shift32.SweepBand.chosen`, `Shift32.SweepBand.rows`, `Shift32.RowsAt.distinct`, `Shift32.RowsAt.avoid`, `Shift32.SweepBand.all_pure`, `Shift32.SweepBand.clean_rows`, `Shift32.many_sweeps`, `Shift32.mem_fallen`, `Shift32.Ramp.cost_le`, `Shift32.mem_defects`, `Shift32.SweepBand.defects_le`, `Shift32.PureEdge.no_defects`, `Shift32.col_mono`, `Shift32.col_save`, `Shift32.bill_save`, `Shift32.bill_le`, `Shift32.prune`, `Shift32.Ramp.follow`, `Shift32.Sweep.road`, `Shift32.Road.distinct`, `Shift32.Tracks.limit`, `Shift32.chunk_lt`, `Shift32.chunk_le`, `Shift32.chunk_eq`, `Shift32.RoadSet.distinct`, `Shift32.TimeArc.shared`, `Shift32.SweepBand.roads`, `Shift32.RoadSet.tracks`, `Shift32.RoadSet.bill_le`, `Shift32.RoadSet.charges`, `Shift32.SweepBand.rich`, `Shift32.wide_tracks`, `Shift32.PureEdge.clear`, `Shift32.simple_products`, `Shift32.pure_blocks`, `Shift32.CommonRegions.tracks`, `Shift32.SlowJoint.tracks`, `Shift32.slow_of_limits`, `Shift32.high_of_fast`, `Shift32.tracks_alternative`, `Shift32.trace_loop`, `Shift32.sweep_to`, `Shift32.finite_jumps`, `Shift32.jumps_min`, `Shift32.jump_sweeps`, `Shift32.sum_fees`, `Shift32.fee_fall`, `Shift32.small_paid`, `Shift32.small_fee`, `Shift32.pair_fee`, `Shift32.layerFee_mono`, `Shift32.layerFee_save`, `Shift32.totalFee_save`, `Shift32.totalFee_le`, `Shift32.prune_features`, `Shift32.tagFee_sum`, `Shift32.source_tag`, `Shift32.divisor_tag`, `Shift32.fee_total`, `Shift32.tag_prune`, `Shift32.Regime.follow`, `Shift32.Sweep.chrono`, `Shift32.ChronoPath.vertex`, `Shift32.timed_blocks`, `Shift32.outer_ge`, `Shift32.span_pos`, `Shift32.paid_time`, `Shift32.PaidTime.ne`, `Shift32.PaidTime.many`, `Shift32.PaidTime.many_factor`, `Shift32.PaidTime.rich`, `Shift32.link_families`, `Shift32.late_record`, `Shift32.cap_late_record`, `Shift32.CapUp.divisor`, `Shift32.CapUp.separated`, `Shift32.CapUp.site`, `Shift32.sites`, `Shift32.mem_dues`, `Shift32.large_factor_eq`, `Shift32.SeparatedSources.dues`, `Shift32.Site.payment`, `Shift32.PaidDrop.low`, `Shift32.PaidDrop.mid`, `Shift32.SiteFamily.mesh`, `Shift32.SiteFamily.tally`, `Shift32.SiteFamily.low_sum`, `Shift32.SiteFamily.mid_sum`, `Shift32.both_small`, `Shift32.SiteFamily.selected`, `Shift32.PassedAt.lower`, `Shift32.BelowSquare.desert`, `Shift32.Site.passed`, `Shift32.Site.below`, `Shift32.dual_cross`, `Shift32.mem_rootBills`, `Shift32.RootBill.bound`, `Shift32.SeparatedSources.roots`, `Shift32.root_cap`, `Shift32.Site.root_payment`, `Shift32.SiteFamily.root_sum`, `Shift32.mem_modHits`, `Shift32.hit_small`, `Shift32.Site.composite`, `Shift32.Site.root_hit`, `Shift32.Site.mod_count`, `Shift32.Site.no_short`, `Shift32.SiteFamily.all_three`, `Shift32.Site.scarce`, `Shift32.combined_cross`, `Shift32.DualTest.scarcity`, `Shift32.DualTest.supply`, `Shift32.simultaneous_tests`, `Shift32.perm_of_short_supply`, `Shift32.OnceCut.unique`, `Shift32.choose_safe`, `Shift32.SweepBand.cut`, `Shift32.CutWalk.up`, `Shift32.CutWalk.first_rise`, `Shift32.CutWalk.left_down`, `Shift32.CutWalk.right_down`, `Shift32.CutWalk.before_high`, `Shift32.CutWalk.last_clean`, `Shift32.CutWalk.extend`, `Shift32.ZigLine.ends`, `Shift32.CutWalk.line_to`, `Shift32.CutWalk.line`, `Shift32.ZigLine.last`, `Shift32.ZigLine.direct`, `Shift32.ZigLine.head`, `Shift32.UpCut.range`, `Shift32.Zig.range`, `Shift32.Zig.order`, `Shift32.CutWalk.branch`, `Shift32.Walks.sub`, `Shift32.Walks.divide`, `Shift32.SweepBand.walks`, `Shift32.Hooks.sub`, `Shift32.Hooks.chronology`, `Shift32.Hooks.limits`, `Shift32.CutWalk.next`, `Shift32.pure_by_usage`, `Shift32.SweepBand.clean_change`, `Shift32.Turns.project`, `Shift32.Hooks.cost`, `Shift32.Hooks.thick`, `Shift32.Hook.quad`, `Shift32.Hooks.dense`, `Shift32.cutCost_mono`, `Shift32.cutCost_split`, `Shift32.cutCost_bound`, `Shift32.SweepBand.cost`, `Shift32.cutCost_lower`, `Shift32.SweepBand.light`, `Shift32.SweepBand.all_cuts`, `Shift32.Outer.fit`, `Shift32.SlowJoint.graded`, `Shift32.PureEdge.widen`, `Shift32.ChargePath.cut`, `Shift32.CleanPair.direct`, `Shift32.RareFalls.one`, `Shift32.cut_alternative`, `Shift32.fFee_total`, `Shift32.fdown_of_term`, `Shift32.small_fFee`, `Shift32.fmin_power`, `Shift32.fFee_split`, `Shift32.levelF_step`, `Shift32.levelF_mono`, `Shift32.fFee_required`, `Shift32.cheap_flevel`, `Shift32.SimpleRise.unique`, `Shift32.FUp.source`, `Shift32.FUp.own`, `Shift32.FUp.super`, `Shift32.ExtraRise.triple`, `Shift32.TripleRise.cubes`, `Shift32.TripleRise.mul_bound`, `Shift32.TripleRise.power`, `Shift32.ExtraRise.extra_dvd`, `Shift32.rise_out`, `Shift32.rise_in`, `Shift32.rise_min`, `Shift32.rise_fac`, `Shift32.FUp.rise_factor`, `Shift32.rise_cost`, `Shift32.tiny_tags`, `Shift32.simple_cost`, `Shift32.extra_tags`, `Shift32.FUp.datum`, `Shift32.RiseDatum.bounds`, `Shift32.RiseDatum.positive`, `Shift32.RiseDatum.minimal`, `Shift32.FUp.ordered`, `Shift32.choose_rise`, `Shift32.rise_test`, `Shift32.RiseFamily.many`, `Shift32.RiseFamily.high`, `Shift32.tail_value`, `Shift32.value_finite`, `Shift32.value_balance`, `Shift32.value_up_set`, `Shift32.ValueUp.separated`, `Shift32.ValueUp.bounds`, `Shift32.value_min`, `Shift32.mem_atSource`, `Shift32.ValueUp.drop`, `Shift32.find_deficient`, `Shift32.Deficient.nonempty`, `Shift32.Deficient.erase_eq`, `Shift32.Deficient.shared`, `Shift32.Deficient.light`, `Shift32.count_with_small`, `Shift32.ValueUp.datum`, `Shift32.ValueUp.fees`, `Shift32.value_family`, `Shift32.ValueFamily.other`, `Shift32.ValueFamily.charge`, `Shift32.ValueFamily.multiplicity`, `Shift32.ValueFamily.light`, `Shift32.ValueFamily.smooth`, `Shift32.ValueFamily.short`, `Shift32.ValueFamily.clear`, `Shift32.ValueDatum.factor`, `Shift32.ValueFamily.above`, `Shift32.ValueFamily.barren`, `Shift32.ValueFamily.least`, `Shift32.ValueFamily.greater`, `Shift32.ValueFamily.square`, `Shift32.ValueFamily.least_short`, `Shift32.mem_weightedHits`, `Shift32.hitTotal_nonneg`, `Shift32.WeightedHit.total`, `Shift32.Regime.past`, `Shift32.WeightedHit.small_next`, `Shift32.WeightedHit.next_ne`, `Shift32.WeightedHit.loss_bound`, `Shift32.WeightedHit.previous`, `Shift32.sum_hitTotal`, `Shift32.MajorGain.spec`, `Shift32.MajorGain.before`, `Shift32.MajorGain.power`, `Shift32.MajorGain.sum`, `Shift32.block_paid`, `Shift32.blocks_paid`, `Shift32.gain_cases`, `Shift32.PrimeGain.desert`, `Shift32.Underpaid.weight`, `Shift32.WeightedHit.inequality`, `Shift32.ceiling_bound`, `Shift32.from_large_hit`, `Shift32.Underpaid.gap`, `Shift32.gain_test`, `Shift32.gain_gap`, `Shift32.perm_of_weight`, `Shift32.branch_le`, `Shift32.branch_loss`, `Shift32.root_by_success`, `Shift32.root_by_gain`, `Shift32.root_by_drop`, `Shift32.RootPayment.fiber`, `Shift32.sum_payments`, `Shift32.sum_roots`, `Shift32.gains_for_joint`, `Shift32.sum_joint_image`, `Shift32.BranchSetup.bounds`, `Shift32.BranchSetup.stop`, `Shift32.Anchored.extend`, `Shift32.BranchSetup.back`, `Shift32.BranchSetup.anchor`, `Shift32.BranchBound.sum`, `Shift32.BranchSetup.impossible`, `Shift32.branch_test`, `Shift32.mem_accountSet`, `Shift32.RootPayment.funded`, `Shift32.total_account`, `Shift32.sum_funded`, `Shift32.funded_roots`, `Shift32.WeightedHit.accounted`, `Shift32.account_bounds`, `Shift32.mem_activeHits`, `Shift32.mem_paidBefore`, `Shift32.active_before_gain`, `Shift32.gain_account`, `Shift32.mem_fixedHits`, `Shift32.fixedHits_active`, `Shift32.fixed_weight`, `Shift32.fixed_count`, `Shift32.branch_lt`, `Shift32.scarce_gain`, `Shift32.price_before`, `Shift32.price_both`, `Shift32.FixedRoot.self`, `Shift32.BranchSetup.big_joint`, `Shift32.BranchSetup.move`, `Shift32.BranchSetup.route`, `Shift32.BranchSetup.cover`, `Shift32.FixedBound.sum`, `Shift32.BranchSetup.fixed_impossible`, `Shift32.fixed_test`, `Shift32.width_pos`, `Shift32.variation_nonneg`, `Shift32.variation_mono`, `Shift32.phase_mono`, `Shift32.phase_bounds`, `Shift32.phase_height`, `Shift32.joint_adjusted`, `Shift32.phase_le`, `Shift32.phase_near`, `Shift32.marker_mem`, `Shift32.markers_size`, `Shift32.PhaseRoot.self`, `Shift32.BranchSetup.phase_move`, `Shift32.BranchSetup.phase_route`, `Shift32.BranchSetup.phase_cover`, `Shift32.marker_sum`, `Shift32.stop_sum`, `Shift32.PhaseBound.sum`, `Shift32.BranchSetup.phase_impossible`, `Shift32.phase_test`, `Shift32.PhaseTrace.steps`, `Shift32.PhaseTarget.counted`, `Shift32.ArcSteps.dry`, `Shift32.ArcSteps.bounds`, `Shift32.LowPrice.fixed`, `Shift32.ArcSteps.drops`, `Shift32.PhaseTrace.shortest`, `Shift32.ShortestArc.prev`, `Shift32.ShortestArc.trim`, `Shift32.FixedArc.height`, `Shift32.ShortestArc.tally`, `Shift32.ShortestArc.many`, `Shift32.shorten_targets`, `Shift32.sample_arcs`, `Shift32.arc_test`, `Shift32.earlier_pair`, `Shift32.EarlierPair.factors`, `Shift32.TwoFactors.not_power`, `Shift32.TwoFactors.not_prime`, `Shift32.earlier_success`, `Shift32.earlier_prime_power`, `Shift32.singleton_first_two`, `Shift32.ProductWindow.low`, `Shift32.ProductWindow.space`, `Shift32.ProductWindow.high_factor`, `Shift32.ProductWindow.hit`, `Shift32.SimpleStep.with_factor`, `Shift32.ProductCross.value`, `Shift32.SweepBand.region_data`, `Shift32.ProductRegion.pair_before`, `Shift32.ProductRegion.entry_pair`, `Shift32.ProductRegion.exit_pair`, `Shift32.AllUsedPure.through`, `Shift32.ProductRegion.point`, `Shift32.value_prune`, `Shift32.product_count`, `Shift32.ProductRegion.find_set`, `Shift32.SweepBand.product_set`, `Shift32.Ramp.a_sweep`, `Shift32.Entire.simple_step`, `Shift32.Entire.product_set`, `Shift32.Ramp.product_choice`, `Shift32.factor_floor`, `Shift32.outer_product`, `Shift32.inner_product`, `Shift32.product_test`, `Shift32.product_alternative`, `Shift32.bonus_bounds`, `Shift32.raised_bounds`, `Shift32.raised_composite`, `Shift32.raised_prime`, `Shift32.cofactor_iff`, `Shift32.prime_predecessor_cost`, `Shift32.LiftGain.fact`, `Shift32.LiftGain.change`, `Shift32.LiftGain.size`, `Shift32.LiftGain.floor`, `Shift32.LiftGain.prime_gap`, `Shift32.mem_bills`, `Shift32.fullCost_nonneg`, `Shift32.LiftBill.single`, `Shift32.fullSum_hit`, `Shift32.WeightedHit.lift_cap`, `Shift32.LiftBill.full_bound`, `Shift32.LiftBill.paid`, `Shift32.total_fullSum`, `Shift32.mem_charged`, `Shift32.below_charged`, `Shift32.LiftGain.full_charged`, `Shift32.sum_charged`, `Shift32.LiftGain.ordered`, `Shift32.LiftGain.total`, `Shift32.lift_group`, `Shift32.lift_groups`, `Shift32.raised_telescope`, `Shift32.riseAmt_bound`, `Shift32.raised_escapes`, `Shift32.lift_gap`, `Shift32.height_reflect`, `Shift32.LiftGap.bounds`, `Shift32.LiftGap.rough`, `Shift32.LiftGap.all_power`, `Shift32.LiftGap.remove_B`, `Shift32.LiftGap.pay_total`, `Shift32.LiftGap.old_gap`, `Shift32.LiftGap.composite_power`, `Shift32.LiftGap.below_power`, `Shift32.EarlierPair.cost_size`, `Shift32.EarlierPair.next_raised`, `Shift32.EarlierPair.rank_cost`, `Shift32.LiftGap.small_source`, `Shift32.LiftGap.rank`, `Shift32.LiftGap.short_end`, `Shift32.LiftGap.large_end`, `Shift32.LiftGap.test`, `Shift32.raised_tests`, `Shift32.perm_of_raised`, `Shift32.LiftGain.floor_bonus`, `Shift32.LiftGap.surplus`, `Shift32.cover_group`, `Shift32.cover_groups`, `Shift32.first_height`, `Shift32.covered_prefix`, `Shift32.profit_test`, `Shift32.profit_bound`, `Shift32.profitable_cover`, `Shift32.ProfitTest.count`, `Shift32.perm_of_profit`, `Shift32.forced_hole`, `Shift32.CutBand.near`, `Shift32.even_hole`, `Shift32.CutBand.fit_multiple`, `Shift32.CutResult.edge`, `Shift32.CutBand.hole`, `Shift32.OneCut.holes`, `Shift32.GradedCuts.holes`, `Shift32.hole_alternative`, `Shift32.first_above`, `Shift32.AboveGap.link`, `Shift32.FirstGap.entry`, `Shift32.FirstGap.return_low`, `Shift32.AboveGap.hole_link`, `Shift32.FirstGap.choice`, `Shift32.every_hole`, `Shift32.RaisedTest.bare`, `Shift32.profitable_sub`, `Shift32.ProfitCount.bare`, `Shift32.BareCount.strict`, `Shift32.bare_count`, `Shift32.perm_of_bare_deficits`, `Shift32.eventual_regimes`, `Shift32.arithmetic_tests`, `Shift32.slow_tests`, `Shift32.simultaneous_obstructions`, `Shift32.perm_of_test_failures`, `Shift32.sample_height`, `Shift32.BareCount.natural`, `Shift32.bareSet_mono`, `Shift32.BoundedDeficit.real`, `Shift32.natural_obstruction`, `Shift32.perm_of_natural_deficits`, `Shift32.large_multiplier`, `Shift32.finiteCandidates_eq`, `Shift32.perm_of_finite_deficits`, `Shift32.cofactor_size`, `Shift32.LiftGap.prior_power`, `Shift32.LiftGap.cubic_prior`, `Shift32.first_523`, `Shift32.candidate_523`, `Shift32.LiftGap.refined`, `Shift32.refined_test`, `Shift32.refined_523`, `Shift32.Prefix.checkDiv_spec`, `Shift32.Prefix.primeTest_spec`, `Shift32.Prefix.follows`, `Shift32.Prefix.floorAt_spec`, `Shift32.Prefix.floor_le`, `Shift32.Prefix.multiples_spec`, `Shift32.Prefix.factor_mem`, `Shift32.Prefix.stepTest_spec`, `Shift32.Prefix.trace_spec`, `Shift32.Prefix.checkCover_spec`, `Shift32.Prefix.certificate_sound`, `Shift32.Prefix.cover_sample`, `Shift32.Prefix.finite_coverage`

**Closeness (self-estimate).** 47/100

**Recorded Lean result.** No elaboration error in the partial lemmas. The premise of Shift32.perm_of_finite_deficits is unproved, as is the alternative premise of Shift32.perm_of_test_failures. The goal Set.BijOn (fun n => a n - 32) (Set.Ici 1) {p : ℕ | p.Prime} remains open.

**Dead-end summary.**

DEAD END: The permutation conjecture remains open. The argument gives a lower bound for the number of primes passing simultaneous multiplier tests if the permutation fails.

Write H(x)=log log x. Call c≥2 successful at a prime p if pc−32 is prime, and put s(c)=minFac(c). Under failure, the least prime factor of a(i) escapes. For every sufficiently large integer l, each prime p dividing a sufficiently late term bounds the next term by p^l.

Add log(l/(l−1)) to H at prime terms. Arrival at a prime term p through pd requires pd≤d^l, since that product had to be entered through a prime dividing d. This makes the corrected height at p at most H(pd). Group positive changes by the least prime factor p at their source. Greed orders their intervals without overlap. For the last target Y, every success c<p with pc≤Y has already been visited through that target. The losses at these terms cannot be charged to two groups since p is the unique prime divisor of pc above its square root.

For sufficiently large p in a group with a positive surplus, (pc)²≤c^(l²) for every success. If Y≥p² then pc<s(c)^(l²) for all successes c<p. Otherwise p−32 is prime, every success satisfies pc≤c^l, and Y=pe for a success e<p with p<s(e)^l. In this case pc<s(c)^(2l) for all successes c≤e. These alternatives define the weaker finite test in Shift32.finiteCandidates.

Each group contributes at most log(l−1). Summing up to the first term above X gives H(X)≤C+log(l−1) times the number of candidates up to X. Thus for X=2^((l−1)^n) there are at least n−k candidates, with k independent of n. See Shift32.profit_test and Shift32.natural_obstruction.

The missing step in Shift32.perm_of_finite_deficits is an unbounded deficit in this count for arbitrarily large l. A large-power bound for the least prime in a progression does not yield that estimate. The stronger Shift32.refined_test constrains composite successes before e by (pc)³<c^(2l). For l=3 it excludes 523, which passes the weaker test. The cut and traversal arguments in Shift32.simultaneous_obstructions also leave both growth cases possible.

Shift32.Prefix.finite_coverage proves that every prime below 797 occurs by term 1406. There is no counterexample here.

**Logged details.**

- 2026-12-13T08:40:29Z · checkpoint · round 1 · closeness 20 · new-lemmas 182 · continue 1 · stall 0 · 119m
- 2026-12-13T10:39:42Z · checkpoint · round 2 · closeness 27 · new-lemmas 208 · continue 1 · stall 0 · 238m
- 2026-12-13T12:38:29Z · checkpoint · round 3 · closeness 32 · new-lemmas 334 · continue 1 · stall 0 · 357m
- 2026-12-13T14:37:15Z · checkpoint · round 4 · closeness 38 · new-lemmas 347 · continue 1 · stall 0 · 476m
- 2026-12-13T16:36:41Z · checkpoint · round 5 · closeness 43 · new-lemmas 342 · continue 1 · stall 0 · 595m
- 2026-12-13T18:33:28Z · released · 712m

**Lean files.** [`ActiveDensity.lean`](lean/ActiveDensity.lean), [`ActiveFactors.lean`](lean/ActiveFactors.lean), [`ActiveLink.lean`](lean/ActiveLink.lean), [`Advance.lean`](lean/Advance.lean), [`AllCuts.lean`](lean/unverified/AllCuts.lean), [`Alternative.lean`](lean/Alternative.lean), [`Arithmetic.lean`](lean/Arithmetic.lean), [`Arrivals.lean`](lean/Arrivals.lean), [`Bad.lean`](lean/Bad.lean), [`Balance.lean`](lean/Balance.lean), [`Bands.lean`](lean/Bands.lean), [`BareCount.lean`](lean/unverified/BareCount.lean), [`Base.lean`](lean/Base.lean), [`BeforeComposite.lean`](lean/BeforeComposite.lean), [`Below.lean`](lean/Below.lean), [`Block.lean`](lean/Block.lean), [`BranchCost.lean`](lean/unverified/BranchCost.lean), [`BranchSum.lean`](lean/unverified/BranchSum.lean), [`BranchWalk.lean`](lean/unverified/BranchWalk.lean), [`Bridges.lean`](lean/Bridges.lean), [`Capped.lean`](lean/Capped.lean), [`CellCost.lean`](lean/unverified/CellCost.lean), [`CellPack.lean`](lean/unverified/CellPack.lean), [`Chain.lean`](lean/Chain.lean), [`ChargeLinks.lean`](lean/ChargeLinks.lean), [`Charged.lean`](lean/Charged.lean), [`Cheap.lean`](lean/Cheap.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`Chrono.lean`](lean/unverified/Chrono.lean), [`CleanTurns.lean`](lean/unverified/CleanTurns.lean), [`ClearBand.lean`](lean/ClearBand.lean), [`ClearChanges.lean`](lean/ClearChanges.lean), [`ClearHigh.lean`](lean/ClearHigh.lean), [`Cluster.lean`](lean/Cluster.lean), [`CombineCost.lean`](lean/CombineCost.lean), [`CommonPattern.lean`](lean/CommonPattern.lean), [`CompositeDrop.lean`](lean/CompositeDrop.lean), [`CompositePrior.lean`](lean/unverified/CompositePrior.lean), [`Contact.lean`](lean/Contact.lean), [`Cost.lean`](lean/Cost.lean), [`Count.lean`](lean/Count.lean), [`Counted.lean`](lean/Counted.lean), [`Cover.lean`](lean/Cover.lean), [`CrossCost.lean`](lean/CrossCost.lean), [`Cube.lean`](lean/Cube.lean), [`CubeCross.lean`](lean/CubeCross.lean), [`CubeDrop.lean`](lean/CubeDrop.lean), [`CubeIterate.lean`](lean/CubeIterate.lean), [`CubeTally.lean`](lean/CubeTally.lean), [`CubeTest.lean`](lean/CubeTest.lean), [`Cubic.lean`](lean/Cubic.lean), [`CutExit.lean`](lean/unverified/CutExit.lean), [`Debut.lean`](lean/Debut.lean), [`Deficient.lean`](lean/unverified/Deficient.lean), [`DenseCut.lean`](lean/unverified/DenseCut.lean), [`Density.lean`](lean/Density.lean), [`Down.lean`](lean/Down.lean), [`DownBudget.lean`](lean/DownBudget.lean), [`DownCost.lean`](lean/DownCost.lean), [`Due.lean`](lean/unverified/Due.lean), [`ExitWindow.lean`](lean/ExitWindow.lean), [`ExtraRise.lean`](lean/unverified/ExtraRise.lean), [`FFee.lean`](lean/unverified/FFee.lean), [`Face.lean`](lean/Face.lean), [`FactorWords.lean`](lean/FactorWords.lean), [`Factors.lean`](lean/Factors.lean), [`Fallen.lean`](lean/Fallen.lean), [`Fast.lean`](lean/Fast.lean), [`Fast451.lean`](lean/Fast451.lean), [`FastLoss.lean`](lean/FastLoss.lean), [`FastVerified.lean`](lean/FastVerified.lean), [`Fault.lean`](lean/Fault.lean), [`FaultBand.lean`](lean/FaultBand.lean), [`Feature.lean`](lean/unverified/Feature.lean), [`FeeMesh.lean`](lean/unverified/FeeMesh.lean), [`Fees.lean`](lean/unverified/Fees.lean), [`FilterActive.lean`](lean/FilterActive.lean), [`FinalAudit.lean`](lean/FinalAudit.lean), [`FinalCut.lean`](lean/FinalCut.lean), [`FinalTests.lean`](lean/unverified/FinalTests.lean), [`First.lean`](lean/First.lean), [`FirstHole.lean`](lean/unverified/FirstHole.lean), [`FirstReturn.lean`](lean/FirstReturn.lean), [`FirstTree.lean`](lean/FirstTree.lean), [`FiveBands.lean`](lean/FiveBands.lean), [`Fixed.lean`](lean/Fixed.lean), [`FixedHits.lean`](lean/unverified/FixedHits.lean), [`FixedTrace.lean`](lean/unverified/FixedTrace.lean), [`FlatSquare.lean`](lean/FlatSquare.lean), [`Fourth.lean`](lean/Fourth.lean), [`FullFactor.lean`](lean/FullFactor.lean), [`GainBlock.lean`](lean/unverified/GainBlock.lean), [`GainGap.lean`](lean/unverified/GainGap.lean), [`GapLinks.lean`](lean/unverified/GapLinks.lean), [`Gate.lean`](lean/Gate.lean), [`Gather.lean`](lean/Gather.lean), [`Growth.lean`](lean/Growth.lean), [`HitLoss.lean`](lean/unverified/HitLoss.lean), [`HoleCut.lean`](lean/unverified/HoleCut.lean), [`Holes.lean`](lean/Holes.lean), [`Intervals.lean`](lean/Intervals.lean), [`JointBudget.lean`](lean/JointBudget.lean), [`JointCounts.lean`](lean/JointCounts.lean), [`JointLink.lean`](lean/JointLink.lean), [`JointPair.lean`](lean/JointPair.lean), [`JointPass.lean`](lean/JointPass.lean), [`JumpSweep.lean`](lean/unverified/JumpSweep.lean), [`Keys4.lean`](lean/unverified/Keys4.lean), [`LastAudit.lean`](lean/LastAudit.lean), [`LastJoint.lean`](lean/LastJoint.lean), [`LastWalk.lean`](lean/LastWalk.lean), [`LatePeak.lean`](lean/unverified/LatePeak.lean), [`Launch.lean`](lean/Launch.lean), [`Ledger.lean`](lean/Ledger.lean), [`Line.lean`](lean/unverified/Line.lean), [`Linear.lean`](lean/Linear.lean), [`Local.lean`](lean/Local.lean), [`LocalBand.lean`](lean/LocalBand.lean), [`LocalCount.lean`](lean/LocalCount.lean), [`LocalDrop.lean`](lean/LocalDrop.lean), [`LocalReturn.lean`](lean/LocalReturn.lean), [`LocalUp.lean`](lean/LocalUp.lean), [`LocalWalks.lean`](lean/LocalWalks.lean), [`Logarithm.lean`](lean/Logarithm.lean), [`LongRun.lean`](lean/LongRun.lean), [`LossAccount.lean`](lean/unverified/LossAccount.lean), [`LowInvoice.lean`](lean/LowInvoice.lean), [`Many.lean`](lean/Many.lean), [`ManySweeps.lean`](lean/ManySweeps.lean), [`MarkBand.lean`](lean/MarkBand.lean), [`Marks.lean`](lean/Marks.lean), [`MaxActivity.lean`](lean/MaxActivity.lean), [`Mesh.lean`](lean/Mesh.lean), [`MeshCount.lean`](lean/MeshCount.lean), [`Multi.lean`](lean/Multi.lean), [`Narrow.lean`](lean/Narrow.lean), [`NaturalTest.lean`](lean/unverified/NaturalTest.lean), [`NeighborGrowth.lean`](lean/NeighborGrowth.lean), [`Network.lean`](lean/Network.lean), [`Obstruction.lean`](lean/unverified/Obstruction.lean), [`OneWalk.lean`](lean/OneWalk.lean), [`Ordinary.lean`](lean/Ordinary.lean), [`OtherFactor.lean`](lean/OtherFactor.lean), [`Outer.lean`](lean/Outer.lean), [`Pairs.lean`](lean/Pairs.lean), [`Passage.lean`](lean/Passage.lean), [`PeakCount.lean`](lean/PeakCount.lean), [`PeakFamily.lean`](lean/PeakFamily.lean), [`PeakPatterns.lean`](lean/PeakPatterns.lean), [`PeakSizes.lean`](lean/PeakSizes.lean), [`PeakSource.lean`](lean/PeakSource.lean), [`Phase.lean`](lean/unverified/Phase.lean), [`PhaseTest.lean`](lean/unverified/PhaseTest.lean), [`PhaseWalk.lean`](lean/unverified/PhaseWalk.lean), [`Polynomial.lean`](lean/Polynomial.lean), [`Positions.lean`](lean/Positions.lean), [`Potential.lean`](lean/Potential.lean), [`PowerActive.lean`](lean/PowerActive.lean), [`PowerExcess.lean`](lean/PowerExcess.lean), [`PowerPatterns.lean`](lean/PowerPatterns.lean), [`Prefix.lean`](lean/Prefix.lean), [`PrimeInterval.lean`](lean/unverified/PrimeInterval.lean), [`Prior.lean`](lean/Prior.lean), [`Pristine.lean`](lean/Pristine.lean), [`ProbeAmount.lean`](lean/ProbeAmount.lean), [`ProductClean.lean`](lean/unverified/ProductClean.lean), [`ProductRange.lean`](lean/unverified/ProductRange.lean), [`ProductRoute.lean`](lean/unverified/ProductRoute.lean), [`ProductWindow.lean`](lean/unverified/ProductWindow.lean), [`Profit.lean`](lean/unverified/Profit.lean), [`ProfitSum.lean`](lean/unverified/ProfitSum.lean), [`Progressions.lean`](lean/Progressions.lean), [`Prune.lean`](lean/Prune.lean), [`Pure.lean`](lean/Pure.lean), [`PureRegion.lean`](lean/PureRegion.lean), [`Quantitative.lean`](lean/Quantitative.lean), [`Quiet.lean`](lean/Quiet.lean), [`Raised.lean`](lean/unverified/Raised.lean), [`RaisedActual.lean`](lean/unverified/RaisedActual.lean), [`RaisedFee.lean`](lean/unverified/RaisedFee.lean), [`RaisedGroup.lean`](lean/unverified/RaisedGroup.lean), [`RaisedPowers.lean`](lean/unverified/RaisedPowers.lean), [`RaisedRank.lean`](lean/unverified/RaisedRank.lean), [`RaisedTest.lean`](lean/unverified/RaisedTest.lean), [`RampTail.lean`](lean/RampTail.lean), [`RayCuts.lean`](lean/unverified/RayCuts.lean), [`RayWindow.lean`](lean/RayWindow.lean), [`Ready.lean`](lean/Ready.lean), [`ReadySample.lean`](lean/ReadySample.lean), [`Relax.lean`](lean/Relax.lean), [`Returns.lean`](lean/Returns.lean), [`RichLinks.lean`](lean/unverified/RichLinks.lean), [`RiseChoice.lean`](lean/unverified/RiseChoice.lean), [`RiseDatum.lean`](lean/unverified/RiseDatum.lean), [`RiseTags.lean`](lean/unverified/RiseTags.lean), [`Road.lean`](lean/Road.lean), [`RootBudget.lean`](lean/RootBudget.lean), [`RootLoss.lean`](lean/RootLoss.lean), [`RowCount.lean`](lean/RowCount.lean), [`Rows.lean`](lean/Rows.lean), [`RunAlternative.lean`](lean/RunAlternative.lean), [`RunBudget.lean`](lean/RunBudget.lean), [`RunDrop.lean`](lean/RunDrop.lean), [`RunEscape.lean`](lean/RunEscape.lean), [`RunGate.lean`](lean/RunGate.lean), [`RunHeight.lean`](lean/RunHeight.lean), [`RunSum.lean`](lean/RunSum.lean), [`Runs.lean`](lean/Runs.lean), [`Seats.lean`](lean/Seats.lean), [`Sharp.lean`](lean/Sharp.lean), [`ShortArc.lean`](lean/unverified/ShortArc.lean), [`ShortBand.lean`](lean/ShortBand.lean), [`ShortTax.lean`](lean/unverified/ShortTax.lean), [`ShortTest.lean`](lean/unverified/ShortTest.lean), [`SideEntry.lean`](lean/SideEntry.lean), [`Sides.lean`](lean/unverified/Sides.lean), [`Singleton.lean`](lean/unverified/Singleton.lean), [`Sites.lean`](lean/unverified/Sites.lean), [`SlowTracks.lean`](lean/unverified/SlowTracks.lean), [`SmallSpike.lean`](lean/SmallSpike.lean), [`Sources.lean`](lean/Sources.lean), [`Span.lean`](lean/Span.lean), [`SparseHigh.lean`](lean/SparseHigh.lean), [`SpikeArithmetic.lean`](lean/SpikeArithmetic.lean), [`Split.lean`](lean/Split.lean), [`Square.lean`](lean/Square.lean), [`SquareMesh.lean`](lean/SquareMesh.lean), [`SquarePartner.lean`](lean/SquarePartner.lean), [`SquarePeak.lean`](lean/SquarePeak.lean), [`SquareSources.lean`](lean/SquareSources.lean), [`StainLimit.lean`](lean/StainLimit.lean), [`Stars.lean`](lean/Stars.lean), [`Stretch.lean`](lean/Stretch.lean), [`StringTest.lean`](lean/StringTest.lean), [`Subpower.lean`](lean/Subpower.lean), [`Sweeps.lean`](lean/Sweeps.lean), [`TCheck.lean`](lean/unverified/TCheck.lean), [`Tagged.lean`](lean/unverified/Tagged.lean), [`Tall.lean`](lean/Tall.lean), [`Tally.lean`](lean/Tally.lean), [`Terms.lean`](lean/Terms.lean), [`TestCluster.lean`](lean/unverified/TestCluster.lean), [`ThinPath.lean`](lean/ThinPath.lean), [`Through.lean`](lean/Through.lean), [`Tight.lean`](lean/Tight.lean), [`Tools3.lean`](lean/unverified/Tools3.lean), [`Traffic.lean`](lean/Traffic.lean), [`Trail.lean`](lean/Trail.lean), [`Trips.lean`](lean/Trips.lean), [`Turns.lean`](lean/Turns.lean), [`TwinLevels.lean`](lean/TwinLevels.lean), [`TwoBounds.lean`](lean/unverified/TwoBounds.lean), [`Uniform.lean`](lean/Uniform.lean), [`UniformRoot.lean`](lean/UniformRoot.lean), [`UniformSquare.lean`](lean/UniformSquare.lean), [`Uphill.lean`](lean/Uphill.lean), [`ValueClear.lean`](lean/unverified/ValueClear.lean), [`ValueFamily.lean`](lean/unverified/ValueFamily.lean), [`ValueUp.lean`](lean/unverified/ValueUp.lean), [`Vantage.lean`](lean/Vantage.lean), [`Verified.lean`](lean/Verified.lean), [`Verify218.lean`](lean/Verify218.lean), [`Verify451.lean`](lean/Verify451.lean), [`Verify95.lean`](lean/Verify95.lean), [`Vertical.lean`](lean/Vertical.lean), [`Walk.lean`](lean/Walk.lean), [`WideBand.lean`](lean/WideBand.lean), [`WideFaults.lean`](lean/WideFaults.lean), [`WideStep.lean`](lean/WideStep.lean), [`WideTimed.lean`](lean/unverified/WideTimed.lean), [`WindowReturns.lean`](lean/WindowReturns.lean), [`WindowTerms.lean`](lean/WindowTerms.lean), [`Work.lean`](lean/Work.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`ActiveDensity.lean`](lean/ActiveDensity.lean)

**verified (not standalone, imports `PowerExcess.lean`).**

- `Shift32.active_abundance` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.active_abundance {m t : ℕ} (h : ¬Few (activeCount m t)) :
  ∃ W ≥ 2, ∀ (M : ℕ), ∃ A ≥ M, A ^ 2 ≤ activeCount m t (A ^ W)
```

- `Shift32.fall_to_wide_mesh` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fall_to_wide_mesh {W X l m t p : ℕ} (hnp : ¬Perm) (hl : 2 ≤ l) (hw : 2 ≤ W) (hm : 1 ≤ m) (ht : t ≤ l * m)
  (hx : 1 < X) (he : X < p) (hhi : p ≤ X ^ W) (hp : Nat.Prime p) (h : ¬ClearFall m t p) :
  ∃ i ∈ meshSet hnp (2 * ↑(l * W) * lg X) (l * W) (t + 1), p ∣ a i ∧ 0 < a i ∧ a i ≤ X ^ (2 * (l * W))
```

- `Shift32.waste_few` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.waste_few {W l : ℕ} (hl : 2 ≤ l) (hw : 2 ≤ W) (h : Few peakSize) (t : ℕ) : Few (waste l W t)
```

- `Shift32.large_retained` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.large_retained {A B W l m t : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m) (hf : 2 * m ≤ t + 1)
  (ht : t ≤ l * m) (hw : 2 ≤ W) (ha : B ≤ A) (hcnt : A ^ 2 ≤ activeCount m t (A ^ W)) (hloss : waste l W t A < A) :
  ∃ P, A < P.card ∧ ∀ p ∈ P, A < p ∧ p ≤ A ^ W ∧ Retained l m t p
```

### [`ActiveFactors.lean`](lean/ActiveFactors.lean)

**verified (not standalone, imports `FlatSquare.lean`).**

- `Shift32.WithinTop.logs` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.WithinTop.logs {c n p : ℕ} (hc : WithinTop n p c) (hn : 1 ≤ n) (hp : 1 < p) :
  0 < lg c ∧ lg c ≤ 2 * lg p ∧ lg (p * c) = lg p + lg c ∧ (2 * ↑n - 1) * lg c ≤ ↑n * lg (p * c)
```

- `Shift32.WithinTop.near` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.WithinTop.near {c m n s p y : ℕ} (hc : WithinTop n p c) (hm : 2 ≤ m) (hn : 4 * m ≤ n) (hp : 1 < p)
  (hy : ↑n * lg (p * c) ≤ (↑n + 1) * lg y) (hs : Nat.Prime s) (hd : s ∣ c) : (2 * ↑m - 1) * lg s ≤ ↑m * lg y
```

- `Shift32.WithinTop.factor` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.WithinTop.factor {B c l i m n s p : ℕ} (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m) (hn : 4 * m ≤ n)
  (hp : Nat.Prime p) (hb : B ^ (4 * l) < p) (hs : Nat.Prime s) (hd : s ∣ c) (hi : 2 ≤ i) (hdiv : s ∣ a i)
  (hy : ↑n * lg (p * c) ≤ (↑n + 1) * lg (a (i + 1))) : NearFactor l m p s
```

- `Shift32.WithinTop.successor` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.WithinTop.successor {B c l i m n p : ℕ} (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m) (hn : 4 * m ≤ n)
  (hp : Nat.Prime p) (hb : B ^ (4 * l) < p) (hi : 2 ≤ i) (he : a i = p * c) (hu : Nat.Prime (a (i + 1)))
  (hd : a (i + 1) ∣ c) (hy : ↑n * lg (p * c) ≤ (↑n + 1) * lg (a (i + 1) ^ 2)) : c = a (i + 1)
```

- `Shift32.WithinTop.all_active` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.WithinTop.all_active {B c l i m n p : ℕ} (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m) (hn : 4 * m ≤ n)
  (hp : Nat.Prime p) (hb : B ^ (4 * l) < p) (hi : 4 ≤ i) (he : a i = p * c) (hne : a (i + 1) ≠ p)
  (hy : ↑n * lg (p * c) ≤ (↑n + 1) * lg (capped (i + 1))) (s : ℕ) : Nat.Prime s → s ∣ c → NearFactor l m p s
```

- `Shift32.WithinTop.mesh` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.WithinTop.mesh {c l i n p : ℕ} (hc : WithinTop n p c) (hl : 2 ≤ l) (hn : 1 ≤ n) (hp : Nat.Prime p) (hi : 4 ≤ i)
  (he : a i = p * c) (hy : (↑n + 1) * lg (capped (i + 1)) ≤ ↑n * lg (p * c)) :
  ∃ j < divisions l n, CapDown (tick (3 * lg p) l n j) i
```

### [`ActiveLink.lean`](lean/ActiveLink.lean)

**verified (not standalone, imports `FilterActive.lean`).**

- `Shift32.Retained.prime` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.prime {l m t p : ℕ} (self : Retained l m t p) : Nat.Prime p
```

- `Shift32.Retained.current` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.current {l m t p : ℕ} (self : Retained l m t p) : ActiveAt m t p
```

- `Shift32.Retained.nofall` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.nofall {l m t p : ℕ} (self : Retained l m t p) : ClearFall m t p
```

- `Shift32.Retained.ceil` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.ceil {l m t p : ℕ} (self : Retained l m t p) : t ≤ l * m
```

- `Shift32.Retained.floor` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.floor {l m t p : ℕ} (self : Retained l m t p) : 2 * m ≤ t + 1
```

- `Shift32.Retained.size` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.size {l m t p : ℕ} (self : Retained l m t p) : l ≤ m
```

- `Shift32.Retained.half` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.half {c l i m t p : ℕ} (h : Retained l m t p) (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p * c) :
  (↑t + 1) * lg (p * c) < 2 * (↑t + 2) * lg (a (i + 1))
```

- `Shift32.Retained.factor_range` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.factor_range {B c l i m s t p : ℕ} (h : Retained l m t p) (hr : Regime l B) (hb : B ^ (4 * l) < p)
  (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p * c) (hs : Nat.Prime s) (hd : s ∣ c) : p < s ^ (4 * l) ∧ s ≤ p ^ l
```

- `Shift32.Retained.partial` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.partial {B c l i m s t p : ℕ} (h : Retained l m t p) (hr : Regime l B) (hb : B ^ (4 * l) < p)
  (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p * c) (hs : Nat.Prime s) (hd : s ∣ c)
  (hsmall : 2 * (↑t + 2) * lg s ≤ ↑m * lg (p * c)) : LinkFactor l m t p s
```

- `Shift32.Retained.smooth_rise` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.smooth_rise {c l i m t p : ℕ} (h : Retained l m t p) (hc : Tested m t p c) (hi : 4 ≤ i)
  (he : a i = p * c) (hf : EvenFactors m t p c) (hne : a (i + 1) ≠ p) :
  (↑t + 1) * lg (p * c) < (↑t + 2) * lg (a (i + 1))
```

- `Shift32.Retained.all_links` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.all_links {B c l i m s t p : ℕ} (h : Retained l m t p) (hr : Regime l B) (hb : B ^ (4 * l) < p)
  (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p * c) (hf : EvenFactors m t p c) (hne : a (i + 1) ≠ p)
  (hs : Nat.Prime s) (hd : s ∣ c) : LinkFactor l m t p s
```

- `Shift32.Retained.entered` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.entered {B c l i m t p : ℕ} (h : Retained l m t p) (hr : Regime l B) (hb : B ^ (4 * l) < p)
  (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p * c) (hf : EvenFactors m t p c) (hnext : a (i + 1) = p) :
  Nat.Prime (p - 32) ∧ ∃ s, s ∣ c ∧ LinkFactor l m t p s
```

- `Shift32.ActiveAt.gap` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ActiveAt.gap {m t p b D : ℕ} (h : ActiveAt m t p) (hs : Sealed b D) (hb : D < p) (hm : 1 ≤ m) :
  GapThrough b p t m
```

- `Shift32.Retained.gap` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.gap {c l i m s t p b D z : ℕ} (h : Retained l m t p) (hc : Tested m t p c) (hi : 4 ≤ i)
  (he : a i = p * c) (hs : Sealed b D) (hb : D < p) (hr : Nat.Prime s) (hd : s ∣ c) (hz : Nat.Prime z)
  (hdz : s ∣ z + 32) (hsm : Small b (z + 32)) : (p * c) ^ (t + 1) < (z + 32) ^ (2 * (t + 2))
```

### [`Advance.lean`](lean/Advance.lean)

**verified (not standalone, imports `JointBudget.lean`).**

- `Shift32.next_change_ex` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.next_change_ex (hnp : ¬Perm) (i : ℕ) : ∃ j > i, joint j ≠ joint (j + 1)
```

- `Shift32.following_spec` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.following_spec (hnp : ¬Perm) (i : ℕ) :
  i < following hnp i ∧ joint (following hnp i) ≠ joint (following hnp i + 1)
```

- `Shift32.following_min` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.following_min {i j : ℕ} (hnp : ¬Perm) (hij : i < j) (hj : joint j ≠ joint (j + 1)) : following hnp i ≤ j
```

- `Shift32.following_joint` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.following_joint (hnp : ¬Perm) (i : ℕ) : joint (following hnp i) = joint (i + 1)
```

- `Shift32.advance_zero` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_zero (hnp : ¬Perm) (i : ℕ) : advance hnp 0 i = i
```

- `Shift32.advance_step` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_step (hnp : ¬Perm) (n i : ℕ) : advance hnp (n + 1) i = following hnp (advance hnp n i)
```

- `Shift32.advance_joint` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_joint (hnp : ¬Perm) (n i : ℕ) : joint (advance hnp (n + 1) i) = joint (advance hnp n i + 1)
```

- `Shift32.advance_strict` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_strict (hnp : ¬Perm) (i : ℕ) : StrictMono fun n => advance hnp n i
```

- `Shift32.JChange.advance` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JChange.advance {i : ℕ} (h : JChange i) (hnp : ¬Perm) (n : ℕ) : JChange (advance hnp n i)
```

- `Shift32.advance_mono` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_mono {i j : ℕ} (hnp : ¬Perm) (hj : JChange j) (hij : i < j) (n : ℕ) : advance hnp n i < advance hnp n j
```

- `Shift32.advance_inj` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_inj (hnp : ¬Perm) (n : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, JChange i) : Set.InjOn (advance hnp n) ↑S
```

- `Shift32.advance_bound` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.advance_bound {B X l i m : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hi : JChange i)
  (hu : joint i ≤ X ^ l ^ m) (n : ℕ) : joint (advance hnp n i) ≤ X ^ l ^ (m + n)
```

- `Shift32.GoodRun.large` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GoodRun.large {X l i n : ℕ} {hnp : ¬Perm} (h : GoodRun hnp l X n i) (hi : JHigh (X ^ l) i) :
  X ^ l < joint (advance hnp n i)
```

- `Shift32.quiet_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.quiet_bound {B W X l d : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hno : ¬Crowded l X W d) (S : Finset ℕ)
  (hS : ∀ i ∈ S, JHigh (X ^ l) i ∧ joint i ≤ X ^ W ∧ Hit X (joint i)) : S.card ≤ d * jCount (X ^ l)
```

- `Shift32.stop_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.stop_bound {B W X l d : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hno : ¬Crowded l X W d) (S : Finset ℕ)
  (hS : ∀ i ∈ S, JChange i ∧ X ^ l < joint i ∧ joint i ≤ X ^ W ∧ ¬(JHigh (X ^ l) i ∧ ¬Hit X (joint i))) :
  S.card ≤ (d + 1) * jCount (X ^ l)
```

### [`AllCuts.lean`](lean/unverified/AllCuts.lean)

**unverified (not standalone, imports `CellCost.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CellCost'

- `Outer.fit` · line 15 · unverified · axioms unavailable

```lean
lemma Outer.fit (o : Outer H₁ F e) (hx : 1 ≤ X)
    (hj : ∀ V, J₁ V ^ b ≤ V^(b+1)) (hb : 1 ≤ b) (hw : (2^n-1)*e ≤ b) :
    J₁^[n] X ≤ F X
```

- `SlowJoint.graded` · line 37 · unverified · axioms unavailable

```lean
lemma SlowJoint.graded (hs : SlowJoint) (hk : 4 ≤ k) (hf : ¬RareFalls k)
    (d : ℕ) : GradedCuts k d
```

### [`Alternative.lean`](lean/Alternative.lean)

**verified (not standalone, imports `Block.lean`, `Count.lean`).**

- `Shift32.test_from_power` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.test_from_power {B k : ℕ} (hB : 3 ≤ B) (h : ¬LargeGaps B (3 * k + 1)) :
  ∃ C, ∀ W ≥ C, Test B (W ^ (2 * k + 1)) W k
```

- `Shift32.alternatives` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.alternatives (h : ¬Perm) {B k : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k) :
  LargeGaps B (3 * k + 1) ∨ FrequentChains B k ∧ Blocks k ∧ ManyNeighbors B k
```

- `Shift32.perm_of_alternatives` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_alternatives {B k : ℕ} (hB : 3 ≤ B) (hk : 3 ≤ k) (hg : ¬LargeGaps B (3 * k + 1))
  (hc : ¬(FrequentChains B k ∧ ManyNeighbors B k)) : Perm
```

### [`Arithmetic.lean`](lean/Arithmetic.lean)

**verified (not standalone, imports `Gather.lean`).**

- `Shift32.Adjacent.first` · line 9 · verified · axioms `propext`

```lean
Shift32.Adjacent.first {b e q r : ℕ} (self : Adjacent b e q r) : Nat.Prime q
```

- `Shift32.Adjacent.second` · line 10 · verified · axioms `propext`

```lean
Shift32.Adjacent.second {b e q r : ℕ} (self : Adjacent b e q r) : Nat.Prime r
```

- `Shift32.Adjacent.ne` · line 11 · verified · axioms `propext`

```lean
Shift32.Adjacent.ne {b e q r : ℕ} (self : Adjacent b e q r) : q ≠ r
```

- `Shift32.Adjacent.contact` · line 12 · verified · axioms `propext`

```lean
Shift32.Adjacent.contact {b e q r : ℕ} (self : Adjacent b e q r) :
  ∃ p s,
    Nat.Prime p ∧
      Nat.Prime s ∧
        p ≠ s ∧
          q * r ∣ p + 32 ∧
            q ∣ s + 32 ∧
              (∀ (d : ℕ), Nat.Prime d → d ∣ p + 32 → max (p + 32) (s + 32) ≤ d ^ e) ∧
                ClearTo b r (p + 32) ∧ ClearTo b r (s + 32) ∧ ClearTo b q (s + 32)
```

- `Shift32.Adjacent.missing` · line 15 · verified · axioms `propext`

```lean
Shift32.Adjacent.missing {b e q r : ℕ} (self : Adjacent b e q r) (c : ℕ) :
  c ^ e ≤ max q r → ClearTo b q (q * c) ∧ ClearTo b r (r * c)
```

- `Shift32.companion_adjacent` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.companion_adjacent {M b A V e q r : ℕ}
  (hm : ∀ i ≥ 1, ∀ (d : ℕ), Nat.Prime d → d ≤ b → d ∣ OMA.S_oeis_a257315.a i → OMA.S_oeis_a257315.a i ≤ M) (he : 0 < e)
  (hma : M ≤ A) (hav : A ≤ V) (h : Companions V (A ^ e) q r) : Adjacent b e q r
```

- `Shift32.desert_of_no_hit` · line 59 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.desert_of_no_hit {A e q : ℕ} (he : 0 < e) (hb : q ≤ A ^ e) (h : ¬Hit A q) : Desert e q
```

- `Shift32.desert_clusters` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.desert_clusters {k : ℕ} (hk : 1 ≤ k) : ∃ e, 0 < e ∧ (¬Perm → ∀ (b D : ℕ), Configuration b D e k)
```

- `Shift32.perm_of_no_clusters` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_no_clusters {k : ℕ} (hk : 1 ≤ k) (h : ∀ (e : ℕ), 0 < e → ∃ b D, ¬Configuration b D e k) : Perm
```

### [`Arrivals.lean`](lean/Arrivals.lean)

**verified (not standalone, imports `OneWalk.lean`).**

- `Shift32.Arrives.prime` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Arrives.prime {r j : ℕ} (self : Arrives r j) : Nat.Prime r
```

- `Shift32.Arrives.pos` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Arrives.pos {r j : ℕ} (self : Arrives r j) : 1 ≤ j
```

- `Shift32.Arrives.dvd` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Arrives.dvd {r j : ℕ} (self : Arrives r j) : r ∣ a j
```

- `Shift32.Arrives.fresh` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Arrives.fresh {r j : ℕ} (self : Arrives r j) (i : ℕ) : 1 ≤ i → i < j → ¬r ∣ OMA.S_oeis_a257315.a i
```

- `Shift32.Birth.toArrives` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.toArrives {p r j : ℕ} (self : Birth p r j) : Arrives r j
```

- `Shift32.Birth.late` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.late {p r j : ℕ} (self : Birth p r j) : 3 ≤ j
```

- `Shift32.Birth.shared` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.shared {p r j : ℕ} (self : Birth p r j) : Shared p (j - 1)
```

- `Shift32.Arrives.unique` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Arrives.unique {i j r : ℕ} (h : Arrives r i) (h' : Arrives r j) : i = j
```

- `Shift32.Arrives.before` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Arrives.before {i j r : ℕ} (h : Arrives r j) (hi : 1 ≤ i) (hd : r ∣ a i) : j ≤ i
```

- `Shift32.first_dividing` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.first_dividing {i r : ℕ} (hp : Nat.Prime r) (hi : 1 ≤ i) (hd : r ∣ a i) : ∃ j ≤ i, Arrives r j
```

- `Shift32.Birth.incoming` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.incoming {j r p : ℕ} (h : Birth p r j) : Nat.Prime p ∧ p ∣ a (j - 1) ∧ p ∣ a j
```

- `Shift32.Birth.ne` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.ne {j r p : ℕ} (h : Birth p r j) : p ≠ r
```

- `Shift32.Birth.prod` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.prod {j r p : ℕ} (h : Birth p r j) : p * r ∣ a j
```

- `Shift32.Birth.lower` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.lower {j r p : ℕ} (h : Birth p r j) : p * r ≤ a j
```

- `Shift32.Birth.above` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.above {j r p : ℕ} (h : Birth p r j) : r < a j
```

- `Shift32.Birth.later` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.later {j k r p : ℕ} (h : Birth p r j) (hk : j < k) (hd : p ∣ a k) : a j < a k
```

- `Shift32.Birth.available` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.available {Y j r p : ℕ} (h : Birth p r j) (hy : Nat.Prime (Y - 32)) (hd : r ∣ Y) (hne : Y ≠ a j) :
  a (j + 1) ≤ Y
```

- `Shift32.Birth.bound` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.bound {B l j r p : ℕ} (h : Birth p r j) (hr : Regime l B) : a j ≤ max B p ^ l
```

- `Shift32.Birth.previous` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.previous {j r p : ℕ} (h : Birth p r j) : ∃ i < j, Arrives p i
```

- `Shift32.Birth.forbidden` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.forbidden {Y j k r s p : ℕ} (h : Birth p r j) (ha : Arrives s k) (hjk : j < k) (hy : Nat.Prime (Y - 32))
  (hp : p ∣ Y) (hs : s ∣ Y) : a j < Y
```

- `Shift32.Birth.simple` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.simple {j k r p : ℕ} (h : Birth p r j) (hd : p ∣ a k ∨ r ∣ a k) (hk : j < k) (hle : a k ≤ a j) : r ∣ a k
```

- `Shift32.Birth.out_factor` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.out_factor {j r p : ℕ} (h : Birth p r j) (he : a j = p * r) (hle : a (j + 1) ≤ a j) : r ∣ a (j + 1)
```

- `Shift32.Birth.singleton` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.singleton {j r p : ℕ} (h : Birth p r j) (he : a j = p * r) : a (j + 1) = r ↔ Nat.Prime (r - 32)
```

- `Shift32.AfterBirth.time` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.AfterBirth.time {j r u : ℕ} (ha : AfterBirth r j u) : j < u ∧ u ≤ j + 2
```

- `Shift32.after_exists` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.after_exists (r j : ℕ) : ∃ u, AfterBirth r j u
```

- `Shift32.Birth.after_factor` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.after_factor {j r p u : ℕ} (h : Birth p r j) (he : a j = p * r) (ha : AfterBirth r j u)
  (hle : a u ≤ a j) : r ∣ a u ∧ a u ≠ r
```

- `Shift32.Birth.after_le` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.after_le {Y j r p u : ℕ} (h : Birth p r j) (ha : AfterBirth r j u) (hy : Nat.Prime (Y - 32)) (hd : r ∣ Y)
  (hr : Y ≠ r) (hne : Y ≠ a j) : a u ≤ Y
```

- `Shift32.LeastMultiplier.strict` · line 162 · verified · axioms `propext`

```lean
Shift32.LeastMultiplier.strict {c r : ℕ} (h : LeastMultiplier r c) (hp : Nat.Prime r) : r < r * c
```

- `Shift32.LeastMultiplier.unique` · line 165 · verified · axioms `propext`

```lean
Shift32.LeastMultiplier.unique {c d r : ℕ} (h : LeastMultiplier r c) (h' : LeastMultiplier r d) : c = d
```

- `Shift32.Birth.least` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.least {j r p : ℕ} (h : Birth p r j) (he : a j = p * r) : ∃ c ≤ p, LeastMultiplier r c
```

- `Shift32.Birth.after_lower` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.after_lower {c j r p u : ℕ} (h : Birth p r j) (he : a j = p * r) (ha : AfterBirth r j u)
  (hc : LeastMultiplier r c) (hle : a u ≤ a j) : r * c ≤ a u
```

- `Shift32.Birth.least_rule` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Birth.least_rule {c j r p u : ℕ} (h : Birth p r j) (he : a j = p * r) (ha : AfterBirth r j u)
  (hc : LeastMultiplier r c) : c = p ∧ a j < a u ∨ c < p ∧ a u = r * c
```

### [`Bad.lean`](lean/Bad.lean)

**verified (not standalone, imports `Fast.lean`).**

- `Shift32.BadTerm.prime` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.prime {p i c : ℕ} (self : BadTerm p i c) : Nat.Prime p
```

- `Shift32.BadTerm.late` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.late {p i c : ℕ} (self : BadTerm p i c) : 3 ≤ i
```

- `Shift32.BadTerm.eq` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.eq {p i c : ℕ} (self : BadTerm p i c) : a i = p * c
```

- `Shift32.BadTerm.big` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.big {p i c : ℕ} (self : BadTerm p i c) : 2 ≤ c
```

- `Shift32.BadTerm.size` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.size {p i c : ℕ} (self : BadTerm p i c) : c ^ 17 ≤ p ^ 24
```

- `Shift32.BadTerm.bad` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.bad {p i c : ℕ} (self : BadTerm p i c) : ¬Nat.Prime c ∨ c ^ 2 ≤ p
```

- `Shift32.first_bad` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.first_bad {i p : ℕ} (hp : Nat.Prime p) (hb : 35 < p) (hi : 2 ≤ i) (hd : p ∣ a i)
  (h : ∃ c, BadFactor p (a (i + 1)) c) : ∃ k ≤ i + 1, ∃ c, BadTerm p k c
```

- `Shift32.BadTerm.sizes` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.sizes {c i p : ℕ} (h : BadTerm p i c) :
  0 < lg p ∧ 0 < lg c ∧ 17 * lg c ≤ 24 * lg p ∧ lg (a i) = lg p + lg c
```

- `Shift32.BadTerm.factor` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.factor {B c i t p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hd : t ∣ c) (ht : 2 ≤ t) :
  17 * lg (a (i + 1)) ≤ 41 * max (lg B) (lg t)
```

- `Shift32.BadTerm.square` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.square {B c i p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hb : B ^ 10 ≤ p) :
  34 * lg (a (i + 1)) ≤ 41 * max (lg p) (lg c)
```

- `Shift32.BadTerm.div` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.div {q c i p : ℕ} (h : BadTerm p i c) (hq : Nat.Prime q) (hd : q ∣ a i) (hne : q ≠ p) : q ∣ c
```

- `Shift32.BadTerm.small` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.small {c i p : ℕ} (h : BadTerm p i c) (hc : Nat.Prime c) : 2 * lg c ≤ lg p
```

- `Shift32.BadTerm.before` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.before {B c i p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hb : B ^ 10 ≤ p)
  (hne : joint (i - 1) ≠ p) : lg (a (i + 1)) < lg p ∧ 24 * lg (a (i + 1)) ≤ 17 * lg (incoming i)
```

- `Shift32.BadTerm.shrink` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.shrink {B c i p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hb : B ^ 10 ≤ p) :
  lg (a (i + 1)) < lg (a i)
```

- `Shift32.BadTerm.no_out` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.no_out {B c i p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hb : B ^ 10 ≤ p) : ¬p ∣ a (i + 1)
```

- `Shift32.BadTerm.lower` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.lower {c i p : ℕ} (h : BadTerm p i c) : lg p ≤ lg (incoming i)
```

- `Shift32.BadTerm.out_size` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.out_size {B c i p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hb : B ^ 10 ≤ p)
  (hc : lg c ≤ lg (incoming i)) : 24 * lg (joint i) ≤ 17 * lg (incoming i)
```

- `Shift32.BadTerm.drop` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.drop {B c i p : ℕ} (h : BadTerm p i c) (hf : FastControl B) (hb : B ^ 10 ≤ p) : margin ≤ fall i
```

- `Shift32.BadTerm.double` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.double {B q c i p : ℕ} (h : BadTerm p i c) (hq : Nat.Prime q) (hd : q ∣ a i) (hlt : p < q)
  (hf : FastControl B) (hb : B ^ 10 ≤ p) : 2 * margin ≤ fall i
```

### [`Balance.lean`](lean/Balance.lean)

**verified (not standalone, imports `Cheap.lean`).**

- `Shift32.gain_cap` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.gain_cap {B l i : ℕ} (hr : Regime l B) (hi : 3 ≤ i) (hb : B ≤ (a i).minFac) : gain i ≤ Real.log ↑l
```

- `Shift32.RegularAt.large` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RegularAt.large {B l i : ℕ} (hr : Regime l B) (hi : RegularAt l B i) : B ≤ (a i).minFac
```

- `Shift32.late_balance` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.late_balance {B l N : ℕ} (hr : Regime l B) (S : Finset ℕ) (hs : S ⊆ Finset.range N)
  (h : ∀ i ∈ S, RegularAt l B i) : ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N + 1), loss i
```

- `Shift32.regular_height` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.regular_height {B l K N : ℕ} (hr : Regime l B) (hh : ∀ i ≥ K, RegularAt l B i) (hN : K ≤ N) :
  height (adjusted (N + 1)) ≤ height (adjusted 0) + ∑ i ∈ Finset.range K, gain i + Real.log ↑l
```

- `Shift32.escapes_height` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.escapes_height (hn : ¬Perm) (K : ℕ) (C : ℝ) : ∃ N ≥ K, C < height (adjusted (N + 1))
```

- `Shift32.no_regular_tail` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.no_regular_tail {B l : ℕ} (hn : ¬Perm) (hr : Regime l B) (K : ℕ) : ¬∀ i ≥ K, RegularAt l B i
```

- `Shift32.unbalanced_step` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.unbalanced_step {B l : ℕ} (hn : ¬Perm) (hr : Regime l B) (D : ℕ) : ∃ p > D, FreeSquare l p ∨ CheapStep l p
```

- `Shift32.cheap_step_card` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cheap_step_card {q l K : ℕ} (hl : 2 ≤ l) (hK : 2 * Real.log 2 ≤ ↑K * logStep l) (h : CheapStep l q) :
  ∃ d c,
    2 ≤ d ∧
      d < c ∧
        c < q ∧
          Nat.Prime (q * d - 32) ∧
            Nat.Prime (q * c - 32) ∧ Clean (l * 2 * l ^ 2) q (q * c) ∧ (earlierSet q d c).card < K
```

- `Shift32.balance_alternatives` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.balance_alternatives (hn : ¬Perm) :
  ∃ l B K,
    Regime l B ∧
      2 * Real.log 2 ≤ ↑K * logStep l ∧ ((∀ (D : ℕ), ∃ p > D, FreeSquare l p) ∨ ∀ (D : ℕ), ∃ q > D, CheapStep l q)
```

### [`Bands.lean`](lean/Bands.lean)

**verified (not standalone, imports `Network.lean`).**

- `Shift32.spread_exponents` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.spread_exponents {l d s N : ℕ} (hl : 2 ≤ l) (hn : 1 ≤ N) (hs : N ≤ s) (hd : 4 * N * (l ^ 3 + 1) < d) :
  ∃ F, (∀ j < N, s * l ^ 3 ≤ F j ∧ F j ≤ s * l ^ 4) ∧ ∀ (j k : ℕ), j < k → k < N → F j * (d + 2) < F k * d
```

- `Shift32.slab_separate` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.slab_separate {l i j d p : ℕ} (hl : 2 ≤ l) (hsep : i * (d + 2) < j * d) (hi : Slab d ((2 ^ i) ^ (2 * l)) p)
  (hj : Slab d ((2 ^ j) ^ (2 * l)) p) : False
```

- `Shift32.sum_invoices` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.sum_invoices {A l n d r N : ℕ} (hl : 2 ≤ l) (F : ℕ → ℕ)
  (hsep : ∀ (j k : ℕ), j < k → k < N → F j * (d + 2) < F k * d)
  (hh : ∀ j < N, ∃ Q, r + 1 ≤ n * Q.card ∧ ∀ p ∈ Q, Invoice l d A ((2 ^ F j) ^ (2 * l)) p) :
  N * (r + 1) ≤ n * (l * retCount l A)
```

- `Shift32.invoice_impossible` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.invoice_impossible {B l n d : ℕ} (hl : 2 ≤ l) (hd : 4 * (n * l + 1) * (l ^ 3 + 1) < d)
  (h :
    ∀ A ≥ B,
      ∀ (X : ℕ),
        A ^ l ^ 3 ≤ X → X ≤ A ^ l ^ 4 → ∃ Q, retCount l X + 1 ≤ n * Q.card ∧ ∀ p ∈ Q, Invoice l d A (X ^ (2 * l)) p) :
  False
```

- `Shift32.exists_regime` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.exists_regime (hn : ¬Perm) : ∃ l B, Regime l B
```

- `Shift32.layout_at` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.layout_at {B l m n d w : ℕ} (hn : ¬Perm) (h : Regime l B) (hw : 1 ≤ w) (hwd : w ≤ d) (hd : 16 * l ≤ d)
  (hg : 4 * (n * l + 1) * (l ^ 3 + 1) < d) (hm : 3 ^ n * d ≤ m) (ht : ¬ThinShared l m) (hr : ¬RichShared l m) :
  ManyLayouts l w n
```

- `Shift32.trail_alternatives` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.trail_alternatives (hn : ¬Perm) :
  ∃ l ≥ 2, (∃ m ≥ 16 * l, ThinShared l m ∨ RichShared l m) ∨ ∀ w ≥ 1, ∀ (n : ℕ), ManyLayouts l w n
```

### [`BareCount.lean`](lean/unverified/BareCount.lean)

**unverified (not standalone, imports `GapLinks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GapLinks'

- `RaisedTest.bare` · line 26 · unverified · axioms unavailable

```lean
lemma RaisedTest.bare (h : RaisedTest l B b p x Y) : BareTest l p
```

- `profitable_sub` · line 35 · unverified · axioms unavailable

```lean
lemma profitable_sub (l B b X : ℕ) : profitableSet l B b X ⊆ bareSet l X
```

- `ProfitCount.bare` · line 43 · unverified · axioms unavailable

```lean
lemma ProfitCount.bare (h : ProfitCount l B) : BareCount l
```

- `BareCount.strict` · line 49 · unverified · axioms unavailable

```lean
lemma BareCount.strict (h : BareCount l) (hl : 2 ≤ l) : 2 < l
```

- `bare_count` · line 61 · unverified · axioms unavailable

```lean
lemma bare_count (hnp : ¬Perm) (hr : Regime l B) : BareCount l
```

- `perm_of_bare_deficits` · line 64 · unverified · axioms unavailable

```lean
theorem perm_of_bare_deficits (hh : ∀ l > 2, ∀ C : ℝ, ∃ X ≥ 2,
    C + (bareSet l X).card * lg (l-1) < height X) : Perm
```

### [`Base.lean`](lean/Base.lean)

**verified.**

- `OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt {M : ℕ} (hM : Odd M) (B : ℕ) : ∃ p > B, Nat.Prime p ∧ M ∣ p + 32
```

- `OMA.R_oeis_a257315_R1.mem_L_34` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_34 (k : ℕ) : 34 ∈ OMA.S_oeis_a257315.L k
```

- `OMA.R_oeis_a257315_R1.step_spec` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.step_spec {l : List ℕ} (h34 : 34 ∈ l) (hodd : Odd l.headI) (hgt1 : 1 < l.headI) :
  (∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.step l = p + 32) ∧
    OMA.S_oeis_a257315.step l ∉ l ∧
      1 < (OMA.S_oeis_a257315.step l).gcd l.headI ∧
        Odd (OMA.S_oeis_a257315.step l) ∧
          35 ≤ OMA.S_oeis_a257315.step l ∧
            ∀ (m : ℕ), (∃ p, Nat.Prime p ∧ m = p + 32) → m ∉ l → 1 < m.gcd l.headI → OMA.S_oeis_a257315.step l ≤ m
```

- `OMA.R_oeis_a257315_R1.L_head_props` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.L_head_props (k : ℕ) :
  (∀ m ∈ OMA.S_oeis_a257315.L k, ∃ p, Nat.Prime p ∧ m = p + 32) ∧
    (1 ≤ k → Odd (OMA.S_oeis_a257315.L k).headI ∧ 35 ≤ (OMA.S_oeis_a257315.L k).headI)
```

- `OMA.R_oeis_a257315_R1.mem_L_iff_exists_a` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_iff_exists_a (k m : ℕ) :
  m ∈ OMA.S_oeis_a257315.L k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ OMA.S_oeis_a257315.a i = m
```

- `OMA.R_oeis_a257315_R1.a_mem_L_self` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_mem_L_self {n : ℕ} (hn : 1 ≤ n) : OMA.S_oeis_a257315.a n ∈ OMA.S_oeis_a257315.L (n - 1)
```

- `OMA.R_oeis_a257315_R1.a_prime_sub_32` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_prime_sub_32 {n : ℕ} (hn : 1 ≤ n) : ∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.a n = p + 32
```

- `OMA.R_oeis_a257315_R1.a_odd_and_ge_35` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_odd_and_ge_35 {n : ℕ} (hn : 2 ≤ n) : Odd (OMA.S_oeis_a257315.a n) ∧ 35 ≤ OMA.S_oeis_a257315.a n
```

- `OMA.R_oeis_a257315_R1.a_succ_eq_step` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_succ_eq_step {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) = OMA.S_oeis_a257315.step (OMA.S_oeis_a257315.L (n - 1))
```

- `OMA.R_oeis_a257315_R1.a_step_props` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_step_props {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) ∉ OMA.S_oeis_a257315.L (n - 1) ∧
    1 < (OMA.S_oeis_a257315.a (n + 1)).gcd (OMA.S_oeis_a257315.a n) ∧
      ∀ (m : ℕ),
        (∃ p, Nat.Prime p ∧ m = p + 32) →
          m ∉ OMA.S_oeis_a257315.L (n - 1) → 1 < m.gcd (OMA.S_oeis_a257315.a n) → OMA.S_oeis_a257315.a (n + 1) ≤ m
```

- `OMA.R_oeis_a257315_R1.a_ne_of_lt` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : OMA.S_oeis_a257315.a i ≠ OMA.S_oeis_a257315.a j
```

- `OMA.R_oeis_a257315_R1.a_injOn` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_injOn : Set.InjOn OMA.S_oeis_a257315.a (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_injOn` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_injOn : Set.InjOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_mapsTo` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_mapsTo : Set.MapsTo (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite {q : ℕ} (hq : Nat.Prime q)
  (hq_inf : {n | 1 ≤ n ∧ q ∣ OMA.S_oeis_a257315.a n}.Infinite) {p : ℕ} (hp : Nat.Prime p) (hq_dvd : q ∣ p + 32) :
  ∃ i, 1 ≤ i ∧ OMA.S_oeis_a257315.a i = p + 32
```

- `OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd
  (hex : ∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) :
  Set.BijOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite
  (hno : ¬∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) (K : ℕ) :
  ∃ N, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → K < (OMA.S_oeis_a257315.a n).minFac
```

### [`BeforeComposite.lean`](lean/BeforeComposite.lean)

**verified.**

- `OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt {M : ℕ} (hM : Odd M) (B : ℕ) : ∃ p > B, Nat.Prime p ∧ M ∣ p + 32
```

- `OMA.R_oeis_a257315_R1.mem_L_34` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_34 (k : ℕ) : 34 ∈ OMA.S_oeis_a257315.L k
```

- `OMA.R_oeis_a257315_R1.step_spec` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.step_spec {l : List ℕ} (h34 : 34 ∈ l) (hodd : Odd l.headI) (hgt1 : 1 < l.headI) :
  (∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.step l = p + 32) ∧
    OMA.S_oeis_a257315.step l ∉ l ∧
      1 < (OMA.S_oeis_a257315.step l).gcd l.headI ∧
        Odd (OMA.S_oeis_a257315.step l) ∧
          35 ≤ OMA.S_oeis_a257315.step l ∧
            ∀ (m : ℕ), (∃ p, Nat.Prime p ∧ m = p + 32) → m ∉ l → 1 < m.gcd l.headI → OMA.S_oeis_a257315.step l ≤ m
```

- `OMA.R_oeis_a257315_R1.L_head_props` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.L_head_props (k : ℕ) :
  (∀ m ∈ OMA.S_oeis_a257315.L k, ∃ p, Nat.Prime p ∧ m = p + 32) ∧
    (1 ≤ k → Odd (OMA.S_oeis_a257315.L k).headI ∧ 35 ≤ (OMA.S_oeis_a257315.L k).headI)
```

- `OMA.R_oeis_a257315_R1.mem_L_iff_exists_a` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_iff_exists_a (k m : ℕ) :
  m ∈ OMA.S_oeis_a257315.L k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ OMA.S_oeis_a257315.a i = m
```

- `OMA.R_oeis_a257315_R1.a_mem_L_self` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_mem_L_self {n : ℕ} (hn : 1 ≤ n) : OMA.S_oeis_a257315.a n ∈ OMA.S_oeis_a257315.L (n - 1)
```

- `OMA.R_oeis_a257315_R1.a_prime_sub_32` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_prime_sub_32 {n : ℕ} (hn : 1 ≤ n) : ∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.a n = p + 32
```

- `OMA.R_oeis_a257315_R1.a_odd_and_ge_35` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_odd_and_ge_35 {n : ℕ} (hn : 2 ≤ n) : Odd (OMA.S_oeis_a257315.a n) ∧ 35 ≤ OMA.S_oeis_a257315.a n
```

- `OMA.R_oeis_a257315_R1.a_succ_eq_step` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_succ_eq_step {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) = OMA.S_oeis_a257315.step (OMA.S_oeis_a257315.L (n - 1))
```

- `OMA.R_oeis_a257315_R1.a_step_props` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_step_props {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) ∉ OMA.S_oeis_a257315.L (n - 1) ∧
    1 < (OMA.S_oeis_a257315.a (n + 1)).gcd (OMA.S_oeis_a257315.a n) ∧
      ∀ (m : ℕ),
        (∃ p, Nat.Prime p ∧ m = p + 32) →
          m ∉ OMA.S_oeis_a257315.L (n - 1) → 1 < m.gcd (OMA.S_oeis_a257315.a n) → OMA.S_oeis_a257315.a (n + 1) ≤ m
```

- `OMA.R_oeis_a257315_R1.a_ne_of_lt` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : OMA.S_oeis_a257315.a i ≠ OMA.S_oeis_a257315.a j
```

- `OMA.R_oeis_a257315_R1.a_injOn` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_injOn : Set.InjOn OMA.S_oeis_a257315.a (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_injOn` · line 231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_injOn : Set.InjOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_mapsTo` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_mapsTo : Set.MapsTo (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite {q : ℕ} (hq : Nat.Prime q)
  (hq_inf : {n | 1 ≤ n ∧ q ∣ OMA.S_oeis_a257315.a n}.Infinite) {p : ℕ} (hp : Nat.Prime p) (hq_dvd : q ∣ p + 32) :
  ∃ i, 1 ≤ i ∧ OMA.S_oeis_a257315.a i = p + 32
```

- `OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd
  (hex : ∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) :
  Set.BijOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite
  (hno : ¬∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) (K : ℕ) :
  ∃ N, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → K < (OMA.S_oeis_a257315.a n).minFac
```

- `MissingLinnik.sum_log_factorial` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.sum_log_factorial (n : ℕ) : ∑ k ∈ Finset.Ioc 0 n, Real.log ↑k = Real.log ↑n.factorial
```

- `MissingLinnik.log_factorial_lower` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.log_factorial_lower (n : ℕ) : ↑n * Real.log ↑n - ↑n ≤ Real.log ↑n.factorial
```

- `MissingLinnik.product_row_factors_dvd_det` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.product_row_factors_dvd_det.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι]
  [DecidableEq ι] (M : Matrix ι ι R) (a : ι → R) (h : ∀ (i j : ι), a i ∣ M i j) : ∏ i, a i ∣ M.det
```

- `MissingLinnik.row_prime_powers_dvd_det` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.row_prime_powers_dvd_det.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι] [DecidableEq ι]
  (M : Matrix ι ι R) (p : R) (h : ι → ℕ) (hrow : ∀ (i j : ι), p ^ h i ∣ M i j) : p ^ ∑ i, h i ∣ M.det
```

- `MissingLinnik.det_unitriangular_mul` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_unitriangular_mul.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] (U M : Matrix ι ι R) (htri : U.IsLowerTriangular) (hdiag : ∀ (i : ι), U i i = 1) : (U * M).det = M.det
```

- `MissingLinnik.dvd_iterate_derivative_mul` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.dvd_iterate_derivative_mul.{u_1} {R : Type u_1} [CommRing R] (a z : R) (P Q : Polynomial R)
  (hP : ∀ (j : ℕ), a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[j] P)) (n : ℕ) :
  a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (P * Q))
```

- `MissingLinnik.pow_dvd_iterate_derivative_pow` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.pow_dvd_iterate_derivative_pow.{u_1} {R : Type u_1} [CommRing R] (a z : R) (P : Polynomial R)
  (hP : ∀ (j : ℕ), a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[j] P)) (h n : ℕ) :
  a ^ h ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (P ^ h))
```

- `MissingLinnik.frobenius_polynomial_derivatives_dvd` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.frobenius_polynomial_derivatives_dvd.{u_1} {R : Type u_1} [CommRing R] (p : ℕ) (z w : R)
  (hf : ↑p ∣ z ^ p - w) (n : ℕ) :
  ↑p ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (Polynomial.X ^ p - Polynomial.C w))
```

- `MissingLinnik.modified_row_derivatives_dvd` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.modified_row_derivatives_dvd.{u_1} {R : Type u_1} [CommRing R] (p : ℕ) (z w : R) (hf : ↑p ∣ z ^ p - w)
  (Q : Polynomial R) (h n : ℕ) :
  ↑p ^ h ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] ((Polynomial.X ^ p - Polynomial.C w) ^ h * Q))
```

- `MissingLinnik.det_eq_one_of_degree_lower` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_eq_one_of_degree_lower.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι]
  [DecidableEq ι] (U : Matrix ι ι R) (degree : ι → ℕ) (hdiag : ∀ (i : ι), U i i = 1)
  (hlower : ∀ (i j : ι), i ≠ j → degree i ≤ degree j → U i j = 0) : U.det = 1
```

- `MissingLinnik.rowDifferenceCoeff_zero_of_lt` · line 567 · verified · axioms `propext`

```lean
MissingLinnik.rowDifferenceCoeff_zero_of_lt.{u_1} {K : Type u_1} [Ring K] (p h r s u v : ℕ) (hr : r < u) :
  MissingLinnik.rowDifferenceCoeff p h r s u v = 0
```

- `MissingLinnik.rowDifferenceCoeff_at_or_above` · line 576 · verified · axioms `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifferenceCoeff_at_or_above.{u_1} {K : Type u_1} [Ring K] (p h r s u v : ℕ) (hp : 0 < p)
  (hpr : p * h ≤ r) (hru : r ≤ u) : MissingLinnik.rowDifferenceCoeff p h r s u v = if r = u ∧ s = v then 1 else 0
```

- `MissingLinnik.rowDifference_eq_sum` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_eq_sum.{u_1} {K : Type u_1} [CommRing K] (p h r s R S : ℕ) (B : ℕ → ℕ → K) (hr : r < R)
  (hs : s + h < S) :
  MissingLinnik.rowDifference p B h r s = ∑ i, MissingLinnik.rowDifferenceCoeff p h r s ↑i.1 ↑i.2 * B ↑i.1 ↑i.2
```

- `MissingLinnik.rowDifference_map` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_map.{u_1, u_2, u_3} {K : Type u_1} {V : Type u_2} {W : Type u_3} [Ring K] [AddCommGroup V]
  [AddCommGroup W] [_root_.Module K V] [_root_.Module K W] (L : V →ₗ[K] W) (p h r s : ℕ) (B : ℕ → ℕ → V) :
  L (MissingLinnik.rowDifference p B h r s) = MissingLinnik.rowDifference p (fun r s => L (B r s)) h r s
```

- `MissingLinnik.rowDifference_polynomial` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_polynomial.{u_1} {K : Type u_1} [CommRing K] (p h r s : ℕ) (w : K) (hr : p * h ≤ r) :
  MissingLinnik.rowDifference p (fun r s => Polynomial.X ^ r * Polynomial.C (w ^ s)) h r s =
    (Polynomial.X ^ p - Polynomial.C w) ^ h * Polynomial.X ^ (r - p * h) * Polynomial.C (w ^ s)
```

- `MissingLinnik.det_rowDifference` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_rowDifference.{u_1} {K : Type u_1} [CommRing K] (p R S : ℕ) (B : ℕ → ℕ → Fin R × Fin S → K)
  (h : Fin R × Fin S → ℕ) (hp : 0 < p) (hr : ∀ (i : Fin R × Fin S), p * h i ≤ ↑i.1)
  (hs : ∀ (i : Fin R × Fin S), ↑i.2 + h i < S) :
  (Matrix.of fun i j => MissingLinnik.rowDifference p (fun r s => B r s j) (h i) ↑i.1 ↑i.2).det =
    (Matrix.of fun i j => B (↑i.1) (↑i.2) j).det
```

- `MissingLinnik.map_monomialJet` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.map_monomialJet.{u_1, u_2} {K : Type u_1} {L : Type u_2} [CommRing K] [CommRing L] (f : K →+* L) (z w : K)
  (j r s : ℕ) : f (MissingLinnik.monomialJet z w j r s) = MissingLinnik.monomialJet (f z) (f w) j r s
```

- `MissingLinnik.rowDifference_monomialJet` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_monomialJet.{u_1} {K : Type u_1} [CommRing K] (p h r s j : ℕ) (z w : K) :
  MissingLinnik.rowDifference p (MissingLinnik.monomialJet z w j) h r s =
    Polynomial.eval z
      ((⇑Polynomial.derivative)^[j]
        (MissingLinnik.rowDifference p (fun r s => Polynomial.X ^ r * Polynomial.C (w ^ s)) h r s))
```

- `MissingLinnik.rowDifference_monomialJet_dvd` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_monomialJet_dvd.{u_1} {K : Type u_1} [CommRing K] (p h r s j : ℕ) (z w : K) (hr : p * h ≤ r)
  (hf : ↑p ∣ z ^ p - w) : ↑p ^ h ∣ MissingLinnik.rowDifference p (MissingLinnik.monomialJet z w j) h r s
```

- `MissingLinnik.prime_power_dvd_jet_determinant` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.prime_power_dvd_jet_determinant.{u_1} {K : Type u_1} [CommRing K] (p R S : ℕ) (z w : Fin R × Fin S → K)
  (j h : Fin R × Fin S → ℕ) (hp : 0 < p) (hr : ∀ (i : Fin R × Fin S), p * h i ≤ ↑i.1)
  (hs : ∀ (i : Fin R × Fin S), ↑i.2 + h i < S) (hf : ∀ (c : Fin R × Fin S), ↑p ∣ z c ^ p - w c) :
  ↑p ^ ∑ i, h i ∣ (Matrix.of fun i c => MissingLinnik.monomialJet (z c) (w c) (j c) ↑i.1 ↑i.2).det
```

- `MissingLinnik.integer_dvd_quadratic_iff` · line 741 · verified · axioms `propext`

```lean
MissingLinnik.integer_dvd_quadratic_iff {d : ℤ} (p : ℕ) (x : ℤ√d) : ↑p ∣ x ↔ ↑p ∣ x.re ∧ ↑p ∣ x.im
```

- `MissingLinnik.quadraticReduction_eq_zero_iff` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.quadraticReduction_eq_zero_iff (p : ℕ) (d : ℤ) (x : ℤ√d) :
  (MissingLinnik.quadraticReduction p d) x = 0 ↔ ↑p ∣ x
```

- `MissingLinnik.quadraticReduction_star` · line 758 · verified · axioms `Quot.sound`, `propext`

```lean
MissingLinnik.quadraticReduction_star (p : ℕ) (d : ℤ) (x : ℤ√d) :
  (MissingLinnik.quadraticReduction p d) (star x) = star ((MissingLinnik.quadraticReduction p d) x)
```

2,914 more declarations are in [`BeforeComposite.lean`](lean/BeforeComposite.lean).

### [`Below.lean`](lean/Below.lean)

**verified (not standalone, imports `Sharp.lean`).**

- `Shift32.fast_below_of_short` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fast_below_of_short {A B Y l b M : ℕ} (hr : Regime l B) (hba : B ≤ A) (hma : M ≤ A)
  (hm : ∀ i ≥ 1, ∀ (b' : ℕ), Nat.Prime b' → b' ≤ b → b' ∣ OMA.S_oeis_a257315.a i → OMA.S_oeis_a257315.a i ≤ M)
  (hs : ∀ q > A, q ≤ Y → Nat.Prime q → Odd q → ShortAt b q) : FastBelow (A ^ l) Y
```

- `Shift32.FastBelow.localize` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastBelow.localize {A B Y l i p : ℕ} {H : ℝ} (hf : FastBelow (A ^ l) Y) (hr : Regime l B) (hba : B ≤ A)
  (hb : lg A ≤ H) (hh : ↑l * H ≤ lg Y) (hy : 0 < Y) (hi : 2 ≤ i) (hp : Nat.Prime p) (hd : p ∣ a i) (hl : lg p ≤ H) :
  FastAt (A ^ l) i
```

- `Shift32.FastBelow.restrict` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastBelow.restrict {A B Y l : ℕ} {H : ℝ} (hf : FastBelow (A ^ l) Y) (hr : Regime l B) (hba : B ≤ A)
  (hb : lg A ≤ H) (hh : ↑l * H ≤ lg Y) (hy : 0 < Y) : FastRange (A ^ l) H
```

- `Shift32.FastRange.at_low` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastRange.at_low {B i : ℕ} {H : ℝ} (hf : FastRange B H) (hi : 3 ≤ i) (hx : ¬Mark H i) : FastPair B i
```

- `Shift32.FastRange.at_largest` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastRange.at_largest {B i p : ℕ} {H : ℝ} (hf : FastRange B H) (hi : 3 ≤ i) (hp : LargestAt p i)
  (hl : lg p ≤ H) : FastPair B i
```

### [`Block.lean`](lean/Block.lean)

**verified (not standalone, imports `Chain.lean`).**

- `Shift32.cut_block` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cut_block (h : ¬Perm) (B : ℕ) :
  ∃ C, ∀ X ≥ C, ∃ n Q, Regular B n ∧ Q 0 ≤ X ∧ (∀ (i : ℕ), Shared (Q i) (n + i)) ∧ ∀ (i : ℕ), X < Q (i + 1)
```

- `Shift32.same_shared` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.same_shared {B X W k n r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W) (hx : W ≤ X) (hr : X < r) (hrb : r ≤ X * W ^ k)
  (hreg : Regular B n) (h : Shared r n) (h' : Shared r (n + 1)) :
  ∃ c, a (n + 1) = r * c ∧ (c = 1 ∨ Nat.Prime c ∧ X < c * W)
```

- `Shift32.block_step` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.block_step {B X W k n i q r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W) (hx : W ^ (2 * k + 1) ≤ X) (hi : i < k)
  (hq : q ≤ X * W ^ i) (hr : X < r) (hreg : Regular B n) (h : Shared q n) (h' : Shared r (n + 1)) :
  r ≤ X * W ^ (i + 1) ∧ X < q * W ∧ ∃ c, a (n + 1) = q * c ∧ (c = 1 ∨ Nat.Prime c ∧ X < c * W)
```

- `Shift32.consecutive` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.consecutive (h : ¬Perm) (B : ℕ) :
  ∃ C,
    ∀ X ≥ C,
      ∀ W ≥ 1,
        ∀ (k : ℕ), W ^ (2 * k + 1) ≤ X → Test B X W k → ∃ n ≥ 2, ∀ i < k, Thin X W (OMA.S_oeis_a257315.a (n + i + 1))
```

### [`BranchCost.lean`](lean/unverified/BranchCost.lean)

**unverified (not standalone, imports `GainGap.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GainGap'

- `branch_le` · line 18 · unverified · axioms unavailable

```lean
lemma branch_le (hl : 2 ≤ l) (K : ℕ) : l ≤ branchPower l K
```

- `branch_loss` · line 26 · unverified · axioms unavailable

```lean
lemma branch_loss (hi : 3 ≤ i) (hc : ¬(a i).Prime) (hy : a (i+1) ≤ c^l)
    (hx : c^(branchPower l K) ≤ a i) : 2*K*lg l ≤ loss i
```

- `root_by_success` · line 34 · unverified · axioms unavailable

```lean
lemma root_by_success (hr : Regime l B) (hi : 2 ≤ i) (hp : p.Prime)
    (hd : p ∣ a i) (hg : B^(branchPower l K) < p)
    (hc : 2 ≤ c) (hpr : (p*c-32).Prime) (hs : c^(branchPower l K) ≤ p)
    (hle : p*c ≤ a (i+1)) (hn : i+1 < N) :
    RootPayment l K N p
```

- `root_by_gain` · line 73 · unverified · axioms unavailable

```lean
lemma root_by_gain (hr : Regime l B) (hi : 3 ≤ i) (hn : i+1 < N)
    (hg : B^(branchPower l K) < joint i) (hgain : 0 < gain i)
    (hnd : ¬Desert (branchPower l K) (joint i)) :
    RootPayment l K N (joint i)
```

- `root_by_drop` · line 111 · unverified · axioms unavailable

```lean
lemma root_by_drop (hr : Regime l B) (h : JChange i)
    (hb : B ≤ joint (i+1)) (hn : i+1 < N)
    (hgt : joint (i+1)^(branchPower l K) < joint i) :
    RootPayment l K N (joint (i+1))
```

### [`BranchSum.lean`](lean/unverified/BranchSum.lean)

**unverified (not standalone, imports `BranchCost.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BranchCost'

- `RootPayment.fiber` · line 17 · unverified · axioms unavailable

```lean
lemma RootPayment.fiber (hk : 3 ≤ k)
    (hh : ∀ p ∈ S, p.Prime ∧ ((p ∣ a k ∧ a k < p^2) ∨ joint k = p)) :
    S.card ≤ 2
```

- `sum_payments` · line 36 · unverified · axioms unavailable

```lean
lemma sum_payments (h : ∀ p ∈ S, RootPayment l K N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    ∑ p ∈ S, w p ≤ ∑ k ∈ Finset.range N, loss k
```

- `sum_roots` · line 65 · unverified · axioms unavailable

```lean
lemma sum_roots (h : ∀ p ∈ S, p ≤ M ∨ RootPayment l K N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    ∑ p ∈ S, w p ≤ (M+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k
```

- `gains_for_joint` · line 81 · unverified · axioms unavailable

```lean
lemma gains_for_joint (hp : p.Prime) (hpY : p ≤ Y)
    (hs : ∀ i ∈ S, 3 ≤ i ∧ joint i = p ∧ 0 < gain i ∧ a (i+1) ≤ Y) :
    ∑ i ∈ S, gain i ≤ height Y - height p
```

- `sum_joint_image` · line 108 · unverified · axioms unavailable

```lean
lemma sum_joint_image (hr : Regime l B)
    (hs : ∀ i ∈ S, 3 ≤ i ∧ B ≤ joint i ∧ 0 < gain i) :
    ∑ i ∈ S, gain i ≤ ∑ _p ∈ S.image joint, lg l
```

### [`BranchWalk.lean`](lean/unverified/BranchWalk.lean)

**unverified (not standalone, imports `BranchSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BranchSum'

- `BranchSetup.bounds` · line 33 · unverified · axioms unavailable

```lean
lemma BranchSetup.bounds (h : BranchSetup l B K b D X) :
    B ≤ X ∧ X ≤ X^l ∧ X^l ≤ (X^l)^l
```

- `BranchSetup.stop` · line 43 · unverified · axioms unavailable

```lean
lemma BranchSetup.stop (_h : BranchSetup l B K b D X) (hi : 2 ≤ i)
    (hg : X^l < joint i) (hp : joint i ≤ (X^l)^l ∨ RootPayment l K N (joint i)) :
    Anchored l K b X N (joint i)
```

- `Anchored.extend` · line 48 · unverified · axioms unavailable

```lean
lemma Anchored.extend (h : Anchored l K b X N p) (he : BranchEdge l K b X p r) :
    Anchored l K b X N r
```

- `BranchSetup.back` · line 53 · unverified · axioms unavailable

```lean
lemma BranchSetup.back (h : BranchSetup l B K b D X)
    (hi : 2 ≤ i) (hn : i < N) (hg : X^l < joint i)
    (hd : Desert (branchPower l K) (joint i)) :
    Anchored l K b X N (joint i)
```

- `BranchSetup.anchor` · line 94 · unverified · axioms unavailable

```lean
lemma BranchSetup.anchor (h : BranchSetup l B K b D X)
    (hi : 3 ≤ i) (hn : i+1 < N) (hg : X^l < joint i)
    (hgain : 0 < gain i) : Anchored l K b X N (joint i)
```

- `BranchBound.sum` · line 105 · unverified · axioms unavailable

```lean
lemma BranchBound.sum (h : BranchBound l K b X)
    (hs : ∀ r ∈ S, Anchored l K b X N r) :
    (∑ _r ∈ S, lg l) ≤ ((X^l)^l+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k
```

- `BranchSetup.impossible` · line 129 · unverified · axioms unavailable

```lean
lemma BranchSetup.impossible (h : BranchSetup l B K b D X) (hnp : ¬Perm)
    (hbound : BranchBound l K b X) : False
```

- `branch_test` · line 176 · unverified · axioms unavailable

```lean
theorem branch_test (hnp : ¬Perm) (hr : Regime l B) : BranchTest l
```

### [`Bridges.lean`](lean/Bridges.lean)

**verified (not standalone, imports `Span.lean`).**

- `Shift32.no_dip_bound` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.no_dip_bound {l m e w : ℕ} (h : ∀ (C : ℕ), ¬BoundedDips l C) (hb : PartnerBands l e m w) : DensePartners e m w
```

- `Shift32.low_or_overshoot` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.low_or_overshoot {B V X l m e : ℕ} (hr : Regime l B) (hx : B ≤ X) (hc : ClearBand e X V) (hb : ¬LowBand m X V) :
  ∃ p > X, Nat.Prime p ∧ ∃ Y, p ^ (2 * m + 1) < Y ^ m ∧ Y ≤ p ^ l ∧ p ∣ Y ∧ Nat.Prime (Y - 32) ∧ (dirty e p Y).card = 0
```

- `Shift32.paths_of_bounded` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.paths_of_bounded {B l m e C w : ℕ} (hn : ¬Perm) (hr : Regime l B) (hc : BoundedDips l C) (hw : 2 * l < w)
  (he : spanExp l w (l * C + 1) * (l * l) ≤ e) (hm : 8 * l ≤ m) : CleanOvershoot l e m ∨ CrossingPaths l e m w
```

- `Shift32.bridge_alternatives` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.bridge_alternatives (hn : ¬Perm) : ∃ l ≥ 2, HasBridges l ∨ HasDenseBands l
```

- `Shift32.perm_of_no_bridges_or_density` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_no_bridges_or_density (h : ∀ l ≥ 2, ¬HasBridges l ∧ ¬HasDenseBands l) : Perm
```

### [`Capped.lean`](lean/Capped.lean)

**verified (not standalone, imports `FactorWords.lean`).**

- `Shift32.capped_bounds` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.capped_bounds {i : ℕ} (hi : 3 ≤ i) : a i ≤ capped i ∧ capped i ≤ a i ^ 2
```

- `Shift32.capped_pos` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.capped_pos {i : ℕ} (hi : 3 ≤ i) : 0 < capped i
```

- `Shift32.capped_eq` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.capped_eq {i : ℕ} (h : ¬Nat.Prime (a i)) : capped i = a i
```

- `Shift32.CapUp.sizes` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.sizes {i : ℕ} {H : ℝ} (h : CapUp H i) : lg (a i) ≤ H ∧ H < lg (a (i + 1)) ∧ ¬Nat.Prime (a (i + 1))
```

- `Shift32.CapDown.end_low` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapDown.end_low {i : ℕ} {H : ℝ} (h : CapDown H i) : lg (a (i + 1)) ≤ H
```

- `Shift32.cap_tail` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cap_tail (hn : ¬Perm) (H : ℝ) : ∃ N ≥ 4, ∀ i ≥ N, H < lg (capped i)
```

- `Shift32.cap_finite` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cap_finite (hn : ¬Perm) (H : ℝ) : {i | CapDown H i}.Finite
```

- `Shift32.cap_tally` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cap_tally {N : ℕ} {H : ℝ} (hh : lg (capped 4) ≤ H) (hN : 4 ≤ N) :
  (Finset.filter (CapUp H) (Finset.range N)).card =
    (Finset.filter (CapDown H) (Finset.range N)).card + if H < lg (capped N) then 1 else 0
```

- `Shift32.cap_up_set` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cap_up_set {H : ℝ} (hn : ¬Perm) (hh : lg (capped 4) ≤ H) : ∃ S, S.card = capCount H + 1 ∧ ∀ i ∈ S, CapUp H i
```

- `Shift32.cap_uniform` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cap_uniform {B l : ℕ} {H J : ℝ} (hn : ¬Perm) (hr : Regime l B) (hB : lg B ≤ H) (hle : J ≤ H) :
  capCount J ≤ ⌊Real.exp H⌋₊ ^ l
```

- `Shift32.cap_peak` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cap_peak {B l : ℕ} {H : ℝ} (hn : ¬Perm) (hr : Regime l B) (hB : lg B ≤ H) :
  ∃ J ≤ H, ∀ R ≤ H, capCount R ≤ capCount J
```

### [`CellCost.lean`](lean/unverified/CellCost.lean)

**unverified (not standalone, imports `DenseCut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'DenseCut'

- `cutCost_mono` · line 15 · unverified · axioms unavailable

```lean
lemma cutCost_mono (h1 : X ≤ V) (h2 : W ≤ Y) :
    cutCost F A R₁ E V W ≤ cutCost F A R₁ E X Y
```

- `cutCost_split` · line 23 · unverified · axioms unavailable

```lean
lemma cutCost_split (h1 : X ≤ V) (h2 : V ≤ Y) :
    cutCost F A R₁ E X Y = cutCost F A R₁ E X V + cutCost F A R₁ E V Y
```

- `cutCost_bound` · line 37 · unverified · axioms unavailable

```lean
lemma cutCost_bound (w : Ramp joint F C) (ha : C ≤ A) (hx : A ≤ X)
    (hn : R₁^4 ≤ A^5) (hk : Nat.card (Falls joint F A) = K) (Y : ℕ) :
    cutCost F A R₁ (badPrimes F A X Y R₁) X Y ≤ 4*K
```

- `SweepBand.cost` · line 51 · unverified · axioms unavailable

```lean
lemma SweepBand.cost (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (hk : Nat.card (Falls joint F A) = K) :
    cutCost F A R₁ (badPrimes F A X Y R₁) X Y ≤ 3*K
```

- `cutCost_lower` · line 68 · unverified · axioms unavailable

```lean
lemma cutCost_lower (o : Outer H₁ J₁ b)
    (h : ∀ j < n, K ≤ d*cutCost F A R₁ E (J₁^[j] X) (J₁^[j+1] X)) :
    n*K ≤ d*cutCost F A R₁ E X (J₁^[n] X)
```

- `SweepBand.light` · line 82 · unverified · axioms unavailable

```lean
lemma SweepBand.light (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (hk : Nat.card (Falls joint F A) = K)
    (o : Outer H₁ J₁ b) (hw : J₁^[cells d] X ≤ Y) :
    ∃ L ≥ X, J₁ L ≤ Y ∧ 4*(d+1)*cutCost F A R₁ (badPrimes F A X Y R₁) L (J₁ L) < K
```

- `SweepBand.all_cuts` · line 104 · unverified · axioms unavailable

```lean
lemma SweepBand.all_cuts (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hx : B ≤ X)
    (hu : H₁ X ≤ U) (hv : B ≤ V) (hvu : H₁ V ≤ U) (hy : H₁ U ≤ Y)
    (hb : 4*(d+1)*cutCost F A R₁ (badPrimes F A X Y R₁) V (H₁ U) < K) :
    CutResult A R₁ V U (H₁ U) K d
```

### [`CellPack.lean`](lean/unverified/CellPack.lean)

**unverified (not standalone, imports `Line.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Line'

- `CutWalk.branch` · line 23 · unverified · axioms unavailable

```lean
lemma CutWalk.branch (h : CutWalk X Y U t u) (hs : SafeSweep E U t u) :
    ∃ i, t < i ∧ i < u ∧
      (CleanTurn E U i ∨ ∃ j k, k < u ∧ Hook E U i j k)
```

- `Walks.sub` · line 42 · unverified · axioms unavailable

```lean
lemma Walks.sub (h : Walks X Y U S t₁ t₂) (ht : T₁ ⊆ S) :
    Walks X Y U T₁ t₁ t₂
```

- `Walks.divide` · line 54 · unverified · axioms unavailable

```lean
lemma Walks.divide (h : Walks X Y U S t₁ t₂) (hs : K ≤ S.card) (he : 2*E.card < K) :
    (∃ T₁ f, K < 4*T₁.card ∧ Turns X Y U E T₁ t₁ t₂ f) ∨
    (∃ T₁ f g Q, K < 4*T₁.card ∧ Hooks X Y U E T₁ t₁ t₂ f g Q)
```

- `SweepBand.walks` · line 76 · unverified · axioms unavailable

```lean
lemma SweepBand.walks (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hx : B ≤ X) (hu : H₁ X ≤ U) (hy : H₁ U ≤ Y) :
    ∃ S t₁ t₂, K ≤ S.card ∧ Walks X Y U S t₁ t₂
```

- `Hooks.sub` · line 85 · unverified · axioms unavailable

```lean
lemma Hooks.sub (h : Hooks X Y U E S t₁ t₂ f g Q) (ht : T₁ ⊆ S) :
    Hooks X Y U E T₁ t₁ t₂ f g Q
```

- `Hooks.chronology` · line 89 · unverified · axioms unavailable

```lean
lemma Hooks.chronology (h : Hooks X Y U E S t₁ t₂ f g Q)
    (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) : Q i < f j
```

- `Hooks.limits` · line 93 · unverified · axioms unavailable

```lean
lemma Hooks.limits (h : Hooks X Y U E S t₁ t₂ f g Q) (hi : i ∈ S) :
    t₁ i < f i ∧ f i < g i ∧ g i < Q i ∧ Q i < t₂ i
```

- `CutWalk.next` · line 97 · unverified · axioms unavailable

```lean
lemma CutWalk.next (h : CutWalk X Y U t u) (hi : t < i) (hi' : i < u)
    (hup : UpCut U i) :
    ∃ j, i < j ∧ j < u ∧ joint j = joint (i+1) ∧ joint j ≠ joint (j+1)
```

### [`Chain.lean`](lean/Chain.lean)

**verified (not standalone, imports `Multi.lean`).**

- `Shift32.test_value` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.test_value {B X W k i q r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W) (hx : W ^ (2 * k + 1) ≤ X) (hi : i < k)
  (hq : q ≤ X * W ^ i) (hr : X < r) {p : ℕ} (hqp : Nat.Prime q) (ho : Odd q) (hd : q * r ∣ p + 32)
  (hc : ClearTo B q (p + 32)) (hall : ∀ (d : ℕ), Nat.Prime d → d ∣ p + 32 → Odd d ∧ ClearTo B d r) :
  r ≤ X * W ^ (i + 1) ∧ p + 32 = q * r
```

- `Shift32.test_step` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.test_step {B X W k i q r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W) (hx : W ^ (2 * k + 1) ≤ X) (hi : i < k)
  (hq : q ≤ X * W ^ i) (hr : X < r) (hl : Link B q r) :
  r ≤ X * W ^ (i + 1) ∧ Nat.Prime (q * r - 32) ∧ ClearTo B q (q * r)
```

- `Shift32.scale_alternative` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.scale_alternative (h : ¬Perm) (B : ℕ) :
  ∃ C, ∀ X ≥ C, ∀ W ≥ 1, ∀ (k : ℕ), W ^ (2 * k + 1) ≤ X → Test B X W k → Chain B X W k
```

- `Shift32.perm_of_no_chain` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_no_chain {B : ℕ}
  (hc : ∀ (C : ℕ), ∃ X ≥ C, ∃ W ≥ 1, ∃ k, W ^ (2 * k + 1) ≤ X ∧ Test B X W k ∧ ¬Chain B X W k) : Perm
```

### [`ChargeLinks.lean`](lean/ChargeLinks.lean)

**verified (not standalone, imports `ReadySample.lean`).**

- `Shift32.pair_reached` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.pair_reached {i p : ℕ} (hi : 2 ≤ i) (hp : Shared p i) : ∃ j ≥ 2, p ∣ a j ∧ topPair i = a (j + 1)
```

- `Shift32.pair_upper` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.pair_upper {B l i p : ℕ} (hr : Regime l B) (hb : B ≤ p) (hp : Shared p i) : topPair i ≤ p ^ l
```

- `Shift32.pair_cost` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.pair_cost {B X l i m p : ℕ} (hr : Regime l B) (hx : B ≤ X) (hp : Shared p i) (hbig : X ^ l ^ 3 < p)
  (hm : m ∈ smallSet X p (topPair i)) : Blemish (X ^ l) ((X ^ l) ^ l) l (m, p)
```

- `Shift32.pair_budget` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.pair_budget {B W X l d : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hno : ¬Overloaded l X W d)
  (S : Finset ℕ) (hS : ∀ i ∈ S, JHigh (X ^ l ^ 3) i ∧ joint i ≤ X ^ W ∧ ¬ClearTo X (joint i) (topPair i)) :
  S.card ≤ d * (l * jCount (X ^ l))
```

### [`Charged.lean`](lean/Charged.lean)

**verified (not standalone, imports `Through.lean`).**

- `Shift32.blemish_count` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.blemish_count {U V l : ℕ} (S : Finset (ℕ × ℕ)) (h : ∀ x ∈ S, Blemish U V l x) :
  S.card ≤ l * Nat.card (Returns U V)
```

- `Shift32.last_blemish` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.last_blemish {A U V W q l i : ℕ} (sc : Scale A U V W) (hw : W < q) (h : Shared q i) (hle : a (i + 1) ≤ q ^ l)
  (hno : ¬ClearTo A q (a (i + 1))) : ∃ m, Blemish U V l (m, q) ∧ m ≤ a (i + 1) ∧ CleanAfter A q m (a (i + 1))
```

- `Shift32.common_gap` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.common_gap {A l k e : ℕ} (sc : Scale A (A ^ l) ((A ^ l) ^ l) (A ^ l ^ 3))
  (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l)) (hn : ∀ (q : ℕ), A ^ l ^ 3 < q → q ≤ A ^ e → ¬HighTest A l q)
  (S : Finset ℕ) (hs : k * l * retCount l A < S.card) (hp : ∀ i ∈ S, JointBand A l e i) : ∃ q m, CommonGap A l e k q m
```

- `Shift32.extract_run` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.extract_run {A q l k m e b : ℕ} (hl : 1 ≤ l) (ha : 35 ≤ A) (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l))
  (hm : ∀ i ≥ 1, ∀ (s : ℕ), Nat.Prime s → s ≤ b → s ∣ OMA.S_oeis_a257315.a i → OMA.S_oeis_a257315.a i ≤ A)
  (h : CommonGap A l e (k + 2) q m) : A ^ l ^ 3 < q ∧ q ≤ A ^ e ∧ CleanRun A b l k q
```

- `Shift32.runs_of_missing` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.runs_of_missing {B l : ℕ} (h : ¬Perm) (hl : 1 ≤ l) (hc : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l))
  (hno : ∀ e > 0, ¬SquareOften l e) : UnlimitedRuns l
```

- `Shift32.runs_or_square` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.runs_or_square (h : ¬Perm) : ∃ l ≥ 1, (∃ e > 0, SquareOften l e) ∨ PrimeStars l ∧ UnlimitedRuns l
```

### [`Cheap.lean`](lean/Cheap.lean)

**verified (not standalone, imports `Prior.lean`).**

- `Shift32.energy_exponent` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.energy_exponent {l : ℕ} (hl : 2 ≤ l) : l < l * 2 * l ^ 2
```

- `Shift32.unclean_loss` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.unclean_loss {B l i p : ℕ} (hl : 2 ≤ l) (hB : 35 ≤ B) (hc : ∀ x ≥ B, x ≤ x ^ l ∧ Control x (x ^ l))
  (hp : Nat.Prime p) (hbp : B ^ (l * 2 * l ^ 2) ≤ p) (hs : ¬Clean (l * 2 * l ^ 2) p (a (i + 1))) (hi : 3 ≤ i)
  (hd : p ∣ a i) (hy : a (i + 1) < p ^ 2) : ∃ k ≤ i + 1, p ∣ a k ∧ 0 < a k ∧ a k < p ^ 2 ∧ 2 * Real.log ↑l ≤ loss k
```

- `Shift32.split_prime_gain` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.split_prime_gain {i : ℕ} (hi : 3 ≤ i) (hg : 0 < gain i) (hp : Nat.Prime (a i)) (hy : a (i + 1) < a i ^ 2) :
  ∃ d c,
    2 ≤ d ∧
      d < c ∧
        c < a i ∧
          a (i - 1) = a i * d ∧
            a (i + 1) = a i * c ∧
              Nat.Prime (a i * d - 32) ∧ Nat.Prime (a i * c - 32) ∧ gain i = height (a i * c) - height (a i * d)
```

- `Shift32.paid_prime_gain` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.paid_prime_gain {B l i : ℕ} (hl : 2 ≤ l) (hB : 35 ≤ B) (hc : ∀ x ≥ B, x ≤ x ^ l ∧ Control x (x ^ l))
  (hi : 3 ≤ i) (hg : 0 < gain i) (hp : Nat.Prime (a i)) (hy : a (i + 1) < a i ^ 2) (hbp : B ^ (l * 2 * l ^ 2) < a i)
  (hn : ¬CheapStep l (a i)) : Paid i
```

- `Shift32.total_prime_gains` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.total_prime_gains {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range N)
  (hh : ∀ i ∈ S, 3 ≤ i ∧ Nat.Prime (OMA.S_oeis_a257315.a i) ∧ Paid i) :
  2 * ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N + 1), loss i
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.primeSeven`

No named theorems or lemmas found.

### [`Chrono.lean`](lean/unverified/Chrono.lean)

**unverified (not standalone, imports `Tagged.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tagged'

- `Regime.follow` · line 21 · unverified · axioms unavailable

```lean
lemma Regime.follow (hr : Regime l B) (hb : B ≤ X) (hi : 2 ≤ i) (hle : joint i ≤ X) :
    joint (i+1) ≤ X^l
```

- `Sweep.chrono` · line 28 · unverified · axioms unavailable

```lean
lemma Sweep.chrono (h : Sweep X (X^(l^(N+1))) t u)
    (hr : Regime l B) (hx : B ≤ X) :
    ∃ f, ChronoPath X (X^(l^(N+1))) t u N f
```

- `ChronoPath.vertex` · line 84 · unverified · axioms unavailable

```lean
lemma ChronoPath.vertex (h : ChronoPath X Y t u N f) (hi : i ≤ N) :
    X < joint (f i) ∧ joint (f i) ≤ Y
```

- `timed_blocks` · line 90 · unverified · axioms unavailable

```lean
lemma timed_blocks (h : ∀ i ∈ S, ChronoPath X Y (t₁ i) (t₂ i) (L*n) (P₁ i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j)
    (hI : I ⊆ S ×ˢ Finset.range L) :
    Timed X Y n I (chunk P₁ n)
```

### [`CleanTurns.lean`](lean/unverified/CleanTurns.lean)

**unverified (not standalone, imports `CellPack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CellPack'

- `pure_by_usage` · line 15 · unverified · axioms unavailable

```lean
lemma pure_by_usage (h : AllUsedPure A R₁ p) (hi : Shared p i)
    (hr : r.Prime) (hne : p ≠ r) (he : a (i+1) = p*r)
    (hp : A < p) (hb : p ≤ R₁) (hu : A < r) (hv : r ≤ R₁) :
    PureEdge A R₁ p r
```

- `SweepBand.clean_change` · line 28 · unverified · axioms unavailable

```lean
lemma SweepBand.clean_change (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (s : CutWalk X Y U t u) (hi : t < i) (hi' : i < u)
    (hne : joint i ≠ joint (i+1)) (hc : joint i ∉ badPrimes F A X Y R₁) :
    PureEdge A R₁ (joint i) (joint (i+1))
```

- `Turns.project` · line 64 · unverified · axioms unavailable

```lean
lemma Turns.project (h : Turns X Y U (badPrimes F A X Y R₁) S t₁ t₂ f)
    (hb : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hv : B ≤ V) (hv' : H₁ V ≤ U)
    (hc : K < 4*S.card) : DirectSet A R₁ V U (H₁ U) K
```

### [`ClearBand.lean`](lean/ClearBand.lean)

**verified (not standalone, imports `Cover.lean`).**

- `Shift32.spanExp_step` · line 14 · verified · axioms `propext`

```lean
Shift32.spanExp_step (A l w n : ℕ) : A ^ spanExp l w (n + 1) = (A ^ spanExp l w n) ^ w
```

- `Shift32.spoiled_bands` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.spoiled_bands {A l e w : ℕ} (_hl : 2 ≤ l) (hw : 1 ≤ w) (ha : 1 ≤ A) (h : ∀ X ≥ A ^ l, ¬ClearBand e X (X ^ w))
  (n : ℕ) :
  ∃ S,
    n ≤ S.card ∧
      Set.InjOn joint ↑S ∧
        ∀ i ∈ S,
          2 ≤ i ∧
            A ^ l < joint i ∧ joint i ≤ A ^ spanExp l w n ∧ (dirty e (joint i) (OMA.S_oeis_a257315.a (i + 1))).card ≠ 0
```

- `Shift32.spoiled_bound` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.spoiled_bound {A B l e E : ℕ} (hn : ¬Perm) (hr : Regime l B) (ha : B ^ (l * l) ≤ A) (he : E * (l * l) ≤ e)
  (S : Finset ℕ) (hi : Set.InjOn joint ↑S)
  (hh :
    ∀ i ∈ S, 2 ≤ i ∧ A ^ l < joint i ∧ joint i ≤ A ^ E ∧ (dirty e (joint i) (OMA.S_oeis_a257315.a (i + 1))).card ≠ 0) :
  S.card ≤ l * downCount l A
```

- `Shift32.clear_band_exists` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.clear_band_exists {B l e C w : ℕ} (hn : ¬Perm) (hr : Regime l B) (hw : 1 ≤ w) (hc : BoundedDips l C)
  (he : spanExp l w (l * C + 1) * (l * l) ≤ e) (D : ℕ) : ∃ X ≥ D, ClearBand e X (X ^ w)
```

### [`ClearChanges.lean`](lean/ClearChanges.lean)

**verified (not standalone, imports `ChargeLinks.lean`).**

- `Shift32.Ready.bound` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Ready.bound {B X l i j m n : ℕ} {hnp : ¬Perm} (h : Ready hnp (X ^ l ^ 3) n i) (hr : Regime l B) (hx : B ≤ X)
  (hi : joint i ≤ X ^ l ^ m) (hj : j < n) :
  joint (advance hnp j i) ≤ X ^ l ^ (m + n) ∧ topPair (advance hnp j i) ≤ X ^ l ^ (m + n)
```

- `Shift32.ready_clean` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ready_clean {B X l m n d : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hn : 1 ≤ n)
  (hno : ¬Overloaded l X (l ^ (m + n)) d) (T : Finset ℕ) (hT : ∀ i ∈ T, joint i ≤ X ^ l ^ m ∧ Ready hnp (X ^ l ^ 3) n i)
  (ht : n * (d * (l * jCount (X ^ l))) < T.card) : ∃ i ∈ T, ∀ j < n, OpenChange X (advance hnp j i)
```

- `Shift32.JMinimum.clear_or_many` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JMinimum.clear_or_many {B X l n d : ℕ} (h : JMinimum l X) (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
  (hj : joint 2 ≤ X) (hn : 1 ≤ n) (hd : 1 ≤ d) :
  Overloaded l X (stringWidth l n d) d ∨
    ∃ i,
      joint i ≤ X ^ l ^ startLevel l n d ∧
        Ready hnp (X ^ l ^ 3) n i ∧ joint i < joint (i + 1) ∧ ∀ j < n, OpenChange X (advance hnp j i)
```

### [`ClearHigh.lean`](lean/ClearHigh.lean)

**verified (not standalone, imports `WideBand.lean`).**

- `Shift32.HighWitness.used_value` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighWitness.used_value {Y l n p z : ℕ} (h : HighWitness l n p Y) (hz : Nat.Prime z) (hd : p ∣ z + 32)
  (hle : z + 32 ≤ Y) : ∃ k ≥ 1, a k = z + 32
```

- `Shift32.HighWitness.interval_dip` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighWitness.interval_dip {A B W Y l n p : ℕ} (hy : HighWitness l n p Y) (hr : Regime l B) (ha : B ^ (2 * l) ≤ A)
  (h3 : a 3 ≤ A) (hap : A < p) (hY : Y ≤ A ^ W) (hno : ¬Unspoiled (2 * l * W) p Y) :
  ∃ k, CapDown (lg A) k ∧ p ≤ a k ∧ a k ≤ Y
```

- `Shift32.disjoint_dips` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.disjoint_dips {A W : ℕ} (hnp : ¬Perm) (hw : 1 ≤ W) (ha : 1 ≤ A) (m : ℕ)
  (h :
    ∀ X ≥ A, X ^ W ≤ A ^ W ^ m → ∃ k, CapDown (lg A) k ∧ X < OMA.S_oeis_a257315.a k ∧ OMA.S_oeis_a257315.a k ≤ X ^ W) :
  m ≤ capCount (lg A)
```

- `Shift32.HighWitness.rare` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighWitness.rare {Y l n e K p : ℕ} (h : HighWitness l n p Y) (hclean : Unspoiled e p Y)
  (hfew : (wideHits n p).card ≤ K) : RareHigh l n e K p Y
```

- `Shift32.LowActivity.rare` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LowActivity.rare {A B l m n K C D : ℕ} (hlow : LowActivity l m K D) (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
  (hn : 4 * m ≤ n) (hn' : 9 * (K + 1) ≤ n) (hcap : ∀ (J : ℝ), capCount J ≤ C) (h0 : D ≤ A) (ht : HighEnough l B (lg A))
  (ha : B ^ (4 * l) ≤ A) (h3 : a 3 ≤ A) :
  ∃ p > A, ∃ Y ≤ A ^ highWidth l ^ (C + 1), RareHigh l n (2 * l * highWidth l ^ (C + 1)) (wideLimit l n K C) p Y
```

- `Shift32.LowActivity.uniform` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LowActivity.uniform {B l m K C D : ℕ} (hlow : LowActivity l m K D) (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
  (hcap : ∀ (J : ℝ), capCount J ≤ C) : UniformRareHigh l
```

### [`Cluster.lean`](lean/Cluster.lean)

**verified (not standalone, imports `Polynomial.lean`).**

- `Shift32.recorded_unique` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.recorded_unique {q r c d : ℕ} (hp : Nat.Prime q) (hd : 0 < d) (hle : d < q) (he : q * c = r * d)
  (hr : Nat.Prime r) : q = r
```

- `Shift32.finite_records` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.finite_records {N U V : ℕ} (hnv : N ≤ V) : Finite (Records N U V)
```

- `Shift32.launch_record` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.launch_record {N U V A q : ℕ} (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V) (ctrl : Control A U) (han : A ≤ N)
  (hq : V < q) (hla : Launches N q) (hh : Hit A q) : Recorded A U V q
```

- `Shift32.Companions.qlarge` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.qlarge {N W q r : ℕ} (self : Companions N W q r) : N < q
```

- `Shift32.Companions.rlarge` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.rlarge {N W q r : ℕ} (self : Companions N W q r) : N < r
```

- `Shift32.Companions.prime` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.prime {N W q r : ℕ} (self : Companions N W q r) : Nat.Prime q
```

- `Shift32.Companions.prime'` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.prime' {N W q r : ℕ} (self : Companions N W q r) : Nat.Prime r
```

- `Shift32.Companions.odd` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.odd {N W q r : ℕ} (self : Companions N W q r) : Odd q
```

- `Shift32.Companions.odd'` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.odd' {N W q r : ℕ} (self : Companions N W q r) : Odd r
```

- `Shift32.Companions.ne` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.ne {N W q r : ℕ} (self : Companions N W q r) : q ≠ r
```

- `Shift32.Companions.joined` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.joined {N W q r : ℕ} (self : Companions N W q r) : ∃ p, Nat.Prime p ∧ q * r ∣ p + 32 ∧ p + 32 ≤ W
```

- `Shift32.Companions.start` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.start {N W q r : ℕ} (self : Companions N W q r) : Launches N q
```

- `Shift32.Companions.start'` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.start' {N W q r : ℕ} (self : Companions N W q r) : Launches N r
```

- `Shift32.Companions.hook` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.hook {N W q r : ℕ} (self : Companions N W q r) :
  ∃ x, Shared r x ∧ q ∣ a (x + 1) ∧ q ∣ a (x + 2) ∧ a (x + 1) ≤ W ∧ a (x + 2) ≤ W ∧ ¬Small N (a (x + 1))
```

- `Shift32.before_high_pair` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.before_high_pair {V W j t : ℕ} (ht : 2 ≤ t) (hat : a t ≤ V) (htj : t < j) (ha : V < a j) (hb : V < a (j + 1))
  (ctrl : Control V W) (hvw : V ≤ W) :
  ∃ i, t ≤ i ∧ i < j ∧ Exit V i ∧ ∀ (u : ℕ), t ≤ u → u ≤ i → OMA.S_oeis_a257315.a u ≤ W
```

- `Shift32.exit_companion` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.exit_companion {N U V W i t : ℕ} (hnu : N ≤ U) (h1 : Control N U) (h2 : Control U V) (h3 : Control V W)
  (ht : 2 ≤ t) (hat : a t ≤ U) (hti : t ≤ i) (hi : Exit V i)
  (hh : ∀ (u : ℕ), t ≤ u → u ≤ i → OMA.S_oeis_a257315.a u ≤ W) : ∃ q r, Shared q i ∧ Companions N W q r
```

- `Shift32.Scale.start` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.start {N U V W : ℕ} (self : Scale N U V W) : 35 ≤ N
```

- `Shift32.Scale.nu` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.nu {N U V W : ℕ} (self : Scale N U V W) : N ≤ U
```

- `Shift32.Scale.uv` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.uv {N U V W : ℕ} (self : Scale N U V W) : U ≤ V
```

- `Shift32.Scale.vw` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.vw {N U V W : ℕ} (self : Scale N U V W) : V ≤ W
```

- `Shift32.Scale.c1` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.c1 {N U V W : ℕ} (self : Scale N U V W) : Control N U
```

- `Shift32.Scale.c2` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.c2 {N U V W : ℕ} (self : Scale N U V W) : Control U V
```

- `Shift32.Scale.c3` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Scale.c3 {N U V W : ℕ} (self : Scale N U V W) : Control V W
```

- `Shift32.choice_before` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.choice_before {N U V W j : ℕ} (h : Scale N U V W) (hj : 2 ≤ j) (ha : V < a j) (hb : V < a (j + 1)) :
  ∃ i q r, Exit V i ∧ Shared q i ∧ Companions N W q r ∧ i < j ∧ ∀ (s : ℕ), i < s → s ≤ j → U < OMA.S_oeis_a257315.a s
```

- `Shift32.choice_centers` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.choice_centers {N U V W : ℕ} (h : Scale N U V W) :
  ∃ f g, Function.Injective f ∧ ∀ (x : Option (Records N U V)), Companions N W (f x) (g x)
```

### [`CombineCost.lean`](lean/CombineCost.lean)

**verified (not standalone, imports `Sources.lean`).**

- `Shift32.billable_bound` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.billable_bound {B l K N : ℕ} (hr : Regime l B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
  (hh : ∀ i ∈ S, Billable i ∧ Sufficient l B K (origin i)) : 2 * ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N + 1), loss i
```

- `Shift32.aggregate_bound` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.aggregate_bound {B l K N : ℕ} (hr : Regime l B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
  (hh : ∀ i ∈ S, 4 ≤ i ∧ Sufficient l B K (origin i)) : ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range (N + 1), loss i
```

- `Shift32.tail_origin` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.tail_origin (hn : ¬Perm) (D : ℕ) : ∃ T ≥ 4, ∀ i ≥ T, D < origin i ∧ D < (OMA.S_oeis_a257315.a i).minFac
```

- `Shift32.find_shortfall` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.find_shortfall {B l : ℕ} (hn : ¬Perm) (hr : Regime l B) (D K : ℕ) :
  ∃ p > D, SquareAccess l p ∧ (Stain (depth l K) p → Loaded l K p)
```

- `Shift32.source_alternatives` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.source_alternatives (hn : ¬Perm) : ∃ l B, Regime l B ∧ ((∃ e ≥ 2, BareAccess l e) ∨ ∀ (K : ℕ), SpikeExcess l K)
```

### [`CommonPattern.lean`](lean/CommonPattern.lean)

**verified (not standalone, imports `ActiveLink.lean`).**

- `Shift32.CommonPattern.prime` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CommonPattern.prime {l m t b p : ℕ} {T : Finset ℕ} (self : CommonPattern l m t b p T) : Nat.Prime p
```

- `Shift32.CommonPattern.gap` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CommonPattern.gap {l m t b p : ℕ} {T : Finset ℕ} (self : CommonPattern l m t b p T) : GapThrough b p t m
```

- `Shift32.CommonPattern.factors` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CommonPattern.factors {l m t b p : ℕ} {T : Finset ℕ} (self : CommonPattern l m t b p T) (c : ℕ) :
  Tested m t p c →
    ∀ (s : ℕ),
      Nat.Prime s →
        s ∣ c →
          p < s ^ (4 * l) ∧
            (2 * (↑t + 2) * lg s ≤ ↑m * lg (p * c) → s ∈ T) ∧
              ∀ (z : ℕ), Nat.Prime z → s ∣ z + 32 → Small b (z + 32) → (p * c) ^ (t + 1) < (z + 32) ^ (2 * (t + 2))
```

- `Shift32.CommonPattern.exceptional` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CommonPattern.exceptional {l m t b p : ℕ} {T : Finset ℕ} (self : CommonPattern l m t b p T) (c : ℕ) :
  Lone l m t p c T → Nat.Prime (p - 32) ∧ ∃ s ∈ T, s ∣ c
```

- `Shift32.CommonPattern.unique` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CommonPattern.unique {l m t b p : ℕ} {T : Finset ℕ} (self : CommonPattern l m t b p T) (c d : ℕ) :
  Lone l m t p c T → Lone l m t p d T → c = d
```

- `Shift32.Retained.to_word` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.to_word {B c l i m t p : ℕ} (h : Retained l m t p) (hr : Regime l B) (hb : B ^ (4 * l) < p)
  (T : Finset ℕ) (ht : ∀ (s : ℕ), LinkFactor l m t p s → s ∈ T) (hc : Tested m t p c) (hi : 4 ≤ i) (he : a i = p * c)
  (hf : EvenFactors m t p c) (hne : a (i + 1) ≠ p) : c ∈ factorWords T (4 * l ^ 2)
```

- `Shift32.Retained.pattern` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Retained.pattern {B l m t p b D : ℕ} (h : Retained l m t p) (hr : Regime l B) (hb : B ^ (4 * l) < p)
  (hs : Sealed b D) (hd : D < p) (h3 : a 3 < p) (T : Finset ℕ) (ht : ∀ (s : ℕ), LinkFactor l m t p s → s ∈ T) :
  CommonPattern l m t b p T
```

- `Shift32.common_activity` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.common_activity {B l m t C : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m) (hf : 2 * m ≤ t + 1)
  (ht : t ≤ l * m) (hcap : ∀ (J : ℝ), capCount J ≤ C) (h : ¬Scattered m t) (hs : Scattered m (t + 1)) :
  CommonGroups l m t
```

- `Shift32.arithmetic_profiles` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.arithmetic_profiles (hnp : ¬Perm) :
  ∃ l ≥ 2, PackedPeaks l ∨ UniformRareHigh l ∨ ∀ m ≥ l, ∃ t, 2 * m ≤ t + 1 ∧ t ≤ l * m ∧ CommonGroups l m t
```

### [`CompositeDrop.lean`](lean/CompositeDrop.lean)

**verified (not standalone, imports `NeighborGrowth.lean`).**

- `Shift32.SquareFault.lt` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SquareFault.lt {c p : ℕ} (hf : SquareFault p c) (hp : Nat.Prime p) : c < p
```

- `Shift32.paid_iff` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.paid_iff {c n p b : ℕ} : c ∈ paidFaults b n p ↔ RegularFault b n p c
```

- `Shift32.Regime.at_divisor` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Regime.at_divisor {B l i v : ℕ} (hr : Regime l B) (hi : 2 ≤ i) (hv : 2 ≤ v) (hd : v ∣ a i) :
  a (i + 1) ≤ max B v ^ l
```

- `Shift32.SquareFault.prime_out` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SquareFault.prime_out {B c l i n p : ℕ} (hf : SquareFault p c) (hr : Regime l B) (hn : l ≤ n)
  (hb : B ^ (2 * l) ≤ p) (hi : 2 ≤ i) (he : a i = p * c) (hu : Nat.Prime (a (i + 1))) (hd : a (i + 1) ∣ c) :
  (a (i + 1) ^ 2) ^ (n + 1) ≤ (p * c) ^ n
```

- `Shift32.RegularFault.drop_cap` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RegularFault.drop_cap {B c l k n p b D : ℕ} (hc : RegularFault b n p c) (hr : Regime l B) (hn : l ≤ n)
  (hb : B ^ (2 * l) ≤ p) (hs : Sealed b D) (hp : Nat.Prime p) (hD : D < p) (hk : 3 ≤ k) (he : a k = p * c)
  (hx : a (k + 1) ≠ p) : (↑n + 1) * lg (capped (k + 1)) ≤ ↑n * lg (p * c)
```

- `Shift32.FullSource.prime` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.prime {l : ℕ} {H : ℝ} {p : ℕ} (self : FullSource l H p) : Nat.Prime p
```

- `Shift32.FullSource.reach` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.reach {l : ℕ} {H : ℝ} {p : ℕ} (self : FullSource l H p) : ∃ i ≥ 2, p ∣ a i ∧ p ^ 2 ≤ a (i + 1)
```

- `Shift32.FullSource.lo` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.lo {l : ℕ} {H : ℝ} {p : ℕ} (self : FullSource l H p) : H < 2 * ↑l * lg p
```

- `Shift32.FullSource.hi` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.hi {l : ℕ} {H : ℝ} {p : ℕ} (self : FullSource l H p) : 2 * lg p ≤ H
```

- `Shift32.FullSource.large` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.large {l p D : ℕ} {H : ℝ} (hp : FullSource l H p) (hl : 2 ≤ l) (hd : 2 * ↑l * lg D ≤ H) : D < p
```

- `Shift32.FullSource.used` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.used {c l p : ℕ} {H : ℝ} (hp : FullSource l H p) (hb : 35 < p) (hf : SquareFault p c) :
  ∃ k ≥ 3, a k = p * c
```

- `Shift32.FullSource.paid_down` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.paid_down {B c l k n p b D : ℕ} {H : ℝ} (hp : FullSource l H p) (hr : Regime l B) (hh : 0 < H)
  (hf : RegularFault b n p c) (hn : l ≤ n) (hs : Sealed b D) (hb : B ^ (2 * l) ≤ p) (hd : D < p) (hk : 4 ≤ k)
  (he : a k = p * c) (hx : a (k + 1) ≠ p) : ∃ j < divisions l n, CapDown (tick H l n j) k
```

### [`CompositePrior.lean`](lean/unverified/CompositePrior.lean)

**unverified (not standalone, imports `NaturalTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'NaturalTest'

- `cofactor_size` · line 16 · unverified · axioms unavailable

```lean
lemma cofactor_size (hs : s.Prime) (hsd : s ∣ c) (hc : ¬c.Prime)
    (hc2 : 2 ≤ c) : s*c.minFac ≤ c
```

- `LiftGap.prior_power` · line 23 · unverified · axioms unavailable

```lean
lemma LiftGap.prior_power (h : LiftGap l B p i j) (hr : Regime l B) (hg : B^(l^2) < p)
    (hy : a (j+1) < p^2) (hc : 2 ≤ c) (hm : p*c < a (j+1)) (hpr : (p*c-32).Prime)
    (hn : ¬c.Prime) : (p*c)^3 < c^(2*l)
```

- `LiftGap.cubic_prior` · line 45 · unverified · axioms unavailable

```lean
lemma LiftGap.cubic_prior (h : LiftGap 3 B p i j) (hr : Regime 3 B) (hg : B^(3^2) < p)
    (hy : a (j+1) < p^2) (hc : 2 ≤ c) (hm : p*c < a (j+1)) (hpr : (p*c-32).Prime) :
    c.Prime
```

- `first_523` · line 56 · unverified · axioms unavailable

```lean
lemma first_523 (hc : 2 ≤ c) (hp : (523*c-32).Prime) : 25 ≤ c
```

- `candidate_523` · line 61 · unverified · axioms unavailable

```lean
lemma candidate_523 : BareTest 3 523
```

- `LiftGap.refined` · line 79 · unverified · axioms unavailable

```lean
lemma LiftGap.refined (h : LiftGap l B p i j) (hr : Regime l B) (hg : B^(l^2) < p)
    (hs : Sealed b D) (hd : D < p) : RefinedTest l p
```

- `refined_test` · line 91 · unverified · axioms unavailable

```lean
theorem refined_test (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, RefinedTest l p
```

- `refined_523` · line 97 · unverified · axioms unavailable

```lean
lemma refined_523 : ¬RefinedTest 3 523
```

### [`Contact.lean`](lean/Contact.lean)

**verified (not standalone, imports `Pairs.lean`).**

- `Shift32.last_multiple` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.last_multiple (h : ¬Perm) {i Y r : ℕ} (hri : r ∣ a i) (hlt : a i < Y) :
  ∃ j ≥ i, r ∣ a j ∧ a j < Y ∧ (r ∣ a (j + 1) → Y ≤ OMA.S_oeis_a257315.a (j + 1))
```

- `Shift32.later_ge` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.later_ge {i j r : ℕ} (hi : 2 ≤ i) (hj : i + 1 ≤ j) (hr : Nat.Prime r) (hd : r ∣ a i) (hd' : r ∣ a j) :
  a (i + 1) ≤ a j
```

- `Shift32.contact_or_prime` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.contact_or_prime (h : ¬Perm) {i r B Y M : ℕ}
  (hm : ∀ j ≥ 1, ∀ (b : ℕ), Nat.Prime b → b ≤ B → b ∣ OMA.S_oeis_a257315.a j → OMA.S_oeis_a257315.a j ≤ M)
  (hs : Shared r i) (hlt : a (i + 1) < Y) (hlarge : ∀ j > i, M < (OMA.S_oeis_a257315.a j).minFac)
  (hhigh : ∀ j > i, ∀ (t : ℕ), Shared t j → ClearTo B t Y) : Contact B Y r ∨ a (i + 1) = r
```

- `Shift32.jump_contact` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.jump_contact (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (D : ℕ) :
  ∃ C, ∀ Y ≥ C, ∃ q r, D < q ∧ D < r ∧ Jump B Y q r ∧ (Contact B Y r ∨ Nat.Prime (r - 32))
```

- `Shift32.perm_of_isolated_jumps` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_isolated_jumps {B D : ℕ} (hB : 3 ≤ B)
  (hc : ∀ (C : ℕ), ∃ Y ≥ C, ∀ (q r : ℕ), D < q → D < r → Jump B Y q r → ¬Contact B Y r ∧ ¬Nat.Prime (r - 32)) : Perm
```

### [`Cost.lean`](lean/Cost.lean)

**verified (not standalone, imports `Balance.lean`).**

- `Shift32.depth_base` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.depth_base {l K : ℕ} (hl : 2 ≤ l) : l * 2 * l ^ 2 ≤ depth l K
```

- `Shift32.depth_large` · line 14 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.depth_large {l K : ℕ} (hl : 2 ≤ l) : l < depth l K
```

- `Shift32.mem_dirty` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_dirty {Y m e p : ℕ} :
  m ∈ dirty e p Y ↔ m ≤ Y ∧ p ∣ m ∧ Nat.Prime (m - 32) ∧ ∃ s, Nat.Prime s ∧ s ^ e ≤ p ∧ s ∣ m
```

- `Shift32.dirty_mono` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.dirty_mono {X Y e p : ℕ} (h : X ≤ Y) : dirty e p X ⊆ dirty e p Y
```

- `Shift32.dirty_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.dirty_pos {Y e p : ℕ} (h : Stain e p) (hY : p ^ 2 ≤ Y) : 1 ≤ (dirty e p Y).card
```

- `Shift32.Reaches.sat` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Reaches.sat {Y m e N p : ℕ} (h : Reaches N p Y) (hm : m ∈ dirty e p Y) : ∃ k, 1 ≤ k ∧ k ≤ N ∧ a k = m
```

- `Shift32.deep_loss` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.deep_loss {i e : ℕ} (hi : 3 ≤ i) (hcomp : ¬Nat.Prime (a i)) (hpow : (a (i + 1) ^ 2) ^ e ≤ a i) :
  Real.log ↑e ≤ loss i
```

- `Shift32.dirty_loss` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.dirty_loss {B Y l k K p : ℕ} (hr : Regime l B) (hp : Nat.Prime p) (hb : B ^ depth l K < p) (hk : 1 ≤ k)
  (hm : a k ∈ dirty (depth l K) p Y) : ↑(orderCost l K) * Real.log ↑l ≤ loss k
```

- `Shift32.dirty_subset_lossValues` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.dirty_subset_lossValues {B Y l K N p : ℕ} (hr : Regime l B) (hy : Reaches N p Y) (hb : B ^ depth l K < p) :
  dirty (depth l K) p Y ⊆ lossValues l K N
```

- `Shift32.lossValues_bound` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lossValues_bound {l K N : ℕ} (hl : 2 ≤ l) :
  ↑(lossValues l K N).card * (↑(orderCost l K) * Real.log ↑l) ≤ ∑ i ∈ Finset.range (N + 1), loss i
```

- `Shift32.count_dirty` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_dirty {B l K N : ℕ} (hr : Regime l B) (P : Finset ℕ) (Y : ℕ → ℕ)
  (h : ∀ p ∈ P, B ^ depth l K < p ∧ Reaches N p (Y p) ∧ Y p ≤ p ^ l) :
  ∑ p ∈ P, (dirty (depth l K) p (Y p)).card ≤ l * (lossValues l K N).card
```

- `Shift32.allowance_total` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.allowance_total {B l K N : ℕ} (hr : Regime l B) (P : Finset ℕ) (Y : ℕ → ℕ)
  (h : ∀ p ∈ P, B ^ depth l K < p ∧ Reaches N p (Y p) ∧ Y p ≤ p ^ l) :
  2 * ∑ p ∈ P, allowance l K (dirty (depth l K) p (Y p)).card ≤ ∑ i ∈ Finset.range (N + 1), loss i
```

### [`Count.lean`](lean/Count.lean)

**verified (not standalone, imports `Chain.lean`).**

- `Shift32.entry_size` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.entry_size {q W B X n : ℕ} (w : Window B X q n) (ht : Test B X W 0) {i s : ℕ} (hi : 1 ≤ i) (hd : q ∣ a i)
  (hs : Nat.Prime s) (hne : s ≠ q) (hsX : s ≤ X) (hsd : s ∣ a i) (hc : ClearTo B s (a i)) :
  q * s ∣ a i ∧ a i < s ^ 2 * W ∧ q < s * W
```

- `Shift32.short_forced` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.short_forced {q W c B X n : ℕ} (w : Window B X q n) (hqX : q ≤ X) (ht : Test B X W 0) (hw : 1 ≤ W)
  (hc : Short q W c) : Forced B X q (q * c)
```

- `Shift32.simple_entry` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.simple_entry {q W B X n : ℕ} (w : Window B X q n) (ht : Test B X W 0) (hw : 1 ≤ W) (hx : W ^ 6 ≤ X)
  (hb : Blocked B X q) (hqX : q ≤ X) {j : ℕ} (hj : 1 ≤ j) (he : Entry B X q (a j)) (hnext : q ∣ a (j + 1)) :
  ∃ s, Neighbor B X q W s ∧ a j = q * s
```

- `Shift32.short_injection` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.short_injection {q W B X n : ℕ} (w : Window B X q n) (ht : Test B X W 0) (hw : 1 ≤ W) (hx : W ^ 6 ≤ X)
  (hb : Blocked B X q) (hqX : q ≤ X) : Nonempty (Option { c // Short q W c } ↪ { s // Neighbor B X q W s })
```

- `Shift32.count_obstruction` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_obstruction {B : ℕ} (h : ¬Perm) (hB : 3 ≤ B) (D : ℕ) :
  ∃ Y,
    ∀ X ≥ Y,
      ∀ W ≥ 1,
        W ^ 6 ≤ X → Test B X W 0 → ∃ q, Nat.Prime q ∧ Odd q ∧ D < q ∧ q ≤ X ∧ X < q * W ∧ Blocked B X q ∧ Excess B X q W
```

- `Shift32.perm_of_counts` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_counts {B D : ℕ} (hB : 3 ≤ B)
  (hc :
    ∀ (C : ℕ),
      ∃ X ≥ C,
        ∃ W ≥ 1,
          W ^ 6 ≤ X ∧
            Test B X W 0 ∧
              ∀ (q : ℕ), Nat.Prime q → Odd q → D < q → q ≤ X → X < q * W → Blocked B X q → ¬Excess B X q W) :
  Perm
```

### [`Counted.lean`](lean/Counted.lean)

**verified (not standalone, imports `PeakSource.lean`).**

- `Shift32.FromUp.mesh_pay` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FromUp.mesh_pay {B l n p b D : ℕ} {H : ℝ} (hp : FromUp l H p) (hnp : ¬Perm) (hrg : Regime l B) (hh : 0 < H)
  (hn : l ≤ n) (hs : Sealed b D) (hbase : B ^ (2 * l) ≤ D) (hb : D < p) (h3 : a 3 ≤ D) :
  ∃ T ⊆ meshSet hnp H l n,
    (paySet H b n p).card ≤ T.card + 1 ∧ ∀ k ∈ T, 3 ≤ k ∧ p ∣ OMA.S_oeis_a257315.a k ∧ OMA.S_oeis_a257315.a k < p ^ 2
```

- `Shift32.counted_total` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.counted_total {B l n b D M : ℕ} {H : ℝ} (hnp : ¬Perm) (hrg : Regime l B) (hh : 0 < H) (hn : l ≤ n)
  (hs : Sealed b D) (hbase : B ^ (2 * l) ≤ D) (hd : ↑l * lg D ≤ H) (h3 : a 3 ≤ D) (hc : ∀ J ≤ H, capCount J ≤ M)
  (P : Finset ℕ) (hP : ∀ p ∈ P, FromUp l H p) : ∑ p ∈ P, ((paySet H b n p).card - 1) ≤ divisions l n * M
```

- `Shift32.FromUp.mesh_cap` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FromUp.mesh_cap {B l n p b D M : ℕ} {H : ℝ} (hp : FromUp l H p) (hnp : ¬Perm) (hrg : Regime l B) (hh : 0 < H)
  (hn : l ≤ n) (hs : Sealed b D) (hbase : B ^ (2 * l) ≤ D) (hd : ↑l * lg D ≤ H) (h3 : a 3 ≤ D)
  (hc : ∀ J ≤ H, capCount J ≤ M) : (paySet H b n p).card ≤ divisions l n * M + 1
```

### [`Cover.lean`](lean/Cover.lean)

**verified (not standalone, imports `DownBudget.lean`).**

- `Shift32.Marked.upper` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Marked.upper {V l m e K N M : ℕ} {P S : Finset ℕ} {Yf : ℕ → ℕ} (h : Marked l m e M V S)
  (hb : DownBudget l m K e M V N P Yf) (hn : ∀ i ∈ S, i < N) : S.card ≤ (2 * K + 1) * ∑ p ∈ P, (dirty e p (Yf p)).card
```

- `Shift32.Marked.bound` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Marked.bound {A B l m e K E : ℕ} {S : Finset ℕ} (hn : ¬Perm) (hr : Regime l B) (ha : B ^ (l * l) ≤ A)
  (he : E * (l * l) ≤ e) (hc : HighCap e m K (A ^ l)) (h : Marked l m e (A ^ l) (A ^ E) S) :
  S.card ≤ (2 * K + 1) * l * downCount l A
```

- `Shift32.covered_band` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.covered_band {A B l m e K w : ℕ} (hn : ¬Perm) (hr : Regime l B) (hw : 1 ≤ w) (hm : 4 * l ≤ m)
  (ha : B ^ (l * l) ≤ A) (h0 : level l 2 ≤ A) (he : coverExponent l w K ≤ e) (hc : HighCap e m K (A ^ l))
  (hmin : ∀ U ≥ A, downCount l A ≤ downCount l U) :
  ∃ X ≥ A, ∀ U ≥ X, U ≤ X ^ w → downCount l A < 2 * (partnerSet e m U).card
```

- `Shift32.make_partner_bands` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.make_partner_bands {B l m e K M w : ℕ} (hn : ¬Perm) (hr : Regime l B) (hw : 1 ≤ w) (hm : 4 * l ≤ m)
  (he : coverExponent l w K ≤ e) (hc : HighCap e m K M) : PartnerBands l e m w
```

- `Shift32.high_supply` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.high_supply {B l m e K : ℕ} (hn : ¬Perm) (hr : Regime l B) (hh : ∀ (M : ℕ), ¬HighCap e m K M) :
  HighSupply l e m K
```

- `Shift32.coverage_alternative` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.coverage_alternative (hn : ¬Perm) :
  ∃ l B,
    Regime l B ∧ ∀ m ≥ 4 * l, ∀ w ≥ 1, ∀ (K e : ℕ), e ≥ coverExponent l w K → HighSupply l e m K ∨ PartnerBands l e m w
```

### [`CrossCost.lean`](lean/CrossCost.lean)

**verified (not standalone, imports `Passage.lean`).**

- `Shift32.MarkUp.straddles` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.MarkUp.straddles {B i r : ℕ} {H J : ℝ} (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
  (hr : Nat.Prime r) (hr' : H < lg r) (he : a (i + 1) = joint i * r) (hc : SquarePure (joint i)) : Straddles H (joint i)
```

- `Shift32.LargestAt.unique` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LargestAt.unique {q k p : ℕ} (h : LargestAt p k) (h' : LargestAt q k) : p = q
```

- `Shift32.BadTerm.largest` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BadTerm.largest {c i p : ℕ} (h : BadTerm p i c) (hc : c ≤ p) : LargestAt p i
```

- `Shift32.MarkUp.spoil` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.MarkUp.spoil {B i : ℕ} {H J : ℝ} (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
  (hc : ¬SquarePure (joint i)) : ∃ k, MarkDown J k ∧ ¬Mark H k ∧ LargestAt (joint i) k
```

- `Shift32.MarkUp.cost` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.MarkUp.cost {B i : ℕ} {H J : ℝ} (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
  (hn : ¬Straddles H (joint i)) : ∃ k, MarkDown J k ∧ MarkCost H i k
```

- `Shift32.MarkCost.unique` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.MarkCost.unique {B i j k : ℕ} {H J : ℝ} (h : MarkCost H i k) (h' : MarkCost H j k) (hi : MarkUp H i)
  (hj : MarkUp H j) (w : LogWindow B J H) (hf : FastControl B) : i = j
```

- `Shift32.mark_cost_bound` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mark_cost_bound {B : ℕ} {H J : ℝ} (hn : ¬Perm) (w : LogWindow B J H) (hf : FastControl B) (S : Finset ℕ)
  (hS : ∀ i ∈ S, MarkUp H i ∧ ¬Straddles H (joint i)) : S.card ≤ markCount J
```

- `Shift32.mark_excess` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mark_excess {B : ℕ} {H J : ℝ} (hn : ¬Perm) (w : LogWindow B J H) (hf : FastControl B) :
  ∃ P, markCount H + 1 ≤ markCount J + P.card ∧ ∀ p ∈ P, Straddles H p
```

### [`Cube.lean`](lean/Cube.lean)

**verified (not standalone, imports `Alternative.lean`, `Stars.lean`).**

- `Shift32.factor_limit` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.factor_limit {U i r : ℕ} (_hu : 35 ≤ U) (hi : 2 ≤ i)
  (h : a i ≤ U ∨ ∃ r, Nat.Prime r ∧ r ≤ U ∧ ∃ d ≤ U, a i = r * d) (hp : Nat.Prime r) (hd : r ∣ a i) : r ≤ U
```

- `Shift32.ratio_before` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ratio_before {U V j : ℕ} (hu : 35 ≤ U) (huv : U ≤ V) (hc : Control U V) (hj : 2 ≤ j) (hh : V < a j) :
  ∃ i, AboveRatio U i ∧ i < j ∧ ∀ (k : ℕ), i < k → k ≤ j → U < OMA.S_oeis_a257315.a k
```

- `Shift32.ratio_small` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ratio_small {U q i : ℕ} (hi : AboveRatio U i) (hq : q = (a i).minFac) (hh : q * U < a i) : q ^ 2 ≤ U
```

- `Shift32.ratio_gate` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ratio_gate {A U i : ℕ} (hc : Control A U) (h : AboveRatio U i) :
  A < (a i).minFac ∧ (a i).minFac ≤ U ∧ Nat.Prime (a i).minFac ∧ Departs U (a i).minFac
```

- `Shift32.ratio_low` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ratio_low {A B U i : ℕ} (hf : CubeFree B) (hba : B ≤ A) (hc : Control A U) (h : AboveRatio U i) :
  a i ≤ (a i).minFac * U
```

- `Shift32.ratio_inj` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ratio_inj {A B U i j : ℕ} (hf : CubeFree B) (hba : B ≤ A) (hc : Control A U) (hx : AboveRatio U i)
  (hy : AboveRatio U j) (he : (a i).minFac = (a j).minFac) : i = j
```

- `Shift32.count_ratios` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_ratios {A B U V W : ℕ} (hf : CubeFree B) (hba : B ≤ A) (h : Scale A U V W) :
  ∃ S, Nat.card (Returns U V) + 1 ≤ S.card ∧ ∀ q ∈ S, A < q ∧ q ≤ U ∧ Nat.Prime q ∧ Departs U q
```

- `Shift32.same_return` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.same_return {q r z : ℕ} (hp : Nat.Prime q) (hp' : Nat.Prime r) (hz : 0 < z) (hd : q ∣ z) (hd' : r ∣ z)
  (hq : z ≤ q ^ 2) (hr : z ≤ r ^ 2) : q = r
```

- `Shift32.count_sq_spoiled` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_sq_spoiled {U V : ℕ} (S : Finset ℕ) (h : ∀ q ∈ S, Nat.Prime q ∧ Spoiled U V 2 q) :
  S.card ≤ Nat.card (Returns U V)
```

- `Shift32.ratio_clean` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ratio_clean {A U V W X q : ℕ} (sc : Scale A U V W) (hw : W < q) (hp : Nat.Prime q) (hd : Departs X q)
  (hx : q ≤ X) (hno : ¬Spoiled U V 2 q) : ClearTo A q (q ^ 2)
```

- `Shift32.cube_free_square` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_free_square {B l : ℕ} (hc : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l)) (hf : CubeFree B) : BareSquare l
```

- `Shift32.cube_of_limit` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_of_limit (h : ¬Perm) {b : ℕ} (hb : 3 ≤ b) (hg : ¬LargeGaps b 1) :
  ∃ B ≥ 35, CubeFree B ∧ ∀ X ≥ B, X ≤ X ^ 3 ∧ Control X (X ^ 3)
```

- `Shift32.cubic_or_square` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cubic_or_square (h : ¬Perm) : (∀ b ≥ 3, LargeGaps b 1) ∨ BareSquare 3
```

### [`CubeCross.lean`](lean/CubeCross.lean)

**verified (not standalone, imports `StringTest.lean`).**

- `Shift32.cube_band` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_band {B X Y l b D S : ℕ} (hr : Regime l B) (hs : Sealed b D) (hx : B ≤ X) (hd : D ≤ X) (hS : X ^ l ≤ S)
  (hc : ∀ p > X, p ≤ Y → Nat.Prime p → Odd p → CubeShort b p) : CubeBand S Y
```

- `Shift32.CubeBand.raise` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeBand.raise {U Y S T : ℕ} (h : CubeBand S Y) (ht : S ≤ T) (hu : U ≤ Y) : CubeBand T U
```

- `Shift32.FUp.depart` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FUp.depart {i T : ℕ} (h : FUp T i) :
  joint i ≤ T ∧ a (i + 1) = joint i * incoming (i + 1) ∧ joint i * T < a (i + 1)
```

- `Shift32.FUp.band` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FUp.band {i S : ℕ} (h : FUp (S ^ 2) i) (hc : CubeBand S (S ^ 2)) :
  S < joint i ∧ a (i + 1) ≤ joint i ^ 3 ∧ S ^ 3 < a (i + 1)
```

- `Shift32.FUp.big_divisor` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FUp.big_divisor {i t S : ℕ} (h : FUp (S ^ 2) i) (hc : CubeBand S (S ^ 2)) (ht : 2 ≤ t) (hd : t ∣ a i) : S < t
```

- `Shift32.FUp.shape` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FUp.shape {i S : ℕ} (h : FUp (S ^ 2) i) (hc : CubeBand S (S ^ 2)) :
  a i = joint i ∨ ∃ q, Nat.Prime q ∧ S < q ∧ q ≤ S ^ 2 ∧ a i = joint i * q
```

- `Shift32.FUp.arrival` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FUp.arrival {i S : ℕ} (h : FUp (S ^ 2) i) (hc : CubeBand S (S ^ 2)) : a i ≤ joint i * S ^ 2
```

- `Shift32.FUp.distinct` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FUp.distinct {i j S : ℕ} (h : FUp (S ^ 2) i) (h' : FUp (S ^ 2) j) (hc : CubeBand S (S ^ 2)) (hij : i < j) :
  joint i ≠ joint j
```

### [`CubeDrop.lean`](lean/CubeDrop.lean)

**verified (not standalone, imports `CubeCross.lean`).**

- `Shift32.CubeFee.two` · line 11 · verified · axioms `propext`

```lean
Shift32.CubeFee.two {S p c : ℕ} (self : CubeFee S p c) : 2 ≤ c
```

- `Shift32.CubeFee.lt` · line 12 · verified · axioms `propext`

```lean
Shift32.CubeFee.lt {S p c : ℕ} (self : CubeFee S p c) : c < p
```

- `Shift32.CubeFee.ok` · line 13 · verified · axioms `propext`

```lean
Shift32.CubeFee.ok {S p c : ℕ} (self : CubeFee S p c) : Nat.Prime (p * c - 32)
```

- `Shift32.CubeFee.low` · line 14 · verified · axioms `propext`

```lean
Shift32.CubeFee.low {S p c : ℕ} (self : CubeFee S p c) :
  ∃ t, Nat.Prime t ∧ t ∣ c ∧ t ^ 2 ≤ S ∧ ∀ (r : ℕ), Nat.Prime r → r ∣ c → S < r → t ^ 3 < r
```

- `Shift32.CubeFee.entry` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeFee.entry {c t p S w : ℕ} (h : CubeFee S p c) (hp : S < p) (hw : Nat.Prime w) (hd : w ∣ c)
  (hle : p * c ≤ w ^ 3) (ht : Nat.Prime t) (htd : t ∣ c) (hts : t ^ 2 ≤ S) : t ^ 3 < p
```

- `Shift32.cube_low_out` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_low_out {i t S : ℕ} (hc : CubeBand S (S ^ 2)) (hi : 3 ≤ i) (ht : Nat.Prime t) (htd : t ∣ a i)
  (hts : t ^ 2 ≤ S) (hr : joint i ≤ S) : incoming (i + 1) ≤ S
```

- `Shift32.CubeFee.drop` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeFee.drop {c i p S : ℕ} (h : CubeFee S p c) (hc : CubeBand S (S ^ 2)) (hp : Nat.Prime p) (hsp : S < p)
  (hup : p ≤ S ^ 2) (hi : 3 ≤ i) (he : a i = p * c) : FDown S i
```

### [`CubeIterate.lean`](lean/CubeIterate.lean)

**verified (not standalone, imports `CubeTally.lean`).**

- `Shift32.CubeSource.fee_le` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeSource.fee_le {p S : ℕ} (h : CubeSource S p) (hnp : ¬Perm) (hc : CubeBand S (S ^ 2)) :
  (cubeFees S p).card ≤ fCount S
```

- `Shift32.cube_descend` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_descend {S : ℕ} (hnp : ¬Perm) (hc : CubeBand S (S ^ 2)) (h3 : incoming 3 ≤ S)
  (hpos : ∀ (p : ℕ), CubeSource S p → 0 < (cubeFees S p).card) : fCount (S ^ 2) < fCount S
```

- `Shift32.cube_step` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_step {U k : ℕ} (hnp : ¬Perm) (hc : CubeBand U (U ^ 2 ^ k)) (h3 : incoming 3 ≤ U)
  (hpos : ∀ (S : ℕ), U ≤ S → S ^ 2 ≤ U ^ 2 ^ k → ∀ (p : ℕ), CubeSource S p → 0 < (cubeFees S p).card) :
  fCount (U ^ 2 ^ k) ≤ fCount U
```

- `Shift32.cube_sparse` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_sparse {U k n : ℕ} (hnp : ¬Perm) (hc : CubeBand U ((U ^ 2 ^ k) ^ 2)) (h3 : incoming 3 ≤ U) (hn : 1 ≤ n)
  (hk : 2 * n ≤ 2 ^ k) : ∃ S ≥ U, S ^ 2 ≤ (U ^ 2 ^ k) ^ 2 ∧ ∃ p, CubeSource S p ∧ (cubeFees S p).card ^ n < p
```

### [`CubeTally.lean`](lean/CubeTally.lean)

**verified (not standalone, imports `CubeDrop.lean`).**

- `Shift32.tail_incoming` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.tail_incoming (hnp : ¬Perm) (V : ℕ) : ∃ T ≥ 3, ∀ i ≥ T, V < incoming i
```

- `Shift32.f_finite` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.f_finite (hnp : ¬Perm) (V : ℕ) : {i | FDown V i}.Finite
```

- `Shift32.incoming_balance` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.incoming_balance {V N : ℕ} (hv : incoming 3 ≤ V) (hn : 3 ≤ N) :
  (Finset.filter (FUp V) (Finset.range N)).card =
    (Finset.filter (FDown V) (Finset.range N)).card + if V < incoming N then 1 else 0
```

- `Shift32.f_up_set` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.f_up_set {V : ℕ} (hnp : ¬Perm) (hv : incoming 3 ≤ V) : ∃ S, S.card = fCount V + 1 ∧ ∀ i ∈ S, FUp V i
```

- `Shift32.mem_cubeFees` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_cubeFees {c p S : ℕ} : c ∈ cubeFees S p ↔ CubeFee S p c
```

- `Shift32.cube_sources` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_sources {S : ℕ} (hnp : ¬Perm) (hc : CubeBand S (S ^ 2)) (h3 : incoming 3 ≤ S ^ 2) :
  ∃ P, P.card = fCount (S ^ 2) + 1 ∧ ∀ p ∈ P, CubeSource S p
```

- `Shift32.CubeSource.props` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeSource.props {p S : ℕ} (h : CubeSource S p) (hc : CubeBand S (S ^ 2)) : Nat.Prime p ∧ S < p ∧ p ≤ S ^ 2
```

- `Shift32.CubeSource.fee` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeSource.fee {c p S : ℕ} (h : CubeSource S p) (hc : CubeBand S (S ^ 2)) (hf : CubeFee S p c) :
  ∃ k, FDown S k ∧ a k = p * c
```

- `Shift32.cube_fees_le` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_fees_le {S : ℕ} (hnp : ¬Perm) (hc : CubeBand S (S ^ 2)) (P : Finset ℕ) (hP : ∀ p ∈ P, CubeSource S p) :
  ∑ p ∈ P, (cubeFees S p).card ≤ fCount S
```

- `Shift32.f_count_le` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.f_count_le (hnp : ¬Perm) (S : ℕ) : fCount S ≤ S ^ 2
```

### [`CubeTest.lean`](lean/CubeTest.lean)

**verified (not standalone, imports `CubeIterate.lean`).**

- `Shift32.CubeBad.lo` · line 11 · verified · axioms `propext`

```lean
Shift32.CubeBad.lo {p c : ℕ} (self : CubeBad p c) : 2 ≤ c
```

- `Shift32.CubeBad.hi` · line 12 · verified · axioms `propext`

```lean
Shift32.CubeBad.hi {p c : ℕ} (self : CubeBad p c) : c < p
```

- `Shift32.CubeBad.ok` · line 13 · verified · axioms `propext`

```lean
Shift32.CubeBad.ok {p c : ℕ} (self : CubeBad p c) : Nat.Prime (p * c - 32)
```

- `Shift32.CubeBad.test` · line 14 · verified · axioms `propext`

```lean
Shift32.CubeBad.test {p c : ℕ} (self : CubeBad p c) :
  ∃ t,
    Nat.Prime t ∧
      t ∣ c ∧ t ^ 4 ≤ p ∧ (t ^ 6 ≤ p ∨ c ^ 3 ≤ p ^ 2 ∨ ∀ (r : ℕ), Nat.Prime r → r ∣ c → r ^ 2 ≤ p ∨ t ^ 3 < r)
```

- `Shift32.mem_cubeBad` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_cubeBad {c p : ℕ} : c ∈ cubeBad p ↔ CubeBad p c
```

- `Shift32.CubeBad.fee` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeBad.fee {c p S : ℕ} (h : CubeBad p c) (hu : p ≤ S ^ 2) : CubeFee S p c
```

- `Shift32.CubeBad.short` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeBad.short {c p : ℕ} (h2 : 2 ≤ c) (hpr : Nat.Prime (p * c - 32)) (hsq : c ^ 2 ≤ p)
  (hb : ¬Nat.Prime c ∨ c ^ 4 ≤ p) : CubeBad p c
```

- `Shift32.CubeSource.pair` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CubeSource.pair {p b D S : ℕ} (h : CubeSource S p) (hc : CubeBand S (S ^ 2)) (hs : Sealed b D) (hd : D ≤ S) :
  CubePair b p
```

- `Shift32.cube_local` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_local {B X l k n b D : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hs : Sealed b D) (hx : B ≤ X) (hd : D ≤ X)
  (hi : incoming 3 ≤ X) (hn : 1 ≤ n) (hk : 2 * n ≤ 2 ^ k) : ∃ p > X, p ≤ X ^ (l * 2 ^ k * 2) ∧ CubicTest b n p
```

- `Shift32.Regime.cube_windows` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Regime.cube_windows {B l : ℕ} (hr : Regime l B) (hnp : ¬Perm) : CubeWindows l
```

- `Shift32.cube_windows` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_windows (hnp : ¬Perm) : ∃ l ≥ 2, CubeWindows l
```

- `Shift32.f_minimum` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.f_minimum (M : ℕ) : ∃ S ≥ M, ∀ T ≥ S, fCount S ≤ fCount T
```

- `Shift32.cube_empty` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cube_empty {B X l b D : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hs : Sealed b D) (hx : B ≤ X) (hd : D ≤ X)
  (hi : incoming 3 ≤ X) (h : ∀ p > X, Nat.Prime p → Odd p → CubeShort b p) : ∃ p > X, CubeEmpty b p
```

- `Shift32.cubic_alternative` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.cubic_alternative (hnp : ¬Perm) :
  (∀ (b M : ℕ), ∃ p > M, Nat.Prime p ∧ Odd p ∧ ¬CubeShort b p) ∨ ∀ (b M : ℕ), ∃ p > M, CubeEmpty b p
```

### [`Cubic.lean`](lean/Cubic.lean)

**verified (not standalone, imports `MeshCount.lean`).**

- `Shift32.HighEnough.positive` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighEnough.positive {l B : ℕ} {H : ℝ} (self : HighEnough l B H) : 0 < H
```

- `Shift32.HighEnough.start` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighEnough.start {l B : ℕ} {H : ℝ} (self : HighEnough l B H) : lg (capped 4) ≤ H
```

- `Shift32.HighEnough.floor` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighEnough.floor {l B : ℕ} {H : ℝ} (self : HighEnough l B H) : 2 * ↑l * lg B ≤ H
```

- `Shift32.HighEnough.lift` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.HighEnough.lift {B l i p : ℕ} {H : ℝ} (h : HighEnough l B H) (hr : Regime l B) (hi : 2 ≤ i) (hp : Nat.Prime p)
  (hd : p ∣ a i) (hy : H < 2 * lg (a (i + 1))) : B < p ∧ H < 2 * ↑l * lg p ∧ a (i + 1) ≤ p ^ l
```

- `Shift32.CapUp.direct` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.direct {B l i : ℕ} {H : ℝ} (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H) (hd : DirectUp H i) :
  CapSource l H (a i).minFac
```

- `Shift32.CapUp.no_repeat` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.no_repeat {i j p : ℕ} {H : ℝ} (h : CapUp H i) (h' : CapUp H j) (hij : i < j) (hp : Nat.Prime p)
  (hd : p ∣ a i) (hd' : p ∣ a j) : False
```

- `Shift32.CapUp.indirect` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.indirect {i : ℕ} {H : ℝ} (h : CapUp H i) (hd : ¬DirectUp H i) :
  Nat.Prime (a i) ∧ 2 * H < 3 * lg (a i) ∧ lg (a (i - 1)) ≤ H ∧ ∃ d, 2 ≤ d ∧ d ^ 2 < a i ∧ a (i - 1) = a i * d
```

- `Shift32.CapUp.indirect_source` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.indirect_source {B l i : ℕ} {H : ℝ} (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
  (hd : ¬DirectUp H i) :
  CapSource l H (joint (i - 2)) ∧ joint (i - 2) ^ 3 < a (i - 1) ∧ a (i - 1) ≤ joint (i - 2) ^ l ∧ joint (i - 2) ≠ a i
```

- `Shift32.CapUp.source` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.source {B l i : ℕ} {H : ℝ} (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H) :
  CapSource l H (capSource H i)
```

- `Shift32.CapUp.cubic_friend` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CapUp.cubic_friend {B l i b D : ℕ} {H : ℝ} (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
  (hd : ¬DirectUp H i) (hs : Sealed b D) (hb : B ≤ D) (hD : 2 * ↑l * lg D ≤ H) : CubicFriend l b (capSource H i) (a i)
```

### [`CutExit.lean`](lean/unverified/CutExit.lean)

**unverified (not standalone, imports `FinalTests.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FinalTests'

- `OnceCut.unique` · line 26 · unverified · axioms unavailable

```lean
lemma OnceCut.unique (h : OnceCut U p i) (h' : OnceCut U p j) : i = j
```

- `choose_safe` · line 39 · unverified · axioms unavailable

```lean
lemma choose_safe (S E : Finset ℕ) (U : ℕ) (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j) :
    ∃ T₁ ⊆ S, S.card ≤ T₁.card + E.card ∧ ∀ i ∈ T₁, SafeSweep E U (t₁ i) (t₂ i)
```

- `SweepBand.cut` · line 81 · unverified · axioms unavailable

```lean
lemma SweepBand.cut (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hx : B ≤ X) (hu : H₁ X ≤ U) (hy : H₁ U ≤ Y)
    (hs : Sweep X Y t u) : CutWalk X Y U t u
```

- `CutWalk.up` · line 97 · unverified · axioms unavailable

```lean
lemma CutWalk.up (h : CutWalk X Y U t u) (hi : t < i) (hi' : i < u)
    (hl : joint i ≤ U) (hu : U < joint (i+1)) : UpCut U i
```

- `CutWalk.first_rise` · line 101 · unverified · axioms unavailable

```lean
lemma CutWalk.first_rise (h : CutWalk X Y U t u) :
    ∃ i, t < i ∧ i < u ∧ UpCut U i ∧ ∀ j, t < j → j < i → ¬UpCut U j
```

### [`Debut.lean`](lean/Debut.lean)

**verified (not standalone, imports `Arrivals.lean`).**

- `Shift32.Debut.shared` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.shared {r j : ℕ} (self : Debut r j) : Shared r j
```

- `Shift32.Debut.first` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.first {r j : ℕ} (self : Debut r j) (i : ℕ) : i < j → ¬Shared r i
```

- `Shift32.Shared.debut` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Shared.debut {i r : ℕ} (h : Shared r i) : ∃ j ≤ i, Debut r j
```

- `Shift32.Debut.unique` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.unique {i j r : ℕ} (h : Debut r j) (h' : Debut r i) : j = i
```

- `Shift32.Debut.prime` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.prime {j r : ℕ} (h : Debut r j) : Nat.Prime r
```

- `Shift32.Debut.parent` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.parent {j r : ℕ} (h : Debut r j) (hj : 3 ≤ j) :
  Shared (joint (j - 1)) (j - 1) ∧ joint (j - 1) ≠ r ∧ joint (j - 1) * r ∣ a j
```

- `Shift32.Debut.earlier` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.earlier {B c l i j r : ℕ} (h : Debut r j) (hr : Regime l B) (hg : 35 < r) (hi : 1 ≤ i) (hij : i ≤ j)
  (he : a i = r * c) : ∃ s, Nat.Prime s ∧ s ∣ c ∧ Shared s (i - 1) ∧ r * c ≤ max B s ^ l
```

- `Shift32.Debut.unused` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.unused {B c l i j r : ℕ} (h : Debut r j) (hr : Regime l B) (hg : 35 < r) (hc : 1 ≤ c)
  (hsmall : max B c ^ l < r * c) (hi : 1 ≤ i) (hij : i ≤ j) : a i ≠ r * c
```

- `Shift32.Debut.no_singleton` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.no_singleton {i j r : ℕ} (h : Debut r j) (hg : 35 < r) (hi : 1 ≤ i) (hij : i ≤ j) : a i ≠ r
```

- `Shift32.Debut.singleton` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.singleton {j r : ℕ} (h : Debut r j) (hg : 35 < r) : a (j + 1) = r ↔ Nat.Prime (r - 32)
```

- `Shift32.Shared.after` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Shared.after {j r u : ℕ} (h : Shared r j) (ha : AfterBirth r j u) : Shared r (u - 1) ∧ a u ≠ r
```

- `Shift32.Shared.after_lower` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Shared.after_lower {c j r u : ℕ} (h : Shared r j) (ha : AfterBirth r j u) (hc : LeastMultiplier r c) :
  r * c ≤ a u
```

- `Shift32.Shared.after_use` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Shared.after_use {c j r u : ℕ} (h : Shared r j) (ha : AfterBirth r j u) (hc : LeastMultiplier r c) :
  ∃ i ≥ 1, i ≤ u ∧ a i = r * c
```

- `Shift32.Debut.forced` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.forced {B c l j r u : ℕ} (h : Debut r j) (hr : Regime l B) (hg : 35 < r) (hc : LeastMultiplier r c)
  (hsmall : max B c ^ l < r * c) (ha : AfterBirth r j u) : a u = r * c
```

### [`Deficient.lean`](lean/unverified/Deficient.lean)

**unverified (not standalone, imports `ValueUp.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ValueUp'

- `find_deficient` · line 20 · unverified · axioms unavailable

```lean
lemma find_deficient (hs : (S.biUnion W₁).card < S.card) :
    ∃ E ⊆ S, Deficient W₁ E
```

- `Deficient.nonempty` · line 31 · unverified · axioms unavailable

```lean
lemma Deficient.nonempty (h : Deficient W₁ S) : S.Nonempty
```

- `Deficient.erase_eq` · line 34 · unverified · axioms unavailable

```lean
lemma Deficient.erase_eq (h : Deficient W₁ S) (hi : i ∈ S) :
    (S.erase i).biUnion W₁ = S.biUnion W₁ ∧ (S.biUnion W₁).card + 1 = S.card
```

- `Deficient.shared` · line 46 · unverified · axioms unavailable

```lean
lemma Deficient.shared (h : Deficient W₁ S) (hi : i ∈ S) (hm : m ∈ W₁ i) :
    ∃ j ∈ S, j ≠ i ∧ m ∈ W₁ j
```

- `Deficient.light` · line 55 · unverified · axioms unavailable

```lean
lemma Deficient.light (h : Deficient W₁ S) (hd : 0 < d)
    (hm : ∀ m ∈ S.biUnion W₁, (S.filter fun i => m ∈ W₁ i).card ≤ d) :
    ∃ i ∈ S, (W₁ i).card < d
```

- `count_with_small` · line 76 · unverified · axioms unavailable

```lean
lemma count_with_small (hm : 0 < m) (ht : t.Prime) (hd : t ∣ m)
    (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ m ≤ p^l ∧ t < p)
    (hl : 2 ≤ l) : S.card ≤ l-1
```

### [`DenseCut.lean`](lean/unverified/DenseCut.lean)

**unverified (not standalone, imports `CleanTurns.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CleanTurns'

- `Hooks.cost` · line 23 · unverified · axioms unavailable

```lean
lemma Hooks.cost (h : Hooks X Y U E S t₁ t₂ f g Q)
    (w : Ramp joint H₁ B) (hv : B ≤ V) (hu : H₁ V ≤ U) (F : ℕ → ℕ) (A R₁ : ℕ) :
    totalFee (incident g) (chargeAt F A R₁) S 1 ≤ cutCost F A R₁ E V (H₁ U)
```

- `Hooks.thick` · line 37 · unverified · axioms unavailable

```lean
lemma Hooks.thick (h : Hooks X Y U E S t₁ t₂ f g Q)
    (w : Ramp joint H₁ B) (hv : B ≤ V) (hu : H₁ V ≤ U)
    (hc : (d+1)*cutCost F A R₁ E V (H₁ U) < S.card) :
    ∃ T₁, T₁.Nonempty ∧ Hooks X Y U E T₁ t₁ t₂ f g Q ∧
      ∀ i ∈ T₁, ∀ p ∈ incident g i 0, d * chargeAt F A R₁ p <
        (T₁.filter fun j => p ∈ incident g j 0).card
```

- `Hook.quad` · line 72 · unverified · axioms unavailable

```lean
lemma Hook.quad (h : Hook (badPrimes F A X Y R₁) U i j k)
    (hb : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hv : B ≤ V) (hv' : H₁ V ≤ U)
    (hs : CutWalk X Y U t u) (hi : t < i) (hk : k < u) :
    CrossQuad A R₁ V U (H₁ U) (joint i) (joint j) (joint (j+1)) (joint (k+1))
```

- `Hooks.dense` · line 99 · unverified · axioms unavailable

```lean
lemma Hooks.dense (h : Hooks X Y U (badPrimes F A X Y R₁) S t₁ t₂ f g Q)
    (hb : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hv : B ≤ V) (hv' : H₁ V ≤ U) (hy : H₁ U ≤ Y)
    (hc : (d+1)*cutCost F A R₁ (badPrimes F A X Y R₁) V (H₁ U) < S.card) :
    DenseCut A R₁ V U (H₁ U) d
```

### [`Density.lean`](lean/Density.lean)

**verified (not standalone, imports `Charged.lean`).**

- `Shift32.blemish_small` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.blemish_small {A U V W q l i m : ℕ} (sc : Scale A U V W) (hw : W < q) (h : Shared q i) (hle : a (i + 1) ≤ q ^ l)
  (hm : m ∈ smallSet A q (a (i + 1))) : Blemish U V l (m, q)
```

- `Shift32.count_small_sum` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_small_sum {A U V l : ℕ} (Q : Finset ℕ) (Y : ℕ → ℕ)
  (h : ∀ q ∈ Q, ∀ m ∈ smallSet A q (Y q), Blemish U V l (m, q)) :
  ∑ q ∈ Q, (smallSet A q (Y q)).card ≤ l * Nat.card (Returns U V)
```

- `Shift32.fiber_surplus` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fiber_surplus {A k : ℕ} (S : Finset ℕ) (q Y : ℕ)
  (h : ∀ i ∈ S, joint i = q → OMA.S_oeis_a257315.a (i + 1) ≤ Y ∧ Shared q i ∧ q ^ 2 < OMA.S_oeis_a257315.a (i + 1))
  (hn : (k + 1) * (smallSet A q Y).card < {i ∈ S | joint i = q}.card) : Surplus A q Y k
```

- `Shift32.concentrated_on` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.concentrated_on {A l k e : ℕ} (sc : Scale A (A ^ l) ((A ^ l) ^ l) (A ^ l ^ 3))
  (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l)) (S : Finset ℕ) (hs : (k + 1) * l * retCount l A < S.card)
  (hp :
    ∀ i ∈ S, A ^ l ^ 3 < joint i ∧ joint i ≤ A ^ e ∧ Shared (joint i) i ∧ joint i ^ 2 < OMA.S_oeis_a257315.a (i + 1)) :
  ∃ i ∈ S, Surplus A (joint i) (a (i + 1)) k
```

- `Shift32.concentrated` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.concentrated {A l k e : ℕ} (sc : Scale A (A ^ l) ((A ^ l) ^ l) (A ^ l ^ 3))
  (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l)) (S : Finset ℕ) (hs : (k + 1) * l * retCount l A < S.card)
  (hp : ∀ i ∈ S, JointBand A l e i) : ∃ i ∈ S, Surplus A (joint i) (a (i + 1)) k
```

- `Shift32.density_limit` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.density_limit {B l : ℕ} (h : ¬Perm) (hl : 1 ≤ l) (hc : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l)) (k : ℕ) :
  Concentration l (l ^ (3 + (k + 1) * l)) k
```

- `Shift32.density_obstruction` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.density_obstruction (h : ¬Perm) : ∃ l ≥ 1, ∀ (k : ℕ), Concentration l (l ^ (3 + (k + 1) * l)) k
```

- `Shift32.perm_of_density` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.perm_of_density (h : ∀ l ≥ 1, ∃ k, ¬Concentration l (l ^ (3 + (k + 1) * l)) k) : Perm
```

### [`Down.lean`](lean/Down.lean)

**verified (not standalone, imports `RunEscape.lean`).**

- `Shift32.eventually_level` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.eventually_level {l : ℕ} (hn : ¬Perm) (hl : 2 ≤ l) (U : ℕ) : ∃ N ≥ 2, ∀ i ≥ N, U < level l i
```

- `Shift32.downs_finite` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.downs_finite {l : ℕ} (hn : ¬Perm) (hl : 2 ≤ l) (U : ℕ) : {i | GoesDown l U i}.Finite
```

- `Shift32.tally_levels` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.tally_levels {N : ℕ} (l U : ℕ) (hU : level l 2 ≤ U) (hN : 2 ≤ N) :
  (Finset.filter (GoesUp l U) (Finset.range N)).card =
    (Finset.filter (GoesDown l U) (Finset.range N)).card + if U < level l N then 1 else 0
```

- `Shift32.upward_set` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.upward_set {U l : ℕ} (hn : ¬Perm) (hl : 2 ≤ l) (hU : level l 2 ≤ U) :
  ∃ S, S.card = downCount l U + 1 ∧ ∀ i ∈ S, GoesUp l U i
```

- `Shift32.height_strict` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.height_strict {x y : ℕ} (hx : 1 < x) (hxy : x < y) : height x < height y
```

- `Shift32.GoesUp.change` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GoesUp.change {U l i : ℕ} (hl : 2 ≤ l) (h : GoesUp l U i) : joint i ≤ U ∧ U < joint (i + 1) ∧ U < a (i + 1)
```

- `Shift32.BandRise.toRunRise` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.toRunRise {l X U i : ℕ} (self : BandRise l X U i) : RunRise l i
```

- `Shift32.BandRise.big` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.big {l X U i : ℕ} (self : BandRise l X U i) : X ^ l < joint i
```

- `Shift32.BandRise.small` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.small {l X U i : ℕ} (self : BandRise l X U i) : joint i ≤ U
```

- `Shift32.BandRise.below` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.below {l X U i : ℕ} (self : BandRise l X U i) : priorPrime i ≤ U
```

- `Shift32.BandRise.above` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.above {l X U i : ℕ} (self : BandRise l X U i) : X < priorPrime i
```

- `Shift32.BandRise.crosses` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.crosses {l X U i : ℕ} (self : BandRise l X U i) : U < joint (i + 1)
```

- `Shift32.GoesUp.band` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GoesUp.band {B U X l i : ℕ} (hr : Regime l B) (hx : B ≤ X) (hx' : joint 2 ≤ X) (hu : (X ^ l) ^ l ≤ U)
  (h : GoesUp l U i) : BandRise l X U i
```

### [`DownBudget.lean`](lean/DownBudget.lean)

**verified (not standalone, imports `DownCost.lean`).**

- `Shift32.DownBudget.large` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.DownBudget.large {l m K e M V N : ℕ} {P : Finset ℕ} {Y : ℕ → ℕ} (self : DownBudget l m K e M V N P Y) (p : ℕ) :
  p ∈ P → M < p ∧ p ≤ V ∧ Reaches N p (Y p) ∧ Y p ≤ p ^ l
```

- `Shift32.DownBudget.tall` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.DownBudget.tall {l m K e M V N : ℕ} {P : Finset ℕ} {Y : ℕ → ℕ} (self : DownBudget l m K e M V N P Y) (p : ℕ) :
  p ∈ P → (hotSet m p (Y p)).card ≤ K * (dirty e p (Y p)).card
```

- `Shift32.DownBudget.contains` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.DownBudget.contains {l m K e M V N : ℕ} {P : Finset ℕ} {Y : ℕ → ℕ} (self : DownBudget l m K e M V N P Y)
  (i : ℕ) : 2 ≤ i → i < N → M < joint i → joint i ≤ V → joint i ∈ P ∧ OMA.S_oeis_a257315.a (i + 1) ≤ Y (joint i)
```

- `Shift32.make_down_budget` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.make_down_budget {B l m e K M : ℕ} (hr : Regime l B) (hm : B ≤ M) (hh : HighCap e m K M) (N V : ℕ) :
  ∃ P Y, DownBudget l m K e M V N P Y
```

- `Shift32.DownBudget.high_count` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.DownBudget.high_count {V l m e K N M : ℕ} {P : Finset ℕ} {Yf : ℕ → ℕ} (hb : DownBudget l m K e M V N P Yf)
  (T : Finset ℕ) (ht : ∀ j ∈ T, ToHigh m j ∧ j < N ∧ M < joint j ∧ joint j ≤ V) :
  T.card ≤ K * ∑ p ∈ P, (dirty e p (Yf p)).card
```

- `Shift32.DownBudget.low_count` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.DownBudget.low_count {V l m e K N M : ℕ} {P : Finset ℕ} {Yf : ℕ → ℕ} (hb : DownBudget l m K e M V N P Yf)
  (T : Finset ℕ) (hinj : Set.InjOn joint ↑T)
  (ht :
    ∀ i ∈ T, 2 ≤ i ∧ i < N ∧ M < joint i ∧ joint i ≤ V ∧ (dirty e (joint i) (OMA.S_oeis_a257315.a (i + 1))).card ≠ 0) :
  T.card ≤ ∑ p ∈ P, (dirty e p (Yf p)).card
```

### [`DownCost.lean`](lean/DownCost.lean)

**verified (not standalone, imports `Intervals.lean`).**

- `Shift32.dirty_down` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.dirty_down {A B Y l k e p E : ℕ} (hr : Regime l B) (ha : B ^ (l * l) ≤ A) (he : E * (l * l) ≤ e)
  (hap : A ^ l < p) (hpa : p ≤ A ^ E) (hk : 2 ≤ k) (hm : a (k + 1) ∈ dirty e p Y) : GoesDown l A k
```

- `Shift32.down_pool` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.down_pool {l : ℕ} (hn : ¬Perm) (hl : 2 ≤ l) (A : ℕ) :
  ∃ T, T.card ≤ downCount l A ∧ (∀ (k : ℕ), GoesDown l A k → OMA.S_oeis_a257315.a (k + 1) ∈ T) ∧ ∀ m ∈ T, 0 < m
```

- `Shift32.dirty_in_pool` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.dirty_in_pool {A B Y l e N p E : ℕ} (hr : Regime l B) (ha : B ^ (l * l) ≤ A) (he : E * (l * l) ≤ e)
  (hap : A ^ l < p) (hpa : p ≤ A ^ E) (hy : Reaches N p Y) (T : Finset ℕ)
  (ht : ∀ (k : ℕ), GoesDown l A k → OMA.S_oeis_a257315.a (k + 1) ∈ T) : dirty e p Y ⊆ T
```

- `Shift32.down_total` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.down_total {A B l e N E : ℕ} (hn : ¬Perm) (hr : Regime l B) (ha : B ^ (l * l) ≤ A) (he : E * (l * l) ≤ e)
  (P : Finset ℕ) (Y : ℕ → ℕ) (h : ∀ p ∈ P, A ^ l < p ∧ p ≤ A ^ E ∧ Reaches N p (Y p) ∧ Y p ≤ p ^ l) :
  ∑ p ∈ P, (dirty e p (Y p)).card ≤ l * downCount l A
```

### [`Due.lean`](lean/unverified/Due.lean)

**unverified (not standalone, imports `Sites.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sites'

- `mem_dues` · line 22 · unverified · axioms unavailable

```lean
lemma mem_dues : m ∈ dues e x y ↔ Due e x y m
```

- `large_factor_eq` · line 27 · unverified · axioms unavailable

```lean
lemma large_factor_eq (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ m) (hd' : q ∣ m) (hb : m ≤ p^2) (hb' : m ≤ q^2) : p = q
```

- `SeparatedSources.dues` · line 37 · unverified · axioms unavailable

```lean
lemma SeparatedSources.dues (h : SeparatedSources S) (e : ℕ) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (fun i => Shift32.dues e (a i) (a (i+1)))
```

- `Site.payment` · line 54 · unverified · axioms unavailable

```lean
lemma Site.payment (h : Site l M H R i) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) (he : e ≤ 2*l^3) (hd : Due e (a i) (a (i+1)) m) :
    ∃ k, PaidDrop H R l e m k
```

### [`ExitWindow.lean`](lean/ExitWindow.lean)

**verified (not standalone, imports `FirstReturn.lean`).**

- `Shift32.ExitPrime.active` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExitPrime.active {Y l p : ℕ} (h : ExitPrime l Y p) : Participates p
```

- `Shift32.ExitPrime.range` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExitPrime.range {B Y l p : ℕ} (h : ExitPrime l Y p) (hr : Regime l B) (hy : B ≤ Y) : Y < p ∧ p ≤ Y ^ l
```

- `Shift32.exit_family` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.exit_family (l Y : ℕ) : ∃ P, P.card = exitNumber l Y ∧ ∀ p ∈ P, ExitPrime l Y p
```

- `Shift32.ExitWitness.prime` · line 36 · verified · axioms `propext`

```lean
Shift32.ExitWitness.prime {l b Y p : ℕ} (self : ExitWitness l b Y p) : Nat.Prime p
```

- `Shift32.ExitWitness.lo` · line 37 · verified · axioms `propext`

```lean
Shift32.ExitWitness.lo {l b Y p : ℕ} (self : ExitWitness l b Y p) : Y < p
```

- `Shift32.ExitWitness.hi` · line 38 · verified · axioms `propext`

```lean
Shift32.ExitWitness.hi {l b Y p : ℕ} (self : ExitWitness l b Y p) : p ≤ Y ^ l
```

- `Shift32.ExitWitness.pair` · line 39 · verified · axioms `propext`

```lean
Shift32.ExitWitness.pair {l b Y p : ℕ} (self : ExitWitness l b Y p) :
  ∃ v w,
    Nat.Prime (v - 32) ∧
      Nat.Prime (w - 32) ∧
        v ≠ w ∧
          p ∣ v ∧
            p * Y < v ∧
              v ≤ p ^ l ∧
                Y ^ l < w ∧
                  w ≤ p ^ l ∧
                    ClearTo b p v ∧
                      (∃ r, Nat.Prime r ∧ r ∣ v ∧ r ∣ w) ∧
                        ∀ (s : ℕ), Nat.Prime s → s ∣ v → Y < s ∧ w ≤ s ^ l ∧ ClearTo b s w
```

- `Shift32.ExitPrime.witness` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExitPrime.witness {B Y l p b D : ℕ} (h : ExitPrime l Y p) (hr : Regime l B) (hy : B ≤ Y) (hs : Sealed b D)
  (hd : D ≤ Y) : ExitWitness l b Y p
```

- `Shift32.base_minimum` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.base_minimum (l M : ℕ) : ∃ X ≥ M, BaseMinimum l X
```

- `Shift32.Hit.desert_of_not` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Hit.desert_of_not {X e p : ℕ} (he : p ≤ X ^ e) (hne : e ≠ 0) (h : ¬Hit X p) : Desert e p
```

- `Shift32.BaseMinimum.good` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BaseMinimum.good {B X Y l : ℕ} (h : BaseMinimum l X) (hr : Regime l B) (hx : B ≤ X) (hy : X ^ l ≤ Y) :
  ∃ p, ExitPrime l Y p ∧ ¬Hit X p
```

- `Shift32.early_exceptions` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.early_exceptions {B X l : ℕ} (hr : Regime l B) (hx : B ≤ X) :
  ∃ R, R.card < exitNumber l X ∧ ∀ (r : ℕ), r ∈ R ↔ EarlyHit l X r
```

- `Shift32.BaseMinimum.families` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BaseMinimum.families {B X l b D : ℕ} (h : BaseMinimum l X) (hr : Regime l B) (hx : B ≤ X) (hs : Sealed b D)
  (hd : D ≤ X) :
  ∃ R,
    (∀ (r : ℕ), r ∈ R ↔ EarlyHit l X r) ∧
      ∀ Y ≥ X ^ l,
        ∃ P,
          R.card < P.card ∧ exitNumber l X ≤ P.card ∧ ∀ p ∈ P, ExitWitness l b Y p ∧ ExitPrime l Y p ∧ (Hit X p ↔ p ∈ R)
```

- `Shift32.BaseMinimum.many` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BaseMinimum.many {B X l b D : ℕ} (h : BaseMinimum l X) (hr : Regime l B) (hx : B ≤ X) (hs : Sealed b D)
  (hd : D ≤ X) :
  ∃ P,
    exitNumber l X < P.card ∧
      ∀ p ∈ P, X ^ l < p ∧ p ≤ X ^ l ^ 3 ∧ Desert (l ^ 3) p ∧ ∃ Y, ExitPrime l Y p ∧ ExitWitness l b Y p
```

### [`ExtraRise.lean`](lean/unverified/ExtraRise.lean)

**unverified (not standalone, imports `FFee.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FFee'

- `SimpleRise.unique` · line 18 · unverified · axioms unavailable

```lean
lemma SimpleRise.unique (h : SimpleRise U i) (h' : SimpleRise U j) (he : joint i = joint j) :
    i = j
```

- `FUp.source` · line 32 · unverified · axioms unavailable

```lean
lemma FUp.source (h : FUp (V^l) i) (hr : Regime l B) (hv : B ≤ V)
    (hs : s.Prime) (hd : s ∣ a i) :
    V < s ∧ s ≤ V^l ∧ a (i+1) ≤ s^l
```

- `FUp.own` · line 45 · unverified · axioms unavailable

```lean
lemma FUp.own (h : FUp (V^l) i) (hr : Regime l B) (hv : B ≤ V) :
    V < joint i ∧ joint i ≤ V^l ∧ a (i+1) ≤ joint i^l
```

- `FUp.super` · line 50 · unverified · axioms unavailable

```lean
lemma FUp.super (h : FUp U i) : (joint i)^2 < a (i+1)
```

- `ExtraRise.triple` · line 62 · unverified · axioms unavailable

```lean
lemma ExtraRise.triple (h : ExtraRise U i) :
    ∃ t, TripleRise U (joint i) (joint (i-1)) (a i) (a (i+1)) t
```

- `TripleRise.cubes` · line 92 · unverified · axioms unavailable

```lean
lemma TripleRise.cubes (h : TripleRise U p q x y t) (h1 : 2 ≤ p) :
    x.minFac^3 ≤ p*U
```

- `TripleRise.mul_bound` · line 101 · unverified · axioms unavailable

```lean
lemma TripleRise.mul_bound (h : TripleRise U p q x y t) :
    p^2*t ≤ p*U
```

- `TripleRise.power` · line 106 · unverified · axioms unavailable

```lean
lemma TripleRise.power (h : TripleRise U p q x y t) (hl : 2 ≤ l) (hp : 0 < p)
    (hy : y ≤ t^l) : p^(2*l) < y^(l-1)
```

- `ExtraRise.extra_dvd` · line 118 · unverified · axioms unavailable

```lean
lemma ExtraRise.extra_dvd (h : ExtraRise (V^l) i) (hr : Regime l B) (hv : B ≤ V)
    (ht : TripleRise (V^l) (joint i) (joint (i-1)) (a i) (a (i+1)) t) :
    V < t ∧ a (i+1) ≤ t^l
```

### [`FFee.lean`](lean/unverified/FFee.lean)

**unverified (not standalone, imports `RayCuts.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RayCuts'

- `fFee_total` · line 21 · unverified · axioms unavailable

```lean
lemma fFee_total (hnp : ¬Perm) (l U : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, fFee hnp l U p ≤ l*fCount U
```

- `fdown_of_term` · line 38 · unverified · axioms unavailable

```lean
lemma fdown_of_term (hr : Regime l B) (ha : B ≤ A) (hk : 1 ≤ k)
    (hp : p.Prime) (hd : p ∣ a k) (hgt : A^l < p) (hs : Small A (a k)) :
    FDown (A^l) k
```

- `small_fFee` · line 57 · unverified · axioms unavailable

```lean
lemma small_fFee (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hgt : A^l < p) :
    (smallSet A p (a (i+1))).card ≤ fFee hnp l (A^l) p
```

- `fmin_power` · line 79 · unverified · axioms unavailable

```lean
lemma fmin_power (l M : ℕ) : ∃ A ≥ M, ∀ V ≥ A, fCount (A^l) ≤ fCount (V^l)
```

- `fFee_split` · line 85 · unverified · axioms unavailable

```lean
lemma fFee_split (hnp : ¬Perm) (l A : ℕ) (h1 : X ≤ V) (h2 : V ≤ Y) :
    ∑ p ∈ Finset.Ioc X Y, fFee hnp l A p = (∑ p ∈ Finset.Ioc X V, fFee hnp l A p) +
      ∑ p ∈ Finset.Ioc V Y, fFee hnp l A p
```

- `levelF_step` · line 101 · unverified · axioms unavailable

```lean
lemma levelF_step (l S j : ℕ) : levelF l S (j+1) = (levelF l S j)^l
```

- `levelF_mono` · line 105 · unverified · axioms unavailable

```lean
lemma levelF_mono (hl : 2 ≤ l) (S : ℕ) : Monotone (levelF l S)
```

- `fFee_required` · line 111 · unverified · axioms unavailable

```lean
lemma fFee_required (hnp : ¬Perm) (hl : 2 ≤ l) (S : ℕ)
    (h : ∀ j < n, K ≤ d * ∑ p ∈ Finset.Ioc (levelF l S j) (levelF l S (j+1)), fFee hnp l S p) :
    n*K ≤ d * ∑ p ∈ Finset.Ioc S (levelF l S n), fFee hnp l S p
```

- `cheap_flevel` · line 126 · unverified · axioms unavailable

```lean
lemma cheap_flevel (hnp : ¬Perm) (hl : 2 ≤ l) (S d : ℕ) :
    ∃ V ≥ S, V ≤ levelF l S (riseDepth l d) ∧
    (4*(d+1)+1)*(∑ p ∈ Finset.Ioc V (V^l), fFee hnp l S p) < fCount S+1
```

### [`Face.lean`](lean/Face.lean)

**verified (not standalone, imports `CombineCost.lean`).**

- `Shift32.face_mul` · line 8 · verified · axioms `propext`

```lean
Shift32.face_mul {t p : ℕ} (hp : 0 < p) : face p (p * t) = max p t
```

- `Shift32.face_lo` · line 11 · verified · axioms `propext`

```lean
Shift32.face_lo (p x : ℕ) : p ≤ face p x
```

- `Shift32.face_hi` · line 13 · verified · axioms `propext`

```lean
Shift32.face_hi {p x : ℕ} (hx : 0 < x) (hd : p ∣ x) : face p x ≤ x
```

- `Shift32.face_square` · line 16 · verified · axioms `propext`

```lean
Shift32.face_square {p x : ℕ} (hd : p ∣ x) : x ≤ face p x ^ 2
```

- `Shift32.face_mono` · line 21 · verified · axioms `propext`

```lean
Shift32.face_mono {x y : ℕ} (p : ℕ) (h : x ≤ y) : face p x ≤ face p y
```

- `Shift32.prime_le_face` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.prime_le_face {r p x : ℕ} (hx : 0 < x) (hp : Nat.Prime p) (hd : p ∣ x) (hr : Nat.Prime r) (hdr : r ∣ x) :
  r ≤ face p x
```

- `Shift32.climb_nonneg` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.climb_nonneg (i : ℕ) : 0 ≤ climb i
```

- `Shift32.fall_nonneg` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fall_nonneg (i : ℕ) : 0 ≤ fall i
```

- `Shift32.entering` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.entering {i : ℕ} (hi : 3 ≤ i) : Nat.Prime (joint (i - 1)) ∧ joint (i - 1) ∣ a i
```

- `Shift32.incoming_bounds` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.incoming_bounds {i : ℕ} (hi : 3 ≤ i) : 1 < incoming i ∧ incoming i ≤ a i ∧ a i ≤ incoming i ^ 2
```

- `Shift32.joint_le_incoming` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.joint_le_incoming {i : ℕ} (hi : 3 ≤ i) : joint i ≤ incoming i
```

- `Shift32.incoming_next` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.incoming_next (i : ℕ) : incoming (i + 1) = face (joint i) (a (i + 1))
```

- `Shift32.climb_spec` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.climb_spec {i : ℕ} (hi : 3 ≤ i) (hg : 0 < climb i) :
  incoming i < incoming (i + 1) ∧
    a (i + 1) = joint i * incoming (i + 1) ∧
      joint i ^ 2 < a (i + 1) ∧ climb i = height (incoming (i + 1)) - height (incoming i)
```

- `Shift32.incoming_change` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.incoming_change (i : ℕ) : height (incoming (i + 1)) - height (incoming i) = climb i - fall i
```

- `Shift32.incoming_telescope` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.incoming_telescope (N : ℕ) :
  height (incoming N) - height (incoming 0) = ∑ i ∈ Finset.range N, climb i - ∑ i ∈ Finset.range N, fall i
```

- `Shift32.climb_cap` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.climb_cap {B l i : ℕ} (hr : Regime l B) (hi : 3 ≤ i) (hb : B ≤ joint i) : climb i ≤ Real.log ↑l
```

- `Shift32.switch_shape` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.switch_shape {i : ℕ} (hi : 3 ≤ i) (hsw : Switch i) :
  joint i < joint (i - 1) ∧
    ∃ t ≥ 2, a i = joint (i - 1) * (joint i * t) ∧ joint i * t ≤ incoming i ∧ incoming i < joint (i - 1) * t
```

- `Shift32.turn_of_switch` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.turn_of_switch {B l i : ℕ} (hr : Regime l B) (hi : 3 ≤ i) (hg : 0 < climb i) (hsw : Switch i)
  (hb : B ^ l < joint i) : Turn l (joint i) i
```

### [`FactorWords.lean`](lean/FactorWords.lean)

**verified (not standalone, imports `SpikeArithmetic.lean`).**

- `Shift32.factor_one` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.factor_one (P : Finset ℕ) (n : ℕ) : 1 ∈ factorWords P n
```

- `Shift32.factor_size` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.factor_size (P : Finset ℕ) (n : ℕ) : (factorWords P n).card ≤ (P.card + 1) ^ n
```

- `Shift32.word_of_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.word_of_bound {c l e p : ℕ} (P : Finset ℕ) (hp : 0 < p) (hl : 0 < l) (hc : 0 < c)
  (hbig : ∀ (s : ℕ), Nat.Prime s → s ∣ c → s ∈ P ∧ p < s ^ l) (he : c ^ l ≤ p ^ e) : c ∈ factorWords P e
```

- `Shift32.RootReach.avoid` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.RootReach.avoid {c s p b : ℕ} (hr : RootReach b p) (hb : 35 ≤ b) (hh : RootHit p c) (hs : Nat.Prime s)
  (hd : s ∣ c) : b < s ∧ Odd s
```

- `Shift32.odd_large_factor` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.odd_large_factor {c n s p b L : ℕ} (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hr : RootReach b p) (hb : 35 ≤ b)
  (hn : 2 ≤ n) (hh : RootHit p c) (hno : ¬RootRegular b n p c) (hs : Nat.Prime s) (hd : s ∣ c) :
  b < s ∧
    Odd s ∧
      p < s ^ (2 * L) ∧
        s ^ 2 ≤ p ∧
          MissingSmall b n (p * c) s ∧
            ∀ (z : ℕ), Nat.Prime z → s ∣ z + 32 → Small b (z + 32) → s ^ (3 * n) < (z + 32) ^ (n + 1)
```

- `Shift32.collect_rare` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.collect_rare {n p b L : ℕ} (hL : 1 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hr : RootReach b p)
  (hb : 35 ≤ b) (hn : 2 ≤ n) :
  ∃ E, (∀ s ∈ E, RareFactor b n L p s) ∧ (rootHits p).card ≤ (regularHits b n p).card + (E.card + 1) ^ L
```

- `Shift32.root_distribution` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.root_distribution (hn : ¬Perm) :
  ∃ l ≥ 2,
    ∃ L ≥ 1,
      ∀ n ≥ 2,
        ∃ K ≥ 1,
          ∀ b ≥ 35,
            ∀ (M : ℕ),
              ∃ p > M,
                RootReach b p ∧
                  ∃ S E,
                    RootFan l b p S ∧
                      (∀ s ∈ E, RareFactor b n L p s) ∧ (rootHits p).card ≤ K * (S.card + 1) + (E.card + 1) ^ L
```

### [`Factors.lean`](lean/Factors.lean)

**verified (not standalone, imports `Uniform.lean`).**

- `Shift32.departure_record` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.departure_record {N U V A q : ℕ} (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V) (ctrl : Control A U) (han : A ≤ N)
  (hq : V < q) (hla : Departs N q) (hh : Hit A q) : Recorded A U V q
```

- `Shift32.depart_missing` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.depart_missing {U V A e K : ℕ} {α : Type} [Fintype α] (he : 0 < e) (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V)
  (hctrl : Control A U) (f : α → ℕ) (hf : Function.Injective f)
  (hh : ∀ (x : α), V < f x ∧ f x ≤ A ^ e ∧ Nat.Prime (f x) ∧ Departs A (f x))
  (hc : K + Nat.card (Records A U V) ≤ Fintype.card α) :
  ∃ S, K ≤ S.card ∧ ∀ q ∈ S, A < q ∧ q ≤ A ^ e ∧ Nat.Prime q ∧ Desert e q
```

- `Shift32.Limitation.depart_capacity` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Limitation.depart_capacity {A l B K : ℕ} (h : Limitation l B K) (ha : B ≤ A) {α : Type} [Fintype α] (f : α → ℕ)
  (hf : Function.Injective f)
  (hh : ∀ (x : α), (A ^ l) ^ l < f x ∧ f x ≤ A ^ l ^ 11 ∧ Nat.Prime (f x) ∧ Departs A (f x)) :
  Fintype.card α < K + nrec l A
```

- `Shift32.Limitation.moderate` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Limitation.moderate {A q i l B K : ℕ} (h : Limitation l B K) (ha : B ≤ A) (hm : Moderate l A i)
  (hq : Nat.Prime q) (hd : q ∣ a i) : (A ^ l) ^ l < q ∧ q ≤ A ^ l ^ 11 ∧ Nat.Prime q ∧ Departs A q
```

- `Shift32.Limitation.few_factors` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Limitation.few_factors {l B K : ℕ} (h : Limitation l B K) :
  ∃ C, ∀ A ≥ B, ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q ∧ ∃ i, Moderate l A i ∧ q ∣ OMA.S_oeis_a257315.a i) → S.card ≤ C
```

### [`Fallen.lean`](lean/Fallen.lean)

**verified (not standalone, imports `ManySweeps.lean`).**

- `Shift32.mem_fallen` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_fallen {A c p : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} : c ∈ fallen F A R₁ p ↔ c ≤ R₁ ∧ ∃ i, a (↑i + 1) = p * c
```

- `Shift32.Ramp.cost_le` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Ramp.cost_le {A C : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} {S : Finset ℕ} (w : Ramp joint F C) (ha : C ≤ A)
  (hr : R₁ ^ 4 ≤ A ^ 5) (hs : ∀ p ∈ S, A < p ∧ Nat.Prime p) :
  ∑ p ∈ S, (fallen F A R₁ p).card ≤ 2 * Nat.card (Falls joint F A)
```

- `Shift32.mem_defects` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_defects {A c r p : ℕ} : c ∈ defects A p r ↔ c ≤ r ∧ 2 ≤ c ∧ Nat.Prime (p * c - 32) ∧ ¬(A < c ∧ Nat.Prime c)
```

- `Shift32.SweepBand.defects_le` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.defects_le {A X Y i e r K C p : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} (h : SweepBand F C A X Y R₁ K)
  (w : Ramp joint F C) (he : 1 ≤ e) (hp : ∀ (U : ℕ), F U ^ e ≤ U ^ (e + 1)) (hs : Shared p i) (hl : X < p)
  (heq : a (i + 1) = p * r) (hu : r ≤ R₁) : (defects A p r).card ≤ (fallen F A R₁ p).card
```

- `Shift32.PureEdge.no_defects` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PureEdge.no_defects {A Y r p : ℕ} (h : PureEdge A Y p r) : (defects A p r).card = 0
```

### [`Fast.lean`](lean/Fast.lean)

**verified (not standalone, imports `Outer.lean`).**

- `Shift32.lg_pos` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_pos {x : ℕ} (h : 1 < x) : 0 < lg x
```

- `Shift32.lg_le` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_le {x y : ℕ} (h : 0 < x) (h' : x ≤ y) : lg x ≤ lg y
```

- `Shift32.lg_lt` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_lt {x y : ℕ} (h : 0 < x) (h' : x < y) : lg x < lg y
```

- `Shift32.lt_of_lg` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lt_of_lg {x y : ℕ} (h : 0 < y) (h' : lg x < lg y) : x < y
```

- `Shift32.le_of_lg` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.le_of_lg {x y : ℕ} (h : 0 < y) (h' : lg x ≤ lg y) : x ≤ y
```

- `Shift32.lg_prod` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_prod {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : lg (x * y) = lg x + lg y
```

- `Shift32.lg_pow` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_pow (x k : ℕ) : lg (x ^ k) = ↑k * lg x
```

- `Shift32.lg_pow_le` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_pow_le {i j x y : ℕ} (hx : 0 < x) (h : x ^ i ≤ y ^ j) : ↑i * lg x ≤ ↑j * lg y
```

- `Shift32.fast_of_no_gap` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fast_of_no_gap {b : ℕ} (hn : ¬Perm) (hg : ¬FastGaps b) : ∃ B, FastControl B
```

- `Shift32.FastControl.big` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastControl.big {B i p : ℕ} (h : FastControl B) (hi : 2 ≤ i) (hp : B ≤ p) (hd : p ∣ a i) :
  17 * lg (a (i + 1)) ≤ 41 * lg p
```

- `Shift32.lg_bound` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.lg_bound {B p : ℕ} (hb : 35 ≤ B) (hp : B ^ 10 ≤ p) : B ≤ p ∧ 10 * lg B ≤ lg p
```

- `Shift32.margin_pos` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.margin_pos : 0 < margin
```

- `Shift32.margin_le` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.margin_le {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : 24 * lg y ≤ 17 * lg x) : margin ≤ height x - height y
```

- `Shift32.double_margin_le` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.double_margin_le {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : 24 ^ 2 * lg y ≤ 17 ^ 2 * lg x) :
  2 * margin ≤ height x - height y
```

- `Shift32.margin_upper` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.margin_upper {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : 17 * lg y ≤ 24 * lg x) : height y - height x ≤ margin
```

- `Shift32.FastControl.no_switch` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastControl.no_switch {B i : ℕ} (h : FastControl B) (hi : 3 ≤ i) (hg : 0 < climb i) (hb : B ^ 10 ≤ joint i) :
  ¬Switch i
```

- `Shift32.FastControl.top` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastControl.top {B i : ℕ} (h : FastControl B) (hi : 3 ≤ i) (hg : 0 < climb i) (hb : B ≤ joint i) :
  17 * lg (incoming (i + 1)) ≤ 24 * lg (joint i)
```

- `Shift32.FastControl.peak` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastControl.peak {B i : ℕ} (h : FastControl B) (hi : 3 ≤ i) (hg : 0 < climb i) (hb : B ^ 10 ≤ joint i) :
  climb i ≤ margin
```

- `Shift32.FastControl.sum_climbs` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FastControl.sum_climbs {B p : ℕ} (h : FastControl B) (hb : B ^ 10 ≤ p) (S : Finset ℕ)
  (hh : ∀ i ∈ S, 3 ≤ i ∧ 0 < climb i ∧ joint i = p) : ∑ i ∈ S, climb i ≤ margin
```

### [`Fast451.lean`](lean/Fast451.lean)

**verified (not standalone, imports `Base.lean`).**

- `Shift32.Prefix.checkDiv_spec` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.checkDiv_spec (x k d : ℕ) (hd : 2 ≤ d) (hk : x ≤ d + k) :
  checkDiv x k d = true ↔ ∀ (e : ℕ), d ≤ e → e * e ≤ x → ¬e ∣ x
```

- `Shift32.Prefix.primeTest_spec` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.primeTest_spec (x : ℕ) : primeTest x = true ↔ Nat.Prime x
```

- `Shift32.Prefix.follows` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.follows {n : ℕ} (hn : 2 ≤ n) : L n = a (n + 1) :: L (n - 1)
```

- `Shift32.Prefix.floorAt_spec` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.floorAt_spec (n f j : ℕ) :
  floorAt (L n) f j = 0 ∨ ∃ i, 2 ≤ i ∧ i ≤ n ∧ f ∣ a i ∧ floorAt (L n) f j = a (i + 1)
```

- `Shift32.Prefix.floor_le` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.floor_le {n f : ℕ} (hn : 2 ≤ n) (hf : Nat.Prime f) (j : ℕ) (hd : f ∣ a (n + 1)) :
  floorAt (L (n - 1)) f j < a (n + 1)
```

- `Shift32.Prefix.multiples_spec` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.multiples_spec {l : List ℕ} {f k lo : ℕ} (h : multiples l f lo k = true) (t : ℕ) :
  1 ≤ t → t ≤ k → lo < f * t → Nat.Prime (f * t - 32) → f * t ∈ l
```

- `Shift32.Prefix.factor_mem` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.factor_mem {q : ℕ} (hq : Nat.Prime q) {fs : List ℕ} (hp : fs.all primeTest = true) (hd : q ∣ fs.prod) :
  q ∈ fs
```

- `Shift32.Prefix.stepTest_spec` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.stepTest_spec {n m : ℕ} {fs : List (ℕ × ℕ)} (hn : 2 ≤ n) (h : stepTest (L (n - 1)) fs m = true) :
  a (n + 1) = m
```

- `Shift32.Prefix.trace_spec` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.trace_spec {n : ℕ} (hn : 2 ≤ n) {t : Trace} (h : checkTrace (L (n - 1)) t = true) (m : ℕ) :
  m ∈ List.map Prod.snd t → ∃ i, n < i ∧ i ≤ n + List.length t ∧ OMA.S_oeis_a257315.a i = m
```

- `Shift32.Prefix.checkCover_spec` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.checkCover_spec {l : List ℕ} {b : ℕ} (h : checkCover l b = true) {p : ℕ} (hp : Nat.Prime p)
  (hb : p < b) : p + 32 ∈ l
```

- `Shift32.Prefix.certificate_sound` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.certificate_sound {b : ℕ} {t : Trace} (h : certificate t b = true) (p : ℕ) (hp : Nat.Prime p)
  (hb : p < b) : ∃ i, 1 ≤ i ∧ i ≤ 2 + List.length t ∧ a i - 32 = p
```

- `Shift32.Prefix.cover_sample` · line 706 · verified · axioms `propext`

```lean
Shift32.Prefix.cover_sample : certificate sample 491 = true
```

- `Shift32.Prefix.finite_coverage` · line 709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.finite_coverage (p : ℕ) (hp : Nat.Prime p) (hb : p < 491) : ∃ i, 1 ≤ i ∧ i ≤ 451 ∧ a i - 32 = p
```

### [`FastLoss.lean`](lean/FastLoss.lean)

**verified (not standalone, imports `Bad.lean`).**

- `Shift32.Claim.divides` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Claim.divides {B i p : ℕ} (h : Claim B i p) : Nat.Prime p ∧ p ∣ a i
```

- `Shift32.Claim.cube` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Claim.cube {B i p : ℕ} (h : Claim B i p) : 0 < a i ∧ a i < p ^ 3
```

- `Shift32.claims_le_two` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.claims_le_two {B i : ℕ} (S : Finset ℕ) (h : ∀ q ∈ S, Claim B i q) : S.card ≤ 2
```

- `Shift32.Claim.pair` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Claim.pair {B q i p : ℕ} (h : Claim B i p) (h' : Claim B i q) (hne : p ≠ q) (hf : FastControl B) :
  2 * margin ≤ fall i
```

- `Shift32.claims_loss` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.claims_loss {B i : ℕ} (hf : FastControl B) (S : Finset ℕ) (h : ∀ q ∈ S, Claim B i q) : ∑ _q ∈ S, margin ≤ fall i
```

- `Shift32.total_claims_loss` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.total_claims_loss {B N : ℕ} (hf : FastControl B) (P : Finset ℕ) (h : ∀ p ∈ P, ∃ i ≤ N, Claim B i p) :
  ∑ _p ∈ P, margin ≤ ∑ i ∈ Finset.range (N + 1), fall i
```

- `Shift32.fast_balance` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fast_balance {B N : ℕ} (hf : FastControl B) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
  (hh : ∀ i ∈ S, 3 ≤ i ∧ B ^ 10 ≤ joint i ∧ (0 < climb i → BadCovered i)) :
  ∑ i ∈ S, climb i ≤ ∑ i ∈ Finset.range (N + 1), fall i
```

- `Shift32.fast_unbounded` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fast_unbounded {B t : ℕ} (hn : ¬Perm) (hf : FastControl B) (hT : 3 ≤ t) (hb : ∀ i ≥ t, B ^ 10 ≤ joint i)
  (C : ℝ) : ∃ N ≥ t, C < ∑ i ∈ {i ∈ Finset.range N | ¬i < t} with ¬BadCovered i, climb i
```

- `Shift32.fast_uncovered` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fast_uncovered {B : ℕ} (hn : ¬Perm) (hf : FastControl B) (D : ℕ) :
  ∃ i ≥ 3, D < joint i ∧ B ^ 10 ≤ joint i ∧ 0 < climb i ∧ ¬BadCovered i
```

- `Shift32.open_partner` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.open_partner {B i : ℕ} (hf : FastControl B) (hi : 3 ≤ i) (hb : B ^ 10 ≤ joint i) (hg : 0 < climb i)
  (hh : ¬BadCovered i) : OpenPartner (joint i) (incoming (i + 1))
```

- `Shift32.explicit_alternative` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.explicit_alternative (hn : ¬Perm) : (∀ b ≥ 3, FastGaps b) ∨ ∀ (D : ℕ), ∃ p > D, ∃ r, OpenPartner p r
```

### [`FastVerified.lean`](lean/FastVerified.lean)

**verified (not standalone, imports `Base.lean`).**

- `Shift32.Prefix.checkDiv_spec` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.checkDiv_spec (x k d : ℕ) (hd : 2 ≤ d) (hk : x ≤ d + k) :
  checkDiv x k d = true ↔ ∀ (e : ℕ), d ≤ e → e * e ≤ x → ¬e ∣ x
```

- `Shift32.Prefix.primeTest_spec` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.primeTest_spec (x : ℕ) : primeTest x = true ↔ Nat.Prime x
```

- `Shift32.Prefix.follows` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.follows {n : ℕ} (hn : 2 ≤ n) : L n = a (n + 1) :: L (n - 1)
```

- `Shift32.Prefix.floorAt_spec` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.floorAt_spec (n f j : ℕ) :
  floorAt (L n) f j = 0 ∨ ∃ i, 2 ≤ i ∧ i ≤ n ∧ f ∣ a i ∧ floorAt (L n) f j = a (i + 1)
```

- `Shift32.Prefix.floor_le` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.floor_le {n f : ℕ} (hn : 2 ≤ n) (hf : Nat.Prime f) (j : ℕ) (hd : f ∣ a (n + 1)) :
  floorAt (L (n - 1)) f j < a (n + 1)
```

- `Shift32.Prefix.multiples_spec` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.multiples_spec {l : List ℕ} {f k lo : ℕ} (h : multiples l f lo k = true) (t : ℕ) :
  1 ≤ t → t ≤ k → lo < f * t → Nat.Prime (f * t - 32) → f * t ∈ l
```

- `Shift32.Prefix.factor_mem` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.factor_mem {q : ℕ} (hq : Nat.Prime q) {fs : List ℕ} (hp : fs.all primeTest = true) (hd : q ∣ fs.prod) :
  q ∈ fs
```

- `Shift32.Prefix.stepTest_spec` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.stepTest_spec {n m : ℕ} {fs : List (ℕ × ℕ)} (hn : 2 ≤ n) (h : stepTest (L (n - 1)) fs m = true) :
  a (n + 1) = m
```

- `Shift32.Prefix.trace_spec` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.trace_spec {n : ℕ} (hn : 2 ≤ n) {t : Trace} (h : checkTrace (L (n - 1)) t = true) (m : ℕ) :
  m ∈ List.map Prod.snd t → ∃ i, n < i ∧ i ≤ n + List.length t ∧ OMA.S_oeis_a257315.a i = m
```

- `Shift32.Prefix.checkCover_spec` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.checkCover_spec {l : List ℕ} {b : ℕ} (h : checkCover l b = true) {p : ℕ} (hp : Nat.Prime p)
  (hb : p < b) : p + 32 ∈ l
```

- `Shift32.Prefix.certificate_sound` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.certificate_sound {b : ℕ} {t : Trace} (h : certificate t b = true) (p : ℕ) (hp : Nat.Prime p)
  (hb : p < b) : ∃ i, 1 ≤ i ∧ i ≤ 2 + List.length t ∧ a i - 32 = p
```

- `Shift32.Prefix.cover_sample` · line 1684 · verified · axioms `propext`

```lean
Shift32.Prefix.cover_sample : certificate sample 797 = true
```

- `Shift32.Prefix.finite_coverage` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Prefix.finite_coverage (p : ℕ) (hp : Nat.Prime p) (hb : p < 797) : ∃ i, 1 ≤ i ∧ i ≤ 1406 ∧ a i - 32 = p
```

### [`Fault.lean`](lean/Fault.lean)

**verified (not standalone, imports `MarkBand.lean`).**

- `Shift32.MarkUp.fault` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.MarkUp.fault {B c i : ℕ} {H J : ℝ} (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
  (hh : SquareFault (joint i) c) : ∃ k, MarkDown J k ∧ LargestAt (joint i) k ∧ a k = joint i * c
```

- `Shift32.all_faults` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.all_faults {B : ℕ} (hn : ¬Perm) (hf : FastControl B) (J : ℝ) :
  (BandFaults B J).Finite ∧ (BandFaults B J).ncard ≤ markCount J
```

- `Shift32.multi_bound` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.multi_bound {B : ℕ} {J : ℝ} (hn : ¬Perm) (hf : FastControl B) (P : Finset ℕ)
  (hP : ∀ p ∈ P, BandSource B J p ∧ ¬OneFault p) : 2 * P.card ≤ markCount J
```

### [`FaultBand.lean`](lean/FaultBand.lean)

**verified (not standalone, imports `Fault.lean`).**

- `Shift32.MarkUp.nearly` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.MarkUp.nearly {B i : ℕ} {H J : ℝ} (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
  (hc : OneFault (joint i)) : NearlyPure H (joint i)
```

- `Shift32.mark_half` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mark_half {B : ℕ} {H J : ℝ} (hn : ¬Perm) (w : LogWindow B J H) (hf : FastControl B) :
  ∃ P, 2 * (markCount H + 1) ≤ markCount J + 2 * P.card ∧ ∀ p ∈ P, NearlyPure H p
```

- `Shift32.nearly_of_large` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.nearly_of_large {B : ℕ} (hn : ¬Perm) (hf : FastControl B) (hg : ∀ (K : ℕ), ∃ D, ∀ J > D, K ≤ markCount J) :
  ManyNearly
```

- `Shift32.recurring_minimum` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.recurring_minimum (K : ℕ) (hk : ∀ (D : ℝ), ∃ J > D, markCount J < K) :
  ∃ C, ∀ (D : ℝ), ∃ J > D, markCount J = C ∧ ∀ H ≥ J, C ≤ markCount H
```

- `Shift32.fault_cases` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fault_cases {B : ℕ} (hn : ¬Perm) (hf : FastControl B) : ManyNearly ∨ FewFaults B
```

- `Shift32.explicit_fault_alternatives` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.explicit_fault_alternatives (hn : ¬Perm) :
  (∀ b ≥ 3, FastGaps b) ∨
    PureWindows ∧ (∀ (D : ℕ), ∃ p > D, ∃ r, OpenPartner p r) ∧ ∃ B, FastControl B ∧ (ManyNearly ∨ FewFaults B)
```

### [`Feature.lean`](lean/unverified/Feature.lean)

**unverified (not standalone, imports `Fees.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Fees'

- `layerFee_mono` · line 13 · unverified · axioms unavailable

```lean
lemma layerFee_mono (h : T ⊆ S) (P : α → ℕ → Finset β) (w : β → ℕ) (j : ℕ) :
    layerFee P w T j ≤ layerFee P w S j
```

- `layerFee_save` · line 19 · unverified · axioms unavailable

```lean
lemma layerFee_save (h : T ⊆ S) (hp : ∃ i ∈ S, p ∈ P i j)
    (ht : ∀ i ∈ T, p ∉ P i j) (w : β → ℕ) :
    w p + layerFee P w T j ≤ layerFee P w S j
```

- `totalFee_save` · line 33 · unverified · axioms unavailable

```lean
lemma totalFee_save (h : T ⊆ S) (hj : j < n) (hp : ∃ i ∈ S, p ∈ P i j)
    (ht : ∀ i ∈ T, p ∉ P i j) (w : β → ℕ) :
    w p + totalFee P w T n ≤ totalFee P w S n
```

- `totalFee_le` · line 43 · unverified · axioms unavailable

```lean
lemma totalFee_le (h : ∀ j < n, layerFee P w S j ≤ B) : totalFee P w S n ≤ n*B
```

- `prune_features` · line 47 · unverified · axioms unavailable

```lean
lemma prune_features (h : (d+1)*totalFee P w S n < S.card) :
    ∃ T ⊆ S, S.card - (d+1)*totalFee P w S n ≤ T.card ∧
      ∀ i ∈ T, ∀ j < n, ∀ p ∈ P i j, d*w p < (T.filter fun x => p ∈ P x j).card
```

### [`FeeMesh.lean`](lean/unverified/FeeMesh.lean)

**unverified (not standalone, imports `Due.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Due'

- `PaidDrop.low` · line 14 · unverified · axioms unavailable

```lean
lemma PaidDrop.low (h : PaidDrop H R l (2*l^3) m k)
    (hl : 2 ≤ l) (hb : H ≤ (l:ℝ)^2*R) : CapDown R k
```

- `PaidDrop.mid` · line 22 · unverified · axioms unavailable

```lean
lemma PaidDrop.mid (h : PaidDrop H R l (2*l+1) m k) (hl : 2 ≤ l) (hh : 0 < H) :
    ∃ j < divisions (l^2) (2*l), H ≤ 2*(l:ℝ)^2*tick H (l^2) (2*l) j ∧
      CapDown (tick H (l^2) (2*l) j) k
```

- `SiteFamily.mesh` · line 50 · unverified · axioms unavailable

```lean
lemma SiteFamily.mesh (h : SiteFamily l M H R S) (hnp : ¬Perm) (hl : 2 ≤ l) :
    (topMesh hnp H l).card ≤ divisions (l^2) (2*l)*capCount H
```

- `SiteFamily.tally` · line 67 · unverified · axioms unavailable

```lean
lemma SiteFamily.tally (h : SiteFamily l M H R S) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) (he : e ≤ 2*l^3)
    (T : Finset ℕ) (ht : ∀ m k, PaidDrop H R l e m k → k ∈ T) :
    ∑ i ∈ S, dueSize e i ≤ T.card
```

- `SiteFamily.low_sum` · line 81 · unverified · axioms unavailable

```lean
lemma SiteFamily.low_sum (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∑ i ∈ S, dueSize (2*l^3) i ≤ capCount R
```

- `SiteFamily.mid_sum` · line 89 · unverified · axioms unavailable

```lean
lemma SiteFamily.mid_sum (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∑ i ∈ S, dueSize (2*l+1) i ≤ divisions (l^2) (2*l)*capCount H
```

- `both_small` · line 103 · unverified · axioms unavailable

```lean
lemma both_small (h : K + 2*d < 2*S.card) (hh : 0 < C)
    (hs : ∑ i ∈ S, f i ≤ d) (ht : ∑ i ∈ S, g i ≤ C*K) :
    ∃ i ∈ S, f i = 0 ∧ g i < 2*C
```

- `SiteFamily.selected` · line 117 · unverified · axioms unavailable

```lean
lemma SiteFamily.selected (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∃ i ∈ S, dueSize (2*l^3) i = 0 ∧ dueSize (2*l+1) i < 2*divisions (l^2) (2*l)
```

### [`Fees.lean`](lean/unverified/Fees.lean)

**unverified (not standalone, imports `JumpSweep.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'JumpSweep'

- `sum_fees` · line 23 · unverified · axioms unavailable

```lean
lemma sum_fees (hnp : ¬Perm) (l W U : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, fees hnp l W U p ≤ l*jumps W U
```

- `fee_fall` · line 47 · unverified · axioms unavailable

```lean
lemma fee_fall (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hk : 1 ≤ k) (hm : ((A^l)^W)^l < a k) (hs : Small A (a k)) :
    ∃ i : Falls joint (fun v => v^W) (A^l), i.val+1 = k
```

- `small_paid` · line 72 · unverified · axioms unavailable

```lean
lemma small_paid (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hgt : ((A^l)^W)^l < p)
    (hm : m ∈ smallSet A p (a (i+1))) :
    ∃ j : Falls joint (fun v => v^W) (A^l), pays l W (A^l) p j ∧ a (j.val+1) = m
```

- `small_fee` · line 97 · unverified · axioms unavailable

```lean
lemma small_fee (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hgt : ((A^l)^W)^l < p) :
    (smallSet A p (a (i+1))).card ≤ fees hnp l W (A^l) p
```

- `pair_fee` · line 111 · unverified · axioms unavailable

```lean
lemma pair_fee (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hp : Shared p i) (hgt : ((A^l)^W)^l < p) :
    (smallSet A p (topPair i)).card ≤ fees hnp l W (A^l) p
```

### [`FilterActive.lean`](lean/FilterActive.lean)

**verified (not standalone, imports `MaxActivity.lean`).**

- `Shift32.Tested.positive` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Tested.positive {c m t p : ℕ} (h : Tested m t p c) : 32 < p * c
```

- `Shift32.Tested.bound` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Tested.bound {c l m t p : ℕ} (h : Tested m t p c) (hm : 1 ≤ m) (ht : t ≤ l * m) (hp : Nat.Prime p) :
  p * c ≤ p ^ l
```

- `Shift32.ActiveAt.use` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ActiveAt.use {c m t p : ℕ} (h : ActiveAt m t p) (hm : 1 ≤ m) (hc : Tested m t p c) (hb : 35 < p)
  (h3 : a 3 < p) : ∃ i ≥ 4, a i = p * c
```

- `Shift32.fall_to_mesh` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fall_to_mesh {X l m t p : ℕ} (hnp : ¬Perm) (hl : 2 ≤ l) (hm : 1 ≤ m) (ht : t ≤ l * m) (hx : 1 < X) (he : X < p)
  (hhi : p ≤ X ^ 2) (hp : Nat.Prime p) (h : ¬ClearFall m t p) :
  ∃ i ∈ meshSet hnp (2 * ↑l * lg X) l (t + 1), p ∣ a i ∧ 0 < a i ∧ a i ≤ X ^ (2 * l)
```

- `Shift32.large_parts` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.large_parts {X d y : ℕ} (hX : 1 < X) (ha : 0 < y) (hb : y ≤ X ^ d) (P : Finset ℕ)
  (hp : ∀ p ∈ P, X < p ∧ Nat.Prime p ∧ p ∣ y) : P.card ≤ d
```

- `Shift32.charge_many` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.charge_many {X d : ℕ} (T P : Finset ℕ) (hx : 1 < X)
  (h :
    ∀ p ∈ P,
      X < p ∧
        Nat.Prime p ∧
          ∃ i ∈ T, p ∣ OMA.S_oeis_a257315.a i ∧ 0 < OMA.S_oeis_a257315.a i ∧ OMA.S_oeis_a257315.a i ≤ X ^ d) :
  P.card ≤ T.card * d
```

- `Shift32.clear_collection` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.clear_collection {l m t C : ℕ} (hnp : ¬Perm) (hl : 2 ≤ l) (hm : 1 ≤ m) (ht : t ≤ l * m)
  (hcap : ∀ (J : ℝ), capCount J ≤ C) (h : ¬Scattered m t) (K D : ℕ) :
  ∃ X ≥ D, ∃ P, K < P.card ∧ ∀ p ∈ P, X < p ∧ p ≤ X ^ 2 ∧ ActiveAt m t p ∧ ClearFall m t p
```

### [`FinalAudit.lean`](lean/FinalAudit.lean)

**verified.**

- `OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt {M : ℕ} (hM : Odd M) (B : ℕ) : ∃ p > B, Nat.Prime p ∧ M ∣ p + 32
```

- `OMA.R_oeis_a257315_R1.mem_L_34` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_34 (k : ℕ) : 34 ∈ OMA.S_oeis_a257315.L k
```

- `OMA.R_oeis_a257315_R1.step_spec` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.step_spec {l : List ℕ} (h34 : 34 ∈ l) (hodd : Odd l.headI) (hgt1 : 1 < l.headI) :
  (∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.step l = p + 32) ∧
    OMA.S_oeis_a257315.step l ∉ l ∧
      1 < (OMA.S_oeis_a257315.step l).gcd l.headI ∧
        Odd (OMA.S_oeis_a257315.step l) ∧
          35 ≤ OMA.S_oeis_a257315.step l ∧
            ∀ (m : ℕ), (∃ p, Nat.Prime p ∧ m = p + 32) → m ∉ l → 1 < m.gcd l.headI → OMA.S_oeis_a257315.step l ≤ m
```

- `OMA.R_oeis_a257315_R1.L_head_props` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.L_head_props (k : ℕ) :
  (∀ m ∈ OMA.S_oeis_a257315.L k, ∃ p, Nat.Prime p ∧ m = p + 32) ∧
    (1 ≤ k → Odd (OMA.S_oeis_a257315.L k).headI ∧ 35 ≤ (OMA.S_oeis_a257315.L k).headI)
```

- `OMA.R_oeis_a257315_R1.mem_L_iff_exists_a` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_iff_exists_a (k m : ℕ) :
  m ∈ OMA.S_oeis_a257315.L k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ OMA.S_oeis_a257315.a i = m
```

- `OMA.R_oeis_a257315_R1.a_mem_L_self` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_mem_L_self {n : ℕ} (hn : 1 ≤ n) : OMA.S_oeis_a257315.a n ∈ OMA.S_oeis_a257315.L (n - 1)
```

- `OMA.R_oeis_a257315_R1.a_prime_sub_32` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_prime_sub_32 {n : ℕ} (hn : 1 ≤ n) : ∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.a n = p + 32
```

- `OMA.R_oeis_a257315_R1.a_odd_and_ge_35` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_odd_and_ge_35 {n : ℕ} (hn : 2 ≤ n) : Odd (OMA.S_oeis_a257315.a n) ∧ 35 ≤ OMA.S_oeis_a257315.a n
```

- `OMA.R_oeis_a257315_R1.a_succ_eq_step` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_succ_eq_step {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) = OMA.S_oeis_a257315.step (OMA.S_oeis_a257315.L (n - 1))
```

- `OMA.R_oeis_a257315_R1.a_step_props` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_step_props {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) ∉ OMA.S_oeis_a257315.L (n - 1) ∧
    1 < (OMA.S_oeis_a257315.a (n + 1)).gcd (OMA.S_oeis_a257315.a n) ∧
      ∀ (m : ℕ),
        (∃ p, Nat.Prime p ∧ m = p + 32) →
          m ∉ OMA.S_oeis_a257315.L (n - 1) → 1 < m.gcd (OMA.S_oeis_a257315.a n) → OMA.S_oeis_a257315.a (n + 1) ≤ m
```

- `OMA.R_oeis_a257315_R1.a_ne_of_lt` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : OMA.S_oeis_a257315.a i ≠ OMA.S_oeis_a257315.a j
```

- `OMA.R_oeis_a257315_R1.a_injOn` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_injOn : Set.InjOn OMA.S_oeis_a257315.a (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_injOn` · line 231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_injOn : Set.InjOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_mapsTo` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_mapsTo : Set.MapsTo (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite {q : ℕ} (hq : Nat.Prime q)
  (hq_inf : {n | 1 ≤ n ∧ q ∣ OMA.S_oeis_a257315.a n}.Infinite) {p : ℕ} (hp : Nat.Prime p) (hq_dvd : q ∣ p + 32) :
  ∃ i, 1 ≤ i ∧ OMA.S_oeis_a257315.a i = p + 32
```

- `OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd
  (hex : ∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) :
  Set.BijOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite
  (hno : ¬∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) (K : ℕ) :
  ∃ N, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → K < (OMA.S_oeis_a257315.a n).minFac
```

- `MissingLinnik.sum_log_factorial` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.sum_log_factorial (n : ℕ) : ∑ k ∈ Finset.Ioc 0 n, Real.log ↑k = Real.log ↑n.factorial
```

- `MissingLinnik.log_factorial_lower` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.log_factorial_lower (n : ℕ) : ↑n * Real.log ↑n - ↑n ≤ Real.log ↑n.factorial
```

- `MissingLinnik.product_row_factors_dvd_det` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.product_row_factors_dvd_det.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι]
  [DecidableEq ι] (M : Matrix ι ι R) (a : ι → R) (h : ∀ (i j : ι), a i ∣ M i j) : ∏ i, a i ∣ M.det
```

- `MissingLinnik.row_prime_powers_dvd_det` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.row_prime_powers_dvd_det.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι] [DecidableEq ι]
  (M : Matrix ι ι R) (p : R) (h : ι → ℕ) (hrow : ∀ (i j : ι), p ^ h i ∣ M i j) : p ^ ∑ i, h i ∣ M.det
```

- `MissingLinnik.det_unitriangular_mul` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_unitriangular_mul.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] (U M : Matrix ι ι R) (htri : U.IsLowerTriangular) (hdiag : ∀ (i : ι), U i i = 1) : (U * M).det = M.det
```

- `MissingLinnik.dvd_iterate_derivative_mul` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.dvd_iterate_derivative_mul.{u_1} {R : Type u_1} [CommRing R] (a z : R) (P Q : Polynomial R)
  (hP : ∀ (j : ℕ), a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[j] P)) (n : ℕ) :
  a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (P * Q))
```

- `MissingLinnik.pow_dvd_iterate_derivative_pow` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.pow_dvd_iterate_derivative_pow.{u_1} {R : Type u_1} [CommRing R] (a z : R) (P : Polynomial R)
  (hP : ∀ (j : ℕ), a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[j] P)) (h n : ℕ) :
  a ^ h ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (P ^ h))
```

- `MissingLinnik.frobenius_polynomial_derivatives_dvd` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.frobenius_polynomial_derivatives_dvd.{u_1} {R : Type u_1} [CommRing R] (p : ℕ) (z w : R)
  (hf : ↑p ∣ z ^ p - w) (n : ℕ) :
  ↑p ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (Polynomial.X ^ p - Polynomial.C w))
```

- `MissingLinnik.modified_row_derivatives_dvd` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.modified_row_derivatives_dvd.{u_1} {R : Type u_1} [CommRing R] (p : ℕ) (z w : R) (hf : ↑p ∣ z ^ p - w)
  (Q : Polynomial R) (h n : ℕ) :
  ↑p ^ h ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] ((Polynomial.X ^ p - Polynomial.C w) ^ h * Q))
```

- `MissingLinnik.det_eq_one_of_degree_lower` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_eq_one_of_degree_lower.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι]
  [DecidableEq ι] (U : Matrix ι ι R) (degree : ι → ℕ) (hdiag : ∀ (i : ι), U i i = 1)
  (hlower : ∀ (i j : ι), i ≠ j → degree i ≤ degree j → U i j = 0) : U.det = 1
```

- `MissingLinnik.rowDifferenceCoeff_zero_of_lt` · line 567 · verified · axioms `propext`

```lean
MissingLinnik.rowDifferenceCoeff_zero_of_lt.{u_1} {K : Type u_1} [Ring K] (p h r s u v : ℕ) (hr : r < u) :
  MissingLinnik.rowDifferenceCoeff p h r s u v = 0
```

- `MissingLinnik.rowDifferenceCoeff_at_or_above` · line 576 · verified · axioms `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifferenceCoeff_at_or_above.{u_1} {K : Type u_1} [Ring K] (p h r s u v : ℕ) (hp : 0 < p)
  (hpr : p * h ≤ r) (hru : r ≤ u) : MissingLinnik.rowDifferenceCoeff p h r s u v = if r = u ∧ s = v then 1 else 0
```

- `MissingLinnik.rowDifference_eq_sum` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_eq_sum.{u_1} {K : Type u_1} [CommRing K] (p h r s R S : ℕ) (B : ℕ → ℕ → K) (hr : r < R)
  (hs : s + h < S) :
  MissingLinnik.rowDifference p B h r s = ∑ i, MissingLinnik.rowDifferenceCoeff p h r s ↑i.1 ↑i.2 * B ↑i.1 ↑i.2
```

- `MissingLinnik.rowDifference_map` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_map.{u_1, u_2, u_3} {K : Type u_1} {V : Type u_2} {W : Type u_3} [Ring K] [AddCommGroup V]
  [AddCommGroup W] [_root_.Module K V] [_root_.Module K W] (L : V →ₗ[K] W) (p h r s : ℕ) (B : ℕ → ℕ → V) :
  L (MissingLinnik.rowDifference p B h r s) = MissingLinnik.rowDifference p (fun r s => L (B r s)) h r s
```

- `MissingLinnik.rowDifference_polynomial` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_polynomial.{u_1} {K : Type u_1} [CommRing K] (p h r s : ℕ) (w : K) (hr : p * h ≤ r) :
  MissingLinnik.rowDifference p (fun r s => Polynomial.X ^ r * Polynomial.C (w ^ s)) h r s =
    (Polynomial.X ^ p - Polynomial.C w) ^ h * Polynomial.X ^ (r - p * h) * Polynomial.C (w ^ s)
```

- `MissingLinnik.det_rowDifference` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_rowDifference.{u_1} {K : Type u_1} [CommRing K] (p R S : ℕ) (B : ℕ → ℕ → Fin R × Fin S → K)
  (h : Fin R × Fin S → ℕ) (hp : 0 < p) (hr : ∀ (i : Fin R × Fin S), p * h i ≤ ↑i.1)
  (hs : ∀ (i : Fin R × Fin S), ↑i.2 + h i < S) :
  (Matrix.of fun i j => MissingLinnik.rowDifference p (fun r s => B r s j) (h i) ↑i.1 ↑i.2).det =
    (Matrix.of fun i j => B (↑i.1) (↑i.2) j).det
```

- `MissingLinnik.map_monomialJet` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.map_monomialJet.{u_1, u_2} {K : Type u_1} {L : Type u_2} [CommRing K] [CommRing L] (f : K →+* L) (z w : K)
  (j r s : ℕ) : f (MissingLinnik.monomialJet z w j r s) = MissingLinnik.monomialJet (f z) (f w) j r s
```

- `MissingLinnik.rowDifference_monomialJet` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_monomialJet.{u_1} {K : Type u_1} [CommRing K] (p h r s j : ℕ) (z w : K) :
  MissingLinnik.rowDifference p (MissingLinnik.monomialJet z w j) h r s =
    Polynomial.eval z
      ((⇑Polynomial.derivative)^[j]
        (MissingLinnik.rowDifference p (fun r s => Polynomial.X ^ r * Polynomial.C (w ^ s)) h r s))
```

- `MissingLinnik.rowDifference_monomialJet_dvd` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_monomialJet_dvd.{u_1} {K : Type u_1} [CommRing K] (p h r s j : ℕ) (z w : K) (hr : p * h ≤ r)
  (hf : ↑p ∣ z ^ p - w) : ↑p ^ h ∣ MissingLinnik.rowDifference p (MissingLinnik.monomialJet z w j) h r s
```

- `MissingLinnik.prime_power_dvd_jet_determinant` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.prime_power_dvd_jet_determinant.{u_1} {K : Type u_1} [CommRing K] (p R S : ℕ) (z w : Fin R × Fin S → K)
  (j h : Fin R × Fin S → ℕ) (hp : 0 < p) (hr : ∀ (i : Fin R × Fin S), p * h i ≤ ↑i.1)
  (hs : ∀ (i : Fin R × Fin S), ↑i.2 + h i < S) (hf : ∀ (c : Fin R × Fin S), ↑p ∣ z c ^ p - w c) :
  ↑p ^ ∑ i, h i ∣ (Matrix.of fun i c => MissingLinnik.monomialJet (z c) (w c) (j c) ↑i.1 ↑i.2).det
```

- `MissingLinnik.integer_dvd_quadratic_iff` · line 741 · verified · axioms `propext`

```lean
MissingLinnik.integer_dvd_quadratic_iff {d : ℤ} (p : ℕ) (x : ℤ√d) : ↑p ∣ x ↔ ↑p ∣ x.re ∧ ↑p ∣ x.im
```

- `MissingLinnik.quadraticReduction_eq_zero_iff` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.quadraticReduction_eq_zero_iff (p : ℕ) (d : ℤ) (x : ℤ√d) :
  (MissingLinnik.quadraticReduction p d) x = 0 ↔ ↑p ∣ x
```

- `MissingLinnik.quadraticReduction_star` · line 758 · verified · axioms `Quot.sound`, `propext`

```lean
MissingLinnik.quadraticReduction_star (p : ℕ) (d : ℤ) (x : ℤ√d) :
  (MissingLinnik.quadraticReduction p d) (star x) = star ((MissingLinnik.quadraticReduction p d) x)
```

2,922 more declarations are in [`FinalAudit.lean`](lean/FinalAudit.lean).

### [`FinalCut.lean`](lean/FinalCut.lean)

**verified (not standalone, imports `Alternative.lean`, `ThinPath.lean`).**

- `Shift32.thin_gap` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.thin_gap {b C : ℕ} {Q : ℕ → ℕ} (hb : 3 ≤ b) (hinj : Function.Injective Q)
  (hed : ∀ (i : ℕ), Edge b (Q i) (Q (i + 1))) (hthin : FewPerSquare Q C) : LargeGaps b (3 * (C + 1) + 1)
```

- `Shift32.two_arithmetic_obstructions` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.two_arithmetic_obstructions (h : ¬Perm) : (∃ e, 0 < e ∧ Unlimited e) ∨ ∃ e, 0 < e ∧ ∀ b ≥ 3, LargeGaps b e
```

### [`FinalTests.lean`](lean/unverified/FinalTests.lean)

**unverified (not standalone, imports `ShortTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortTest'

- `combined_cross` · line 25 · unverified · axioms unavailable

```lean
lemma combined_cross (hnp : ¬Perm) (hr : Regime l B) (b N : ℕ) :
    ∃ M ≥ N, ∃ x y, CombinedCross l M b x y
```

- `DualTest.scarcity` · line 58 · unverified · axioms unavailable

```lean
lemma DualTest.scarcity (h : DualTest l) (hl : 2 ≤ l) (N : ℕ) :
    ∃ p > N, Odd p ∧ Scarce l p
```

- `DualTest.supply` · line 70 · unverified · axioms unavailable

```lean
lemma DualTest.supply (h : DualTest l) (hl : 2 ≤ l) : ¬ShortSupply l
```

- `simultaneous_tests` · line 78 · unverified · axioms unavailable

```lean
theorem simultaneous_tests (hnp : ¬Perm) :
    ∃ l ≥ 2, DualTest l ∧ ¬ShortSupply l ∧ LinkFamilies l ∧ LinkTest l ∧ CubeWindows l
```

- `perm_of_short_supply` · line 84 · unverified · axioms unavailable

```lean
theorem perm_of_short_supply (hs : ∀ l ≥ 2, ShortSupply l) : Perm
```

### [`First.lean`](lean/First.lean)

**verified (not standalone, imports `Tall.lean`).**

- `Shift32.first_spill` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.first_spill {U V j : ℕ} (hu : 35 ≤ U) (huv : U ≤ V) (hc : Control U V) (hj : 2 ≤ j) (hh : V < a j) :
  ∃ i, Spill V i ∧ i < j ∧ ∀ (k : ℕ), i < k → k ≤ j → U < OMA.S_oeis_a257315.a k
```

- `Shift32.spill_prime` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.spill_prime {X Y i : ℕ} (hc : Control X Y) (hx : Spill Y i) : SpillPrime X Y (a i).minFac
```

- `Shift32.spill_inj` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.spill_inj {Y i j : ℕ} (hx : Spill Y i) (hy : Spill Y j) (he : (a i).minFac = (a j).minFac) : i = j
```

- `Shift32.count_spills` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_spills {A U V W : ℕ} (h : Scale A U V W) :
  ∃ S, Nat.card (Returns U V) + 1 ≤ S.card ∧ ∀ q ∈ S, SpillPrime U V q
```

- `Shift32.sample_spills` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.sample_spills {A l m : ℕ} (hl : 1 ≤ l) (ha : 35 ≤ A) (hctrl : ∀ X ≥ A, X ≤ X ^ l ∧ Control X (X ^ l))
  (hmin : ∀ X ≥ A, m ≤ retCount l X) (n : ℕ) :
  ∃ S, n * (m + 1) ≤ S.card ∧ ∀ q ∈ S, SpillBand l (A ^ l ^ 3) (A ^ l ^ (3 + 2 * n)) q
```

### [`FirstHole.lean`](lean/unverified/FirstHole.lean)

**unverified (not standalone, imports `HoleCut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'HoleCut'

- `first_above` · line 24 · unverified · axioms unavailable

```lean
lemma first_above (hnp : ¬Perm) (ht : 2 ≤ t) (hu : joint t ≤ U) :
    ∃ i ≥ t, AboveGap U i ∧ ∀ k ≥ t, k ≤ i → joint k ≤ U
```

- `AboveGap.link` · line 36 · unverified · axioms unavailable

```lean
lemma AboveGap.link (h : AboveGap U i) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hu : (X^l)^l ≤ U) :
    JointLink l b X (joint i) (joint (i+1)) (a (i+1)) (a (i+2))
```

- `FirstGap.entry` · line 52 · unverified · axioms unavailable

```lean
lemma FirstGap.entry (h : FirstGap U i) (hr : Regime l B) (hb : B^l ≤ U)
    (hc : LeastMultiplier (joint (i+1)) c) (hc' : c^l ≤ U)
    (hk : 1 ≤ k) (he : a k = joint (i+1)*c) : i+1 < k
```

- `FirstGap.return_low` · line 81 · unverified · axioms unavailable

```lean
lemma FirstGap.return_low (h : FirstGap U i) (hr : Regime l B) (hb : B^l ≤ U)
    (hc : LeastMultiplier (joint (i+1)) c) (hc' : c^l ≤ U) :
    ∃ u, i+1 < u ∧ (a (i+2) = joint (i+1) ∨ a (i+2) = joint (i+1)*c) ∧
      a u = joint (i+1)*c ∧ joint u ≤ U
```

### [`FirstReturn.lean`](lean/FirstReturn.lean)

**verified (not standalone, imports `FirstTree.lean`).**

- `Shift32.Participates.prime` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Participates.prime {r : ℕ} (h : Participates r) : Nat.Prime r
```

- `Shift32.Participates.debut` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Participates.debut {r : ℕ} (h : Participates r) : ∃ j, Debut r j
```

- `Shift32.Hit.least` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Hit.least {X r : ℕ} (h : Hit X r) : ∃ d ≤ X, LeastMultiplier r d
```

- `Shift32.Hit.iff_prime` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Hit.iff_prime {X r : ℕ} : Hit X r ↔ ∃ c ≤ X, 2 ≤ c ∧ Nat.Prime (r * c - 32)
```

- `Shift32.Debut.drop` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Debut.drop {B X c l j r u : ℕ} (h : Debut r j) (hr : Regime l B) (hx : B ≤ X) (hrx : X ^ l < r)
  (hc : LeastMultiplier r c) (hcx : c ≤ X) (ha : AfterBirth r j u) : ReturnAt (X ^ l) (u - 1) ∧ a u = r * c
```

- `Shift32.EarlyHit.ret` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.EarlyHit.ret {B X l r : ℕ} (h : EarlyHit l X r) (hr : Regime l B) (hx : B ≤ X) :
  ∃ i, ReturnAt (X ^ l) i ∧ ∃ c ≤ X, LeastMultiplier r c ∧ a (i + 1) = r * c
```

- `Shift32.return_separates` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.return_separates {X i j k : ℕ} (hj : ReturnAt X j) (hk : ReturnAt X k) (hjk : j < k) (hi : i < j)
  (hh : ∀ (v : ℕ), i < v → v ≤ k → X < OMA.S_oeis_a257315.a v) : False
```

- `Shift32.more_exits` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.more_exits {X : ℕ} (hX : 35 ≤ X) (S : Finset ℕ) (h : ∀ j ∈ S, ReturnAt X j) : S.card < Nat.card (Exits X)
```

- `Shift32.early_count` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.early_count {B X l : ℕ} (hr : Regime l B) (hx : B ≤ X) (P : Finset ℕ) (hp : ∀ p ∈ P, EarlyHit l X p) :
  P.card < exitNumber l X
```

### [`FirstTree.lean`](lean/FirstTree.lean)

**verified (not standalone, imports `Debut.lean`).**

- `Shift32.Occurrences.valid` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.valid {F : ℕ → ℕ → Prop} (self : Occurrences F) {p i : ℕ} :
  F p i → Nat.Prime p ∧ 1 ≤ i ∧ p ∣ OMA.S_oeis_a257315.a i
```

- `Shift32.Occurrences.unique` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.unique {F : ℕ → ℕ → Prop} (self : Occurrences F) {p i j : ℕ} : F p i → F p j → i = j
```

- `Shift32.Occurrences.exists_le` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.exists_le {F : ℕ → ℕ → Prop} (self : Occurrences F) {p i : ℕ} : Shared p i → ∃ j ≤ i, F p j
```

- `Shift32.occurrences_arrives` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.occurrences_arrives : Occurrences Arrives
```

- `Shift32.occurrences_debut` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.occurrences_debut : Occurrences Debut
```

- `Shift32.ChildAt.prior` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ChildAt.prior {j r p : ℕ} {F : ℕ → ℕ → Prop} (h : ChildAt F p r j) (hf : Occurrences F) : ∃ i < j, F p i
```

- `Shift32.ChildAt.bound` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ChildAt.bound {B l j r p : ℕ} {F : ℕ → ℕ → Prop} (h : ChildAt F p r j) (hr : Regime l B) : a j ≤ max B p ^ l
```

- `Shift32.ChildOf.bound` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ChildOf.bound {B l r p : ℕ} {F : ℕ → ℕ → Prop} (h : ChildOf F p r) (hf : Occurrences F) (hr : Regime l B) :
  r ≤ max B p ^ l
```

- `Shift32.Occurrences.root` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.root {j p : ℕ} {F : ℕ → ℕ → Prop} (hf : Occurrences F) (h : F p j) :
  ∃ q ≤ 35, ReflTransGen (ChildOf F) q p
```

- `Shift32.Occurrences.unbounded` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.unbounded {F : ℕ → ℕ → Prop} (hf : Occurrences F) (hnp : ¬Perm) (A : ℕ) : ∃ p > A, ∃ j, F p j
```

- `Shift32.tall_choice` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.tall_choice {F : ℕ → ℕ → Prop} (S : Set ℕ) (hs : S.Finite)
  (hu : ∀ (A : ℕ), ∃ r ∈ S, ∃ q > A, ReflTransGen (ChildOf F) r q) : ∃ r ∈ S, TallTree F r
```

- `Shift32.Occurrences.tall` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.tall {F : ℕ → ℕ → Prop} (hf : Occurrences F) (hnp : ¬Perm) : ∃ p ≤ 35, TallTree F p
```

- `Shift32.TallTree.step` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.TallTree.step {B l p : ℕ} {F : ℕ → ℕ → Prop} (h : TallTree F p) (hf : Occurrences F) (hr : Regime l B) :
  ∃ r, ChildOf F p r ∧ TallTree F r
```

- `Shift32.FirstRay.early` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.early {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (self : FirstRay F Q T) : Q 0 ≤ 35
```

- `Shift32.FirstRay.strict` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.strict {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (self : FirstRay F Q T) : StrictMono T
```

- `Shift32.FirstRay.atTime` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.atTime {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (self : FirstRay F Q T) (i : ℕ) : F (Q i) (T i)
```

- `Shift32.FirstRay.step` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.step {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (self : FirstRay F Q T) (i : ℕ) :
  ChildAt F (Q i) (Q (i + 1)) (T (i + 1))
```

- `Shift32.Occurrences.ray` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Occurrences.ray {B l : ℕ} {F : ℕ → ℕ → Prop} (hf : Occurrences F) (hnp : ¬Perm) (hr : Regime l B) :
  ∃ Q T, FirstRay F Q T
```

- `Shift32.FirstRay.inj` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.inj {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (hf : Occurrences F) : Function.Injective Q
```

- `Shift32.FirstRay.large` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.large {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (hf : Occurrences F) (hnp : ¬Perm)
  (X : ℕ) : ∃ N, ∀ i ≥ N, X < Q i
```

- `Shift32.FirstRay.parent` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.parent {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (i : ℕ) : Shared (Q i) (T (i + 1) - 1)
```

- `Shift32.FirstRay.birth` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.birth {Q T : ℕ → ℕ} (h : FirstRay Arrives Q T) (i : ℕ) : Birth (Q i) (Q (i + 1)) (T (i + 1))
```

- `Shift32.FirstRay.forbidden` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.forbidden {Y i j : ℕ} {Q T : ℕ → ℕ} (h : FirstRay Arrives Q T) (hij : i + 1 < j)
  (hy : Nat.Prime (Y - 32)) (hp : Q i ∣ Y) (hs : Q j ∣ Y) : a (T (i + 1)) < Y
```

- `Shift32.FirstRay.prod` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.prod {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (hf : Occurrences F) (i : ℕ) :
  Q i * Q (i + 1) ∣ a (T (i + 1))
```

- `Shift32.FirstRay.bound` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.bound {B l : ℕ} {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (hf : Occurrences F)
  (hr : Regime l B) (i : ℕ) : Q (i + 1) ≤ max B (Q i) ^ l
```

- `Shift32.FirstRay.entry` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.entry {B l : ℕ} {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (hf : Occurrences F)
  (hr : Regime l B) (i : ℕ) (hb : B ≤ Q i) : Q i * Q (i + 1) ≤ a (T (i + 1)) ∧ a (T (i + 1)) ≤ Q i ^ l
```

- `Shift32.FirstRay.forward` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.forward {i j : ℕ} {F : ℕ → ℕ → Prop} {Q T : ℕ → ℕ} (h : FirstRay F Q T) (hij : i < j)
  (hd : Q i ∣ a (T (j + 1))) : a (T (i + 1)) < a (T (j + 1))
```

### [`FiveBands.lean`](lean/FiveBands.lean)

**verified (not standalone, imports `JointPass.lean`).**

- `Shift32.Ramp.larger` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Ramp.larger {e C : ℕ} {F H₁ : ℕ → ℕ} (w : Ramp joint H₁ C) (o : Outer H₁ F e) : Ramp joint F C
```

- `Shift32.SlowJoint.outer` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SlowJoint.outer {e : ℕ} (h : SlowJoint) (he : 3 ≤ e) : ∃ H₁ F C, Ramp joint F C ∧ Outer H₁ F e
```

- `Shift32.falls_minimum` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.falls_minimum (F : ℕ → ℕ) (M : ℕ) : ∃ A ≥ M, ∀ X ≥ A, Nat.card (Falls joint F A) ≤ Nat.card (Falls joint F X)
```

- `Shift32.many_falls` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.many_falls {k e C : ℕ} {F : ℕ → ℕ} (hf : ¬RareFalls k) (w : Ramp joint F C) (he : 9 * k ≤ e)
  (hp : ∀ (U : ℕ), F U ^ e ≤ U ^ (e + 1)) (K : ℕ) : ∃ M, ∀ A ≥ M, K < Nat.card (Falls joint F A)
```

- `Shift32.mem_badPrimes` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_badPrimes {A X Y p : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} :
  p ∈ badPrimes F A X Y R₁ ↔ X < p ∧ p ≤ Y ∧ Nat.Prime p ∧ Stained joint F A R₁ p
```

- `Shift32.Ramp.bad_bound` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Ramp.bad_bound {A X C : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} (w : Ramp joint F C) (ha : C ≤ A) (hR : R₁ ^ 4 ≤ A ^ 5)
  (hx : A ≤ X) (Y : ℕ) : (badPrimes F A X Y R₁).card ≤ 2 * Nat.card (Falls joint F A)
```

- `Shift32.bad_split` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.bad_split {A U X Y : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} (h : X ≤ U) (h' : U ≤ Y) :
  (badPrimes F A X Y R₁).card = (badPrimes F A X U R₁).card + (badPrimes F A U Y R₁).card
```

- `Shift32.bad_lower` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.bad_lower {A n e K : ℕ} {F H₁ : ℕ → ℕ} {R₁ : ℕ} (o : Outer H₁ F e)
  (h : ∀ j < n, K ≤ 2 * (badPrimes F A (F^[j + 2] A) (F^[j + 3] A) R₁).card) :
  n * K ≤ 2 * (badPrimes F A (F^[2] A) (F^[n + 2] A) R₁).card
```

- `Shift32.SweepBand.base` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.base {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) : C ^ 4 ≤ A
```

- `Shift32.SweepBand.lower` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.lower {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) : F (F A) ≤ X
```

- `Shift32.SweepBand.upper` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.upper {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) : F X = Y
```

- `Shift32.SweepBand.ceiling` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.ceiling {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) : F Y ≤ R₁
```

- `Shift32.SweepBand.narrow` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.narrow {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) : R₁ ^ 4 ≤ A ^ 5
```

- `Shift32.SweepBand.large` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.large {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) :
  K ≤ Nat.card (Falls joint F X)
```

- `Shift32.SweepBand.few` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.SweepBand.few {F : ℕ → ℕ} {C A X Y R₁ K : ℕ} (self : SweepBand F C A X Y R₁ K) :
  2 * (badPrimes F A X Y R₁).card < K
```

- `Shift32.Ramp.five` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Ramp.five {A e K C : ℕ} {F H₁ : ℕ → ℕ} (w : Ramp joint F C) (o : Outer H₁ F e) (ha : C ^ 4 ≤ A)
  (hR : F^[8] A ^ 4 ≤ A ^ 5) (he : Nat.card (Falls joint F A) = K) (hk : 0 < K)
  (hmin : ∀ V ≥ A, K ≤ Nat.card (Falls joint F V)) : ∃ X Y, SweepBand F C A X Y (F^[8] A) K
```

### [`Fixed.lean`](lean/Fixed.lean)

**verified (not standalone, imports `RampTail.lean`).**

- `Shift32.high_transfer` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.high_transfer {Y q l m : ℕ} (hl : 2 ≤ l) (hm : l ≤ m) (hp : Nat.Prime q) (hu : Y ^ m ≤ q ^ (2 * m + 2)) :
  Y ^ l ≤ q ^ (2 * l + 2)
```

- `Shift32.JointPos.high_source` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPos.high_source {A l j Z : ℕ} (haz : A ≤ Z) (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l))
  (hj : JointPos Z l j) (hlt : joint j * Z ^ l < a j) : joint j ^ (2 * l + 2) < a (j + 1) ^ l
```

- `Shift32.JointPos.pair` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPos.pair {A X l i m : ℕ} (hl : 2 ≤ l) (hm : l ≤ m) (ha : A ≤ X)
  (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l)) (hj : JointPos X l i) (hw : A ^ l ^ 3 < joint i)
  (hlo : a (i + 1) ^ m ≤ joint i ^ (2 * m + 2)) (hcl : ClearTo A (joint i) (a (i + 1))) : PairAt l m A (X ^ l) (joint i)
```

- `Shift32.PairBudget.power` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.power {l m B K C d : ℕ} (self : PairBudget l m B K C d) : 2 ≤ l
```

- `Shift32.PairBudget.testing` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.testing {l m B K C d : ℕ} (self : PairBudget l m B K C d) : l ≤ m
```

- `Shift32.PairBudget.big` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.big {l m B K C d : ℕ} (self : PairBudget l m B K C d) : 35 ≤ B
```

- `Shift32.PairBudget.ctrl` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.ctrl {l m B K C d : ℕ} (self : PairBudget l m B K C d) (n : ℕ) :
  n ≥ B → n ≤ n ^ l ∧ Control n (n ^ l)
```

- `Shift32.PairBudget.free` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.free {l m B K C d : ℕ} (self : PairBudget l m B K C d) (A : ℕ) :
  A ≥ B → ∀ U ≤ A ^ l ^ 5, ∀ (S : Finset ℕ), (∀ q ∈ S, PairAt l m A U q) → S.card ≤ C * Nat.log 2 A ^ d
```

- `Shift32.PairBudget.count` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.count {l m B K C d : ℕ} (self : PairBudget l m B K C d) (A : ℕ) :
  A ≥ B →
    ∀ i ≥ 2,
      ∀ (q : ℕ),
        Nat.Prime q →
          q ∣ OMA.S_oeis_a257315.a i →
            A ^ l ^ 3 < q →
              q ≤ A ^ l ^ 5 →
                q ^ (2 * m + 2) < OMA.S_oeis_a257315.a (i + 1) ^ m →
                  (allSet q (OMA.S_oeis_a257315.a (i + 1))).card ≤
                    K * (smallSet A q (OMA.S_oeis_a257315.a (i + 1))).card
```

- `Shift32.PairBudget.toll` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.toll {A B U l m d K C : ℕ} (h : PairBudget l m B K C d) (ha : B ≤ A) (hu : U ≤ A ^ l ^ 5)
  (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q ∧ (Spoiled (A ^ l) ((A ^ l) ^ l) l q ∨ PairAt l m A U q)) :
  S.card ≤ l * retCount l A + C * Nat.log 2 A ^ d
```

- `Shift32.PairBudget.low` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.low {A B X l i m d K C : ℕ} (h : PairBudget l m B K C d) (ha : B ≤ A) (hax : A ≤ X)
  (hj : JointPos X l i) (hb : A ^ l ^ 3 < joint i ∧ joint i ≤ A ^ l ^ 5 ∧ Shared (joint i) i ∧ joint i ^ 2 < a (i + 1))
  (hlow : ¬joint i ^ (2 * m + 2) < a (i + 1) ^ m) :
  Spoiled (A ^ l) ((A ^ l) ^ l) l (joint i) ∨ PairAt l m A (X ^ l) (joint i)
```

- `Shift32.PairBudget.return_bound` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.return_bound {A B X l m d K C : ℕ} (h : PairBudget l m B K C d) (ha : B ≤ A) (hx : A ^ l ^ 3 ≤ X)
  (hx' : X ≤ A ^ l ^ 4) : retCount l X + 1 ≤ (K + 2) * l * retCount l A + C * Nat.log 2 A ^ d
```

- `Shift32.PairBudget.log_returns` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.log_returns {B l m d K C : ℕ} (h : PairBudget l m B K C d) :
  ∃ M e, ∀ X ≥ 2, retCount l X ≤ M * Nat.log 2 X ^ e
```

- `Shift32.PairBudget.log_progressions` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.log_progressions {B l m d K C : ℕ} (h : PairBudget l m B K C d) :
  ∃ C d D,
    ∀ q > D,
      ∀ (i : ℕ),
        2 ≤ i →
          Nat.Prime q →
            q ∣ OMA.S_oeis_a257315.a i →
              q ^ (2 * m + 2) < OMA.S_oeis_a257315.a (i + 1) ^ m →
                (allSet q (OMA.S_oeis_a257315.a (i + 1))).card ≤ C * Nat.log 2 q ^ d
```

- `Shift32.PairBudget.late` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.PairBudget.late {B l m d K C : ℕ} (h : PairBudget l m B K C d) (hn : ¬Perm) (ht : ¬ThinHigh m) :
  ∃ N ≥ 2, LateBound m N
```

- `Shift32.make_pair_budget` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.make_pair_budget {B l m : ℕ} (hn : ¬Perm) (hl : 2 ≤ l) (hm : l ≤ m)
  (hc : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l)) (ht : ¬ThinHigh m) (hd : ¬RichHigh l m) (he : ¬ManyPairs l m) :
  ∃ T K C d, PairBudget l m T K C d
```

- `Shift32.pair_alternative` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.pair_alternative (hn : ¬Perm) :
  ∃ l ≥ 2, ∀ m ≥ l, ManyPairs l m ∨ RichHigh l m ∨ ThinHigh m ∨ ∃ N ≥ 2, LateBound m N
```

- `Shift32.ManyPairs.lower` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ManyPairs.lower {l m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (h : ManyPairs l m) : ManyPairs l n
```

- `Shift32.fixed_alternatives` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.fixed_alternatives (hn : ¬Perm) :
  ∃ l ≥ 2, (∃ m ≥ l, ThinHigh m ∨ RichHigh l m) ∨ (∀ m ≥ l, ManyPairs l m) ∨ ∀ (k n : ℕ), NearPure k n ∧ NearAbove k n
```

### [`FixedHits.lean`](lean/unverified/FixedHits.lean)

**unverified (not standalone, imports `LossAccount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LossAccount'

- `mem_fixedHits` · line 19 · unverified · axioms unavailable

```lean
lemma mem_fixedHits (hl : 2 ≤ l) :
    c ∈ fixedHits l p ↔ 2 ≤ c ∧ c^l ≤ p ∧ (p*c-32).Prime
```

- `fixedHits_active` · line 26 · unverified · axioms unavailable

```lean
lemma fixedHits_active (hl : 2 ≤ l) (hp : p.Prime) :
    fixedHits l p ⊆ activeHits l p
```

- `fixed_weight` · line 34 · unverified · axioms unavailable

```lean
lemma fixed_weight (hl : 2 ≤ l) (hp : p.Prime) (hb : B^(l+1) ≤ p)
    (hc : c ∈ fixedHits l p) : logStep l ≤ hitWeight l B p c
```

- `fixed_count` · line 53 · unverified · axioms unavailable

```lean
lemma fixed_count (hl : 2 ≤ l) (hp : p.Prime) (hb : B^(l+1) ≤ p) :
    (fixedHits l p).card * logStep l ≤ ∑ c ∈ activeHits l p, hitWeight l B p c
```

- `branch_lt` · line 66 · unverified · axioms unavailable

```lean
lemma branch_lt (hl : 2 ≤ l) (K : ℕ) : l < branchPower l K
```

- `scarce_gain` · line 70 · unverified · axioms unavailable

```lean
lemma scarce_gain (hr : Regime l B) (hi : 3 ≤ i)
    (hg : B^(branchPower l K) < joint i) (hgain : 0 < gain i)
    (hn : i+1 < N) (hu : ¬Funded l K N (joint i)) : ScarceTerminal l B K (joint i)
```

### [`FixedTrace.lean`](lean/unverified/FixedTrace.lean)

**unverified (not standalone, imports `FixedHits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FixedHits'

- `price_before` · line 19 · unverified · axioms unavailable

```lean
lemma price_before (hr : Regime l B) (hp : p.Prime) (hg : B^l < p)
    (hi : 2 ≤ i) (hd : p ∣ a i) (hn : i < N) (hu : ¬Funded l K N p) :
    LowPrice l B K p (a (i+1))
```

- `price_both` · line 25 · unverified · axioms unavailable

```lean
lemma price_both (hr : Regime l B) (hs : Shared p i)
    (hg : B^l < p) (hn : i+1 < N) (hu : ¬Funded l K N p) :
    LowPrice l B K p (max (a (i+1)) (a (i+2)))
```

- `FixedRoot.self` · line 48 · unverified · axioms unavailable

```lean
lemma FixedRoot.self (hp : p.Prime) (hg : X^l < p)
    (h : p ≤ (X^l)^l ∨ Funded l K N p) : FixedRoot l B K b X N p
```

- `BranchSetup.big_joint` · line 52 · unverified · axioms unavailable

```lean
lemma BranchSetup.big_joint (h : BranchSetup l B K b D X) (hg : X^l < p) :
    B^l < p
```

- `BranchSetup.move` · line 58 · unverified · axioms unavailable

```lean
lemma BranchSetup.move (h : BranchSetup l B K b D X)
    (hi : JHigh (X^l) i) (hn : i+1 < N)
    (hd : Desert (branchPower l K) (joint (i+1)))
    (hu : ¬Funded l K N (joint (i+1)))
    (hback : Desert (branchPower l K) (joint i) → ¬Funded l K N (joint i) →
      FixedRoot l B K b X N (joint i)) : FixedRoot l B K b X N (joint (i+1))
```

- `BranchSetup.route` · line 87 · unverified · axioms unavailable

```lean
lemma BranchSetup.route (h : BranchSetup l B K b D X)
    (hi : 2 ≤ i) (hn : i < N) (hg : X^l < joint i)
    (hd : Desert (branchPower l K) (joint i)) (hu : ¬Funded l K N (joint i)) :
    FixedRoot l B K b X N (joint i)
```

- `BranchSetup.cover` · line 113 · unverified · axioms unavailable

```lean
lemma BranchSetup.cover (h : BranchSetup l B K b D X)
    (hi : 3 ≤ i) (hn : i+1 < N) (hg : X^l < joint i)
    (hgain : 0 < gain i) : FixedCover l B K b X N (joint i)
```

- `FixedBound.sum` · line 127 · unverified · axioms unavailable

```lean
lemma FixedBound.sum (h : FixedBound l B K b X)
    (hs : ∀ r ∈ S, FixedCover l B K b X N r) :
    (∑ _r ∈ S, lg l) ≤ ((X^l)^l+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k
```

- `BranchSetup.fixed_impossible` · line 151 · unverified · axioms unavailable

```lean
lemma BranchSetup.fixed_impossible (h : BranchSetup l B K b D X) (hnp : ¬Perm)
    (hbound : FixedBound l B K b X) : False
```

- `fixed_test` · line 198 · unverified · axioms unavailable

```lean
theorem fixed_test (hnp : ¬Perm) (hr : Regime l B) : FixedTest l B
```

### [`FlatSquare.lean`](lean/FlatSquare.lean)

**verified (not standalone, imports `PeakFamily.lean`).**

- `Shift32.FullSource.small_return` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullSource.small_return {A B W l p : ℕ} {H : ℝ} (h : FullSource l H p) (hr : Regime l B) (ha : B ^ (2 * l) ≤ A)
  (h3 : a 3 ≤ A) (hp : A < p) (hW : p ≤ A ^ W) (hno : ¬AvoidSmall (2 * l * W) p p) : Owes (lg A) p
```

- `Shift32.full_in_interval` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.full_in_interval {B X l n C b D : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hn : l ≤ n) (hs : Sealed b D)
  (h3 : a 3 ≤ D) (hBD : B ^ (2 * l) ≤ D) (h4 : capped 4 ≤ D) (hX : D ≤ X) (hcap : ∀ (J : ℝ), capCount J ≤ C) :
  ∃ p > X, p ≤ X ^ (2 * l) ∧ InSquare l b n (divisions l n * C + 1) p
```

- `Shift32.adjacent_squares` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.adjacent_squares {A l : ℕ} (hl : 2 ≤ l) (_ha : 1 ≤ A) (f : ℕ → Prop)
  (hf : ∀ X ≥ A, ∃ p > X, p ≤ X ^ (2 * l) ∧ f p) (m : ℕ) : ∃ S, S.card = m ∧ ∀ p ∈ S, A < p ∧ p ≤ A ^ (2 * l) ^ m ∧ f p
```

- `Shift32.flat_patterns` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.flat_patterns {B l C : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hcap : ∀ (J : ℝ), capCount J ≤ C) : FlatPatterns l C
```

- `Shift32.peak_alternatives` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.peak_alternatives (hnp : ¬Perm) : ∃ l ≥ 2, PackedPeaks l ∨ ∃ C, FlatPatterns l C
```

### [`Fourth.lean`](lean/Fourth.lean)

**verified (not standalone, imports `UniformSquare.lean`).**

- `Shift32.enlarge_power` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.enlarge_power : ∃ L ≥ 2, ∀ x ≥ 35, Majorizes 3 x (x ^ L)
```

- `Shift32.ExcludedFault.reach` · line 17 · verified · axioms `propext`

```lean
Shift32.ExcludedFault.reach {l b n p c : ℕ} (self : ExcludedFault l b n p c) : SquareReach l b p
```

- `Shift32.ExcludedFault.hit` · line 18 · verified · axioms `propext`

```lean
Shift32.ExcludedFault.hit {l b n p c : ℕ} (self : ExcludedFault l b n p c) : SquareFault p c
```

- `Shift32.ExcludedFault.miss` · line 19 · verified · axioms `propext`

```lean
Shift32.ExcludedFault.miss {l b n p c : ℕ} (self : ExcludedFault l b n p c) : ¬RegularFault b n p c
```

- `Shift32.ExcludedFault.avoid` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.avoid {c l n s p b : ℕ} (h : ExcludedFault l b n p c) (hs : Nat.Prime s) (hd : s ∣ c) :
  b < s ∧ MissingSmall b n (p * c) s
```

- `Shift32.ExcludedFault.factor_bound` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.factor_bound {c l n s p b L : ℕ} (h : ExcludedFault l b n p c)
  (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hb : 35 ≤ b) (hn : 1 ≤ n) (hs : Nat.Prime s) (hd : s ∣ c) :
  p * c < s ^ (2 * L)
```

- `Shift32.ExcludedFault.extra_bound` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.extra_bound {c l n t p b L : ℕ} (h : ExcludedFault l b n p c)
  (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hb : 35 ≤ b) (hn : 1 ≤ n) (ht : 2 ≤ t) (hd : t ∣ c) : p * c < t ^ (2 * L)
```

- `Shift32.ExcludedFault.factor_power` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.factor_power {c l n s p b L : ℕ} (h : ExcludedFault l b n p c) (hL : 2 ≤ L)
  (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hb : 35 ≤ b) (hn : 1 ≤ n) (hs : Nat.Prime s) (hd : s ∣ c) :
  s ^ (4 * L + 1) ≤ (p * c) ^ (2 * L - 1)
```

- `Shift32.ExcludedFault.long_gap` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.long_gap {Z c l n s p b L : ℕ} (h : ExcludedFault l b n p c) (hL : 2 ≤ L)
  (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hb : 35 ≤ b) (hn : 2 * L ≤ n) (hs : Nat.Prime s) (hd : s ∣ c)
  (hz : Nat.Prime Z) (hdz : s ∣ Z + 32) (hsm : Small b (Z + 32)) : s ^ (4 * L + 1) < (Z + 32) ^ (2 * L)
```

- `Shift32.ExcludedFault.quartic` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.quartic {Z c l n p b : ℕ} (h : ExcludedFault l b n p c) (hco : ¬Nat.Prime c) (hz : Nat.Prime Z)
  (hdz : c.minFac ∣ Z + 32) (hsm : Small b (Z + 32)) : c.minFac ^ (4 * n) < (Z + 32) ^ (n + 1)
```

### [`FullFactor.lean`](lean/FullFactor.lean)

**verified (not standalone, imports `Fourth.lean`).**

- `Shift32.ExcludedFault.link` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ExcludedFault.link {c l n s p b L : ℕ} (h : ExcludedFault l b n p c) (hL : 2 ≤ L)
  (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hb : 35 ≤ b) (hn : 2 * L ≤ n) (hs : Nat.Prime s) (hd : s ∣ c) :
  LinkedGap L b n p s
```

- `Shift32.mem_squareFaults` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.mem_squareFaults {c p : ℕ} : c ∈ squareFaults p ↔ SquareFault p c
```

- `Shift32.factor_collection` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.factor_collection {l n p b L : ℕ} (hL : 2 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hr : SquareReach l b p)
  (hb : 35 ≤ b) (hn : 2 * L ≤ n) :
  ∃ E, (∀ s ∈ E, LinkedGap L b n p s) ∧ (squareFaults p).card ≤ (paidFaults b n p).card + (E.card + 1) ^ (2 * L)
```

- `Shift32.FullConclusion.cases` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FullConclusion.cases {l k n p b L : ℕ} (h : FullConclusion l b n (2 * k) p) (hl : 2 ≤ l) (hL : 2 ≤ L)
  (hm : ∀ x ≥ 35, Majorizes 3 x (x ^ L)) (hb : 35 ≤ b) (hn : 2 * L ≤ n)
  (hp : (2 * divisions l n + 2 ^ (2 * L)) ^ (2 * k) < p) : FullCases l L b n k p
```

- `Shift32.uniform_full_cases` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.uniform_full_cases (hnp : ¬Perm) :
  ∃ l ≥ 2,
    ∃ L ≥ 2,
      ∀ k ≥ 1,
        ∀ n ≥ max l (2 * L),
          ∀ b ≥ 35, ∃ T, ∀ A ≥ T, ∃ p > A, p ≤ A ^ rootWidth l (2 * k) ∧ SquareReach l b p ∧ FullCases l L b n k p
```

### [`GainBlock.lean`](lean/unverified/GainBlock.lean)

**unverified (not standalone, imports `HitLoss.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'HitLoss'

- `MajorGain.spec` · line 19 · unverified · axioms unavailable

```lean
lemma MajorGain.spec (h : MajorGain p i) :
    p.Prime ∧ p ∣ a i ∧ p^2 ≤ a i ∧ a i < a (i+1) ∧
    gain i = height (a (i+1)) - height (a i)
```

- `MajorGain.before` · line 29 · unverified · axioms unavailable

```lean
lemma MajorGain.before (hi : MajorGain p i) (hj : MajorGain p j) (hij : i < j) :
    a (i+1) ≤ a j
```

- `MajorGain.power` · line 34 · unverified · axioms unavailable

```lean
lemma MajorGain.power (hi : MajorGain p i) (hr : Regime l B) (hb : B^l < p) :
    a (i+1) ≤ p^l
```

- `MajorGain.sum` · line 40 · unverified · axioms unavailable

```lean
lemma MajorGain.sum (_hp : p.Prime) (hx : 1 < X) (hxy : X ≤ Y)
    (hs : ∀ i ∈ S, MajorGain p i ∧ X ≤ a i ∧ a (i+1) ≤ Y) :
    ∑ i ∈ S, gain i ≤ height Y - height X
```

- `block_paid` · line 63 · unverified · axioms unavailable

```lean
lemma block_paid (hp : p.Prime) (hs : ∀ i ∈ S, MajorGain p i)
    (hh : ¬Underpaid l B p) :
    ∑ i ∈ S, gain i ≤ hitTotal l B p
```

- `blocks_paid` · line 89 · unverified · axioms unavailable

```lean
lemma blocks_paid (hr : Regime l B) (hS : S ⊆ Finset.range N)
    (hs : ∀ i ∈ S, MajorGain (a i).minFac i ∧ B^l < (a i).minFac ∧
      ¬Underpaid l B (a i).minFac) : ∑ i ∈ S, gain i ≤ ∑ k ∈ Finset.range N, loss k
```

- `gain_cases` · line 110 · unverified · axioms unavailable

```lean
lemma gain_cases (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p, M < p ∧ B^l < p ∧ ((∃ i, PrimeGain p i) ∨ Underpaid l B p)
```

### [`GainGap.lean`](lean/unverified/GainGap.lean)

**unverified (not standalone, imports `GainBlock.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'GainBlock'

- `PrimeGain.desert` · line 16 · unverified · axioms unavailable

```lean
lemma PrimeGain.desert (h : PrimeGain p i) (hr : Regime l B)
    (hg : B^l < p) (hc : 2 ≤ c) (hpr : (p*c-32).Prime) : p*c ≤ c^l
```

- `Underpaid.weight` · line 51 · unverified · axioms unavailable

```lean
lemma Underpaid.weight (h : Underpaid l B p) (hr : Regime l B) (hg : B^l < p) :
    p.Prime ∧ 2 < l ∧ hitTotal l B p < Real.log l - Real.log 2
```

- `WeightedHit.inequality` · line 70 · unverified · axioms unavailable

```lean
lemma WeightedHit.inequality (h : WeightedHit l p c) (hr : Regime l B)
    (hgt : B^l < p) (hu : Underpaid l B p) : (p*c)^2 < (hitCeiling l B c)^l
```

- `ceiling_bound` · line 82 · unverified · axioms unavailable

```lean
lemma ceiling_bound (hl : 2 ≤ l) (hc : 2 ≤ c) :
    (hitCeiling l B c)^l ≤ (max B c)^(l^2)
```

- `from_large_hit` · line 89 · unverified · axioms unavailable

```lean
lemma from_large_hit (hl : 2 ≤ l) (hc : 2 ≤ c) (hh : p*c ≤ c^l) :
    (p*c)^2 ≤ c^(l^2)
```

- `Underpaid.gap` · line 95 · unverified · axioms unavailable

```lean
lemma Underpaid.gap (h : Underpaid l B p) (hr : Regime l B)
    (hg : B^(l^2) < p) (hc : 2 ≤ c) (hpr : (p*c-32).Prime) :
    (p*c)^2 < c^(l^2)
```

- `gain_test` · line 126 · unverified · axioms unavailable

```lean
lemma gain_test (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, GainTest l B p
```

- `gain_gap` · line 141 · unverified · axioms unavailable

```lean
lemma gain_gap (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p > M, p.Prime ∧ ∀ c ≥ 2, (p*c-32).Prime → p^2 ≤ c^(l^2-2)
```

- `perm_of_weight` · line 151 · unverified · axioms unavailable

```lean
theorem perm_of_weight (h : ∀ l B : ℕ, 2 ≤ l → 35 ≤ B →
    ∃ M, ∀ p > M, ¬GainTest l B p) : Perm
```

### [`GapLinks.lean`](lean/unverified/GapLinks.lean)

**unverified (not standalone, imports `FirstHole.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FirstHole'

- `AboveGap.hole_link` · line 28 · unverified · axioms unavailable

```lean
lemma AboveGap.hole_link (h : AboveGap U i) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hu : (X^l)^l ≤ U)
    (hh : ∀ r : ℕ, U < r → r.Prime → U < 4^(r-U)) :
    HoleLink l b X U (joint i) (joint (i+1)) (a (i+1)) (a (i+2))
```

- `FirstGap.choice` · line 43 · unverified · axioms unavailable

```lean
lemma FirstGap.choice (h : FirstGap U i) (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hu : (X^l)^l ≤ U)
    (hh : ∀ r : ℕ, U < r → r.Prime → U < 4^(r-U)) :
    HoleChoice l b X U (joint i) (joint (i+1)) (a (i+1)) (a (i+2))
```

- `every_hole` · line 70 · unverified · axioms unavailable

```lean
theorem every_hole (hnp : ¬Perm) (hr : Regime l B) : EveryHole l
```

### [`Gate.lean`](lean/Gate.lean)

**verified (not standalone, imports `Fixed.lean`).**

- `Shift32.no_extra` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.no_extra {A q l i v : ℕ} (hc : ∀ n ≥ A, n ≤ n ^ l ∧ Control n (n ^ l)) (hi : 2 ≤ i) (ha : A ^ l < q)
  (hq : q ≤ a (i + 1)) (hd : v ∣ a i) (hv : v ^ l < q) : v = 1
```

- `Shift32.close_extra` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.close_extra {U q l m v : ℕ} (hl : 2 ≤ l) (hm : 8 * l ≤ m) (hq : 1 < q) (hu : U ^ m ≤ q ^ (m + 2))
  (hv : (q * v) ^ m ≤ U ^ (m + 2)) : v ^ l < q
```

- `Shift32.stripped_power` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
Shift32.stripped_power {m p v : ℕ} (hp : 0 < p) (h : (p * v) ^ m ≤ p ^ (2 * m + 2)) : v ^ m ≤ p ^ (m + 2)
```

- `Shift32.GateScale.power` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.power {l m A X U : ℕ} (self : GateScale l m A X U) : 2 ≤ l
```

- `Shift32.GateScale.width` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.width {l m A X U : ℕ} (self : GateScale l m A X U) : 8 * l ≤ m
```

- `Shift32.GateScale.base` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.base {l m A X U : ℕ} (self : GateScale l m A X U) : A ^ l ≤ X
```

- `Shift32.GateScale.large` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.large {l m A X U : ℕ} (self : GateScale l m A X U) : A ≤ X
```

- `Shift32.GateScale.eq` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.eq {l m A X U : ℕ} (self : GateScale l m A X U) : U = X ^ l
```

- `Shift32.GateScale.ctrl` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.ctrl {l m A X U : ℕ} (self : GateScale l m A X U) (n : ℕ) : n ≥ A → n ≤ n ^ l ∧ Control n (n ^ l)
```

- `Shift32.GateScale.up` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.up {A U X q l i m r : ℕ} (h : GateScale l m A X U) (hs : Shared q i) (hr : Shared r (i + 1))
  (hq : q ≤ U) (hur : U < r) (hlo : a (i + 1) ^ m ≤ q ^ (2 * m + 2)) : X < q ∧ U ^ m ≤ q ^ (m + 2) ∧ a (i + 1) = q * r
```

- `Shift32.GateScale.source` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.source {A U X q l i m : ℕ} (h : GateScale l m A X U) (hs : Shared q i) (hx : X < q)
  (hu : U ^ m ≤ q ^ (m + 2)) (hsrc : a i ≤ U ∨ ∃ p, Nat.Prime p ∧ p ≤ U ∧ p ≠ q ∧ p ∣ a i ∧ a i ^ m ≤ p ^ (2 * m + 2)) :
  ∃ s ≤ U, (s = 1 ∨ Nat.Prime s ∧ s ≠ q) ∧ a i = q * s
```

- `Shift32.GateScale.entry` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.entry {A U X q l i m t : ℕ} (h : GateScale l m A X U) (ht : 2 ≤ t) (hlo : a t ≤ U) (hx : X < q)
  (hu : U ^ m ≤ q ^ (m + 2)) (hti : t ≤ i) (he : joint i = q)
  (hp :
    ∀ (j : ℕ), t ≤ j → j < i → joint j ≤ U ∧ (X < joint j → OMA.S_oeis_a257315.a (j + 1) ^ m ≤ joint j ^ (2 * m + 2))) :
  GateEntry U t i q
```

- `Shift32.GateScale.before` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.before {A U V W X l j m : ℕ} (h : GateScale l m A X U) (sc : Scale X U V W) (hj : 2 ≤ j)
  (hh : V < a j) : ∃ i t, GateMark m X U t i ∧ i < j ∧ ∀ (k : ℕ), t < k → k ≤ j → U < OMA.S_oeis_a257315.a k
```

- `Shift32.GateMark.big` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateMark.big {U X i m t : ℕ} (h : GateMark m X U t i) : joint i * joint i < a (i + 1)
```

- `Shift32.GateMark.distinct` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateMark.distinct {U X i j m t u : ℕ} (h : GateMark m X U t i) (h' : GateMark m X U u j) (hsep : i < u)
  (hlo : a (i + 1) ^ m ≤ joint i ^ (2 * m + 2)) (hlo' : a (j + 1) ^ m ≤ joint j ^ (2 * m + 2)) : joint i ≠ joint j
```

- `Shift32.GateScale.positions` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateScale.positions {A U V W X l m : ℕ} (h : GateScale l m A X U) (sc : Scale X U V W) :
  ∃ S,
    Nat.card (Returns U V) ≤ S.card ∧
      (∀ i ∈ S, ∃ t, GateMark m X U t i) ∧ Set.InjOn joint ↑({i ∈ S | ¬joint i ^ (2 * m + 2) < a (i + 1) ^ m})
```

- `Shift32.GateMark.pair` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateMark.pair {A U X l i m t : ℕ} (h : GateMark m X U t i) (hw : A ^ l ^ 3 < joint i)
  (hlo : a (i + 1) ^ m ≤ joint i ^ (2 * m + 2)) (hcl : ClearTo A (joint i) (a (i + 1))) : GatePair l m A U (joint i)
```

- `Shift32.GateBudget.power` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.power {l m B K C d : ℕ} (self : GateBudget l m B K C d) : 2 ≤ l
```

- `Shift32.GateBudget.testing` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.testing {l m B K C d : ℕ} (self : GateBudget l m B K C d) : l ≤ m
```

- `Shift32.GateBudget.wide` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.wide {l m B K C d : ℕ} (self : GateBudget l m B K C d) : 8 * l ≤ m
```

- `Shift32.GateBudget.big` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.big {l m B K C d : ℕ} (self : GateBudget l m B K C d) : 35 ≤ B
```

- `Shift32.GateBudget.ctrl` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.ctrl {l m B K C d : ℕ} (self : GateBudget l m B K C d) (n : ℕ) :
  n ≥ B → n ≤ n ^ l ∧ Control n (n ^ l)
```

- `Shift32.GateBudget.free` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.free {l m B K C d : ℕ} (self : GateBudget l m B K C d) (A : ℕ) :
  A ≥ B → ∀ U ≤ A ^ l ^ 5, ∀ (S : Finset ℕ), (∀ q ∈ S, GatePair l m A U q) → S.card ≤ C * Nat.log 2 A ^ d
```

- `Shift32.GateBudget.count` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.count {l m B K C d : ℕ} (self : GateBudget l m B K C d) (A : ℕ) :
  A ≥ B →
    ∀ i ≥ 2,
      ∀ (q : ℕ),
        Nat.Prime q →
          q ∣ OMA.S_oeis_a257315.a i →
            A ^ l ^ 3 < q →
              q ≤ A ^ l ^ 5 →
                q ^ (2 * m + 2) < OMA.S_oeis_a257315.a (i + 1) ^ m →
                  (allSet q (OMA.S_oeis_a257315.a (i + 1))).card ≤
                    K * (smallSet A q (OMA.S_oeis_a257315.a (i + 1))).card
```

- `Shift32.GateBudget.toll` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.toll {A B U l m d K C : ℕ} (h : GateBudget l m B K C d) (ha : B ≤ A) (hu : U ≤ A ^ l ^ 5)
  (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q ∧ (Spoiled (A ^ l) ((A ^ l) ^ l) l q ∨ GatePair l m A U q)) :
  S.card ≤ l * retCount l A + C * Nat.log 2 A ^ d
```

- `Shift32.GateBudget.low` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.low {A B X l i m d K C : ℕ} (h : GateBudget l m B K C d) (ha : B ≤ A) {t : ℕ}
  (hj : GateMark m X (X ^ l) t i)
  (hb : A ^ l ^ 3 < joint i ∧ joint i ≤ A ^ l ^ 5 ∧ Shared (joint i) i ∧ joint i ^ 2 < a (i + 1))
  (hlow : ¬joint i ^ (2 * m + 2) < a (i + 1) ^ m) :
  Spoiled (A ^ l) ((A ^ l) ^ l) l (joint i) ∨ GatePair l m A (X ^ l) (joint i)
```

- `Shift32.GateBudget.return_bound` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.return_bound {A B X l m d K C : ℕ} (h : GateBudget l m B K C d) (ha : B ≤ A) (hx : A ^ l ^ 3 ≤ X)
  (hx' : X ≤ A ^ l ^ 4) : retCount l X ≤ (K + 2) * l * retCount l A + C * Nat.log 2 A ^ d
```

- `Shift32.GateBudget.log_returns` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.log_returns {B l m d K C : ℕ} (h : GateBudget l m B K C d) :
  ∃ M e, ∀ X ≥ 2, retCount l X ≤ M * Nat.log 2 X ^ e
```

- `Shift32.GateBudget.log_progressions` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.log_progressions {B l m d K C : ℕ} (h : GateBudget l m B K C d) :
  ∃ C d D,
    ∀ q > D,
      ∀ (i : ℕ),
        2 ≤ i →
          Nat.Prime q →
            q ∣ OMA.S_oeis_a257315.a i →
              q ^ (2 * m + 2) < OMA.S_oeis_a257315.a (i + 1) ^ m →
                (allSet q (OMA.S_oeis_a257315.a (i + 1))).card ≤ C * Nat.log 2 q ^ d
```

- `Shift32.GateBudget.late` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.GateBudget.late {B l m d K C : ℕ} (h : GateBudget l m B K C d) (hn : ¬Perm) (ht : ¬ThinHigh m) :
  ∃ N ≥ 2, LateBound m N
```

- `Shift32.make_gate_budget` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.make_gate_budget {B l m : ℕ} (hn : ¬Perm) (hl : 2 ≤ l) (hm : 8 * l ≤ m)
  (hc : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l)) (ht : ¬ThinHigh m) (hd : ¬RichHigh l m) (he : ¬ManyGates l m) :
  ∃ T K C d, GateBudget l m T K C d
```

- `Shift32.gate_alternative` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.gate_alternative (hn : ¬Perm) :
  ∃ l ≥ 2, ∀ m ≥ 8 * l, ManyGates l m ∨ RichHigh l m ∨ ThinHigh m ∨ ∃ N ≥ 2, LateBound m N
```

- `Shift32.ManyGates.lower` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.ManyGates.lower {l m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (h : ManyGates l m) : ManyGates l n
```

- `Shift32.gate_alternatives` · line 540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.gate_alternatives (hn : ¬Perm) :
  ∃ l ≥ 2,
    (∃ m ≥ 8 * l, ThinHigh m ∨ RichHigh l m) ∨ (∀ m ≥ 8 * l, ManyGates l m) ∨ ∀ (k n : ℕ), NearPure k n ∧ NearAbove k n
```

### [`Gather.lean`](lean/Gather.lean)

**verified (not standalone, imports `Cluster.lean`).**

- `Shift32.Companions.lower` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.lower {N W A B q r : ℕ} (h : Companions N W q r) (ha : A ≤ N) (hb : W ≤ B) : Companions A B q r
```

- `Shift32.Companions.small` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Companions.small {N W q r : ℕ} (h : Companions N W q r) : q ≤ W ∧ r ≤ W
```

- `Shift32.crowd` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.crowd {U V A B k : ℕ} {α : Type} [Fintype α] (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V) (hctrl : Control A U)
  (f g : α → ℕ) (hf : Function.Injective f) (hgood : ∀ (x : α), Companions V B (f x) (g x))
  (hn : Nat.card (Records A U V) * k < Fintype.card α) : Cluster A V B k
```

- `Shift32.sample_band` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.sample_band {N U V W : ℕ} (h : Scale N U V W) {α : Type} [Fintype α]
  (hα : Fintype.card α ≤ Nat.card (Records N U V) + 1) :
  ∃ f g, Function.Injective f ∧ ∀ (x : α), Companions N W (f x) (g x)
```

- `Shift32.collect_bands` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.collect_bands {U V A k : ℕ} {x : ℕ → ℕ} (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V) (hctrl : Control A U)
  (hx : x 0 = V) (hm : Monotone x) (hk : 1 ≤ k)
  (hs : ∀ (i : ℕ), ∃ u v, Scale (x i) u v (x (i + 1)) ∧ Nat.card (Records A U V) ≤ Nat.card (Records (x i) u v)) :
  Cluster A V (x k) k
```

- `Shift32.frequent_clusters` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.frequent_clusters {k : ℕ} (hk : 1 ≤ k) :
  ∃ e, 0 < e ∧ (¬Perm → ∀ (D : ℕ), ∃ A ≥ D, ∃ V ≥ A, Cluster A V (A ^ e) k)
```

### [`Growth.lean`](lean/Growth.lean)

**verified (not standalone, imports `Returns.lean`).**

- `Shift32.compare_eventually` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.compare_eventually {l B : ℕ} (hl : 1 ≤ l) (hb : 35 ≤ B) (hctrl : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l))
  (p : ℕ) : ∃ T, ∀ X ≥ T, ∃ n < X, 0 < n ∧ 2 ^ p * n ≤ X ∧ retCount l X + 1 ≤ retCount l n + excCount l X
```

- `Shift32.pow_comparison` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.pow_comparison {B p : ℕ} {R D : ℕ → ℕ} (_hp : 0 < p)
  (hr : ∀ X ≥ B, ∃ n < X, 0 < n ∧ 2 ^ p * n ≤ X ∧ R X + 1 ≤ R n + D X) (hd : ∀ X ≥ B, D X ^ p < X) :
  ∃ C, ∀ X ≥ 1, R X ^ p ≤ C * X
```

- `Shift32.few_returns` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.few_returns {l B : ℕ} (hl : 1 ≤ l) (hb : 35 ≤ B) (hctrl : ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l))
  (hd : Few (excCount l)) : Few (retCount l)
```

- `Shift32.count_dichotomy` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_dichotomy :
  ∃ l,
    1 ≤ l ∧
      (¬Perm →
        (∃ K ≥ 1, ∀ (T : ℕ), ∃ X ≥ T, X ≤ excCount l X ^ K) ∨
          Few (retCount l) ∧ ∃ B ≥ 35, ∀ n ≥ B, n ≤ n ^ l ∧ Control n (n ^ l))
```

### [`HitLoss.lean`](lean/unverified/HitLoss.lean)

**unverified (not standalone, imports `ValueClear.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ValueClear'

- `mem_weightedHits` · line 34 · unverified · axioms unavailable

```lean
lemma mem_weightedHits : c ∈ weightedHits l p ↔ WeightedHit l p c
```

- `hitTotal_nonneg` · line 39 · unverified · axioms unavailable

```lean
lemma hitTotal_nonneg (l B p : ℕ) : 0 ≤ hitTotal l B p
```

- `WeightedHit.total` · line 42 · unverified · axioms unavailable

```lean
lemma WeightedHit.total (h : WeightedHit l p c) (B : ℕ) :
    height (p*c) - height (hitCeiling l B c) ≤ hitTotal l B p
```

- `Regime.past` · line 47 · unverified · axioms unavailable

```lean
lemma Regime.past (hr : Regime l B) (hg : B^l < p) : 35 < p
```

- `WeightedHit.small_next` · line 50 · unverified · axioms unavailable

```lean
lemma WeightedHit.small_next (h : WeightedHit l p c) (hr : Regime l B)
    (hk : 3 ≤ k) (he : a k = p*c) : a (k+1) ≤ (max B c.minFac)^l
```

- `WeightedHit.next_ne` · line 56 · unverified · axioms unavailable

```lean
lemma WeightedHit.next_ne (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hk : 3 ≤ k) (he : a k = p*c) :
    a (k+1) ≠ p
```

- `WeightedHit.loss_bound` · line 73 · unverified · axioms unavailable

```lean
lemma WeightedHit.loss_bound (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hk : 3 ≤ k) (he : a k = p*c) :
    hitWeight l B p c ≤ loss k
```

- `WeightedHit.previous` · line 93 · unverified · axioms unavailable

```lean
lemma WeightedHit.previous (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hi : 3 ≤ i) (hd : p ∣ a i)
    (hlarge : p^2 ≤ a (i+1)) :
    ∃ k ≤ i, 3 ≤ k ∧ a k = p*c ∧ hitWeight l B p c ≤ loss k
```

- `sum_hitTotal` · line 116 · unverified · axioms unavailable

```lean
lemma sum_hitTotal (hr : Regime l B) (hS : ∀ p ∈ S, GainReach l B N p) :
    ∑ p ∈ S, hitTotal l B p ≤ ∑ k ∈ Finset.range N, loss k
```

### [`HoleCut.lean`](lean/unverified/HoleCut.lean)

**unverified (not standalone, imports `PrimeInterval.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PrimeInterval'

- `CutResult.edge` · line 16 · unverified · axioms unavailable

```lean
lemma CutResult.edge (ha : A ≤ V) (h : CutResult A R₁ V U W K d) :
    ∃ p r s : ℕ, PureEdge A R₁ p r ∧ V < p ∧ p ≤ U ∧ U < r ∧ r ≤ W ∧
      s.Prime ∧ s ≠ p ∧ (r*s-32).Prime ∧ A < s ∧ s ≤ R₁
```

- `CutBand.hole` · line 46 · unverified · axioms unavailable

```lean
lemma CutBand.hole (h : CutBand k d b m n A L Z R₁ K F) (hb : 3 ≤ b)
    (hm : 6*b ≤ m) (hl : 648^(2*b) ≤ L) :
    ∃ p > L, ∃ r s, HolePair k p r s
```

- `OneCut.holes` · line 66 · unverified · axioms unavailable

```lean
lemma OneCut.holes (h : OneCut k) : HoleTest k
```

- `GradedCuts.holes` · line 73 · unverified · axioms unavailable

```lean
lemma GradedCuts.holes (h : GradedCuts k d) : HoleTest k
```

- `hole_alternative` · line 80 · unverified · axioms unavailable

```lean
theorem hole_alternative (hnp : ¬Perm) :
    ControlFailure ∨ ∀ k ≥ 4, HoleTest k
```

### [`Holes.lean`](lean/Holes.lean)

**verified (not standalone, imports `Down.lean`).**

- `Shift32.BandRise.plain` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.plain {B U X l i m : ℕ} (hr : Regime l B) (hm : 4 * l ≤ m) (hx : B ≤ X) (h : BandRise l X U i)
  (hd : DoubleLow m i) : PlainRun l m i
```

- `Shift32.BandRise.covered` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.covered {B U X l i m e : ℕ} (hr : Regime l B) (hm : 4 * l ≤ m) (hx : B ≤ X) (h : BandRise l X U i)
  (hd : PairCovered e m i) : joint i ∈ partnerSet e m U
```

- `Shift32.BandRise.distinct` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.BandRise.distinct {B U X l i j m : ℕ} (hr : Regime l B) (hm : 4 * l ≤ m) (hx : B ≤ X) (h : BandRise l X U i)
  (h' : BandRise l X U j) (hd : DoubleLow m i) (hd' : DoubleLow m j) (he : joint i = joint j) : i = j
```

- `Shift32.Marked.data` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Marked.data {l m e W V : ℕ} {S : Finset ℕ} (self : Marked l m e W V S) (i : ℕ) :
  i ∈ S → RunRise l i ∧ W < joint i ∧ joint i ≤ V ∧ W < priorPrime i ∧ priorPrime i ≤ V ∧ ¬PairCovered e m i
```

- `Shift32.Marked.distinct` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Marked.distinct {l m e W V : ℕ} {S : Finset ℕ} (self : Marked l m e W V S) (i : ℕ) :
  i ∈ S → ∀ j ∈ S, DoubleLow m i → DoubleLow m j → joint i = joint j → i = j
```

- `Shift32.sample_hole` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.sample_hole {B U X l m e d : ℕ} (hn : ¬Perm) (hr : Regime l B) (hm : 4 * l ≤ m) (hx : B ≤ X)
  (hx' : level l 2 ≤ X) (hu : (X ^ l) ^ l ≤ U) (hd : d ≤ downCount l U) (hs : 2 * (partnerSet e m U).card ≤ d) :
  ∃ S, d + 1 ≤ 2 * S.card ∧ Marked l m e X U S
```

### [`Intervals.lean`](lean/Intervals.lean)

**verified (not standalone, imports `Holes.lean`).**

- `Shift32.Marked.grow` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Marked.grow {U V X l m e : ℕ} {S : Finset ℕ} (h : Marked l m e X U S) (hu : U ≤ V) : Marked l m e X V S
```

- `Shift32.Marked.combine` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Marked.combine {W X Y l m e : ℕ} {S T : Finset ℕ} (h : Marked l m e W X S) (h' : Marked l m e X Y T)
  (hw : W ≤ X) (hx : X ≤ Y) : Marked l m e W Y (S ∪ T) ∧ Disjoint S T
```

- `Shift32.extent_succ` · line 33 · verified · axioms `propext`

```lean
Shift32.extent_succ (A l w n : ℕ) : A ^ extent l w (n + 1) = (((A ^ extent l w n) ^ l) ^ l) ^ w
```

- `Shift32.extent_base` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.extent_base {l n w : ℕ} (hl : 2 ≤ l) (hw : 1 ≤ w) : l ≤ extent l w n
```

- `Shift32.sample_bands` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.sample_bands {A B l m e d w : ℕ} (hn : ¬Perm) (hr : Regime l B) (hm : 4 * l ≤ m) (hw : 1 ≤ w) (ha : B ≤ A)
  (ha' : level l 2 ≤ A) (hd : ∀ U ≥ A, d ≤ downCount l U) (hh : HolesIn e m w A d) (n : ℕ) :
  ∃ S, n * (d + 1) ≤ 2 * S.card ∧ Marked l m e (A ^ l) (A ^ extent l w n) S
```

### [`JointBudget.lean`](lean/JointBudget.lean)

**verified (not standalone, imports `JointCounts.lean`).**

- `Shift32.initial_iff` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.initial_iff {X c p : ℕ} : c ∈ initialHits p X ↔ c ≤ X ∧ 2 ≤ c ∧ Nat.Prime (p * c - 32)
```

- `Shift32.initial_pos` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.initial_pos {X p : ℕ} : 0 < (initialHits p X).card ↔ Hit X p
```

- `Shift32.JHigh.used` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JHigh.used {X c l i : ℕ} (h : JHigh (X ^ l) i) (hl : 2 ≤ l) (hc : c ∈ initialHits (joint i) X) :
  ∃ k ≥ 1, a k = joint i * c
```

- `Shift32.hit_joint_down` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.hit_joint_down {B X c l k p : ℕ} (hr : Regime l B) (hx : B ≤ X) (hp : Nat.Prime p) (hxp : X ^ l < p)
  (hc : c ∈ initialHits p X) (hk : 1 ≤ k) (he : a k = p * c) : JDown (X ^ l) (k - 1) ∧ joint (k - 1) = p
```

- `Shift32.joint_fees` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.joint_fees {B X l : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (P : Finset ℕ)
  (hp : ∀ p ∈ P, ∃ i, JHigh (X ^ l) i ∧ joint i = p) : ∑ p ∈ P, (initialHits p X).card ≤ jCount (X ^ l)
```

- `Shift32.j_down_count` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.j_down_count {V : ℕ} (hnp : ¬Perm) (S : Finset ℕ) (hs : ∀ i ∈ S, JDown V i) : S.card ≤ jCount V
```

- `Shift32.joint_weighted` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.joint_weighted {B X l d : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (S : Finset ℕ)
  (hs : ∀ i ∈ S, JHigh (X ^ l) i)
  (h : ∀ p ∈ Finset.image joint S, {i ∈ S | joint i = p}.card ≤ d * (initialHits p X).card) :
  S.card ≤ d * jCount (X ^ l)
```

### [`JointCounts.lean`](lean/JointCounts.lean)

**verified (not standalone, imports `ExitWindow.lean`).**

- `Shift32.j_finite` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.j_finite (hnp : ¬Perm) (V : ℕ) : {i | JDown V i}.Finite
```

- `Shift32.joint_balance` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.joint_balance {V N : ℕ} (hv : joint 2 ≤ V) (hn : 2 ≤ N) :
  (Finset.filter (JUp V) (Finset.range N)).card =
    (Finset.filter (JDown V) (Finset.range N)).card + if V < joint N then 1 else 0
```

- `Shift32.j_up_set` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.j_up_set {V : ℕ} (hnp : ¬Perm) (hv : joint 2 ≤ V) : ∃ S, S.card = jCount V + 1 ∧ ∀ i ∈ S, JUp V i
```

- `Shift32.JUp.band` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JUp.band {B Y l i : ℕ} (h : JUp (Y ^ l) i) (hr : Regime l B) (hy : B ≤ Y) : Y < joint i ∧ joint i ≤ Y ^ l
```

- `Shift32.j_minimum` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.j_minimum (l M : ℕ) : ∃ X ≥ M, JMinimum l X
```

- `Shift32.JChange.product` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JChange.product {i : ℕ} (h : JChange i) : joint i * joint (i + 1) ∣ a (i + 1)
```

- `Shift32.JChange.step` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JChange.step {B l i : ℕ} (h : JChange i) (hr : Regime l B) (hx : B ≤ joint i) :
  joint (i + 1) ≤ a (i + 1) ∧ a (i + 1) ≤ joint i ^ l
```

- `Shift32.sample_from` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.sample_from {B X l K : ℕ} (h : ∀ Y ≥ X, K ≤ jCount (Y ^ l)) (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
  (hj : joint 2 ≤ X) (m : ℕ) :
  ∃ S, m * (K + 1) ≤ S.card ∧ ∀ i ∈ S, JHigh (X ^ l) i ∧ joint i ≤ X ^ l ^ (m + 1) ∧ joint i < joint (i + 1)
```

- `Shift32.JMinimum.sample` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JMinimum.sample {B X l : ℕ} (h : JMinimum l X) (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hj : joint 2 ≤ X)
  (m : ℕ) :
  ∃ S,
    m * (jCount (X ^ l) + 1) ≤ S.card ∧ ∀ i ∈ S, JHigh (X ^ l) i ∧ joint i ≤ X ^ l ^ (m + 1) ∧ joint i < joint (i + 1)
```

### [`JointLink.lean`](lean/JointLink.lean)

**verified (not standalone, imports `LongRun.lean`).**

- `Shift32.JointLink.source` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.source {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : Nat.Prime p
```

- `Shift32.JointLink.target` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.target {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : Nat.Prime r
```

- `Shift32.JointLink.ne` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.ne {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : p ≠ r
```

- `Shift32.JointLink.src` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.src {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : X ^ l < p
```

- `Shift32.JointLink.dst` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.dst {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : X ^ l < r
```

- `Shift32.JointLink.first` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.first {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : Nat.Prime (v - 32)
```

- `Shift32.JointLink.second` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.second {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : Nat.Prime (w - 32)
```

- `Shift32.JointLink.diff` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.diff {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : v ≠ w
```

- `Shift32.JointLink.prod` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.prod {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : p * r ∣ v
```

- `Shift32.JointLink.dvd` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.dvd {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : r ∣ w
```

- `Shift32.JointLink.least` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.least {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : r = (v.gcd w).minFac
```

- `Shift32.JointLink.bound` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.bound {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : v ≤ p ^ l
```

- `Shift32.JointLink.upper` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.upper {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : w ≤ p ^ l
```

- `Shift32.JointLink.clear` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.clear {l b X p r v w : ℕ} (self : JointLink l b X p r v w) : ClearTo b p v
```

- `Shift32.JointLink.factors` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.factors {l b X p r v w : ℕ} (self : JointLink l b X p r v w) (s : ℕ) :
  Nat.Prime s → s ∣ v → X < s ∧ w ≤ s ^ l ∧ ClearTo b s w
```

- `Shift32.JHigh.link` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JHigh.link {B X l i b D : ℕ} (h : JHigh (X ^ l) i) (hr : Regime l B) (hx : B ≤ X) (hs : Sealed b D)
  (hd : D ≤ X) : JointLink l b X (joint i) (joint (i + 1)) (a (i + 1)) (a (i + 2))
```

- `Shift32.JointLink.extra` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointLink.extra {X l r p v b w : ℕ} (h : JointLink l b X p r v w) (hne : v ≠ p * r) : p * r * X < v
```

- `Shift32.JointOrder.ne` · line 69 · verified · axioms `propext`

```lean
Shift32.JointOrder.ne {p v w v' w' : ℕ} (self : JointOrder p v w v' w') : v ≠ v'
```

- `Shift32.JointOrder.first` · line 70 · verified · axioms `propext`

```lean
Shift32.JointOrder.first {p v w v' w' : ℕ} (self : JointOrder p v w v' w') : p ∣ v' → v < v'
```

- `Shift32.JointOrder.second` · line 71 · verified · axioms `propext`

```lean
Shift32.JointOrder.second {p v w v' w' : ℕ} (self : JointOrder p v w v' w') : p ∣ w' → v < w'
```

- `Shift32.JointOrder.after` · line 72 · verified · axioms `propext`

```lean
Shift32.JointOrder.after {p v w v' w' : ℕ} (self : JointOrder p v w v' w') (s : ℕ) :
  Nat.Prime s → s ∣ v → (s ∣ v' → w ≤ v') ∧ (s ∣ w' → w < w')
```

- `Shift32.joint_order` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.joint_order {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) :
  JointOrder (joint i) (a (i + 1)) (a (i + 2)) (a (j + 1)) (a (j + 2))
```

### [`JointPair.lean`](lean/JointPair.lean)

**verified (not standalone, imports `LastJoint.lean`).**

- `Shift32.count_through` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.count_through {W X i p : ℕ} (hi : 2 ≤ i) (hp : Nat.Prime p) (hd : p ∣ a i) (hx : X ≤ p)
  (hY : a (i + 1) ≤ X ^ W) : (allThrough p (a (i + 1))).card ≤ (termSet W X).card
```

- `Shift32.test_through` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.test_through {W X i k p b D : ℕ} (hs : Sealed b D) (hd : D ≤ X) (hi : 2 ≤ i) (hp : Nat.Prime p) (hdp : p ∣ a i)
  (hx : X < p) (hY : a (i + 1) ≤ X ^ W) (hc : (termSet W X).card ^ k < X) : TestThrough b k X p (a (i + 1))
```

- `Shift32.JointPair.excess` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.excess {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : ExcessGap b k X p Y
```

- `Shift32.JointPair.other` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.other {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : Nat.Prime r
```

- `Shift32.JointPair.larger` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.larger {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : p < r
```

- `Shift32.JointPair.grow` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.grow {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) :
  ∃ n ≥ 1, n ^ k < X ∧ p ^ (n + 1) < r ^ n
```

- `Shift32.JointPair.prod` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.prod {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : p * r ∣ Y
```

- `Shift32.JointPair.upper` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.upper {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : Y ≤ p ^ l
```

- `Shift32.JointPair.shift` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.shift {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : Nat.Prime (Z - 32)
```

- `Shift32.JointPair.out` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.out {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : r ∣ Z
```

- `Shift32.JointPair.leave` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.leave {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : ¬p ∣ Z
```

- `Shift32.JointPair.bound` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.bound {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : Z ≤ p ^ l
```

- `Shift32.JointPair.rough` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.rough {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) : ¬Small X Z
```

- `Shift32.JointPair.factors` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.JointPair.factors {l b k X p r Y Z : ℕ} (self : JointPair l b k X p r Y Z) (s : ℕ) :
  Nat.Prime s → s ∣ Y → X < s ∧ TestThrough b k X s Z
```

- `Shift32.LastShared.growth` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.growth {B X l i n : ℕ} {H : ℝ} (h : LastShared H i) (hr : Regime l B) (hx : B ≤ X)
  (hh : lg (X ^ l) ≤ H) (hu : H ≤ 4 * lg (X ^ l)) (hg : (↑n + 1) * lg (joint i) < ↑n * lg (joint (i + 1))) :
  HighWitness l n (joint i) (a (i + 1))
```

- `Shift32.LastShared.pair` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.pair {B X l i k n b D : ℕ} {H : ℝ} (h : LastShared H i) (hr : Regime l B) (hx : B ≤ X)
  (hh : lg (X ^ l) ≤ H) (hu : H ≤ 4 * lg (X ^ l)) (hg : (↑n + 1) * lg (joint i) < ↑n * lg (joint (i + 1)))
  (hs : Sealed b D) (hd : D ≤ X) (hn : 1 ≤ n) (hn' : n ^ k < X) (hc : (termSet (4 * l ^ 2) X).card ^ k < X) :
  JointPair l b k X (joint i) (joint (i + 1)) (a (i + 1)) (a (i + 1 + 1))
```

### [`JointPass.lean`](lean/JointPass.lean)

**verified (not standalone, imports `SideEntry.lean`).**

- `Shift32.FirstRay.detailed` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.FirstRay.detailed {A X Y k n C b : ℕ} {F : ℕ → ℕ} {R₁ : ℕ} {Q T : ℕ → ℕ} (h : FirstRay Arrives Q T)
  (hnp : ¬Perm) (w : Ramp joint F C) (hc : C ≤ A) (hreg : PureRegion k b A X Y R₁) (hr : F^[n + 2] X ≤ Y) :
  ∃ i, DetailedPass Q T A X Y R₁ n i
```

- `Shift32.RareFalls.common` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RareFalls.common {k : ℕ} (hf : RareFalls k) (hs : SlowJoint) (hk : 4 ≤ k) (hnp : ¬Perm) : CommonRegions k
```

- `Shift32.CommonRegions.three` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.CommonRegions.three {k : ℕ} (h : CommonRegions k) (hnp : ¬Perm) : ThreeRays k
```

### [`JumpSweep.lean`](lean/unverified/JumpSweep.lean)

**unverified (not standalone, imports `SlowTracks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SlowTracks'

- `trace_loop` · line 14 · unverified · axioms unavailable

```lean
lemma trace_loop {G : ℕ → ℕ} (hi : i ≤ j) :
    ∃ m : ℕ, ∃ f : ℕ → ℕ, G (f 0) = G i ∧ f m = j ∧
    Set.InjOn (G ∘ f) (Set.Iic m) ∧
    (∀ k ≤ m, i ≤ f k ∧ f k ≤ j) ∧
    (∀ k < m, f k < f (k+1) ∧ G (f k+1) = G (f (k+1)))
```

- `sweep_to` · line 57 · unverified · axioms unavailable

```lean
lemma sweep_to (hint : joint 2 ≤ X) (hxy : X ≤ Y) (hi : 2 ≤ i)
    (hgt : Y < joint i) : ∃ t u, SweepAt X Y i t u
```

- `finite_jumps` · line 75 · unverified · axioms unavailable

```lean
lemma finite_jumps (hnp : ¬Perm) (F : ℕ → ℕ) (X : ℕ) : Finite (Falls joint F X)
```

- `jumps_min` · line 83 · unverified · axioms unavailable

```lean
lemma jumps_min (W l M : ℕ) :
    ∃ A ≥ M, ∀ V ≥ A, jumps W (A^l) ≤ jumps W (V^l)
```

- `jump_sweeps` · line 90 · unverified · axioms unavailable

```lean
lemma jump_sweeps (hnp : ¬Perm) (hint : joint 2 ≤ X) (hw : W ≠ 0) :
    ∃ (S : Finset ℕ) (t₁ t₂ : ℕ → ℕ), S.Nonempty ∧ jumps W X ≤ S.card ∧
      (∀ i ∈ S, Sweep X (X^W) (t₁ i) (t₂ i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j
```

### [`Keys4.lean`](lean/unverified/Keys4.lean)

**unverified (not standalone, imports `LocalUp.lean`) — fails.**

First error

> Unknown constant `Real.le_exp_iff_log_le`

No named theorems or lemmas found.

### [`LastAudit.lean`](lean/LastAudit.lean)

**verified.**

- `OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.exists_prime_add_32_dvd_gt {M : ℕ} (hM : Odd M) (B : ℕ) : ∃ p > B, Nat.Prime p ∧ M ∣ p + 32
```

- `OMA.R_oeis_a257315_R1.mem_L_34` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_34 (k : ℕ) : 34 ∈ OMA.S_oeis_a257315.L k
```

- `OMA.R_oeis_a257315_R1.step_spec` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.step_spec {l : List ℕ} (h34 : 34 ∈ l) (hodd : Odd l.headI) (hgt1 : 1 < l.headI) :
  (∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.step l = p + 32) ∧
    OMA.S_oeis_a257315.step l ∉ l ∧
      1 < (OMA.S_oeis_a257315.step l).gcd l.headI ∧
        Odd (OMA.S_oeis_a257315.step l) ∧
          35 ≤ OMA.S_oeis_a257315.step l ∧
            ∀ (m : ℕ), (∃ p, Nat.Prime p ∧ m = p + 32) → m ∉ l → 1 < m.gcd l.headI → OMA.S_oeis_a257315.step l ≤ m
```

- `OMA.R_oeis_a257315_R1.L_head_props` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.L_head_props (k : ℕ) :
  (∀ m ∈ OMA.S_oeis_a257315.L k, ∃ p, Nat.Prime p ∧ m = p + 32) ∧
    (1 ≤ k → Odd (OMA.S_oeis_a257315.L k).headI ∧ 35 ≤ (OMA.S_oeis_a257315.L k).headI)
```

- `OMA.R_oeis_a257315_R1.mem_L_iff_exists_a` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.mem_L_iff_exists_a (k m : ℕ) :
  m ∈ OMA.S_oeis_a257315.L k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ OMA.S_oeis_a257315.a i = m
```

- `OMA.R_oeis_a257315_R1.a_mem_L_self` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_mem_L_self {n : ℕ} (hn : 1 ≤ n) : OMA.S_oeis_a257315.a n ∈ OMA.S_oeis_a257315.L (n - 1)
```

- `OMA.R_oeis_a257315_R1.a_prime_sub_32` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_prime_sub_32 {n : ℕ} (hn : 1 ≤ n) : ∃ p, Nat.Prime p ∧ OMA.S_oeis_a257315.a n = p + 32
```

- `OMA.R_oeis_a257315_R1.a_odd_and_ge_35` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_odd_and_ge_35 {n : ℕ} (hn : 2 ≤ n) : Odd (OMA.S_oeis_a257315.a n) ∧ 35 ≤ OMA.S_oeis_a257315.a n
```

- `OMA.R_oeis_a257315_R1.a_succ_eq_step` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_succ_eq_step {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) = OMA.S_oeis_a257315.step (OMA.S_oeis_a257315.L (n - 1))
```

- `OMA.R_oeis_a257315_R1.a_step_props` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_step_props {n : ℕ} (hn : 2 ≤ n) :
  OMA.S_oeis_a257315.a (n + 1) ∉ OMA.S_oeis_a257315.L (n - 1) ∧
    1 < (OMA.S_oeis_a257315.a (n + 1)).gcd (OMA.S_oeis_a257315.a n) ∧
      ∀ (m : ℕ),
        (∃ p, Nat.Prime p ∧ m = p + 32) →
          m ∉ OMA.S_oeis_a257315.L (n - 1) → 1 < m.gcd (OMA.S_oeis_a257315.a n) → OMA.S_oeis_a257315.a (n + 1) ≤ m
```

- `OMA.R_oeis_a257315_R1.a_ne_of_lt` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : OMA.S_oeis_a257315.a i ≠ OMA.S_oeis_a257315.a j
```

- `OMA.R_oeis_a257315_R1.a_injOn` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.a_injOn : Set.InjOn OMA.S_oeis_a257315.a (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_injOn` · line 231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_injOn : Set.InjOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1)
```

- `OMA.R_oeis_a257315_R1.sub_32_mapsTo` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.sub_32_mapsTo : Set.MapsTo (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.used_of_dvd_of_infinite {q : ℕ} (hq : Nat.Prime q)
  (hq_inf : {n | 1 ≤ n ∧ q ∣ OMA.S_oeis_a257315.a n}.Infinite) {p : ℕ} (hp : Nat.Prime p) (hq_dvd : q ∣ p + 32) :
  ∃ i, 1 ≤ i ∧ OMA.S_oeis_a257315.a i = p + 32
```

- `OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.bijOn_of_exists_prime_infinite_dvd
  (hex : ∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) :
  Set.BijOn (fun n => OMA.S_oeis_a257315.a n - 32) (Set.Ici 1) {p | Nat.Prime p}
```

- `OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a257315_R1.minFac_eventually_gt_of_no_infinite
  (hno : ¬∃ r, Nat.Prime r ∧ {n | 1 ≤ n ∧ r ∣ OMA.S_oeis_a257315.a n}.Infinite) (K : ℕ) :
  ∃ N, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n → K < (OMA.S_oeis_a257315.a n).minFac
```

- `MissingLinnik.sum_log_factorial` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.sum_log_factorial (n : ℕ) : ∑ k ∈ Finset.Ioc 0 n, Real.log ↑k = Real.log ↑n.factorial
```

- `MissingLinnik.log_factorial_lower` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.log_factorial_lower (n : ℕ) : ↑n * Real.log ↑n - ↑n ≤ Real.log ↑n.factorial
```

- `MissingLinnik.product_row_factors_dvd_det` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.product_row_factors_dvd_det.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι]
  [DecidableEq ι] (M : Matrix ι ι R) (a : ι → R) (h : ∀ (i j : ι), a i ∣ M i j) : ∏ i, a i ∣ M.det
```

- `MissingLinnik.row_prime_powers_dvd_det` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.row_prime_powers_dvd_det.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι] [DecidableEq ι]
  (M : Matrix ι ι R) (p : R) (h : ι → ℕ) (hrow : ∀ (i j : ι), p ^ h i ∣ M i j) : p ^ ∑ i, h i ∣ M.det
```

- `MissingLinnik.det_unitriangular_mul` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_unitriangular_mul.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] (U M : Matrix ι ι R) (htri : U.IsLowerTriangular) (hdiag : ∀ (i : ι), U i i = 1) : (U * M).det = M.det
```

- `MissingLinnik.dvd_iterate_derivative_mul` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.dvd_iterate_derivative_mul.{u_1} {R : Type u_1} [CommRing R] (a z : R) (P Q : Polynomial R)
  (hP : ∀ (j : ℕ), a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[j] P)) (n : ℕ) :
  a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (P * Q))
```

- `MissingLinnik.pow_dvd_iterate_derivative_pow` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.pow_dvd_iterate_derivative_pow.{u_1} {R : Type u_1} [CommRing R] (a z : R) (P : Polynomial R)
  (hP : ∀ (j : ℕ), a ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[j] P)) (h n : ℕ) :
  a ^ h ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (P ^ h))
```

- `MissingLinnik.frobenius_polynomial_derivatives_dvd` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.frobenius_polynomial_derivatives_dvd.{u_1} {R : Type u_1} [CommRing R] (p : ℕ) (z w : R)
  (hf : ↑p ∣ z ^ p - w) (n : ℕ) :
  ↑p ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] (Polynomial.X ^ p - Polynomial.C w))
```

- `MissingLinnik.modified_row_derivatives_dvd` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.modified_row_derivatives_dvd.{u_1} {R : Type u_1} [CommRing R] (p : ℕ) (z w : R) (hf : ↑p ∣ z ^ p - w)
  (Q : Polynomial R) (h n : ℕ) :
  ↑p ^ h ∣ Polynomial.eval z ((⇑Polynomial.derivative)^[n] ((Polynomial.X ^ p - Polynomial.C w) ^ h * Q))
```

- `MissingLinnik.det_eq_one_of_degree_lower` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_eq_one_of_degree_lower.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [Fintype ι]
  [DecidableEq ι] (U : Matrix ι ι R) (degree : ι → ℕ) (hdiag : ∀ (i : ι), U i i = 1)
  (hlower : ∀ (i j : ι), i ≠ j → degree i ≤ degree j → U i j = 0) : U.det = 1
```

- `MissingLinnik.rowDifferenceCoeff_zero_of_lt` · line 567 · verified · axioms `propext`

```lean
MissingLinnik.rowDifferenceCoeff_zero_of_lt.{u_1} {K : Type u_1} [Ring K] (p h r s u v : ℕ) (hr : r < u) :
  MissingLinnik.rowDifferenceCoeff p h r s u v = 0
```

- `MissingLinnik.rowDifferenceCoeff_at_or_above` · line 576 · verified · axioms `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifferenceCoeff_at_or_above.{u_1} {K : Type u_1} [Ring K] (p h r s u v : ℕ) (hp : 0 < p)
  (hpr : p * h ≤ r) (hru : r ≤ u) : MissingLinnik.rowDifferenceCoeff p h r s u v = if r = u ∧ s = v then 1 else 0
```

- `MissingLinnik.rowDifference_eq_sum` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_eq_sum.{u_1} {K : Type u_1} [CommRing K] (p h r s R S : ℕ) (B : ℕ → ℕ → K) (hr : r < R)
  (hs : s + h < S) :
  MissingLinnik.rowDifference p B h r s = ∑ i, MissingLinnik.rowDifferenceCoeff p h r s ↑i.1 ↑i.2 * B ↑i.1 ↑i.2
```

- `MissingLinnik.rowDifference_map` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_map.{u_1, u_2, u_3} {K : Type u_1} {V : Type u_2} {W : Type u_3} [Ring K] [AddCommGroup V]
  [AddCommGroup W] [_root_.Module K V] [_root_.Module K W] (L : V →ₗ[K] W) (p h r s : ℕ) (B : ℕ → ℕ → V) :
  L (MissingLinnik.rowDifference p B h r s) = MissingLinnik.rowDifference p (fun r s => L (B r s)) h r s
```

- `MissingLinnik.rowDifference_polynomial` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_polynomial.{u_1} {K : Type u_1} [CommRing K] (p h r s : ℕ) (w : K) (hr : p * h ≤ r) :
  MissingLinnik.rowDifference p (fun r s => Polynomial.X ^ r * Polynomial.C (w ^ s)) h r s =
    (Polynomial.X ^ p - Polynomial.C w) ^ h * Polynomial.X ^ (r - p * h) * Polynomial.C (w ^ s)
```

- `MissingLinnik.det_rowDifference` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.det_rowDifference.{u_1} {K : Type u_1} [CommRing K] (p R S : ℕ) (B : ℕ → ℕ → Fin R × Fin S → K)
  (h : Fin R × Fin S → ℕ) (hp : 0 < p) (hr : ∀ (i : Fin R × Fin S), p * h i ≤ ↑i.1)
  (hs : ∀ (i : Fin R × Fin S), ↑i.2 + h i < S) :
  (Matrix.of fun i j => MissingLinnik.rowDifference p (fun r s => B r s j) (h i) ↑i.1 ↑i.2).det =
    (Matrix.of fun i j => B (↑i.1) (↑i.2) j).det
```

- `MissingLinnik.map_monomialJet` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.map_monomialJet.{u_1, u_2} {K : Type u_1} {L : Type u_2} [CommRing K] [CommRing L] (f : K →+* L) (z w : K)
  (j r s : ℕ) : f (MissingLinnik.monomialJet z w j r s) = MissingLinnik.monomialJet (f z) (f w) j r s
```

- `MissingLinnik.rowDifference_monomialJet` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_monomialJet.{u_1} {K : Type u_1} [CommRing K] (p h r s j : ℕ) (z w : K) :
  MissingLinnik.rowDifference p (MissingLinnik.monomialJet z w j) h r s =
    Polynomial.eval z
      ((⇑Polynomial.derivative)^[j]
        (MissingLinnik.rowDifference p (fun r s => Polynomial.X ^ r * Polynomial.C (w ^ s)) h r s))
```

- `MissingLinnik.rowDifference_monomialJet_dvd` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.rowDifference_monomialJet_dvd.{u_1} {K : Type u_1} [CommRing K] (p h r s j : ℕ) (z w : K) (hr : p * h ≤ r)
  (hf : ↑p ∣ z ^ p - w) : ↑p ^ h ∣ MissingLinnik.rowDifference p (MissingLinnik.monomialJet z w j) h r s
```

- `MissingLinnik.prime_power_dvd_jet_determinant` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.prime_power_dvd_jet_determinant.{u_1} {K : Type u_1} [CommRing K] (p R S : ℕ) (z w : Fin R × Fin S → K)
  (j h : Fin R × Fin S → ℕ) (hp : 0 < p) (hr : ∀ (i : Fin R × Fin S), p * h i ≤ ↑i.1)
  (hs : ∀ (i : Fin R × Fin S), ↑i.2 + h i < S) (hf : ∀ (c : Fin R × Fin S), ↑p ∣ z c ^ p - w c) :
  ↑p ^ ∑ i, h i ∣ (Matrix.of fun i c => MissingLinnik.monomialJet (z c) (w c) (j c) ↑i.1 ↑i.2).det
```

- `MissingLinnik.integer_dvd_quadratic_iff` · line 741 · verified · axioms `propext`

```lean
MissingLinnik.integer_dvd_quadratic_iff {d : ℤ} (p : ℕ) (x : ℤ√d) : ↑p ∣ x ↔ ↑p ∣ x.re ∧ ↑p ∣ x.im
```

- `MissingLinnik.quadraticReduction_eq_zero_iff` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MissingLinnik.quadraticReduction_eq_zero_iff (p : ℕ) (d : ℤ) (x : ℤ√d) :
  (MissingLinnik.quadraticReduction p d) x = 0 ↔ ↑p ∣ x
```

- `MissingLinnik.quadraticReduction_star` · line 758 · verified · axioms `Quot.sound`, `propext`

```lean
MissingLinnik.quadraticReduction_star (p : ℕ) (d : ℤ) (x : ℤ√d) :
  (MissingLinnik.quadraticReduction p d) (star x) = star ((MissingLinnik.quadraticReduction p d) x)
```

2,909 more declarations are in [`LastAudit.lean`](lean/LastAudit.lean).

### [`LastJoint.lean`](lean/LastJoint.lean)

**verified (not standalone, imports `PowerPatterns.lean`).**

- `Shift32.last_shared` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.last_shared {H : ℝ} (hnp : ¬Perm) (h : lg (joint 2) ≤ H) : ∃ i, LastShared H i
```

- `Shift32.LastShared.high` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.high {X l i : ℕ} {H : ℝ} (h : LastShared H i) (hh : lg (X ^ l) ≤ H) (j : ℕ) (hj : i < j) :
  X ^ l < a j
```

- `Shift32.LastShared.rough` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.rough {B X l i j p : ℕ} {H : ℝ} (h : LastShared H i) (hr : Regime l B) (hx : B ≤ X)
  (hh : lg (X ^ l) ≤ H) (hj : i ≤ j) (hp : Nat.Prime p) (hd : p ∣ a j) : X < p
```

- `Shift32.LastShared.final` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.final {i : ℕ} {H : ℝ} (h : LastShared H i) : Final (joint i) i
```

- `Shift32.LastShared.bounds` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.bounds {B X l i : ℕ} {H : ℝ} (h : LastShared H i) (hr : Regime l B) (hx : B ≤ X)
  (hh : lg (X ^ l) ≤ H) (hu : H ≤ 4 * lg (X ^ l)) :
  a (i + 1) ≤ joint i ^ l ∧ a (i + 1 + 1) ≤ joint i ^ l ∧ joint i ^ l ≤ X ^ (4 * l ^ 2)
```

- `Shift32.LastShared.locate` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.locate {B X l i : ℕ} {H : ℝ} (h : LastShared H i) (hr : Regime l B) (hx : B ≤ X)
  (hh : lg (X ^ l) ≤ H) (hu : H ≤ 4 * lg (X ^ l)) : i + 1 ∈ termSet (4 * l ^ 2) X
```

- `Shift32.separate_joints` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.separate_joints {A i j n K u : ℕ} (ha : 1 < A) (hn : 9 * (K + 1) ≤ n) (hij : i < j) (hj : j ≤ K)
  (hi : LastShared (probe A n i) u) (hj' : LastShared (probe A n j) u)
  (hc : ↑n * lg (joint (u + 1)) ≤ (↑n + 1) * lg (joint u)) : False
```

- `Shift32.joint_rise` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.joint_rise {B X l : ℕ} (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) (hs : joint 2 ≤ X) :
  ∃ H,
    lg (X ^ l) ≤ H ∧
      H ≤ 4 * lg (X ^ l) ∧
        ∃ i, LastShared H i ∧ (↑(jointDepth l X) + 1) * lg (joint i) < ↑(jointDepth l X) * lg (joint (i + 1))
```

### [`LastWalk.lean`](lean/LastWalk.lean)

**verified (not standalone, imports `WindowTerms.lean`).**

- `Shift32.LastShared.later` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.later {q i j : ℕ} {H : ℝ} (h : LastShared H i) (hj : i < j) (hs : Shared q j) : joint i < q
```

- `Shift32.LastShared.walk` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.walk {i : ℕ} {H : ℝ} (h : LastShared H i) (hnp : ¬Perm) :
  ∃ Q T,
    Q 0 = joint (i + 1) ∧
      i < T 0 ∧ StrictMono T ∧ (∀ (j : ℕ), Final (Q j) (T j)) ∧ ∀ (j : ℕ), Shared (Q (j + 1)) (T j + 1)
```

- `Shift32.RoughLink.prime` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.prime {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : Nat.Prime p
```

- `Shift32.RoughLink.other` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.other {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : Nat.Prime r
```

- `Shift32.RoughLink.ne` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.ne {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : p ≠ r
```

- `Shift32.RoughLink.shift` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.shift {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) :
  Nat.Prime (Y - 32)
```

- `Shift32.RoughLink.prod` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.prod {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : p * r ∣ Y
```

- `Shift32.RoughLink.bound` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.bound {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : Y ≤ p ^ l
```

- `Shift32.RoughLink.out` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.out {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) :
  Nat.Prime (Z - 32)
```

- `Shift32.RoughLink.dvd` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.dvd {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : r ∣ Z
```

- `Shift32.RoughLink.leaves` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.leaves {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : ¬p ∣ Z
```

- `Shift32.RoughLink.upper` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.upper {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : Z ≤ p ^ l
```

- `Shift32.RoughLink.rough` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.rough {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : ¬Small X Z
```

- `Shift32.RoughLink.clear` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.clear {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) : ClearTo b p Y
```

- `Shift32.RoughLink.few` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.few {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) :
  active → (allThrough p Y).card ^ k < X
```

- `Shift32.RoughLink.factors` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.RoughLink.factors {l b k X p r Y Z : ℕ} {active : Prop} (self : RoughLink l b k X p r Y Z active) (s : ℕ) :
  Nat.Prime s → s ∣ Y → X < s ∧ ClearTo b s Z ∧ (active → (allThrough s Z).card ^ k < X)
```

- `Shift32.LastShared.link` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.link {B W X l i j k r p b D : ℕ} {H : ℝ} (h : LastShared H i) (hr : Regime l B) (hx : B ≤ X)
  (hh : lg (X ^ l) ≤ H) (hs : Sealed b D) (hd : D ≤ X) (hj : i < j) (hf : Final p j) (hg : Shared r (j + 1))
  (hc : (termSet W X).card ^ k < X) {active : Prop} (ha : active → p ^ l ≤ X ^ W) :
  RoughLink l b k X p r (a (j + 1)) (a (j + 1 + 1)) active
```

- `Shift32.LastShared.rough_walk` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.LastShared.rough_walk {B X l i k m b D : ℕ} {H : ℝ} (h : LastShared H i) (hnp : ¬Perm) (hr : Regime l B)
  (hx : B ≤ X) (hh : lg (X ^ l) ≤ H) (hu : H ≤ 4 * lg (X ^ l)) (hs : Sealed b D) (hd : D ≤ X)
  (hc : (termSet (linkWidth l m) X).card ^ k < X) : RoughWalk l b k X m (joint i) (joint (i + 1))
```

### [`LatePeak.lean`](lean/unverified/LatePeak.lean)

**unverified (not standalone, imports `RichLinks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RichLinks'

- `late_record` · line 14 · unverified · axioms unavailable

```lean
lemma late_record (f : ℝ → ℕ) (k : ℝ) (hk : 1 ≤ k)
    (hfin : ∀ H, ∃ M, ∀ J ≤ H, f J ≤ M) (M : ℝ) :
    ∃ H ≥ M, ∀ J ≤ H, H ≤ k*J → f J ≤ f H
```

- `cap_late_record` · line 44 · unverified · axioms unavailable

```lean
lemma cap_late_record (hnp : ¬Perm) (hr : Regime l B) (M : ℝ) :
    ∃ H ≥ M, ∀ J ≤ H, H ≤ 2*(l:ℝ)^2*J → capCount J ≤ capCount H
```

- `CapUp.divisor` · line 63 · unverified · axioms unavailable

```lean
lemma CapUp.divisor (h : CapUp H i) (hr : Regime l B)
    (hm : B ≤ M) (hb : (l:ℝ)*lg (M^(2*l^3)) ≤ H) (hp : p.Prime) (hd : p ∣ a i) :
    M^(2*l^3) < p ∧ H < (l:ℝ)*lg p ∧ lg p ≤ H ∧ a (i+1) ≤ p^l
```

- `CapUp.separated` · line 83 · unverified · axioms unavailable

```lean
lemma CapUp.separated (h : CapUp H i) (h' : CapUp H j)
    (hp : p.Prime) (hd : p ∣ a i) (hd' : p ∣ a j) : i = j
```

### [`Launch.lean`](lean/Launch.lean)

**verified (not standalone, imports `Linear.lean`).**

- `Shift32.finite_exits` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.finite_exits (T : ℕ) : Finite (Exits T)
```

- `Shift32.last_below` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.last_below {T : ℕ} (hT : 35 ≤ T) : ∃ i, Exit T i ∧ ∀ j > i, T < OMA.S_oeis_a257315.a j
```

- `Shift32.exit_unique` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.exit_unique {T i j q : ℕ} (h : Exit T i) (h' : Exit T j) (hi : Shared q i) (hj : Shared q j) : i = j
```

- `Shift32.exit_product` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.exit_product {T V i q : ℕ} (h : Control T V) (he : Exit V i) (hs : Shared q i) :
  T < q ∧ q ≤ V ∧ q * T < a (i + 1)
```

- `Shift32.prior_return` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.prior_return {N T V i : ℕ} (hn : 35 ≤ N) (hnt : N ≤ T) (h1 : Control N T) (h2 : Control T V)
  (hh : SmallHit N T V) (he : Exit V i) : ∃ j q c, ReturnAt T j ∧ Shared q i ∧ T < q ∧ c ≤ N ∧ a (j + 1) = q * c
```

- `Shift32.return_exit` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.return_exit {T j : ℕ} (hT : 35 ≤ T) (h : ReturnAt T j) :
  ∃ i, Exit T i ∧ i < j ∧ ∀ (k : ℕ), i < k → k ≤ j → T < OMA.S_oeis_a257315.a k
```

- `Shift32.exit_decay` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.exit_decay {N T V : ℕ} (hn : 35 ≤ N) (hnt : N ≤ T) (h1 : Control N T) (h2 : Control T V) (hh : SmallHit N T V) :
  Nat.card (Exits V) < Nat.card (Exits T)
```

- `Shift32.empty_scale` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.empty_scale {H : ℕ → ℕ} {D : ℕ} (hH : ∀ N ≥ D, N ≤ H N ∧ Control N (H N)) (K : ℕ) :
  ∃ N ≥ K, ∃ q, H N < q ∧ q ≤ H (H N) ∧ Nat.Prime q ∧ Odd q ∧ ∀ c ≤ N, ¬Makes q c
```

- `Shift32.control_of_majorant` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.control_of_majorant (h : ¬Perm) (B : ℕ) : ∃ D, ∀ N ≥ D, ∀ (T : ℕ), Majorizes B N T → Control N T
```

- `Shift32.majorant_exists` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.majorant_exists {B : ℕ} (hb : 3 ≤ B) (N : ℕ) : ∃ T, Majorizes B N T
```

- `Shift32.leastBound_spec` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.leastBound_spec {B : ℕ} (hb : 3 ≤ B) (N : ℕ) : Majorizes B N (leastBound B N)
```

- `Shift32.arithmetic_gap` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.arithmetic_gap (h : ¬Perm) {B : ℕ} (hb : 3 ≤ B) (K : ℕ) :
  ∃ N ≥ K,
    ∃ q,
      leastBound B N < q ∧
        q ≤ leastBound B (leastBound B N) ∧ Nat.Prime q ∧ Odd q ∧ ∀ c ≤ N, 2 ≤ c → ¬Nat.Prime (q * c - 32)
```

### [`Ledger.lean`](lean/Ledger.lean)

**verified (not standalone, imports `Potential.lean`).**

- `Shift32.Stain.strict` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.Stain.strict {e p : ℕ} (h : Stain e p) (he : 2 ≤ e) (hp : Nat.Prime p) :
  ∃ m, p ≤ m ∧ m < p ^ 2 ∧ p ∣ m ∧ Nat.Prime (m - 32) ∧ ¬Nat.Prime m ∧ ∃ s, Nat.Prime s ∧ s ^ e ≤ p ∧ s ∣ m
```

- `Shift32.unique_great_prime` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.unique_great_prime {q m p : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : p ∣ m) (hd' : q ∣ m) (hm : 0 < m)
  (hx : m < p ^ 2) (hy : m < q ^ 2) : p = q
```

- `Shift32.large_loss` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.large_loss {l i : ℕ} (hi : 3 ≤ i) (hcomp : ¬Nat.Prime (a i)) (hl : 2 ≤ l)
  (hpow : (a (i + 1) ^ 2) ^ l ^ 2 ≤ a i) : 2 * Real.log ↑l ≤ loss i
```

- `Shift32.stain_loss` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.stain_loss {B l i p : ℕ} (hl : 2 ≤ l) (hB : 35 ≤ B) (hc : ∀ x ≥ B, x ≤ x ^ l ∧ Control x (x ^ l))
  (hp : Nat.Prime p) (hbp : B ^ (l * 2 * l ^ 2) ≤ p) (hs : Stain (l * 2 * l ^ 2) p) (hi : 3 ≤ i) (hd : p ∣ a i)
  (hy : p ^ 2 ≤ a (i + 1)) : ∃ k ≤ i, p ∣ a k ∧ a k < p ^ 2 ∧ 2 * Real.log ↑l ≤ loss k
```

- `Shift32.total_square_gains` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Shift32.total_square_gains {B l N : ℕ} (hl : 2 ≤ l) (hB : 35 ≤ B) (hc : ∀ x ≥ B, x ≤ x ^ l ∧ Control x (x ^ l))
  (S : Finset ℕ) (hS : S ⊆ Finset.range N)
  (hh :
    ∀ i ∈ S,
      3 ≤ i ∧
        0 < gain i ∧
          ¬(Nat.Prime (OMA.S_oeis_a257315.a i) ∧ OMA.S_oeis_a257315.a (i + 1) < OMA.S_oeis_a257315.a i ^ 2) ∧
            B ≤ (OMA.S_oeis_a257315.a i).minFac ∧
              B ^ (l * 2 * l ^ 2) ≤ (OMA.S_oeis_a257315.a i).minFac ∧
                Stain (l * 2 * l ^ 2) (OMA.S_oeis_a257315.a i).minFac) :
  2 * ∑ i ∈ S, gain i ≤ ∑ i ∈ Finset.range N, loss i
```

### [`Line.lean`](lean/unverified/Line.lean)

**unverified (not standalone, imports `Sides.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sides'

- `ZigLine.ends` · line 20 · unverified · axioms unavailable

```lean
lemma ZigLine.ends (h : ZigLine E U i n k) :
    UpCut U i ∧ joint i ∉ E ∧ i ≤ k ∧ UpCut U k
```

- `CutWalk.line_to` · line 27 · unverified · axioms unavailable

```lean
lemma CutWalk.line_to (h : CutWalk X Y U t u) (hs : SafeSweep E U t u)
    (hk : t < k) (hku : k < u) (hup : UpCut U k)
    (hb : ∀ i, t < i → i < k → UpCut U i → joint (i+1) ∈ E) :
    ∃ i n, t < i ∧ ZigLine E U i n k
```

- `CutWalk.line` · line 47 · unverified · axioms unavailable

```lean
lemma CutWalk.line (h : CutWalk X Y U t u) (hs : SafeSweep E U t u) :
    ∃ i n k, CrossingLine E U t u i n k
```

- `ZigLine.last` · line 59 · unverified · axioms unavailable

```lean
lemma ZigLine.last (h : ZigLine E U i (n+1) k) :
    ∃ j v, ZigLine E U i n j ∧ Zig E U j v k
```

- `ZigLine.direct` · line 64 · unverified · axioms unavailable

```lean
lemma ZigLine.direct (h : ZigLine E U i 0 k) : i = k
```

- `ZigLine.head` · line 68 · unverified · axioms unavailable

```lean
lemma ZigLine.head (h : ZigLine E U i (n+1) k) :
    ∃ j v, Zig E U i v j ∧ j ≤ k
```

- `UpCut.range` · line 80 · unverified · axioms unavailable

```lean
lemma UpCut.range (h : UpCut U i) (w : Ramp joint H₁ B)
    (hv : B ≤ V) (hvu : H₁ V ≤ U) :
    V < joint i ∧ joint (i+1) ≤ H₁ U ∧ joint (i+1) ≤ H₁ (joint i)
```

- `Zig.range` · line 91 · unverified · axioms unavailable

```lean
lemma Zig.range (h : Zig E U i j k) (w : Ramp joint H₁ B)
    (hv : B ≤ V) (hvu : H₁ V ≤ U) :
    V < joint (j+1) ∧ joint (j+1) ≤ U ∧ U < joint j ∧ joint j ≤ H₁ U
```

- `Zig.order` · line 100 · unverified · axioms unavailable

```lean
lemma Zig.order {i' j' k' : ℕ} (h : Zig E U i j k) (h' : Zig E U i' j' k')
    (ht : k < i') :
    (joint j = joint j' → joint (j+1) < joint i' ∧ joint (j+1) < joint (j'+1)) ∧
    (joint (j+1) = joint (j'+1) → joint (k+1) < joint j' ∧ joint (k+1) < joint (k'+1))
```

### [`Linear.lean`](lean/Linear.lean)

**verified (not standalone, imports `Walk.lean`).**

8 declarations are in [`Linear.lean`](lean/Linear.lean).

### [`Local.lean`](lean/Local.lean)

**verified (not standalone, imports `Narrow.lean`).**

6 declarations are in [`Local.lean`](lean/Local.lean).

### [`LocalBand.lean`](lean/LocalBand.lean)

**verified (not standalone, imports `Stretch.lean`).**

5 declarations are in [`LocalBand.lean`](lean/LocalBand.lean).

### [`LocalCount.lean`](lean/LocalCount.lean)

**verified (not standalone, imports `LocalUp.lean`).**

8 declarations are in [`LocalCount.lean`](lean/LocalCount.lean).

### [`LocalDrop.lean`](lean/LocalDrop.lean)

**verified (not standalone, imports `Below.lean`).**

7 declarations are in [`LocalDrop.lean`](lean/LocalDrop.lean).

### [`LocalReturn.lean`](lean/LocalReturn.lean)

**verified (not standalone, imports `ShortBand.lean`).**

8 declarations are in [`LocalReturn.lean`](lean/LocalReturn.lean).

### [`LocalUp.lean`](lean/LocalUp.lean)

**verified (not standalone, imports `LocalDrop.lean`).**

5 declarations are in [`LocalUp.lean`](lean/LocalUp.lean).

### [`LocalWalks.lean`](lean/LocalWalks.lean)

**verified (not standalone, imports `LastWalk.lean`).**

4 declarations are in [`LocalWalks.lean`](lean/LocalWalks.lean).

### [`Logarithm.lean`](lean/Logarithm.lean)

**verified (not standalone, imports `Density.lean`).**

17 declarations are in [`Logarithm.lean`](lean/Logarithm.lean).

### [`LongRun.lean`](lean/LongRun.lean)

**verified (not standalone, imports `Advance.lean`).**

2 declarations are in [`LongRun.lean`](lean/LongRun.lean).

### [`LossAccount.lean`](lean/unverified/LossAccount.lean)

**unverified (not standalone, imports `BranchWalk.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BranchWalk'

11 declarations are in [`LossAccount.lean`](lean/unverified/LossAccount.lean).

### [`LowInvoice.lean`](lean/LowInvoice.lean)

**verified (not standalone, imports `Counted.lean`).**

3 declarations are in [`LowInvoice.lean`](lean/LowInvoice.lean).

### [`Many.lean`](lean/Many.lean)

**verified (not standalone, imports `Traffic.lean`).**

14 declarations are in [`Many.lean`](lean/Many.lean).

### [`ManySweeps.lean`](lean/ManySweeps.lean)

**verified (not standalone, imports `RowCount.lean`).**

10 declarations are in [`ManySweeps.lean`](lean/ManySweeps.lean).

### [`MarkBand.lean`](lean/MarkBand.lean)

**verified (not standalone, imports `CrossCost.lean`).**

4 declarations are in [`MarkBand.lean`](lean/MarkBand.lean).

### [`Marks.lean`](lean/Marks.lean)

**verified (not standalone, imports `FastLoss.lean`).**

15 declarations are in [`Marks.lean`](lean/Marks.lean).

### [`MaxActivity.lean`](lean/MaxActivity.lean)

**verified (not standalone, imports `ClearHigh.lean`).**

7 declarations are in [`MaxActivity.lean`](lean/MaxActivity.lean).

### [`Mesh.lean`](lean/Mesh.lean)

**verified (not standalone, imports `Capped.lean`).**

10 declarations are in [`Mesh.lean`](lean/Mesh.lean).

### [`MeshCount.lean`](lean/MeshCount.lean)

**verified (not standalone, imports `Mesh.lean`).**

4 declarations are in [`MeshCount.lean`](lean/MeshCount.lean).

### [`Multi.lean`](lean/Multi.lean)

**verified (not standalone, imports `Contact.lean`).**

7 declarations are in [`Multi.lean`](lean/Multi.lean).

### [`Narrow.lean`](lean/Narrow.lean)

**verified (not standalone, imports `Alternative.lean`, `Traffic.lean`).**

20 declarations are in [`Narrow.lean`](lean/Narrow.lean).

### [`NaturalTest.lean`](lean/unverified/NaturalTest.lean)

**unverified (not standalone, imports `Obstruction.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Obstruction'

9 declarations are in [`NaturalTest.lean`](lean/unverified/NaturalTest.lean).

### [`NeighborGrowth.lean`](lean/NeighborGrowth.lean)

**verified (not standalone, imports `UniformRoot.lean`).**

4 declarations are in [`NeighborGrowth.lean`](lean/NeighborGrowth.lean).

### [`Network.lean`](lean/Network.lean)

**verified (not standalone, imports `Tally.lean`).**

17 declarations are in [`Network.lean`](lean/Network.lean).

### [`Obstruction.lean`](lean/unverified/Obstruction.lean)

**unverified (not standalone, imports `BareCount.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'BareCount'

5 declarations are in [`Obstruction.lean`](lean/unverified/Obstruction.lean).

### [`OneWalk.lean`](lean/OneWalk.lean)

**verified (not standalone, imports `LocalWalks.lean`).**

5 declarations are in [`OneWalk.lean`](lean/OneWalk.lean).

### [`Ordinary.lean`](lean/Ordinary.lean)

**verified (not standalone, imports `RunGate.lean`).**

11 declarations are in [`Ordinary.lean`](lean/Ordinary.lean).

### [`OtherFactor.lean`](lean/OtherFactor.lean)

**verified (not standalone, imports `RayWindow.lean`).**

17 declarations are in [`OtherFactor.lean`](lean/OtherFactor.lean).

### [`Outer.lean`](lean/Outer.lean)

**verified (not standalone, imports `Pristine.lean`).**

13 declarations are in [`Outer.lean`](lean/Outer.lean).

### [`Pairs.lean`](lean/Pairs.lean)

**verified (not standalone, imports `Runs.lean`).**

7 declarations are in [`Pairs.lean`](lean/Pairs.lean).

### [`Passage.lean`](lean/Passage.lean)

**verified (not standalone, imports `Marks.lean`).**

7 declarations are in [`Passage.lean`](lean/Passage.lean).

### [`PeakCount.lean`](lean/PeakCount.lean)

**verified (not standalone, imports `Cubic.lean`).**

2 declarations are in [`PeakCount.lean`](lean/PeakCount.lean).

### [`PeakFamily.lean`](lean/PeakFamily.lean)

**verified (not standalone, imports `PeakPatterns.lean`).**

5 declarations are in [`PeakFamily.lean`](lean/PeakFamily.lean).

### [`PeakPatterns.lean`](lean/PeakPatterns.lean)

**verified (not standalone, imports `TwinLevels.lean`).**

4 declarations are in [`PeakPatterns.lean`](lean/PeakPatterns.lean).

### [`PeakSizes.lean`](lean/PeakSizes.lean)

**verified (not standalone, imports `SparseHigh.lean`).**

3 declarations are in [`PeakSizes.lean`](lean/PeakSizes.lean).

### [`PeakSource.lean`](lean/PeakSource.lean)

**verified (not standalone, imports `FullFactor.lean`).**

13 declarations are in [`PeakSource.lean`](lean/PeakSource.lean).

### [`Phase.lean`](lean/unverified/Phase.lean)

**unverified (not standalone, imports `FixedTrace.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FixedTrace'

11 declarations are in [`Phase.lean`](lean/unverified/Phase.lean).

### [`PhaseTest.lean`](lean/unverified/PhaseTest.lean)

**unverified (not standalone, imports `PhaseWalk.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PhaseWalk'

5 declarations are in [`PhaseTest.lean`](lean/unverified/PhaseTest.lean).

### [`PhaseWalk.lean`](lean/unverified/PhaseWalk.lean)

**unverified (not standalone, imports `Phase.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Phase'

4 declarations are in [`PhaseWalk.lean`](lean/unverified/PhaseWalk.lean).

### [`Polynomial.lean`](lean/Polynomial.lean)

**verified (not standalone, imports `Launch.lean`, `Progressions.lean`).**

5 declarations are in [`Polynomial.lean`](lean/Polynomial.lean).

### [`Positions.lean`](lean/Positions.lean)

**verified (not standalone, imports `Quantitative.lean`).**

5 declarations are in [`Positions.lean`](lean/Positions.lean).

### [`Potential.lean`](lean/Potential.lean)

**verified (not standalone, imports `Bands.lean`).**

16 declarations are in [`Potential.lean`](lean/Potential.lean).

### [`PowerActive.lean`](lean/PowerActive.lean)

**verified (not standalone, imports `PeakSizes.lean`).**

6 declarations are in [`PowerActive.lean`](lean/PowerActive.lean).

### [`PowerExcess.lean`](lean/PowerExcess.lean)

**verified (not standalone, imports `PowerActive.lean`).**

2 declarations are in [`PowerExcess.lean`](lean/PowerExcess.lean).

### [`PowerPatterns.lean`](lean/PowerPatterns.lean)

**verified (not standalone, imports `ActiveDensity.lean`).**

4 declarations are in [`PowerPatterns.lean`](lean/PowerPatterns.lean).

### [`Prefix.lean`](lean/Prefix.lean)

**verified (not standalone, imports `Base.lean`).**

9 declarations are in [`Prefix.lean`](lean/Prefix.lean).

### [`PrimeInterval.lean`](lean/unverified/PrimeInterval.lean)

**unverified (not standalone, imports `ProfitSum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ProfitSum'

4 declarations are in [`PrimeInterval.lean`](lean/unverified/PrimeInterval.lean).

### [`Prior.lean`](lean/Prior.lean)

**verified (not standalone, imports `Ledger.lean`).**

5 declarations are in [`Prior.lean`](lean/Prior.lean).

### [`Pristine.lean`](lean/Pristine.lean)

**verified (not standalone, imports `Bridges.lean`).**

3 declarations are in [`Pristine.lean`](lean/Pristine.lean).

### [`ProbeAmount.lean`](lean/ProbeAmount.lean)

**verified (not standalone, imports `Subpower.lean`).**

8 declarations are in [`ProbeAmount.lean`](lean/ProbeAmount.lean).

### [`ProductClean.lean`](lean/unverified/ProductClean.lean)

**unverified (not standalone, imports `ProductWindow.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ProductWindow'

4 declarations are in [`ProductClean.lean`](lean/unverified/ProductClean.lean).

### [`ProductRange.lean`](lean/unverified/ProductRange.lean)

**unverified (not standalone, imports `ProductRoute.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ProductRoute'

5 declarations are in [`ProductRange.lean`](lean/unverified/ProductRange.lean).

### [`ProductRoute.lean`](lean/unverified/ProductRoute.lean)

**unverified (not standalone, imports `ProductClean.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ProductClean'

6 declarations are in [`ProductRoute.lean`](lean/unverified/ProductRoute.lean).

### [`ProductWindow.lean`](lean/unverified/ProductWindow.lean)

**unverified (not standalone, imports `Singleton.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Singleton'

10 declarations are in [`ProductWindow.lean`](lean/unverified/ProductWindow.lean).

### [`Profit.lean`](lean/unverified/Profit.lean)

**unverified (not standalone, imports `RaisedTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RaisedTest'

4 declarations are in [`Profit.lean`](lean/unverified/Profit.lean).

### [`ProfitSum.lean`](lean/unverified/ProfitSum.lean)

**unverified (not standalone, imports `Profit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Profit'

7 declarations are in [`ProfitSum.lean`](lean/unverified/ProfitSum.lean).

### [`Progressions.lean`](lean/Progressions.lean)

**verified.**

507 declarations are in [`Progressions.lean`](lean/Progressions.lean).

### [`Prune.lean`](lean/Prune.lean)

**verified (not standalone, imports `Fallen.lean`).**

5 declarations are in [`Prune.lean`](lean/Prune.lean).

### [`Pure.lean`](lean/Pure.lean)

**verified (not standalone, imports `Vantage.lean`).**

6 declarations are in [`Pure.lean`](lean/Pure.lean).

### [`PureRegion.lean`](lean/PureRegion.lean)

**verified (not standalone, imports `StainLimit.lean`).**

12 declarations are in [`PureRegion.lean`](lean/PureRegion.lean).

### [`Quantitative.lean`](lean/Quantitative.lean)

**verified (not standalone, imports `CommonPattern.lean`).**

9 declarations are in [`Quantitative.lean`](lean/Quantitative.lean).

### [`Quiet.lean`](lean/Quiet.lean)

**verified (not standalone, imports `JointPair.lean`).**

8 declarations are in [`Quiet.lean`](lean/Quiet.lean).

### [`Raised.lean`](lean/unverified/Raised.lean)

**unverified (not standalone, imports `ProductRange.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ProductRange'

11 declarations are in [`Raised.lean`](lean/unverified/Raised.lean).

### [`RaisedActual.lean`](lean/unverified/RaisedActual.lean)

**unverified (not standalone, imports `RaisedFee.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RaisedFee'

4 declarations are in [`RaisedActual.lean`](lean/unverified/RaisedActual.lean).

### [`RaisedFee.lean`](lean/unverified/RaisedFee.lean)

**unverified (not standalone, imports `Raised.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Raised'

8 declarations are in [`RaisedFee.lean`](lean/unverified/RaisedFee.lean).

### [`RaisedGroup.lean`](lean/unverified/RaisedGroup.lean)

**unverified (not standalone, imports `RaisedActual.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RaisedActual'

8 declarations are in [`RaisedGroup.lean`](lean/unverified/RaisedGroup.lean).

### [`RaisedPowers.lean`](lean/unverified/RaisedPowers.lean)

**unverified (not standalone, imports `RaisedGroup.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RaisedGroup'

9 declarations are in [`RaisedPowers.lean`](lean/unverified/RaisedPowers.lean).

### [`RaisedRank.lean`](lean/unverified/RaisedRank.lean)

**unverified (not standalone, imports `RaisedPowers.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RaisedPowers'

5 declarations are in [`RaisedRank.lean`](lean/unverified/RaisedRank.lean).

### [`RaisedTest.lean`](lean/unverified/RaisedTest.lean)

**unverified (not standalone, imports `RaisedRank.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RaisedRank'

5 declarations are in [`RaisedTest.lean`](lean/unverified/RaisedTest.lean).

### [`RampTail.lean`](lean/RampTail.lean)

**verified (not standalone, imports `Relax.lean`, `Uphill.lean`).**

5 declarations are in [`RampTail.lean`](lean/RampTail.lean).

### [`RayCuts.lean`](lean/unverified/RayCuts.lean)

**unverified (not standalone, imports `AllCuts.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'AllCuts'

5 declarations are in [`RayCuts.lean`](lean/unverified/RayCuts.lean).

### [`RayWindow.lean`](lean/RayWindow.lean)

**verified (not standalone, imports `PureRegion.lean`).**

24 declarations are in [`RayWindow.lean`](lean/RayWindow.lean).

### [`Ready.lean`](lean/Ready.lean)

**verified (not standalone, imports `RunAlternative.lean`).**

8 declarations are in [`Ready.lean`](lean/Ready.lean).

### [`ReadySample.lean`](lean/ReadySample.lean)

**verified (not standalone, imports `Ready.lean`).**

3 declarations are in [`ReadySample.lean`](lean/ReadySample.lean).

### [`Relax.lean`](lean/Relax.lean)

**verified (not standalone, imports `Split.lean`).**

14 declarations are in [`Relax.lean`](lean/Relax.lean).

### [`Returns.lean`](lean/Returns.lean)

**verified (not standalone, imports `Arithmetic.lean`).**

5 declarations are in [`Returns.lean`](lean/Returns.lean).

### [`RichLinks.lean`](lean/unverified/RichLinks.lean)

**unverified (not standalone, imports `WideTimed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'WideTimed'

2 declarations are in [`RichLinks.lean`](lean/unverified/RichLinks.lean).

### [`RiseChoice.lean`](lean/unverified/RiseChoice.lean)

**unverified (not standalone, imports `RiseDatum.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RiseDatum'

4 declarations are in [`RiseChoice.lean`](lean/unverified/RiseChoice.lean).

### [`RiseDatum.lean`](lean/unverified/RiseDatum.lean)

**unverified (not standalone, imports `RiseTags.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RiseTags'

5 declarations are in [`RiseDatum.lean`](lean/unverified/RiseDatum.lean).

### [`RiseTags.lean`](lean/unverified/RiseTags.lean)

**unverified (not standalone, imports `ExtraRise.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ExtraRise'

9 declarations are in [`RiseTags.lean`](lean/unverified/RiseTags.lean).

### [`Road.lean`](lean/Road.lean)

**verified (not standalone, imports `Prune.lean`).**

9 declarations are in [`Road.lean`](lean/Road.lean).

### [`RootBudget.lean`](lean/RootBudget.lean)

**verified (not standalone, imports `SmallSpike.lean`).**

4 declarations are in [`RootBudget.lean`](lean/RootBudget.lean).

### [`RootLoss.lean`](lean/RootLoss.lean)

**verified (not standalone, imports `LocalBand.lean`).**

9 declarations are in [`RootLoss.lean`](lean/RootLoss.lean).

### [`RowCount.lean`](lean/RowCount.lean)

**verified (not standalone, imports `Rows.lean`).**

12 declarations are in [`RowCount.lean`](lean/RowCount.lean).

### [`Rows.lean`](lean/Rows.lean)

**verified (not standalone, imports `Sweeps.lean`).**

13 declarations are in [`Rows.lean`](lean/Rows.lean).

### [`RunAlternative.lean`](lean/RunAlternative.lean)

**verified (not standalone, imports `JointLink.lean`).**

3 declarations are in [`RunAlternative.lean`](lean/RunAlternative.lean).

### [`RunBudget.lean`](lean/RunBudget.lean)

**verified (not standalone, imports `RunDrop.lean`).**

6 declarations are in [`RunBudget.lean`](lean/RunBudget.lean).

### [`RunDrop.lean`](lean/RunDrop.lean)

**verified (not standalone, imports `Ordinary.lean`).**

7 declarations are in [`RunDrop.lean`](lean/RunDrop.lean).

### [`RunEscape.lean`](lean/RunEscape.lean)

**verified (not standalone, imports `RunSum.lean`).**

7 declarations are in [`RunEscape.lean`](lean/RunEscape.lean).

### [`RunGate.lean`](lean/RunGate.lean)

**verified (not standalone, imports `RunHeight.lean`).**

5 declarations are in [`RunGate.lean`](lean/RunGate.lean).

### [`RunHeight.lean`](lean/RunHeight.lean)

**verified (not standalone, imports `Turns.lean`).**

22 declarations are in [`RunHeight.lean`](lean/RunHeight.lean).

### [`RunSum.lean`](lean/RunSum.lean)

**verified (not standalone, imports `RunBudget.lean`).**

2 declarations are in [`RunSum.lean`](lean/RunSum.lean).

### [`Runs.lean`](lean/Runs.lean)

**verified (not standalone, imports `Work.lean`).**

20 declarations are in [`Runs.lean`](lean/Runs.lean).

### [`Seats.lean`](lean/Seats.lean)

**verified (not standalone, imports `Trail.lean`).**

31 declarations are in [`Seats.lean`](lean/Seats.lean).

### [`Sharp.lean`](lean/Sharp.lean)

**verified (not standalone, imports `FaultBand.lean`).**

3 declarations are in [`Sharp.lean`](lean/Sharp.lean).

### [`ShortArc.lean`](lean/unverified/ShortArc.lean)

**unverified (not standalone, imports `PhaseTest.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PhaseTest'

15 declarations are in [`ShortArc.lean`](lean/unverified/ShortArc.lean).

### [`ShortBand.lean`](lean/ShortBand.lean)

**verified (not standalone, imports `LocalCount.lean`).**

10 declarations are in [`ShortBand.lean`](lean/ShortBand.lean).

### [`ShortTax.lean`](lean/unverified/ShortTax.lean)

**unverified (not standalone, imports `TwoBounds.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TwoBounds'

6 declarations are in [`ShortTax.lean`](lean/unverified/ShortTax.lean).

### [`ShortTest.lean`](lean/unverified/ShortTest.lean)

**unverified (not standalone, imports `ShortTax.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortTax'

8 declarations are in [`ShortTest.lean`](lean/unverified/ShortTest.lean).

### [`SideEntry.lean`](lean/SideEntry.lean)

**verified (not standalone, imports `OtherFactor.lean`).**

11 declarations are in [`SideEntry.lean`](lean/SideEntry.lean).

### [`Sides.lean`](lean/unverified/Sides.lean)

**unverified (not standalone, imports `CutExit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CutExit'

5 declarations are in [`Sides.lean`](lean/unverified/Sides.lean).

### [`Singleton.lean`](lean/unverified/Singleton.lean)

**unverified (not standalone, imports `ShortArc.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ShortArc'

7 declarations are in [`Singleton.lean`](lean/unverified/Singleton.lean).

### [`Sites.lean`](lean/unverified/Sites.lean)

**unverified (not standalone, imports `LatePeak.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LatePeak'

2 declarations are in [`Sites.lean`](lean/unverified/Sites.lean).

### [`SlowTracks.lean`](lean/unverified/SlowTracks.lean)

**unverified — fails · excluded sibling `RichFamilies.lean`.**

First error

> unknown module prefix 'RichFamilies'

8 declarations are in [`SlowTracks.lean`](lean/unverified/SlowTracks.lean).

### [`SmallSpike.lean`](lean/SmallSpike.lean)

**verified (not standalone, imports `RootLoss.lean`).**

5 declarations are in [`SmallSpike.lean`](lean/SmallSpike.lean).

### [`Sources.lean`](lean/Sources.lean)

**verified (not standalone, imports `Cost.lean`).**

6 declarations are in [`Sources.lean`](lean/Sources.lean).

### [`Span.lean`](lean/Span.lean)

**verified (not standalone, imports `ClearBand.lean`).**

6 declarations are in [`Span.lean`](lean/Span.lean).

### [`SparseHigh.lean`](lean/SparseHigh.lean)

**verified (not standalone, imports `ProbeAmount.lean`).**

13 declarations are in [`SparseHigh.lean`](lean/SparseHigh.lean).

### [`SpikeArithmetic.lean`](lean/SpikeArithmetic.lean)

**verified (not standalone, imports `RootBudget.lean`).**

5 declarations are in [`SpikeArithmetic.lean`](lean/SpikeArithmetic.lean).

### [`Split.lean`](lean/Split.lean)

**verified (not standalone, imports `Logarithm.lean`).**

4 declarations are in [`Split.lean`](lean/Split.lean).

### [`Square.lean`](lean/Square.lean)

**verified (not standalone, imports `Terms.lean`).**

11 declarations are in [`Square.lean`](lean/Square.lean).

### [`SquareMesh.lean`](lean/SquareMesh.lean)

**verified (not standalone, imports `CompositeDrop.lean`).**

3 declarations are in [`SquareMesh.lean`](lean/SquareMesh.lean).

### [`SquarePartner.lean`](lean/SquarePartner.lean)

**verified (not standalone, imports `SquareSources.lean`).**

4 declarations are in [`SquarePartner.lean`](lean/SquarePartner.lean).

### [`SquarePeak.lean`](lean/SquarePeak.lean)

**verified (not standalone, imports `SquarePartner.lean`).**

2 declarations are in [`SquarePeak.lean`](lean/SquarePeak.lean).

### [`SquareSources.lean`](lean/SquareSources.lean)

**verified (not standalone, imports `SquareMesh.lean`).**

5 declarations are in [`SquareSources.lean`](lean/SquareSources.lean).

### [`StainLimit.lean`](lean/StainLimit.lean)

**verified (not standalone, imports `CubeTest.lean`).**

4 declarations are in [`StainLimit.lean`](lean/StainLimit.lean).

### [`Stars.lean`](lean/Stars.lean)

**verified (not standalone, imports `First.lean`).**

8 declarations are in [`Stars.lean`](lean/Stars.lean).

### [`Stretch.lean`](lean/Stretch.lean)

**verified (not standalone, imports `LocalReturn.lean`).**

7 declarations are in [`Stretch.lean`](lean/Stretch.lean).

### [`StringTest.lean`](lean/StringTest.lean)

**verified (not standalone, imports `ClearChanges.lean`).**

5 declarations are in [`StringTest.lean`](lean/StringTest.lean).

### [`Subpower.lean`](lean/Subpower.lean)

**verified (not standalone, imports `Positions.lean`).**

7 declarations are in [`Subpower.lean`](lean/Subpower.lean).

### [`Sweeps.lean`](lean/Sweeps.lean)

**verified (not standalone, imports `FiveBands.lean`).**

15 declarations are in [`Sweeps.lean`](lean/Sweeps.lean).

### [`TCheck.lean`](lean/unverified/TCheck.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.pow_factorization_dvd`

No named theorems or lemmas found.

### [`Tagged.lean`](lean/unverified/Tagged.lean)

**unverified (not standalone, imports `Feature.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Feature'

5 declarations are in [`Tagged.lean`](lean/unverified/Tagged.lean).

### [`Tall.lean`](lean/Tall.lean)

**verified (not standalone, imports `Square.lean`).**

8 declarations are in [`Tall.lean`](lean/Tall.lean).

### [`Tally.lean`](lean/Tally.lean)

**verified (not standalone, imports `Seats.lean`).**

8 declarations are in [`Tally.lean`](lean/Tally.lean).

### [`Terms.lean`](lean/Terms.lean)

**verified (not standalone, imports `Factors.lean`, `ThinPath.lean`).**

9 declarations are in [`Terms.lean`](lean/Terms.lean).

### [`TestCluster.lean`](lean/unverified/TestCluster.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.exists_subset_cardinality_eq`

No named theorems or lemmas found.

### [`ThinPath.lean`](lean/ThinPath.lean)

**verified (not standalone, imports `Uniform.lean`).**

4 declarations are in [`ThinPath.lean`](lean/ThinPath.lean).

### [`Through.lean`](lean/Through.lean)

**verified (not standalone, imports `Trips.lean`).**

9 declarations are in [`Through.lean`](lean/Through.lean).

### [`Tight.lean`](lean/Tight.lean)

**verified (not standalone, imports `Gate.lean`).**

25 declarations are in [`Tight.lean`](lean/Tight.lean).

### [`Tools3.lean`](lean/unverified/Tools3.lean)

**unverified (not standalone, imports `Potential.lean`) — fails.**

First error

> Unknown constant `Finset.sum_union_le`

No named theorems or lemmas found.

### [`Traffic.lean`](lean/Traffic.lean)

**verified (not standalone, imports `Growth.lean`).**

5 declarations are in [`Traffic.lean`](lean/Traffic.lean).

### [`Trail.lean`](lean/Trail.lean)

**verified (not standalone, imports `Tight.lean`).**

12 declarations are in [`Trail.lean`](lean/Trail.lean).

### [`Trips.lean`](lean/Trips.lean)

**verified (not standalone, imports `Cube.lean`).**

7 declarations are in [`Trips.lean`](lean/Trips.lean).

### [`Turns.lean`](lean/Turns.lean)

**verified (not standalone, imports `Vertical.lean`).**

7 declarations are in [`Turns.lean`](lean/Turns.lean).

### [`TwinLevels.lean`](lean/TwinLevels.lean)

**verified (not standalone, imports `LowInvoice.lean`).**

4 declarations are in [`TwinLevels.lean`](lean/TwinLevels.lean).

### [`TwoBounds.lean`](lean/unverified/TwoBounds.lean)

**unverified (not standalone, imports `FeeMesh.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FeeMesh'

5 declarations are in [`TwoBounds.lean`](lean/unverified/TwoBounds.lean).

### [`Uniform.lean`](lean/Uniform.lean)

**verified (not standalone, imports `Many.lean`).**

12 declarations are in [`Uniform.lean`](lean/Uniform.lean).

### [`UniformRoot.lean`](lean/UniformRoot.lean)

**verified (not standalone, imports `PeakCount.lean`).**

8 declarations are in [`UniformRoot.lean`](lean/UniformRoot.lean).

### [`UniformSquare.lean`](lean/UniformSquare.lean)

**verified (not standalone, imports `SquarePeak.lean`).**

4 declarations are in [`UniformSquare.lean`](lean/UniformSquare.lean).

### [`Uphill.lean`](lean/Uphill.lean)

**verified (not standalone, imports `Pure.lean`, `Trips.lean`).**

12 declarations are in [`Uphill.lean`](lean/Uphill.lean).

### [`ValueClear.lean`](lean/unverified/ValueClear.lean)

**unverified (not standalone, imports `ValueFamily.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ValueFamily'

10 declarations are in [`ValueClear.lean`](lean/unverified/ValueClear.lean).

### [`ValueFamily.lean`](lean/unverified/ValueFamily.lean)

**unverified (not standalone, imports `Deficient.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Deficient'

7 declarations are in [`ValueFamily.lean`](lean/unverified/ValueFamily.lean).

### [`ValueUp.lean`](lean/unverified/ValueUp.lean)

**unverified (not standalone, imports `RiseChoice.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'RiseChoice'

9 declarations are in [`ValueUp.lean`](lean/unverified/ValueUp.lean).

### [`Vantage.lean`](lean/Vantage.lean)

**verified (not standalone, imports `Local.lean`).**

9 declarations are in [`Vantage.lean`](lean/Vantage.lean).

### [`Verified.lean`](lean/Verified.lean)

**verified (not standalone, imports `Base.lean`).**

11 declarations are in [`Verified.lean`](lean/Verified.lean).

### [`Verify218.lean`](lean/Verify218.lean)

**verified (not standalone, imports `Base.lean`).**

11 declarations are in [`Verify218.lean`](lean/Verify218.lean).

### [`Verify451.lean`](lean/Verify451.lean)

**verified (not standalone, imports `Base.lean`).**

11 declarations are in [`Verify451.lean`](lean/Verify451.lean).

### [`Verify95.lean`](lean/Verify95.lean)

**verified (not standalone, imports `Base.lean`).**

11 declarations are in [`Verify95.lean`](lean/Verify95.lean).

### [`Vertical.lean`](lean/Vertical.lean)

**verified (not standalone, imports `Face.lean`).**

12 declarations are in [`Vertical.lean`](lean/Vertical.lean).

### [`Walk.lean`](lean/Walk.lean)

**verified (not standalone, imports `Block.lean`).**

27 declarations are in [`Walk.lean`](lean/Walk.lean).

### [`WideBand.lean`](lean/WideBand.lean)

**verified (not standalone, imports `WideStep.lean`).**

7 declarations are in [`WideBand.lean`](lean/WideBand.lean).

### [`WideFaults.lean`](lean/WideFaults.lean)

**verified (not standalone, imports `ActiveFactors.lean`).**

7 declarations are in [`WideFaults.lean`](lean/WideFaults.lean).

### [`WideStep.lean`](lean/WideStep.lean)

**verified (not standalone, imports `WideFaults.lean`).**

12 declarations are in [`WideStep.lean`](lean/WideStep.lean).

### [`WideTimed.lean`](lean/unverified/WideTimed.lean)

**unverified (not standalone, imports `Chrono.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Chrono'

6 declarations are in [`WideTimed.lean`](lean/unverified/WideTimed.lean).

### [`WindowReturns.lean`](lean/WindowReturns.lean)

**verified (not standalone, imports `Quiet.lean`).**

3 declarations are in [`WindowReturns.lean`](lean/WindowReturns.lean).

### [`WindowTerms.lean`](lean/WindowTerms.lean)

**verified (not standalone, imports `WindowReturns.lean`).**

5 declarations are in [`WindowTerms.lean`](lean/WindowTerms.lean).

### [`Work.lean`](lean/Work.lean)

**verified (not standalone, imports `Base.lean`).**

18 declarations are in [`Work.lean`](lean/Work.lean).

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

2,962 declarations are in [`Salvage.lean`](lean/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a257315.lean`](unfiled/oeis-a257315.lean) · unfiled · Proof attempt for A257315: a(1) = 34; a(2) = 35; for n > 2, a(n) is the smallest number of the form prime + 32 not already used which shares a factor with a( · `type_of% @OMA.S_oeis_a257315.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
