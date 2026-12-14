# oeis-a262982

A262982: Number of ordered ways to write n as x^4 + phi(y^2) + z*(z+1)/2 with x >= 0, y > 0 and z > 0, where phi(.) is Euler's totient func

[Left to Solve](https://lefttosolve.com/p/oeis-a262982) · [OEIS A262982](https://oeis.org/A262982)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T13:39:52Z
- Time spent · 119 min
- Outcome · released (gap)

**Approach.** Certify the finite range by bit masks. On the tail restrict y to primes and bound the variance of the shifted representation count by discrete Fourier inversion, quartic Weyl estimates and prime progression estimates. Independently take y=pq and use bilinear character sums to approximate each n. Also test exact lifting of congruences and bounded choices of y.

**Where it broke.** Sun262982.Certificate.reduce_to_tail requires two representations at the prescribed n. In Tail.scaled_count the bound for the number of exceptions in [2t⁴,15t⁴] is C t⁴ D(K!)² / K^(1/112) with K fixed and t sufficiently large depending on K. This can be made o(t⁴) by taking limits in order, but need not fall below one. Clusters.uniform_gap permits a nonzero error n−N after fourth-power rounding. The dyadic lifting discrepancy is too large once the modulus cubed exceeds the box size. Escape.unbounded_input rules out completing the proof with any fixed finite set of y.

**Salvage.** `Sun262982.tri_twice`, `Sun262982.square_weight`, `Sun262982.reps_finite`, `Sun262982.Certificate.fastPhi_eq`, `Sun262982.Certificate.W_eq`, `Sun262982.Certificate.hit_shift`, `Sun262982.Certificate.hit_tri`, `Sun262982.Certificate.triangles_sound`, `Sun262982.Certificate.shifts_sound`, `Sun262982.Certificate.layer_sound`, `Sun262982.Certificate.multi_succ`, `Sun262982.Certificate.multi_sound`, `Sun262982.Certificate.valid_mem`, `Sun262982.Certificate.bits_sound`, `Sun262982.Certificate.table_check`, `Sun262982.Certificate.table_sound`, `Sun262982.Certificate.range_from_bits`, `Sun262982.Certificate.checked`, `Sun262982.Certificate.finite_range`, `Sun262982.Certificate.reduce_to_tail`, `Sun262982.conic`, `Sun262982.local_prime`, `Sun262982.solve_mod`, `Sun262982.lift_linear`, `Sun262982.add_vanish`, `Sun262982.coprime_congr`, `Sun262982.local_lift`, `Sun262982.form_congr`, `Sun262982.local_all`, `Sun262982.first_prime`, `Sun262982.second_prime`, `Sun262982.triangular_shift`, `Sun262982.collision`, `Sun262982.prime_weight`, `Sun262982.two_in_progression`, `Sun262982.floor_aux`, `Sun262982.tri_succ`, `Sun262982.fourth_gap`, `Sun262982.greedy`, `Sun262982.short_interval`, `Sun262982.xs_card`, `Sun262982.ys_card`, `Sun262982.box_card`, `Sun262982.box_mem`, `Sun262982.weight_le`, `Sun262982.box_value`, `Sun262982.diag_bound`, `Sun262982.tri_diff`, `Sun262982.tri_divisor`, `Sun262982.tri_unique`, `Sun262982.off_bound`, `Sun262982.hits_bound`, `Sun262982.collision_cs`, `Sun262982.few_small`, `Sun262982.abundance`, `Sun262982.prime_power_bound`, `Sun262982.divisor_power`, `Sun262982.abundance_power`, `Sun262982.Lift.half_add`, `Sun262982.Lift.half_ne`, `Sun262982.Lift.exchange`, `Sun262982.Lift.sign_shift`, `Sun262982.Lift.cancellation`, `Sun262982.Lift.diagonal_sum`, `Sun262982.Lift.correlation`, `Sun262982.Lift.sumsq`, `Sun262982.Lift.imbalance_sq`, `Sun262982.Lift.sign_ind`, `Sun262982.Lift.tri_add`, `Sun262982.Lift.incident`, `Sun262982.Lift.lift_bound`, `Sun262982.Lift.ind_pair`, `Sun262982.Lift.uniform_tri`, `Sun262982.Lift.uniform_start`, `Sun262982.Lift.points_injective`, `Sun262982.Lift.iterate_step`, `Sun262982.Lift.volume_eq`, `Sun262982.Lift.iterated_bound`, `Sun262982.Lift.Xs_card`, `Sun262982.Lift.Ps_card`, `Sun262982.Lift.prime_mem`, `Sun262982.Lift.cancel_odd`, `Sun262982.Lift.square_cancel`, `Sun262982.Lift.square_residue`, `Sun262982.Lift.box_sep`, `Sun262982.Lift.R_eq`, `Sun262982.Lift.pool_bound`, `Sun262982.Lift.pool_sound`, `Sun262982.Lift.high_count`, `Sun262982.Lift.many_modular`, `Sun262982.Products.block_mem`, `Sun262982.Products.parametrize`, `Sun262982.Products.model_card`, `Sun262982.Products.all_card`, `Sun262982.Products.pair_mem`, `Sun262982.Products.pair_twice`, `Sun262982.Products.positive_facts`, `Sun262982.Products.positive_card`, `Sun262982.Products.collision_card`, `Sun262982.Products.slice_bound`, `Sun262982.Products.whole_bound`, `Sun262982.Products.common_lower`, `Sun262982.Products.estimate_nat`, `Sun262982.Products.log_abundance`, `Sun262982.Frequencies.ortho`, `Sun262982.Frequencies.wave_inner`, `Sun262982.Frequencies.wave_energy`, `Sun262982.Frequencies.full_wave`, `Sun262982.Frequencies.prime_box`, `Sun262982.Frequencies.upper_full`, `Sun262982.Frequencies.binary_energy`, `Sun262982.Frequencies.target_energy`, `Sun262982.Frequencies.minor_estimate`, `Sun262982.Frequencies.few_exceptions`, `Sun262982.Frequencies.phase_add`, `Sun262982.Frequencies.phase_mul`, `Sun262982.Frequencies.phase_norm`, `Sun262982.Frequencies.telescoping`, `Sun262982.Frequencies.phase_separation`, `Sun262982.Frequencies.close_sub`, `Sun262982.Frequencies.shifts_intersect`, `Sun262982.Frequencies.inverse`, `Sun262982.Frequencies.phase_scale`, `Sun262982.Frequencies.mass_step`, `Sun262982.Frequencies.many_step`, `Sun262982.Frequencies.inverse_three`, `Sun262982.Frequencies.upper_succ`, `Sun262982.Frequencies.upper_bound`, `Sun262982.Frequencies.differencing`, `Sun262982.Frequencies.cauchy_range`, `Sun262982.Frequencies.diff4`, `Sun262982.Frequencies.diff8`, `Sun262982.Frequencies.quartic_size`, `Sun262982.Frequencies.third_formula`, `Sun262982.Frequencies.third_norm`, `Sun262982.Frequencies.linear_sum`, `Sun262982.Frequencies.linear_pointwise`, `Sun262982.Frequencies.linear_total`, `Sun262982.Frequencies.weyl_bound`, `Sun262982.Frequencies.arcs_max`, `Sun262982.Frequencies.major_sum`, `Sun262982.Frequencies.energy_log`, `Sun262982.Frequencies.arc_bound`, `Sun262982.LocalCounts.sq_fibre`, `Sun262982.LocalCounts.lines_count`, `Sun262982.LocalCounts.conic_count`, `Sun262982.LocalCounts.good_count`, `Sun262982.LocalCounts.goodX_count`, `Sun262982.LocalCounts.loc_mem`, `Sun262982.LocalCounts.to_loc`, `Sun262982.LocalCounts.prime_count`, `Sun262982.LocalCounts.ok_congr`, `Sun262982.LocalCounts.red_mem`, `Sun262982.LocalCounts.count_pos`, `Sun262982.LocalCounts.extend`, `Sun262982.LocalCounts.digit`, `Sun262982.LocalCounts.residue`, `Sun262982.LocalCounts.lift_count`, `Sun262982.LocalCounts.red_crt`, `Sun262982.LocalCounts.crt_count`, `Sun262982.LocalCounts.power_linear`, `Sun262982.LocalCounts.small_power`, `Sun262982.LocalCounts.large_power`, `Sun262982.LocalCounts.prime_density`, `Sun262982.LocalCounts.prime_power_density`, `Sun262982.LocalCounts.uniform_density`, `Sun262982.Averages.fourth_steps`, `Sun262982.Averages.find_band`, `Sun262982.Averages.many_fibres`, `Sun262982.Averages.count_class`, `Sun262982.Averages.label_prime`, `Sun262982.Averages.pool_mem`, `Sun262982.Averages.small_pair`, `Sun262982.Averages.pool_bound`, `Sun262982.Averages.count_le`, `Sun262982.Averages.pool_sum`, `Sun262982.Averages.amin_le`, `Sun262982.Averages.amin_attained`, `Sun262982.Averages.ap_bound`, `Sun262982.Averages.eventual_class`, `Sun262982.Averages.amin_growth`, `Sun262982.Averages.assemble`, `Sun262982.Averages.twice_floor`, `Sun262982.Averages.local_mean`, `Sun262982.Variance.inversion`, `Sun262982.Variance.one_shift`, `Sun262982.Variance.lower`, `Sun262982.Variance.variance`, `Sun262982.Variance.kernel_norm`, `Sun262982.Variance.outside`, `Sun262982.Variance.all_variance`, `Sun262982.Residues.grid_bound`, `Sun262982.Residues.pair_bound`, `Sun262982.Residues.totient_lower`, `Sun262982.Residues.pg_bound`, `Sun262982.Residues.coll_residue`, `Sun262982.Residues.pcoll_bound`, `Sun262982.Residues.centre_phase`, `Sun262982.Residues.phase_freq`, `Sun262982.Residues.phase_reduced`, `Sun262982.Residues.ortho_mod`, `Sun262982.Residues.binary_split`, `Sun262982.Residues.prime_pair`, `Sun262982.Residues.prime_average`, `Sun262982.Residues.primes_on_arcs`, `Sun262982.Periods.translate`, `Sun262982.Periods.period_sum`, `Sun262982.Periods.repeat_sum`, `Sun262982.Periods.is_periodic`, `Sun262982.Periods.four_period`, `Sun262982.Periods.tri_add`, `Sun262982.Periods.tri_period`, `Sun262982.Periods.phase_one`, `Sun262982.Periods.triangular_corr`, `Sun262982.Periods.triangular_zero`, `Sun262982.Periods.triangular_energy`, `Sun262982.Periods.triangular_bound`, `Sun262982.Periods.avg_bound`, `Sun262982.Periods.quartic_period`, `Sun262982.Periods.large_multiple`, `Sun262982.Periods.small_denominator`, `Sun262982.Periods.complete_fourth`, `Sun262982.Blocks.norm_sum_unit`, `Sun262982.Blocks.shift`, `Sun262982.Blocks.shift_slow`, `Sun262982.Blocks.blocks`, `Sun262982.Blocks.phase_step`, `Sun262982.Blocks.phase_error`, `Sun262982.Blocks.wave_blocks`, `Sun262982.Blocks.quartic_blocks`, `Sun262982.Blocks.triangular_blocks`, `Sun262982.Blocks.wave_norm`, `Sun262982.Blocks.quartic_norm`, `Sun262982.Blocks.tri_norm`, `Sun262982.Blocks.prime_norm`, `Sun262982.Spread.delta_formula`, `Sun262982.Spread.delta_pos`, `Sun262982.Spread.delta_lower`, `Sun262982.Spread.delta_mono`, `Sun262982.Spread.slab_size`, `Sun262982.Spread.part_norm`, `Sun262982.Spread.smooth_norm`, `Sun262982.Spread.smooth_error`, `Sun262982.Spread.disjoint_slabs`, `Sun262982.Spread.slab_N`, `Sun262982.Spread.part_disjoint`, `Sun262982.Spread.smooth_inner`, `Sun262982.Spread.smooth_energy`, `Sun262982.Spread.endpoints`, `Sun262982.Spread.variation`, `Sun262982.Spread.smooth_derivative`, `Sun262982.Spread.shift_est`, `Sun262982.Spread.small_kernel`, `Sun262982.Spread.centre_kernel`, `Sun262982.Major.div_exists`, `Sun262982.Major.rc_nonneg`, `Sun262982.Major.C_nonneg`, `Sun262982.Major.root_pos`, `Sun262982.Major.den_pos`, `Sun262982.Major.root_pow`, `Sun262982.Major.div_cast`, `Sun262982.Major.absorb`, `Sun262982.Major.complete`, `Sun262982.Major.units_mem`, `Sun262982.Major.local_bound`, `Sun262982.Major.combine_error`, `Sun262982.Major.model_error`, `Sun262982.Major.fluctuation_nn`, `Sun262982.Major.fluctuation_le`, `Sun262982.Major.fluctuation_energy`, `Sun262982.Major.model_at_offset`, `Sun262982.Major.baseMass_nn`, `Sun262982.Major.model_total`, `Sun262982.Cover.phase_sub`, `Sun262982.Cover.mean_geom`, `Sun262982.Cover.approx`, `Sun262982.Cover.reduce_centre`, `Sun262982.Cover.piece_eq`, `Sun262982.Cover.cover`, `Sun262982.Cover.offset_large`, `Sun262982.Cover.offset_count`, `Sun262982.Cover.sum_cover`, `Sun262982.Cover.sum_over_image`, `Sun262982.Cover.cost`, `Sun262982.Cover.piece_bound`, `Sun262982.Cover.eta_nn`, `Sun262982.Cover.major_sum_bound`, `Sun262982.Tail.series_nn`, `Sun262982.Tail.gain_pos`, `Sun262982.Tail.gain_pow`, `Sun262982.Tail.gain_mono`, `Sun262982.Tail.gain_ge`, `Sun262982.Tail.eta_le`, `Sun262982.Tail.sum_eta`, `Sun262982.Tail.size_conditions`, `Sun262982.Tail.remainder_small`, `Sun262982.Tail.log_factor`, `Sun262982.Tail.minor_small`, `Sun262982.Tail.bound_pos`, `Sun262982.Tail.minor_total`, `Sun262982.Tail.total`, `Sun262982.Tail.large_log`, `Sun262982.Tail.loss_pos`, `Sun262982.Tail.loss_log`, `Sun262982.Tail.threshold`, `Sun262982.Tail.surplus`, `Sun262982.Tail.cancel`, `Sun262982.Tail.scaled_count`, `Sun262982.Factorial.find_A`, `Sun262982.Factorial.harmonic_sum`, `Sun262982.Factorial.large_primes`, `Sun262982.Factorial.euler`, `Sun262982.Factorial.log_factor_le`, `Sun262982.Factorial.harmonic_total`, `Sun262982.Factorial.ratio_pos`, `Sun262982.Factorial.ratio_growth`, `Sun262982.Factorial.choose_K`, `Sun262982.Factorial.sparse_in_box`, `Sun262982.Factorial.choose_box`, `Sun262982.Factorial.interval_count`, `Sun262982.Factorial.growth_density`, `Sun262982.Factorial.density_zero`, `Sun262982.Bilinear.phase_sym`, `Sun262982.Bilinear.small_inj`, `Sun262982.Bilinear.bil_sq`, `Sun262982.Bilinear.geom_large`, `Sun262982.Bilinear.point_bound`, `Sun262982.Bilinear.expansion`, `Sun262982.Bilinear.ortho_total`, `Sun262982.Bilinear.count_hits`, `Sun262982.Bilinear.hit_cost`, `Sun262982.Bilinear.many_pairs`, `Sun262982.Bilinear.found_mem`, `Sun262982.Short.save`, `Sun262982.Short.U_eq`, `Sun262982.Short.U_le`, `Sun262982.Short.U_mono`, `Sun262982.Short.U_gap`, `Sun262982.Short.U_diff`, `Sun262982.Short.fat_card`, `Sun262982.Short.fat_mem`, `Sun262982.Short.choose_modulus`, `Sun262982.Short.loss_product`, `Sun262982.Short.lower_shift`, `Sun262982.Short.ways_mem`, `Sun262982.Short.thick_hits`, `Sun262982.Short.fat_many`, `Sun262982.Short.base_small`, `Sun262982.Short.block_estimate`, `Sun262982.Clusters.band_mem`, `Sun262982.Clusters.weighted_band`, `Sun262982.Clusters.many_band`, `Sun262982.Clusters.bands_large`, `Sun262982.Clusters.group_block`, `Sun262982.Clusters.retained`, `Sun262982.Clusters.sum_pairs`, `Sun262982.Clusters.count_near`, `Sun262982.Clusters.band_pair`, `Sun262982.Clusters.semi_inj`, `Sun262982.Clusters.semi_weight`, `Sun262982.Clusters.round_four`, `Sun262982.Clusters.near_witness`, `Sun262982.Clusters.improved_gap`, `Sun262982.Clusters.elementary_growth`, `Sun262982.Clusters.growth`, `Sun262982.Clusters.uniform_gap`, `Sun262982.Exact.factor_prod`, `Sun262982.Exact.totient_bound`, `Sun262982.Exact.bounds`, `Sun262982.Exact.tris_complete`, `Sun262982.Exact.tBits_hit`, `Sun262982.Exact.xBits_hit`, `Sun262982.Exact.onlyCheck`, `Sun262982.Exact.rowsCheck`, `Sun262982.Exact.sameXY`, `Sun262982.Exact.listed_singleton`, `Sun262982.unique_in_range`, `Sun262982.Exclusion.avoid`, `Sun262982.Exclusion.avoid_prod`, `Sun262982.Exclusion.band_term`, `Sun262982.Exclusion.tail_cost`, `Sun262982.Exclusion.upper_cost`, `Sun262982.Exclusion.inverse_large`, `Sun262982.Exclusion.ratio_lower`, `Sun262982.Exclusion.sparse_input`, `Sun262982.Exclusion.blocks_coprime`, `Sun262982.Exclusion.zero_input`, `Sun262982.Escape.inert`, `Sun262982.Escape.exclude`, `Sun262982.Escape.avoid_finite`, `Sun262982.Escape.unbounded_input`, `Sun262982.Escape.runs`, `Sun262982.Escape.large_runs`

**Closeness (self-estimate).** 20/100

**Recorded Lean result.** unsolved goals
n : ℕ
hn : 18000000 < n
⊢ 1 < a n

**Dead-end summary.**

DEAD END: A density-zero exceptional set can still contain an integer above 18000000.

Write T(z) = z(z+1)/2 and a(n) for the number of triples with n = x⁴ + φ(y²) + T(z), y,z > 0. The following results are in namespace Sun262982 in `salvage.lean`.

* `Certificate.finite_range` proves the statement through 18000000 by checking masks of triangular numbers shifted by yφ(y) and fourth powers, with explicit witnesses for the leftover cases. `Exact.listed_singleton` also gives the converse direction at all fifteen exceptions. The bound y ≤ 2φ(y)² makes the uniqueness search finite.
* `Factorial.growth_density` proves that for every fixed natural k the integers with a(n)^(4k+1) ≤ n^k have natural density zero. Taking k = 0 gives `Factorial.density_zero` for a(n) ≤ 1.
* `Clusters.uniform_gap` proves that every sufficiently large n admits N ≤ n with (n−N)^400 < n^149 and a(N)^200 > n.
* `Escape.large_runs` gives arbitrarily long intervals with a(n)^(4k+1) > n^k throughout, on which every representation has y larger than any prescribed fixed bound.

## Why the estimates fall short

For prime y use φ(y²) = y(y−1). On [2t⁴,15t⁴] compare each representation count in a box to its average over shifts j K! for 1 ≤ j ≤ 64t³. Local congruence counts and primes in progressions give a lower bound for the average. Fourier inversion and a mean square estimate then bound the size of the exceptional set S. For fixed K ≥ 2, w = K! and D(w) = 65536 (2w/φ(2w))^47, the estimate for all sufficiently large t is

    K^(1/112) |S| ≤ C t⁴ D(w)².

Here C is absolute. Choosing K large makes the coefficient of t⁴ as small as desired. The estimate permits a singleton. In particular K cannot grow fast enough to remove t⁴, since this argument already needs 64 w K < t. The separate dyadic argument gives a squared discrepancy of at most 2d³L for d times the modular count relative to a box of size L. This loses positivity before d is large enough to force equality.

For y a product of two distinct primes a bilinear estimate gives many triples close to n. The final step rounds a residual down to a fourth power. Pigeonholing the error gives two triples of equal value but need not give error zero. Any strategy keeping y bounded misses whole intervals by `Escape.avoid_finite`. For each fixed weight w impose n ≡ w+(5p−1)/8 modulo p² with a new prime p ≡ 5 modulo 8, p > 5. Then p divides 8(n−w)+1 exactly once, which is impossible for (2z+1)²+2(2x²)² since −2 is a nonsquare modulo p.

The outstanding goal after `Certificate.reduce_to_tail` is ∀ n > 18000000, 1 < a n. No counterexample follows from any of these obstructions.

**Logged details.**

- 2026-12-13T13:39:52Z · released · 119m

**Lean files.** [`Big.lean`](lean/unverified/Big.lean), [`Brun.lean`](lean/unverified/Brun.lean), [`Eighth.lean`](lean/unverified/Eighth.lean), [`Eleventh.lean`](lean/unverified/Eleventh.lean), [`Fifth.lean`](lean/unverified/Fifth.lean), [`First.lean`](lean/unverified/First.lean), [`Fourteenth.lean`](lean/unverified/Fourteenth.lean), [`Fourth.lean`](lean/unverified/Fourth.lean), [`Joined.lean`](lean/unverified/Joined.lean), [`Kit.lean`](lean/unverified/Kit.lean), [`LocalProof.lean`](lean/unverified/LocalProof.lean), [`Ninth.lean`](lean/unverified/Ninth.lean), [`Prep.lean`](lean/unverified/Prep.lean), [`Second.lean`](lean/unverified/Second.lean), [`Seventh.lean`](lean/unverified/Seventh.lean), [`Sixth.lean`](lean/unverified/Sixth.lean), [`Tenth.lean`](lean/unverified/Tenth.lean), [`Test.lean`](lean/unverified/Test.lean), [`Third.lean`](lean/unverified/Third.lean), [`Thirteenth.lean`](lean/unverified/Thirteenth.lean), [`Twelfth.lean`](lean/unverified/Twelfth.lean), [`bench.lean`](lean/unverified/bench.lean), [`bench2.lean`](lean/unverified/bench2.lean), [`bench8.lean`](lean/unverified/bench8.lean), [`bench8b.lean`](lean/unverified/bench8b.lean), [`density_proved.lean`](lean/unverified/density_proved.lean), [`incomplete.lean`](lean/unverified/incomplete.lean), [`prev.lean`](lean/unverified/prev.lean), [`Salvage.lean`](lean/Salvage.lean), [`sh.lean`](lean/sh.lean)

## Lemma index

### [`Big.lean`](lean/unverified/Big.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `tri_twice` · line 37 · unverified · axioms unavailable

```lean
lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1)
```

- `square_weight` · line 46 · unverified · axioms unavailable

```lean
lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient
```

- `reps_finite` · line 51 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `checked` · line 94 · unverified · axioms unavailable

```lean
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001
```

### [`Brun.lean`](lean/unverified/Brun.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `sum_interval_neg_one_pow` · line 27 · unverified · axioms unavailable

```lean
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `hFun_pos` · line 67 · unverified · axioms unavailable

```lean
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p
```

- `prod_hFun_pos` · line 70 · unverified · axioms unavailable

```lean
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p
```

- `one_le_selbergG` · line 75 · unverified · axioms unavailable

```lean
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D
```

- `selbergWeight_mul_prod` · line 82 · unverified · axioms unavailable

```lean
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p
```

- `selbergY` · line 94 · unverified · axioms unavailable

```lean
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0
```

- `prod_union_eq` · line 133 · unverified · axioms unavailable

```lean
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0
```

- `selberg_mainTerm` · line 160 · unverified · axioms unavailable

```lean
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D
```

- `abs_selbergWeight_le` · line 206 · unverified · axioms unavailable

```lean
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1
```

- `selbergWeight_empty` · line 263 · unverified · axioms unavailable

```lean
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1
```

- `selberg_sieve_abstract` · line 280 · unverified · axioms unavailable

```lean
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `count_periodic_mul` · line 350 · unverified · axioms unavailable

```lean
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m
```

- `card_filter_range_periodic` · line 365 · unverified · axioms unavailable

```lean
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card
```

- `card_filter_range_mul` · line 396 · unverified · axioms unavailable

```lean
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card
```

- `card_filter_range_shift` · line 424 · unverified · axioms unavailable

```lean
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card
```

- `card_filter_range_prod` · line 460 · unverified · axioms unavailable

```lean
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card
```

- `card_residue_error` · line 502 · unverified · axioms unavailable

```lean
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ)
```

- `selberg_residue` · line 527 · unverified · axioms unavailable

```lean
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
```

- `levelFamily_subset` · line 572 · unverified · axioms unavailable

```lean
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q
```

- `levelFamily_down` · line 575 · unverified · axioms unavailable

```lean
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z
```

- `empty_mem_levelFamily` · line 582 · unverified · axioms unavailable

```lean
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z
```

- `prod_injOn` · line 586 · unverified · axioms unavailable

```lean
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `card_levelFamily_le` · line 599 · unverified · axioms unavailable

```lean
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z
```

- `selberg_residue_level` · line 614 · unverified · axioms unavailable

```lean
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4
```

- `selbergG_congr` · line 654 · unverified · axioms unavailable

```lean
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D
```

- `hFun_inv_nonneg` · line 661 · unverified · axioms unavailable

```lean
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `geom_le_hFun` · line 668 · unverified · axioms unavailable

```lean
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `sum_fiber_le_prod` · line 677 · unverified · axioms unavailable

```lean
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `harmonic_le_selbergG` · line 734 · unverified · axioms unavailable

```lean
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `log_le_sum_Ico_inv` · line 754 · unverified · axioms unavailable

```lean
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ)
```

- `log_le_selbergG` · line 765 · unverified · axioms unavailable

```lean
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `selbergG_le_prod_mul` · line 772 · unverified · axioms unavailable

```lean
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `prod_one_add_hFun_mul_totient` · line 820 · unverified · axioms unavailable

```lean
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1
```

- `totient_mul_log_le_selbergG` · line 836 · unverified · axioms unavailable

```lean
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `sifted_count` · line 856 · unverified · axioms unavailable

```lean
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4
```

- `primes_AP_le_sieve` · line 916 · unverified · axioms unavailable

```lean
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4
```

- `level_choice` · line 956 · unverified · axioms unavailable

```lean
theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t
```

- `brun_titchmarsh_AP` · line 989 · unverified · axioms unavailable

```lean
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q))
```

### [`Eighth.lean`](lean/unverified/Eighth.lean)

**unverified (not standalone, imports `Seventh.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Seventh'

- `norm_sum_unit` · line 8 · unverified · axioms unavailable

```lean
lemma norm_sum_unit {α : Type} {f : α → ℂ} (s : Finset α) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ #s
```

- `shift` · line 12 · unverified · axioms unavailable

```lean
lemma shift (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) (d n : ℕ) :
    ‖(∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j)‖ ≤ 2*d
```

- `shift_slow` · line 25 · unverified · axioms unavailable

```lean
lemma shift_slow (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    (d n : ℕ) {E : ℝ} (hn : 0 < n)
    (he : ∀ j < n, (n:ℝ)*‖g (d+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - ∑ j ∈ range n, f (d+j)*g j‖ ≤ 2*d+E
```

- `blocks` · line 41 · unverified · axioms unavailable

```lean
lemma blocks (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hp : ∀ i, f (d+i) = f i)
    {E : ℝ} (he : ∀ h < d, ∀ j < n, (n:ℝ)*‖g (h+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - average d f * ∑ j ∈ range n, g j‖ ≤ 2*d+E
```

- `phase_step` · line 64 · unverified · axioms unavailable

```lean
lemma phase_step (k : ZMod N) {x y : ℕ} (h : x ≤ y) :
    ‖phase k y-phase k x‖ ≤ ((y-x:ℕ):ℝ)*‖phase k 1-1‖
```

- `phase_error` · line 71 · unverified · axioms unavailable

```lean
lemma phase_error (k : ZMod N) {n t x y A : ℕ} {R : ℝ}
    (h : x ≤ y) (hxy : n*(y-x) ≤ A*t^4)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) :
    (n:ℝ)*‖phase k y-phase k x‖ ≤ A*R
```

- `wave_blocks` · line 83 · unverified · axioms unavailable

```lean
lemma wave_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) (p : ℕ → ℕ)
    {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (l : ℕ)
    (hp : ∀ i, phase a (p (T+i)) = phase a (p i)) {E : ℝ}
    (he : ∀ h < T, ∀ j < n, (n:ℝ)*‖phase b (p (l+(h+j)))-phase b (p (l+j))‖ ≤ E) :
    ‖wave (Ico l (l+n)) p (centre N a+b) -
       average T (fun i => phase a (p i))*wave (Ico l (l+n)) p b‖ ≤ 2*T+E
```

- `quartic_blocks` · line 95 · unverified · axioms unavailable

```lean
lemma quartic_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖quartic t (centre N a+b)-G4 a*quartic t b‖ ≤ 2*q+↑(256*q:ℕ)*R
```

- `triangular_blocks` · line 110 · unverified · axioms unavailable

```lean
lemma triangular_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖triSum t (centre N a+b)-G2 a*triSum t b‖ ≤ 2*↑(2*q:ℕ)+↑(6*q:ℕ)*R
```

- `wave_norm` · line 129 · unverified · axioms unavailable

```lean
lemma wave_norm {α : Type} (A : Finset α) (f : α → ℕ) (k : ZMod N) :
    ‖wave A f k‖ ≤ #A
```

- `quartic_norm` · line 132 · unverified · axioms unavailable

```lean
lemma quartic_norm (t : ℕ) (k : ZMod N) : ‖quartic t k‖ ≤ t
```

- `tri_norm` · line 135 · unverified · axioms unavailable

```lean
lemma tri_norm (t : ℕ) (k : ZMod N) : ‖triSum t k‖ ≤ (t:ℝ)^2
```

- `prime_norm` · line 139 · unverified · axioms unavailable

```lean
lemma prime_norm (t : ℕ) (k : ZMod N) : ‖primeSum t k‖ ≤ (t:ℝ)^2
```

### [`Eleventh.lean`](lean/unverified/Eleventh.lean)

**unverified (not standalone, imports `Tenth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Tenth'

- `phase_sub` · line 8 · unverified · axioms unavailable

```lean
lemma phase_sub (k l : ZMod N) (j : ℕ) :
    phase (k-l) j = phase k j * conj (phase l j)
```

- `mean_geom` · line 12 · unverified · axioms unavailable

```lean
lemma mean_geom (hd : q ∣ N) (k : ZMod N) :
    ∑ a : ZMod q, wave (range q) id (k-centre N a) = q
```

- `approx` · line 25 · unverified · axioms unavailable

```lean
lemma approx (hd : q ∣ N) (k : ZMod N) :
    ∃ a : ZMod q, ‖phase (k-centre N a) 1-1‖ ≤ ‖phase k q-1‖
```

- `reduce_centre` · line 46 · unverified · axioms unavailable

```lean
lemma reduce_centre (hd : q ∣ N) (a : ZMod q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ∃ u : ZMod r, IsUnit u ∧ centre N u = centre N a
```

- `piece_eq` · line 73 · unverified · axioms unavailable

```lean
lemma piece_eq (t R : ℕ) : piece N t R q =
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1
```

- `cover` · line 77 · unverified · axioms unavailable

```lean
lemma cover {t H : ℕ} (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    arcs N t H ⊆ (Icc 1 (24*H^7)).biUnion (fun d => piece N t (216*H^15) d)
```

- `offset_large` · line 95 · unverified · axioms unavailable

```lean
lemma offset_large {t R D : ℕ} (ht : 0 < t) (hD : 2*R*D ≤ t^4)
    (b : ZMod N) (hb : b ∈ offsets N t R) :
    (D:ℝ) ≤ 2*‖wave (range D) id b‖
```

- `offset_count` · line 115 · unverified · axioms unavailable

```lean
lemma offset_count {t R : ℕ} (hN : 18*t^4 < N) (hr : 0 < R) (ht : 2*R ≤ t^4) :
    (#(offsets N t R):ℝ)*(t:ℝ)^4 ≤ 16*N*R
```

- `sum_cover` · line 144 · unverified · axioms unavailable

```lean
lemma sum_cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α)
    (U : α → Finset β) (h : s ⊆ I.biUnion U) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s, f b ≤ ∑ i ∈ I, ∑ b ∈ U i, f b
```

- `sum_over_image` · line 159 · unverified · axioms unavailable

```lean
lemma sum_over_image {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a)
```

- `cost` · line 166 · unverified · axioms unavailable

```lean
lemma cost {t w L R : ℕ} (hd : q ∣ N) (hqt : q ≤ t) (hr : 0 < R) :
    ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
     2*(∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) +
     2*#(offsets N t R)*q*(600*q*R*(t:ℝ)^4*L)^2
```

- `piece_bound` · line 200 · unverified · axioms unavailable

```lean
lemma piece_bound {t w L R Q : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hw : L*w < t^4)
    (hd : q ∣ N) (hqQ : q ≤ Q) (hQt : Q ≤ t) (hr : 0 < R) (hr' : 2*R ≤ t^4)
    {η : ℝ} (hη : 0 ≤ η) (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(η/den q)+remainder Q R t)
```

- `eta_nn` · line 220 · unverified · axioms unavailable

```lean
lemma eta_nn (K q : ℕ) : 0 ≤ eta K q
```

- `major_sum_bound` · line 222 · unverified · axioms unavailable

```lean
theorem major_sum_bound {t w L H K : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hQt : 24*H^7 ≤ t) (hH : 0 < H)
    (hr : 2*(216*H^15) ≤ t^4) (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    (Real.log t)^2 * ∑ k ∈ arcs N t H, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(∑ q ∈ Icc 1 (24*H^7), eta K q/den q)+
        ↑(24*H^7:ℕ)*remainder (24*H^7) (216*H^15) t)
```

### [`Fifth.lean`](lean/unverified/Fifth.lean)

**unverified (not standalone, imports `Fourth.lean`, `Third.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Third'

- `inversion` · line 15 · unverified · axioms unavailable

```lean
lemma inversion {t n : ℕ} (hN : 18*t^4 < N) (hn : n < N) :
    ∑ k : ZMod N, quartic t k * binary t k * conj (phase k n) = N * (count t n:ℂ)
```

- `one_shift` · line 23 · unverified · axioms unavailable

```lean
lemma one_shift {n w L t : ℕ} (hN : 18*t^4 < N) (hn : n+L*w < N) :
    ∑ k : ZMod N, coeff t w L k * conj (phase k n) =
      (N:ℂ)*((∑ j ∈ Icc 1 L, (count t (n+j*w):ℂ)) - L*count t n)
```

- `lower` · line 41 · unverified · axioms unavailable

```lean
lemma lower {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n+L*w < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) {B : ℝ}
    (hh : ∀ n ∈ S, (L:ℝ)+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (#S:ℝ)*(N*B) ≤ (∑ k : ZMod N, coeff t w L k * conj (wave S id k)).re
```

- `variance` · line 55 · unverified · axioms unavailable

```lean
theorem variance {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n+L*w < N) (hbad : ∀ n ∈ S, a n ≤ 1) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ n ∈ S, (L:ℝ)+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2
```

- `kernel_norm` · line 72 · unverified · axioms unavailable

```lean
lemma kernel_norm (w L : ℕ) (k : ZMod N) : ‖kernel w L k‖ ≤ 2*L
```

- `outside` · line 80 · unverified · axioms unavailable

```lean
theorem outside {t H : ℕ} (hN : 18*t^4 < N) (ht : 64*H^4 ≤ t) (hH : 0 < H) (w L : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
    ∑ k ∈ (arcs N t H)ᶜ, ‖coeff t w L k‖^2 ≤
      (2*L*δ)^2 * (N*((t:ℝ)^4 * (17+16*Real.log (2*t^2))))
```

- `variance_local` · line 102 · unverified · axioms unavailable

```lean
theorem variance_local {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {N : ℕ} [NeZero N], 18*t^4 < N →
      ∀ {L : ℕ}, 64*t^3 ≤ L → L*w < t^4 → ∀ {S : Finset ℕ},
        (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
        ∀ {B : ℝ}, 0 ≤ B →
        32768*((2*w:ℕ):ℝ)^47*((L:ℝ)+B)*Real.log t ≤ (L:ℝ)*t*((2*w).totient:ℝ)^47 →
        (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2
```

### [`First.lean`](lean/unverified/First.lean)

**unverified (not standalone, imports `LocalProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalProof'

- `ortho` · line 12 · unverified · axioms unavailable

```lean
lemma ortho {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ k : ZMod N, phase k x * conj (phase k y) = if x = y then (N:ℂ) else 0
```

- `wave_inner` · line 24 · unverified · axioms unavailable

```lean
lemma wave_inner (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
    ∑ k : ZMod N, wave A f k * conj (wave B g k) =
    (N:ℂ)*#{p ∈ A ×ˢ B | f p.1 = g p.2}
```

- `wave_energy` · line 37 · unverified · axioms unavailable

```lean
lemma wave_energy (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
    ∑ k : ZMod N, ‖wave A f k‖^2 = (N:ℝ)*#{p ∈ A ×ˢ A | f p.1 = f p.2}
```

- `full_wave` · line 49 · unverified · axioms unavailable

```lean
lemma full_wave (t : ℕ) (k : ZMod N) :
    quartic t k * binary t k = wave (xs t ×ˢ P (t^2)) value k
```

- `prime_box` · line 56 · unverified · axioms unavailable

```lean
lemma prime_box {t : ℕ} : xs t ×ˢ P (t^2) ⊆ box t
```

- `upper_full` · line 62 · unverified · axioms unavailable

```lean
lemma upper_full {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) :
    (∑ k : ZMod N, term t S k).re ≤ (N:ℝ)*#S
```

- `binary_energy` · line 91 · unverified · axioms unavailable

```lean
lemma binary_energy {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖binary t k‖^2 = (N:ℝ)*#(E (t^2))
```

- `target_energy` · line 101 · unverified · axioms unavailable

```lean
lemma target_energy {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
    ∑ k : ZMod N, ‖wave S id k‖^2 = (N:ℝ)*#S
```

- `minor_estimate` · line 110 · unverified · axioms unavailable

```lean
lemma minor_estimate {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
    (hk : ∀ k ∈ K, ‖quartic t k‖ ≤ δ) :
    ‖∑ k ∈ K, term t S k‖^2 ≤ δ^2 * ((N:ℝ)*#(E (t^2))) * (N*#S)
```

- `few_exceptions` · line 126 · unverified · axioms unavailable

```lean
theorem few_exceptions {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ) (hH : 0 < H)
    (hsmall : ∀ k ∈ Jᶜ, ‖quartic t k‖ ≤ δ)
    (hmain : (N:ℝ)*#S*(1+H) ≤ (∑ k ∈ J, term t S k).re) :
    (#S:ℝ)*H^2 ≤ δ^2 * #(E (t^2))
```

- `phase_add` · line 148 · unverified · axioms unavailable

```lean
lemma phase_add (k : ZMod N) (u v : ℕ) :
    phase k (u+v) = phase k u * phase k v
```

- `phase_mul` · line 152 · unverified · axioms unavailable

```lean
lemma phase_mul (k : ZMod N) (u v : ℕ) :
    phase k (u*v) = phase k u ^ v
```

- `phase_norm` · line 158 · unverified · axioms unavailable

```lean
lemma phase_norm (k : ZMod N) (u : ℕ) : ‖phase k u‖ = 1
```

- `telescoping` · line 161 · unverified · axioms unavailable

```lean
lemma telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n*‖w-1‖
```

- `phase_separation` · line 168 · unverified · axioms unavailable

```lean
lemma phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : n*‖w-1‖ ≤ 1) :
    n*‖w-1‖ ≤ 2*‖w^n-1‖
```

- `close_sub` · line 186 · unverified · axioms unavailable

```lean
lemma close_sub (k : ZMod N) (a b c : ℕ) {ε : ℝ}
    (ha : ‖phase k a - 1‖ ≤ ε) (hb : ‖phase k b - 1‖ ≤ ε) (he : a = b+c) :
    ‖phase k c - 1‖ ≤ 2*ε
```

- `shifts_intersect` · line 194 · unverified · axioms unavailable

```lean
lemma shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ range t)
    (hsize : 2*t < H*#A) (hv : H*v ≤ t) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Icc 1 H, a = b + l*v
```

- `inverse` · line 223 · unverified · axioms unavailable

```lean
lemma inverse (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range t)
    (hclose : ∀ a ∈ A, ‖phase k a-1‖ ≤ ε)
    (hsize : 2*t < H*#A) :
    ∃ q ∈ Icc 1 H, (t:ℝ)*‖phase k q-1‖ ≤ 6*H^2*ε
```

- `phase_scale` · line 278 · unverified · axioms unavailable

```lean
lemma phase_scale (k : ZMod N) (c a : ℕ) : phase ((c:ZMod N)*k) a = phase k (c*a)
```

- `mass_step` · line 282 · unverified · axioms unavailable

```lean
lemma mass_step (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1) (r : ℕ) :
    H*mass k t ε c (r+1) ≤ 2*t^(r+1) +
    H*t*∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) r
```

- `many_step` · line 317 · unverified · axioms unavailable

```lean
lemma many_step (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    (hbig : 2*(r+1)*t^(r+1) < H*mass k t ε c (r+1)) :
    ∃ q ∈ Icc 1 H, 2*r*t^r < H^2*mass k t (6*H^2*ε/t) (c*q) r
```

- `inverse_three` · line 340 · unverified · axioms unavailable

```lean
lemma inverse_three (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (h : ¬ Near k t H) :
    H * mass k t (H/t) 24 3 ≤ 6*t^3
```

### [`Fourteenth.lean`](lean/unverified/Fourteenth.lean)

**unverified (not standalone, imports `Thirteenth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Thirteenth'

- `save` · line 9 · unverified · axioms unavailable

```lean
lemma save {c t i j : ℕ} (ht : 10^10 ≤ t) (hc : c ≤ 10^10) (h : i < j) :
    c*t^i ≤ t^j
```

- `U_eq` · line 16 · unverified · axioms unavailable

```lean
lemma U_eq {p : ℕ} (h : 0 < p) : U p+p=p^2
```

- `U_le` · line 19 · unverified · axioms unavailable

```lean
lemma U_le (p : ℕ) : U p ≤ p^2
```

- `U_mono` · line 21 · unverified · axioms unavailable

```lean
lemma U_mono : Monotone U
```

- `U_gap` · line 23 · unverified · axioms unavailable

```lean
lemma U_gap {x y w : ℕ} (h : x < y) (hw : w ≤ x) : U x+w ≤ U y
```

- `U_diff` · line 28 · unverified · axioms unavailable

```lean
lemma U_diff {a p t : ℕ} (ha : a ≤ p) (hp : p ≤ 4*t^78) (hg : p ≤ a+t^62) :
    U p ≤ U a+8*t^140
```

- `fat_card` · line 48 · unverified · axioms unavailable

```lean
lemma fat_card {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    #(fat t P) = #P*t^42
```

- `fat_mem` · line 63 · unverified · axioms unavailable

```lean
lemma fat_mem {t a x : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t)
    (hx : x ∈ fat t P) :
    x ≤ 17*t^156 ∧ U a ≤ x ∧ x ≤ U a+9*t^140
```

- `choose_modulus` · line 80 · unverified · axioms unavailable

```lean
lemma choose_modulus {t n a b : ℕ} (ht : 10^10 ≤ t) (hl : t^400 ≤ n)
    (hu : n ≤ 2*t^400) (ha : U a ≤ 17*t^156) (hb : U b ≤ 17*t^156) :
    ∃ m : ℕ, t^200 ≤ m ∧ m ≤ 4*t^200 ∧
      tri m+U a*U b ≤ n ∧ n ≤ tri m+U a*U b+m
```

- `loss_product` · line 101 · unverified · axioms unavailable

```lean
lemma loss_product {x y a b L R : ℕ} (ha : a ≤ x) (_hb : b ≤ y)
    (hx : x ≤ a+R) (hy : y ≤ b+R) (hxl : x ≤ L) (hyl : y ≤ L) :
    x*y ≤ a*b+2*L*R
```

- `lower_shift` · line 108 · unverified · axioms unavailable

```lean
lemma lower_shift {t m n B V W s : ℕ} (ht : 10^10 ≤ t)
    (hm : t^200 ≤ m) (h₁ : tri m+B ≤ n) (h₂ : n ≤ tri m+B+m)
    (hB : B ≤ V) (hv : V ≤ B+306*t^296)
    (hw : W ≤ V) (hv' : V ≤ W+34*t^198) (hs : s ≤ 4*t^198)
    (he : tri m+t^198+V+s ≡ n [MOD m]) :
    ∃ z, 0 < z ∧ W+tri z ≤ n ∧ n ≤ W+tri z+39*t^198
```

- `ways_mem` · line 152 · unverified · axioms unavailable

```lean
lemma ways_mem {t n : ℕ} {P Q : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ ways t n P Q ↔ (u.1 ∈ P ∧ u.2 ∈ Q) ∧ Good t n u
```

- `thick_hits` · line 157 · unverified · axioms unavailable

```lean
lemma thick_hits {t n m a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hm : t^200 ≤ m)
    (h₁ : tri m+U a*U b ≤ n) (h₂ : n ≤ tri m+U a*U b+m) :
    #(found (fat t P) (fat t Q) (t^198) m n (tri m+t^198)) ≤ #(ways t n P Q)*(t^42)^2
```

- `fat_many` · line 189 · unverified · axioms unavailable

```lean
lemma fat_many {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    t^103 ≤ #(fat t P)
```

- `base_small` · line 194 · unverified · axioms unavailable

```lean
lemma base_small {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    U a ≤ 17*t^156
```

- `block_estimate` · line 200 · unverified · axioms unavailable

```lean
lemma block_estimate {t n a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hl : t^400 ≤ n) (hu : n ≤ 2*t^400) :
    #P * #Q ≤ 8*t^2*#(ways t n P Q)
```

### [`Fourth.lean`](lean/unverified/Fourth.lean)

**unverified (not standalone, imports `LocalProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalProof'

- `ortho` · line 13 · unverified · axioms unavailable

```lean
lemma ortho {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ k : ZMod N, phase k x * conj (phase k y) = if x = y then (N:ℂ) else 0
```

- `wave_inner` · line 25 · unverified · axioms unavailable

```lean
lemma wave_inner (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
    ∑ k : ZMod N, wave A f k * conj (wave B g k) =
    (N:ℂ)*#{p ∈ A ×ˢ B | f p.1 = g p.2}
```

- `wave_energy` · line 38 · unverified · axioms unavailable

```lean
lemma wave_energy (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
    ∑ k : ZMod N, ‖wave A f k‖^2 = (N:ℝ)*#{p ∈ A ×ˢ A | f p.1 = f p.2}
```

- `full_wave` · line 50 · unverified · axioms unavailable

```lean
lemma full_wave (t : ℕ) (k : ZMod N) :
    quartic t k * binary t k = wave (xs t ×ˢ P (t^2)) value k
```

- `prime_box` · line 57 · unverified · axioms unavailable

```lean
lemma prime_box {t : ℕ} : xs t ×ˢ P (t^2) ⊆ box t
```

- `upper_full` · line 63 · unverified · axioms unavailable

```lean
lemma upper_full {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) :
    (∑ k : ZMod N, term t S k).re ≤ (N:ℝ)*#S
```

- `binary_energy` · line 92 · unverified · axioms unavailable

```lean
lemma binary_energy {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖binary t k‖^2 = (N:ℝ)*#(E (t^2))
```

- `target_energy` · line 102 · unverified · axioms unavailable

```lean
lemma target_energy {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
    ∑ k : ZMod N, ‖wave S id k‖^2 = (N:ℝ)*#S
```

- `minor_estimate` · line 111 · unverified · axioms unavailable

```lean
lemma minor_estimate {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
    (hk : ∀ k ∈ K, ‖quartic t k‖ ≤ δ) :
    ‖∑ k ∈ K, term t S k‖^2 ≤ δ^2 * ((N:ℝ)*#(E (t^2))) * (N*#S)
```

- `few_exceptions` · line 127 · unverified · axioms unavailable

```lean
theorem few_exceptions {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ) (hH : 0 < H)
    (hsmall : ∀ k ∈ Jᶜ, ‖quartic t k‖ ≤ δ)
    (hmain : (N:ℝ)*#S*(1+H) ≤ (∑ k ∈ J, term t S k).re) :
    (#S:ℝ)*H^2 ≤ δ^2 * #(E (t^2))
```

- `phase_add` · line 149 · unverified · axioms unavailable

```lean
lemma phase_add (k : ZMod N) (u v : ℕ) :
    phase k (u+v) = phase k u * phase k v
```

- `phase_mul` · line 153 · unverified · axioms unavailable

```lean
lemma phase_mul (k : ZMod N) (u v : ℕ) :
    phase k (u*v) = phase k u ^ v
```

- `phase_norm` · line 159 · unverified · axioms unavailable

```lean
lemma phase_norm (k : ZMod N) (u : ℕ) : ‖phase k u‖ = 1
```

- `telescoping` · line 162 · unverified · axioms unavailable

```lean
lemma telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n*‖w-1‖
```

- `phase_separation` · line 169 · unverified · axioms unavailable

```lean
lemma phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : n*‖w-1‖ ≤ 1) :
    n*‖w-1‖ ≤ 2*‖w^n-1‖
```

- `close_sub` · line 187 · unverified · axioms unavailable

```lean
lemma close_sub (k : ZMod N) (a b c : ℕ) {ε : ℝ}
    (ha : ‖phase k a - 1‖ ≤ ε) (hb : ‖phase k b - 1‖ ≤ ε) (he : a = b+c) :
    ‖phase k c - 1‖ ≤ 2*ε
```

- `shifts_intersect` · line 195 · unverified · axioms unavailable

```lean
lemma shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ range t)
    (hsize : 2*t < H*#A) (hv : H*v ≤ t) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Icc 1 H, a = b + l*v
```

- `inverse` · line 224 · unverified · axioms unavailable

```lean
lemma inverse (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range t)
    (hclose : ∀ a ∈ A, ‖phase k a-1‖ ≤ ε)
    (hsize : 2*t < H*#A) :
    ∃ q ∈ Icc 1 H, (t:ℝ)*‖phase k q-1‖ ≤ 6*H^2*ε
```

- `phase_scale` · line 279 · unverified · axioms unavailable

```lean
lemma phase_scale (k : ZMod N) (c a : ℕ) : phase ((c:ZMod N)*k) a = phase k (c*a)
```

- `mass_step` · line 283 · unverified · axioms unavailable

```lean
lemma mass_step (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1) (r : ℕ) :
    H*mass k t ε c (r+1) ≤ 2*t^(r+1) +
    H*t*∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) r
```

- `many_step` · line 318 · unverified · axioms unavailable

```lean
lemma many_step (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    (hbig : 2*(r+1)*t^(r+1) < H*mass k t ε c (r+1)) :
    ∃ q ∈ Icc 1 H, 2*r*t^r < H^2*mass k t (6*H^2*ε/t) (c*q) r
```

- `inverse_three` · line 341 · unverified · axioms unavailable

```lean
lemma inverse_three (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (h : ¬ Near k t H) :
    H * mass k t (H/t) 24 3 ≤ 6*t^3
```

- `upper_succ` · line 403 · unverified · axioms unavailable

```lean
lemma upper_succ (f : ℕ → ℂ) (m : ℕ) :
    upper f (m+1) = upper f m + f m * conj (∑ x ∈ range (m+1), f x)
```

- `upper_bound` · line 417 · unverified · axioms unavailable

```lean
lemma upper_bound (f : ℕ → ℂ) (m : ℕ) : (size f m)^2 ≤ 2*(upper f m).re
```

- `differencing` · line 427 · unverified · axioms unavailable

```lean
lemma differencing (f : ℕ → ℂ) {m t : ℕ} (h : m ≤ t) :
    (size f m)^2 ≤ 2 * ∑ a ∈ range t, size (diff f a) (m-a)
```

- `cauchy_range` · line 437 · unverified · axioms unavailable

```lean
lemma cauchy_range (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range t, f i)^2 ≤ t*∑ i ∈ range t, f i^2
```

- `diff4` · line 441 · unverified · axioms unavailable

```lean
lemma diff4 (f : ℕ → ℂ) {t m : ℕ} (h : m ≤ t) :
    (size f m)^4 ≤ 8*t*∑ a ∈ range t, ∑ b ∈ range t,
       size (diff (diff f a) b) (m-a-b)
```

- `diff8` · line 456 · unverified · axioms unavailable

```lean
lemma diff8 (f : ℕ → ℂ) (t : ℕ) :
    (size f t)^8 ≤ 128*(t:ℝ)^4*∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c)
```

- `quartic_size` · line 486 · unverified · axioms unavailable

```lean
lemma quartic_size (k : ZMod N) (t : ℕ) :
    ‖quartic t k‖ = size (monomial k t) t
```

- `third_formula` · line 492 · unverified · axioms unavailable

```lean
lemma third_formula (k : ZMod N) (t a b c x : ℕ) :
    third k t a b c x = third k t a b c 0 * phase k (24*a*b*c)^x
```

- `third_norm` · line 501 · unverified · axioms unavailable

```lean
lemma third_norm (k : ZMod N) (t a b c x : ℕ) :
    ‖third k t a b c x‖ = 1
```

- `linear_sum` · line 505 · unverified · axioms unavailable

```lean
lemma linear_sum (k : ZMod N) (t a b c m : ℕ) :
    size (third k t a b c) m * ‖phase k (24*a*b*c)-1‖ ≤ 2
```

- `linear_pointwise` · line 513 · unverified · axioms unavailable

```lean
lemma linear_pointwise (k : ZMod N) {t : ℕ} (ht : 0 < t) (a b c H : ℕ) :
    H * size (third k t a b c) (t-a-b-c) ≤
      2*t+(H:ℝ)*t*mass k t (H/t) (24*a*b*c) 0
```

- `linear_total` · line 534 · unverified · axioms unavailable

```lean
lemma linear_total (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    H * (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (third k t a b c) (t-a-b-c)) ≤ 8*(t:ℝ)^4
```

- `weyl_bound` · line 550 · unverified · axioms unavailable

```lean
theorem weyl_bound (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    (H:ℝ)*‖quartic t k‖^8 ≤ 1024*(t:ℝ)^8
```

- `arcs_max` · line 567 · unverified · axioms unavailable

```lean
lemma arcs_max {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t) (N : ℕ) [NeZero N] :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
      ∀ k ∈ (arcs N t H)ᶜ, ‖quartic t k‖ ≤ δ
```

- `major_sum` · line 582 · unverified · axioms unavailable

```lean
lemma major_sum (S : Finset ℕ) (N : ℕ) [NeZero N] (t H : ℕ) :
    ∑ n ∈ S, major N t H n = (∑ k ∈ arcs N t H, term t S k).re
```

- `energy_log` · line 587 · unverified · axioms unavailable

```lean
lemma energy_log (t : ℕ) :
    (#(E (t^2)):ℝ) ≤ (t:ℝ)^4 * (17+16*Real.log (2*t^2))
```

- `arc_bound` · line 596 · unverified · axioms unavailable

```lean
theorem arc_bound {t H : ℕ} (hN : 18*t^4 < N) (hH : 0 < H) (ht : 64*H^4 ≤ t)
    {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hmain : ∀ n ∈ S, (N:ℝ)*(1+B) ≤ major N t H n) :
    H*((#S:ℝ)*B^2)^4 ≤ 1024*(t:ℝ)^24*(17+16*Real.log (2*t^2))^4
```

### [`Joined.lean`](lean/unverified/Joined.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `tri_twice` · line 37 · unverified · axioms unavailable

```lean
lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1)
```

- `square_weight` · line 46 · unverified · axioms unavailable

```lean
lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient
```

- `reps_finite` · line 51 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `fastPhi_eq` · line 93 · unverified · axioms unavailable

```lean
lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient
```

- `W_eq` · line 118 · unverified · axioms unavailable

```lean
lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient
```

- `hit_shift` · line 121 · unverified · axioms unavailable

```lean
lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n
```

- `hit_tri` · line 126 · unverified · axioms unavailable

```lean
lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i
```

- `triangles_sound` · line 142 · unverified · axioms unavailable

```lean
lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n
```

- `shifts_sound` · line 154 · unverified · axioms unavailable

```lean
lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n
```

- `layer_sound` · line 166 · unverified · axioms unavailable

```lean
lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x
```

- `multi_succ` · line 174 · unverified · axioms unavailable

```lean
lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4)))
```

- `multi_sound` · line 179 · unverified · axioms unavailable

```lean
lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n)
```

- `valid_mem` · line 234 · unverified · axioms unavailable

```lean
lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n
```

- `bits_sound` · line 243 · unverified · axioms unavailable

```lean
lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l
```

- `table_check` · line 254 · unverified · axioms unavailable

```lean
lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true
```

- `table_sound` · line 257 · unverified · axioms unavailable

```lean
lemma table_sound {n : ℕ} (hn : 1 < n) (h : failx.testBit n = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `range_from_bits` · line 277 · unverified · axioms unavailable

```lean
lemma range_from_bits {b M : ℕ} (hc : ((b ||| failx) &&& mask M) = mask M)
    (hb : ∀ j, b.testBit j = true → 1 < a j)
    (n : ℕ) (hn : 1 < n) (hM : n < M) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `checked` · line 292 · unverified · axioms unavailable

```lean
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001
```

- `finite_range` · line 296 · unverified · axioms unavailable

```lean
theorem finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `reduce_to_tail` · line 301 · unverified · axioms unavailable

```lean
theorem reduce_to_tail (h : ∀ n : ℕ, 18000000 < n → 1 < a n) :
    ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `conic` · line 315 · unverified · axioms unavailable

```lean
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1
```

- `local_prime` · line 349 · unverified · axioms unavailable

```lean
lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p
```

- `solve_mod` · line 398 · unverified · axioms unavailable

```lean
lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p]
```

- `lift_linear` · line 407 · unverified · axioms unavailable

```lean
lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p]
```

- `add_vanish` · line 421 · unverified · axioms unavailable

```lean
lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p]
```

- `coprime_congr` · line 426 · unverified · axioms unavailable

```lean
lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m
```

- `local_lift` · line 429 · unverified · axioms unavailable

```lean
lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p)
```

- `form_congr` · line 457 · unverified · axioms unavailable

```lean
lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m]
```

- `local_all` · line 462 · unverified · axioms unavailable

```lean
lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m
```

- `first_prime` · line 487 · unverified · axioms unavailable

```lean
lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d
```

- `second_prime` · line 497 · unverified · axioms unavailable

```lean
lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d]
```

- `triangular_shift` · line 525 · unverified · axioms unavailable

```lean
lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m]
```

- `collision` · line 542 · unverified · axioms unavailable

```lean
lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d)
```

- `prime_weight` · line 549 · unverified · axioms unavailable

```lean
lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b
```

- `two_in_progression` · line 553 · unverified · axioms unavailable

```lean
theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N
```

- `floor_aux` · line 589 · unverified · axioms unavailable

```lean
lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1)
```

- `tri_succ` · line 602 · unverified · axioms unavailable

```lean
lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1
```

- `fourth_gap` · line 605 · unverified · axioms unavailable

```lean
lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3
```

- `greedy` · line 617 · unverified · axioms unavailable

```lean
lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n
```

- `short_interval` · line 632 · unverified · axioms unavailable

```lean
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N
```

- `xs_card` · line 668 · unverified · axioms unavailable

```lean
lemma xs_card (t : ℕ) : #(xs t) = t
```

- `ys_card` · line 669 · unverified · axioms unavailable

```lean
lemma ys_card (t : ℕ) : #(ys t) = t^2
```

- `box_card` · line 670 · unverified · axioms unavailable

```lean
lemma box_card (t : ℕ) : #(box t) = t^5
```

- `box_mem` · line 672 · unverified · axioms unavailable

```lean
lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2
```

- `weight_le` · line 676 · unverified · axioms unavailable

```lean
lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4
```

- `box_value` · line 683 · unverified · axioms unavailable

```lean
lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4
```

- `diag_bound` · line 697 · unverified · axioms unavailable

```lean
lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6
```

- `tri_diff` · line 724 · unverified · axioms unavailable

```lean
lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b
```

- `tri_divisor` · line 728 · unverified · axioms unavailable

```lean
lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors
```

- `tri_unique` · line 742 · unverified · axioms unavailable

```lean
lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v
```

- `off_bound` · line 751 · unverified · axioms unavailable

```lean
lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6
```

- `hits_bound` · line 777 · unverified · axioms unavailable

```lean
lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6)
```

- `collision_cs` · line 785 · unverified · axioms unavailable

```lean
lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t)
```

- `few_small` · line 805 · unverified · axioms unavailable

```lean
lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4)
```

- `abundance` · line 829 · unverified · axioms unavailable

```lean
theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k)
```

- `prime_power_bound` · line 849 · unverified · axioms unavailable

```lean
lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e
```

- `divisor_power` · line 869 · unverified · axioms unavailable

```lean
lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n
```

- `abundance_power` · line 889 · unverified · axioms unavailable

```lean
theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j
```

### [`Kit.lean`](lean/unverified/Kit.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `RI_eq_zero` · line 44 · unverified · axioms unavailable

```lean
theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0
```

- `integral_b_div_sq_add_sq` · line 50 · unverified · axioms unavailable

```lean
theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b)
```

- `inv_sub_inv_horiz` · line 65 · unverified · axioms unavailable

```lean
theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ)
```

- `inv_sub_inv_vert` · line 81 · unverified · axioms unavailable

```lean
theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ)
```

- `ii_inv_horiz` · line 98 · unverified · axioms unavailable

```lean
theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1
```

- `ii_inv_vert` · line 104 · unverified · axioms unavailable

```lean
theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1
```

- `RI_inv_sym` · line 110 · unverified · axioms unavailable

```lean
theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I
```

- `RIable_of_contOn` · line 144 · unverified · axioms unavailable

```lean
theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1
```

- `RI_add` · line 155 · unverified · axioms unavailable

```lean
theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1
```

- `RI_sub` · line 163 · unverified · axioms unavailable

```lean
theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1
```

- `RI_const_mul` · line 171 · unverified · axioms unavailable

```lean
theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1
```

- `RI_congr` · line 177 · unverified · axioms unavailable

```lean
theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1
```

- `RI_split` · line 187 · unverified · axioms unavailable

```lean
theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1
```

- `RI_inv` · line 198 · unverified · axioms unavailable

```lean
theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I
```

- `RI_pole` · line 210 · unverified · axioms unavailable

```lean
theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0
```

- `norm_integrand_le` · line 253 · unverified · axioms unavailable

```lean
theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1)
```

- `aesm_integrand` · line 259 · unverified · axioms unavailable

```lean
theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ
```

- `integrableOn_integrand` · line 264 · unverified · axioms unavailable

```lean
theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c)
```

- `tail_eq` · line 273 · unverified · axioms unavailable

```lean
theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
```

- `tail_bound` · line 283 · unverified · axioms unavailable

```lean
theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re)
```

- `head_bound` · line 298 · unverified · axioms unavailable

```lean
theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re))
```

- `rpow_neg_mul_exp` · line 319 · unverified · axioms unavailable

```lean
theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1
```

- `tail_bound_exp` · line 325 · unverified · axioms unavailable

```lean
theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re
```

- `head_bound_exp` · line 334 · unverified · axioms unavailable

```lean
theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re)
```

- `GX_differentiable` · line 343 · unverified · axioms unavailable

```lean
theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X)
```

- `KN_zero` · line 388 · unverified · axioms unavailable

```lean
theorem KN_zero (L R : ℝ) : KN L R 0 = 1
```

- `KN_differentiable` · line 390 · unverified · axioms unavailable

```lean
theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R)
```

- `norm_PK` · line 393 · unverified · axioms unavailable

```lean
theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖
```

- `pt_gen` · line 400 · unverified · axioms unavailable

```lean
theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e
```

- `q_top` · line 408 · unverified · axioms unavailable

```lean
theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R
```

- `q_box` · line 430 · unverified · axioms unavailable

```lean
theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5
```

- `abs_mul_exp_le` · line 445 · unverified · axioms unavailable

```lean
theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L
```

- `ii_h` · line 456 · unverified · axioms unavailable

```lean
theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q
```

- `ii_v` · line 461 · unverified · axioms unavailable

```lean
theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q
```

- `memh` · line 466 · unverified · axioms unavailable

```lean
theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0}
```

- `memv` · line 471 · unverified · axioms unavailable

```lean
theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0}
```

- `uIcc_sub` · line 476 · unverified · axioms unavailable

```lean
theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]]
```

- `nb` · line 480 · unverified · axioms unavailable

```lean
theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a)
```

- `norm9` · line 486 · unverified · axioms unavailable

```lean
theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖
```

- `newman_core` · line 505 · unverified · axioms unavailable

```lean
theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X))
```

- `newman` · line 756 · unverified · axioms unavailable

```lean
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0))
```

- `newman_real` · line 785 · unverified · axioms unavailable

```lean
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re)
```

- `taub` · line 805 · unverified · axioms unavailable

```lean
theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c)
```

- `psiAP_nonneg` · line 965 · unverified · axioms unavailable

```lean
theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x
```

- `psiAP_mono` · line 968 · unverified · axioms unavailable

```lean
theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b)
```

- `Icc_one_eq_Ioc_zero` · line 974 · unverified · axioms unavailable

```lean
theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n
```

- `psiAP_le` · line 977 · unverified · axioms unavailable

```lean
theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x
```

- `psiAP_measurable` · line 982 · unverified · axioms unavailable

```lean
theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b)
```

- `psiAP_div_bound` · line 986 · unverified · axioms unavailable

```lean
theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4
```

- `A_bound` · line 992 · unverified · axioms unavailable

```lean
theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹
```

- `A_measurable` · line 999 · unverified · axioms unavailable

```lean
theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹)
```

- `Uq_open` · line 1010 · unverified · axioms unavailable

```lean
theorem Uq_open : IsOpen (Uq q)
```

- `LFunctionTrivChar₁_ne_zero` · line 1018 · unverified · axioms unavailable

```lean
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0
```

- `mem_Uq` · line 1024 · unverified · axioms unavailable

```lean
theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q
```

- `aux_differentiableAt` · line 1036 · unverified · axioms unavailable

```lean
theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s
```

- `Gq_differentiableOn` · line 1050 · unverified · axioms unavailable

```lean
theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q)
```

- `Gq_eq` · line 1061 · unverified · axioms unavailable

```lean
theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z
```

- `tendsto_psiAP` · line 1117 · unverified · axioms unavailable

```lean
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹)
```

- `psiAP_one` · line 1132 · unverified · axioms unavailable

```lean
theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x
```

- `tendsto_psi_div` · line 1138 · unverified · axioms unavailable

```lean
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1)
```

- `tendsto_theta_div` · line 1143 · unverified · axioms unavailable

```lean
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1)
```

- `tendsto_primeCounting_div` · line 1164 · unverified · axioms unavailable

```lean
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1)
```

- `primeCounting_isEquivalent` · line 1191 · unverified · axioms unavailable

```lean
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x)
```

- `tendsto_primeCounting_nat` · line 1196 · unverified · axioms unavailable

```lean
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1)
```

### [`LocalProof.lean`](lean/unverified/LocalProof.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `tri_twice` · line 37 · unverified · axioms unavailable

```lean
lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1)
```

- `square_weight` · line 46 · unverified · axioms unavailable

```lean
lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient
```

- `reps_finite` · line 51 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `conic` · line 69 · unverified · axioms unavailable

```lean
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1
```

- `local_prime` · line 103 · unverified · axioms unavailable

```lean
lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p
```

- `solve_mod` · line 152 · unverified · axioms unavailable

```lean
lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p]
```

- `lift_linear` · line 161 · unverified · axioms unavailable

```lean
lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p]
```

- `add_vanish` · line 175 · unverified · axioms unavailable

```lean
lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p]
```

- `coprime_congr` · line 180 · unverified · axioms unavailable

```lean
lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m
```

- `local_lift` · line 183 · unverified · axioms unavailable

```lean
lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p)
```

- `form_congr` · line 211 · unverified · axioms unavailable

```lean
lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m]
```

- `local_all` · line 216 · unverified · axioms unavailable

```lean
lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m
```

- `first_prime` · line 241 · unverified · axioms unavailable

```lean
lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d
```

- `second_prime` · line 251 · unverified · axioms unavailable

```lean
lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d]
```

- `triangular_shift` · line 279 · unverified · axioms unavailable

```lean
lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m]
```

- `collision` · line 296 · unverified · axioms unavailable

```lean
lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d)
```

- `prime_weight` · line 303 · unverified · axioms unavailable

```lean
lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b
```

- `two_in_progression` · line 307 · unverified · axioms unavailable

```lean
theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N
```

- `floor_aux` · line 343 · unverified · axioms unavailable

```lean
lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1)
```

- `tri_succ` · line 356 · unverified · axioms unavailable

```lean
lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1
```

- `fourth_gap` · line 359 · unverified · axioms unavailable

```lean
lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3
```

- `greedy` · line 371 · unverified · axioms unavailable

```lean
lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n
```

- `short_interval` · line 386 · unverified · axioms unavailable

```lean
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N
```

- `xs_card` · line 422 · unverified · axioms unavailable

```lean
lemma xs_card (t : ℕ) : #(xs t) = t
```

- `ys_card` · line 423 · unverified · axioms unavailable

```lean
lemma ys_card (t : ℕ) : #(ys t) = t^2
```

- `box_card` · line 424 · unverified · axioms unavailable

```lean
lemma box_card (t : ℕ) : #(box t) = t^5
```

- `box_mem` · line 426 · unverified · axioms unavailable

```lean
lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2
```

- `weight_le` · line 430 · unverified · axioms unavailable

```lean
lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4
```

- `box_value` · line 437 · unverified · axioms unavailable

```lean
lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4
```

- `diag_bound` · line 451 · unverified · axioms unavailable

```lean
lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6
```

- `tri_diff` · line 478 · unverified · axioms unavailable

```lean
lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b
```

- `tri_divisor` · line 482 · unverified · axioms unavailable

```lean
lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors
```

- `tri_unique` · line 496 · unverified · axioms unavailable

```lean
lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v
```

- `off_bound` · line 505 · unverified · axioms unavailable

```lean
lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6
```

- `hits_bound` · line 531 · unverified · axioms unavailable

```lean
lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6)
```

- `collision_cs` · line 539 · unverified · axioms unavailable

```lean
lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t)
```

- `few_small` · line 559 · unverified · axioms unavailable

```lean
lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4)
```

- `abundance` · line 583 · unverified · axioms unavailable

```lean
theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k)
```

- `prime_power_bound` · line 603 · unverified · axioms unavailable

```lean
lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e
```

- `divisor_power` · line 623 · unverified · axioms unavailable

```lean
lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n
```

- `abundance_power` · line 643 · unverified · axioms unavailable

```lean
theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j
```

- `block_mem` · line 673 · unverified · axioms unavailable

```lean
lemma block_mem {L g r s u : ℕ} (hg : 0 < g) (hs : 0 < s) (hr : 0 < r)
    (hu : 0 < u) (hle : s ≤ r) (ha : g*r ≤ L) (hd : r*u ≤ L) :
    (g*r,s*u,g*s,r*u) ∈ models L
```

- `parametrize` · line 682 · unverified · axioms unavailable

```lean
lemma parametrize {L a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ L) (hb' : b ≤ L) (hc' : c ≤ L) (hd' : d ≤ L) (he : a*b = c*d) :
    (a,b,c,d) ∈ allModels L
```

- `model_card` · line 708 · unverified · axioms unavailable

```lean
lemma model_card (L : ℕ) : (#(models L) : ℝ) ≤ (L:ℝ)^2 * harmonic L
```

- `all_card` · line 723 · unverified · axioms unavailable

```lean
lemma all_card (L : ℕ) : (#(allModels L) : ℝ) ≤ 2*(L:ℝ)^2 * harmonic L
```

- `pair_mem` · line 737 · unverified · axioms unavailable

```lean
lemma pair_mem {m y z : ℕ} :
    (y,z) ∈ P m ↔ (y ≤ m ∧ y.Prime) ∧ 1 ≤ z ∧ z ≤ m
```

- `pair_twice` · line 741 · unverified · axioms unavailable

```lean
lemma pair_twice {m y z : ℕ} (h : (y,z) ∈ P m) :
    2*Q (y,z)+2*y = 2*y^2 + z^2+z
```

- `positive_facts` · line 748 · unverified · axioms unavailable

```lean
lemma positive_facts {m y z p q : ℕ} (h : ((y,z),(p,q)) ∈ positive m) :
    z < q ∧ (q-z)*(q+z+1) = 2*(y-p)*(y+p-1)
```

- `positive_card` · line 768 · unverified · axioms unavailable

```lean
lemma positive_card (m : ℕ) : #(positive m) ≤ #(allModels (2*m))
```

- `collision_card` · line 786 · unverified · axioms unavailable

```lean
lemma collision_card (m : ℕ) : #(E m) ≤ m^2 + 2*#(allModels (2*m))
```

- `slice_bound` · line 816 · unverified · axioms unavailable

```lean
lemma slice_bound (x m : ℕ) (S : Finset ℕ) :
    #{p ∈ P m | value (x,p) ∈ S}^2 ≤ #S*#(E m)
```

- `whole_bound` · line 836 · unverified · axioms unavailable

```lean
lemma whole_bound (t m : ℕ) (S : Finset ℕ) :
    #{u ∈ xs t ×ˢ P m | value u ∈ S}^2 ≤ t^2*#S*#(E m)
```

- `common_lower` · line 849 · unverified · axioms unavailable

```lean
lemma common_lower {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    t*t^2*(t^2).primeCounting ≤
       2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k}
```

- `estimate_nat` · line 872 · unverified · axioms unavailable

```lean
lemma estimate_nat {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    (t^2)^2 * (t^2).primeCounting^2 ≤
      4*#(abundant t k)*((t^2)^2 + 2*#(allModels (2*t^2)))
```

- `log_abundance` · line 886 · unverified · axioms unavailable

```lean
theorem log_abundance {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    ((t^2).primeCounting : ℝ)^2 ≤
      4*(#(abundant t k):ℝ)*(17+16*Real.log (2*t^2))
```

### [`Ninth.lean`](lean/unverified/Ninth.lean)

**unverified (not standalone, imports `Eighth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Eighth'

- `delta_formula` · line 14 · unverified · axioms unavailable

```lean
lemma delta_formula (x : ℕ) : delta x = 4*x^3+6*x^2+4*x+1
```

- `delta_pos` · line 18 · unverified · axioms unavailable

```lean
lemma delta_pos (x : ℕ) : 0 < delta x
```

- `delta_lower` · line 20 · unverified · axioms unavailable

```lean
lemma delta_lower (x : ℕ) : x^3 ≤ delta x
```

- `delta_mono` · line 22 · unverified · axioms unavailable

```lean
lemma delta_mono : Monotone delta
```

- `slab_size` · line 27 · unverified · axioms unavailable

```lean
lemma slab_size (x : ℕ) : #(slab x) = delta x
```

- `part_norm` · line 29 · unverified · axioms unavailable

```lean
lemma part_norm (x : ℕ) (k : ZMod N) : ‖part x k‖ ≤ 1
```

- `smooth_norm` · line 34 · unverified · axioms unavailable

```lean
lemma smooth_norm (t : ℕ) (k : ZMod N) : ‖smooth t k‖ ≤ t
```

- `smooth_error` · line 37 · unverified · axioms unavailable

```lean
lemma smooth_error {t : ℕ} (k : ZMod N) {R : ℝ} (ht : 0 < t)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) : ‖quartic t k - smooth t k‖ ≤ 32*R
```

- `disjoint_slabs` · line 67 · unverified · axioms unavailable

```lean
lemma disjoint_slabs {x y i : ℕ} (hx : i ∈ slab x) (hy : i ∈ slab y) : x = y
```

- `slab_N` · line 76 · unverified · axioms unavailable

```lean
lemma slab_N {t x : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t) :
    ∀ i ∈ slab x, i < N
```

- `part_disjoint` · line 83 · unverified · axioms unavailable

```lean
lemma part_disjoint {t x y : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t)
    (hy : y ∈ xs t) (he : y ≠ x) :
    ∑ k : ZMod N, part x k * conj (part y k) = 0
```

- `smooth_inner` · line 97 · unverified · axioms unavailable

```lean
lemma smooth_inner {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖smooth t k‖^2 = ∑ x ∈ xs t, ∑ k : ZMod N, ‖part x k‖^2
```

- `smooth_energy` · line 107 · unverified · axioms unavailable

```lean
lemma smooth_energy {t : ℕ} (hN : 18*t^4 < N) (ht : 0 < t) :
    (t:ℝ)^2*∑ k : ZMod N, ‖smooth t k‖^2 ≤ N
```

- `endpoints` · line 124 · unverified · axioms unavailable

```lean
lemma endpoints (k : ZMod N) (x : ℕ) : part x k*(phase k 1-1) =
    (phase k ((x+1)^4)-phase k (x^4))/(delta x:ℂ)
```

- `variation` · line 132 · unverified · axioms unavailable

```lean
lemma variation {t u : ℕ} (hu : t ≤ u) (k : ZMod N) :
    ‖(∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ)‖ ≤
      2/(delta t:ℝ) - 1/(delta u:ℝ)
```

- `smooth_derivative` · line 159 · unverified · axioms unavailable

```lean
lemma smooth_derivative (t : ℕ) (k : ZMod N) :
    (t:ℝ)^3*‖smooth t k*(phase k 1-1)‖ ≤ 2
```

- `shift_est` · line 173 · unverified · axioms unavailable

```lean
lemma shift_est {s : ℕ} (hs : s < N) (t : ℕ) :
    (t:ℝ)^6*∑ k : ZMod N, ‖smooth t k*(phase k s-1)‖^2 ≤ 4*N*s
```

- `small_kernel` · line 193 · unverified · axioms unavailable

```lean
lemma small_kernel {t L w : ℕ} (hw : L*w < N) :
    (t:ℝ)^6 * ∑ b : ZMod N, ‖smooth t b*kernel w L b‖^2 ≤ 4*N*(L:ℝ)^2*(L*w:ℝ)
```

- `centre_kernel` · line 213 · unverified · axioms unavailable

```lean
lemma centre_kernel (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {w : ℕ}
    (hw : q ∣ w) (L : ℕ) : kernel w L (centre N a+b) = kernel w L b
```

### [`Prep.lean`](lean/unverified/Prep.lean)

**unverified (not standalone, imports `LocalProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalProof'

- `fastPhi_eq` · line 33 · unverified · axioms unavailable

```lean
lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient
```

- `W_eq` · line 58 · unverified · axioms unavailable

```lean
lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient
```

- `hit_shift` · line 61 · unverified · axioms unavailable

```lean
lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n
```

- `hit_tri` · line 66 · unverified · axioms unavailable

```lean
lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i
```

- `triangles_sound` · line 82 · unverified · axioms unavailable

```lean
lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n
```

- `shifts_sound` · line 94 · unverified · axioms unavailable

```lean
lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n
```

- `layer_sound` · line 106 · unverified · axioms unavailable

```lean
lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x
```

- `multi_succ` · line 114 · unverified · axioms unavailable

```lean
lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4)))
```

- `multi_sound` · line 119 · unverified · axioms unavailable

```lean
lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n)
```

- `valid_mem` · line 174 · unverified · axioms unavailable

```lean
lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n
```

- `bits_sound` · line 183 · unverified · axioms unavailable

```lean
lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l
```

- `table_check` · line 194 · unverified · axioms unavailable

```lean
lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true
```

### [`Second.lean`](lean/unverified/Second.lean)

**unverified (not standalone, imports `LocalProof.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'LocalProof'

- `sq_fibre` · line 10 · unverified · axioms unavailable

```lean
lemma sq_fibre {s : Finset (ZMod p)} (h : ∀ u ∈ s, ∀ v ∈ s, u^2 = v^2) :
    #s ≤ 2
```

- `lines_count` · line 17 · unverified · axioms unavailable

```lean
lemma lines_count {a b : ZMod p} (ha : a ≠ 0) (h2 : (2:ZMod p) ≠ 0) :
    p-3 ≤ #(lines a b)
```

- `conic_count` · line 45 · unverified · axioms unavailable

```lean
lemma conic_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-3 ≤ #(conicPts c)
```

- `good_count` · line 66 · unverified · axioms unavailable

```lean
lemma good_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-7 ≤ #(goodPts c)
```

- `goodX_count` · line 93 · unverified · axioms unavailable

```lean
lemma goodX_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) : p-4 ≤ #(goodX p n)
```

- `loc_mem` · line 119 · unverified · axioms unavailable

```lean
lemma loc_mem {n m x b z : ℕ} : (x,b,z) ∈ loc n m ↔
    (x < m ∧ b < m ∧ z < m) ∧ OK n m (x,b,z)
```

- `to_loc` · line 123 · unverified · axioms unavailable

```lean
lemma to_loc {n : ℕ} (x t u : ZMod p) (h : (t,u) ∈ goodPts (C n x))
    (h2 : (2:ZMod p) ≠ 0) :
    (x.val,((t-1)/2).val,((u-1)/2).val) ∈ loc n p
```

- `prime_count` · line 154 · unverified · axioms unavailable

```lean
lemma prime_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0) :
    (p-4)*(p-7) ≤ #(loc n p)
```

- `ok_congr` · line 173 · unverified · axioms unavailable

```lean
lemma ok_congr {n m x b z x' b' z' : ℕ} (h : OK n m (x,b,z))
    (hx : x' ≡ x [MOD m]) (hb : b' ≡ b [MOD m]) (hz : z' ≡ z [MOD m]) :
    OK n m (x',b',z')
```

- `red_mem` · line 181 · unverified · axioms unavailable

```lean
lemma red_mem {m n x b z : ℕ} (hm : 0 < m) (h : OK n m (x,b,z)) :
    red m (x,b,z) ∈ loc n m
```

- `count_pos` · line 186 · unverified · axioms unavailable

```lean
lemma count_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 1 ≤ #(loc n m)
```

- `extend` · line 190 · unverified · axioms unavailable

```lean
lemma extend {n m p x b z : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : OK n m (x,b,z)) :
    ∃ u v : ℕ, (if p = 2 then u else v) = 0 ∧
      OK n (m*p) (x,b+m*u,z+m*v)
```

- `digit` · line 225 · unverified · axioms unavailable

```lean
lemma digit {x m p i : ℕ} (hx : x < m) (hi : i < p) :
    (x+m*i)%(m*p)/m = i
```

- `residue` · line 234 · unverified · axioms unavailable

```lean
lemma residue {x m : ℕ} (p i j : ℕ) (hx : x < m) :
    ((x+m*i+m*j)%(m*p))%m = x
```

- `lift_count` · line 239 · unverified · axioms unavailable

```lean
lemma lift_count {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hm' : 0 < m) :
    #(loc n m)*p^2 ≤ #(loc n (m*p))
```

- `red_crt` · line 263 · unverified · axioms unavailable

```lean
lemma red_crt {a b x y : ℕ} (h : a.Coprime b) (hx : x < a) (hy : y < b) :
    ∃ k, k ≡ x [MOD a] ∧ k ≡ y [MOD b] ∧
      k%(a*b)%a = x ∧ k%(a*b)%b = y
```

- `crt_count` · line 273 · unverified · axioms unavailable

```lean
lemma crt_count {a b n : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    #(loc n a)*#(loc n b) ≤ #(loc n (a*b))
```

- `power_linear` · line 290 · unverified · axioms unavailable

```lean
lemma power_linear (a r : ℕ) : a^r*(a+(r+1)) ≤ (a+1)^(r+1)
```

- `small_power` · line 301 · unverified · axioms unavailable

```lean
lemma small_power (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 10) :
    p^2*(p-1)^48 ≤ p^48
```

- `large_power` · line 305 · unverified · axioms unavailable

```lean
lemma large_power (p : ℕ) (hp : 10 < p) :
    p*(p-1)^24 ≤ (p-7)*p^24
```

- `prime_density` · line 319 · unverified · axioms unavailable

```lean
lemma prime_density (p n : ℕ) (hp : p.Prime) :
    p^2*p.totient^48 ≤ #(loc n p)*p^48
```

- `prime_power_density` · line 339 · unverified · axioms unavailable

```lean
lemma prime_power_density (p n j : ℕ) (hp : p.Prime) :
    (p^(j+1))^2*(p^(j+1)).totient^48 ≤ #(loc n (p^(j+1)))*(p^(j+1))^48
```

- `uniform_density` · line 358 · unverified · axioms unavailable

```lean
theorem uniform_density (m n : ℕ) (hm : 0 < m) :
    m^2*m.totient^48 ≤ #(loc n m)*m^48
```

### [`Seventh.lean`](lean/unverified/Seventh.lean)

**unverified (not standalone, imports `Sixth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sixth'

- `translate` · line 8 · unverified · axioms unavailable

```lean
lemma translate (f : ℕ → ℂ) (d n : ℕ) :
    (∑ j ∈ range n, f (d+j)) + ∑ j ∈ range d, f j =
    (∑ j ∈ range d, f (n+j)) + ∑ j ∈ range n, f j
```

- `period_sum` · line 13 · unverified · axioms unavailable

```lean
lemma period_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range n, f (d+j) = ∑ j ∈ range n, f j
```

- `repeat_sum` · line 19 · unverified · axioms unavailable

```lean
lemma repeat_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range (d*n), f j = (d:ℂ)*∑ j ∈ range n, f j
```

- `is_periodic` · line 31 · unverified · axioms unavailable

```lean
lemma is_periodic (a : ZMod q) {x y : ℕ} (h : x ≡ y [MOD q]) :
    phase a x = phase a y
```

- `four_period` · line 34 · unverified · axioms unavailable

```lean
lemma four_period (a : ZMod q) (j : ℕ) : phase a ((q+j)^4) = phase a (j^4)
```

- `tri_add` · line 37 · unverified · axioms unavailable

```lean
lemma tri_add (i j : ℕ) : tri (i+j) = tri i+tri j+i*j
```

- `tri_period` · line 40 · unverified · axioms unavailable

```lean
lemma tri_period (a : ZMod q) (j : ℕ) : phase a (tri (2*q+j)) = phase a (tri j)
```

- `phase_one` · line 47 · unverified · axioms unavailable

```lean
lemma phase_one {a : ZMod q} (ha : IsUnit a) (h : ℕ) :
    phase a h = 1 ↔ q ∣ h
```

- `triangular_corr` · line 53 · unverified · axioms unavailable

```lean
lemma triangular_corr (a : ZMod q) (h : ℕ) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) =
    phase a (tri h) * ∑ z ∈ range (2*q), phase a h ^ z
```

- `triangular_zero` · line 63 · unverified · axioms unavailable

```lean
lemma triangular_zero {a : ZMod q} (ha : IsUnit a) (h : ℕ) (hh : ¬q ∣ h) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) = 0
```

- `triangular_energy` · line 71 · unverified · axioms unavailable

```lean
lemma triangular_energy (a : ZMod q) :
    ((‖∑ j ∈ range (2*q), phase a (tri j)‖^2:ℝ):ℂ) =
    ∑ h ∈ range (2*q), ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z))
```

- `triangular_bound` · line 80 · unverified · axioms unavailable

```lean
lemma triangular_bound {a : ZMod q} (ha : IsUnit a) :
    q*‖G2 a‖^2 ≤ 1
```

- `avg_bound` · line 108 · unverified · axioms unavailable

```lean
lemma avg_bound {n : ℕ} {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖average n f‖ ≤ 1
```

- `quartic_period` · line 116 · unverified · axioms unavailable

```lean
lemma quartic_period (a : ZMod q) {t : ℕ} (hd : q ∣ t) :
    quartic t a = (t:ℂ)*G4 a
```

- `large_multiple` · line 130 · unverified · axioms unavailable

```lean
lemma large_multiple {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H) (hhq : 24*H^7 < q) :
    ∃ t, 64*H^4 ≤ t ∧ q ∣ t ∧ ¬ Near a t H
```

- `small_denominator` · line 151 · unverified · axioms unavailable

```lean
lemma small_denominator {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
    (hhq : 24*H^7 < q) : (H:ℝ)*‖G4 a‖^8 ≤ 1024
```

- `complete_fourth` · line 162 · unverified · axioms unavailable

```lean
theorem complete_fourth {a : ZMod q} (ha : IsUnit a) :
    (q:ℝ)*‖G4 a‖^56 ≤ scale
```

### [`Sixth.lean`](lean/unverified/Sixth.lean)

**unverified (not standalone, imports `Brun.lean`, `Fifth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Fifth'

- `grid_bound` · line 15 · unverified · axioms unavailable

```lean
lemma grid_bound (q : ℕ) : #(q.divisorsAntidiagonal.biUnion grid) ≤ 6*q*#q.divisors
```

- `pair_bound` · line 42 · unverified · axioms unavailable

```lean
lemma pair_bound (q : ℕ) (hq : 0 < q) : #(pairs q) ≤ 6*q*#q.divisors
```

- `totient_lower` · line 72 · unverified · axioms unavailable

```lean
lemma totient_lower (q : ℕ) (hq : 0 < q) : q ≤ #q.divisors*q.totient
```

- `pg_bound` · line 83 · unverified · axioms unavailable

```lean
lemma pg_bound {t q : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) (a : ℕ) :
    (q:ℝ)*#(pg t q a)*Real.log t ≤ 170*(t:ℝ)^2*#q.divisors
```

- `coll_residue` · line 111 · unverified · axioms unavailable

```lean
lemma coll_residue {q t p r : ℕ} (hq : 0 < q) (h : (p,r) ∈ pcoll t q) :
    (p%q,r%q) ∈ pairs q
```

- `pcoll_bound` · line 128 · unverified · axioms unavailable

```lean
lemma pcoll_bound {q t : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) :
    (q:ℝ)*#(pcoll t q)*(Real.log t)^2 ≤ 173400*(t:ℝ)^4*(#q.divisors:ℝ)^3
```

- `centre_phase` · line 162 · unverified · axioms unavailable

```lean
lemma centre_phase (hd : q ∣ N) (a : ZMod q) (j : ℕ) :
    phase (centre N a) j = phase a j
```

- `phase_freq` · line 173 · unverified · axioms unavailable

```lean
lemma phase_freq (k l : ZMod N) (j : ℕ) :
    phase (k+l) j = phase k j * phase l j
```

- `phase_reduced` · line 177 · unverified · axioms unavailable

```lean
lemma phase_reduced (k : ZMod N) (x : ℕ) : phase k (x%N) = phase k x
```

- `ortho_mod` · line 180 · unverified · axioms unavailable

```lean
lemma ortho_mod (x y : ℕ) :
    ∑ k : ZMod q, phase k x * conj (phase k y) = if x ≡ y [MOD q] then (q:ℂ) else 0
```

- `binary_split` · line 191 · unverified · axioms unavailable

```lean
lemma binary_split (t : ℕ) (k : ZMod N) : binary t k = primeSum t k * triSum t k
```

- `prime_pair` · line 194 · unverified · axioms unavailable

```lean
lemma prime_pair (hd : q ∣ N) (b : ZMod N) (x y : ℕ) :
    ‖∑ a : ZMod q, phase (centre N a + b) x * conj (phase (centre N a + b) y)‖ =
    if x ≡ y [MOD q] then (q:ℝ) else 0
```

- `prime_average` · line 206 · unverified · axioms unavailable

```lean
lemma prime_average (hd : q ∣ N) (b : ZMod N) (t : ℕ) :
    ∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2 ≤ (q:ℝ)*#(pcoll t q)
```

- `primes_on_arcs` · line 225 · unverified · axioms unavailable

```lean
theorem primes_on_arcs (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2)*(Real.log t)^2 ≤
      173400*(t:ℝ)^4*(#q.divisors:ℝ)^3
```

### [`Tenth.lean`](lean/unverified/Tenth.lean)

**unverified (not standalone, imports `Ninth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ninth'

- `div_exists` · line 8 · unverified · axioms unavailable

```lean
lemma div_exists (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ q : ℕ, 0 < j → (#q.divisors:ℝ)^j ≤ c*q
```

- `rc_nonneg` · line 17 · unverified · axioms unavailable

```lean
lemma rc_nonneg (j : ℕ) : 0 ≤ rc j
```

- `C_nonneg` · line 18 · unverified · axioms unavailable

```lean
lemma C_nonneg : 0 ≤ C
```

- `root_pos` · line 20 · unverified · axioms unavailable

```lean
lemma root_pos (q : ℕ) (hq : 0 < q) : 0 < root q
```

- `den_pos` · line 21 · unverified · axioms unavailable

```lean
lemma den_pos (q : ℕ) (hq : 0 < q) : 0 < den q
```

- `root_pow` · line 23 · unverified · axioms unavailable

```lean
lemma root_pow (q : ℕ) : (root q)^56 = q
```

- `div_cast` · line 27 · unverified · axioms unavailable

```lean
lemma div_cast (q j : ℕ) (hj : 0 < j) : (#q.divisors:ℝ)^j ≤ rc j*q
```

- `absorb` · line 30 · unverified · axioms unavailable

```lean
lemma absorb {x D : ℝ} (hx : 0 ≤ x) (_hD : 0 ≤ D)
    (hd : D^168 ≤ rc 168*q) (hh : q*x^56 ≤ scale) :
    root q*D^3*x^2 ≤ C
```

- `complete` · line 49 · unverified · axioms unavailable

```lean
lemma complete {a : ZMod q} (ha : IsUnit a) :
    den q * (#q.divisors:ℝ)^3 * (‖G4 a‖^2*‖G2 a‖^2) ≤ C
```

- `units_mem` · line 64 · unverified · axioms unavailable

```lean
lemma units_mem {a : ZMod q} : a ∈ units q ↔ IsUnit a
```

- `local_bound` · line 71 · unverified · axioms unavailable

```lean
theorem local_bound (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖localTerm t a b‖^2 ≤
      173400*C*(t:ℝ)^4
```

- `combine_error` · line 98 · unverified · axioms unavailable

```lean
lemma combine_error {u v r s : ℂ} {A B X Y : ℝ} (ha : ‖u-r‖ ≤ A)
    (hb : ‖v-s‖ ≤ B) (hx : ‖r‖ ≤ X) (hy : ‖v‖ ≤ Y) :
    ‖u*v-r*s‖ ≤ A*Y+X*B
```

- `model_error` · line 110 · unverified · axioms unavailable

```lean
lemma model_error {t : ℕ} (w L : ℕ) (hd : q ∣ N) (a : ZMod q) (b : ZMod N)
    (hqt : q ≤ t) {R : ℝ} (hr : 1 ≤ R) (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖coeff t w L (centre N a+b)-model t w L a b‖ ≤ 600*q*R*(t:ℝ)^4*L
```

- `fluctuation_nn` · line 157 · unverified · axioms unavailable

```lean
lemma fluctuation_nn (t w L q : ℕ) (b : ZMod N) : 0 ≤ fluctuation t w L q b
```

- `fluctuation_le` · line 161 · unverified · axioms unavailable

```lean
lemma fluctuation_le (hd : q ∣ N) (t w L : ℕ) (b : ZMod N) (a : ZMod q) :
    ‖model t w L a b‖^2 ≤ ‖localTerm t a b‖^2*(t:ℝ)^4*fluctuation t w L q b
```

- `fluctuation_energy` · line 176 · unverified · axioms unavailable

```lean
lemma fluctuation_energy {t w L : ℕ} (hN : 18*t^4 < N) (ht : 0 < t)
    (hw : L*w < t^4) {q : ℕ} {η : ℝ} (_hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (t:ℝ)^2 * ∑ b : ZMod N, fluctuation t w L q b ≤ 4*N*(L:ℝ)^2*η
```

- `model_at_offset` · line 202 · unverified · axioms unavailable

```lean
lemma model_at_offset {t : ℕ} (ht : 1 < t) (w L : ℕ) (hd : q ∣ N)
    (hqt : q ≤ t) (b : ZMod N) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖model t w L a b‖^2 ≤
      173400*C*(t:ℝ)^8*fluctuation t w L q b
```

- `baseMass_nn` · line 217 · unverified · axioms unavailable

```lean
lemma baseMass_nn (N t L : ℕ) : 0 ≤ baseMass N t L
```

- `model_total` · line 219 · unverified · axioms unavailable

```lean
theorem model_total {t w L : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hd : q ∣ N) (hqt : q ≤ t) {η : ℝ} (hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * (∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) ≤
      693600*C*baseMass N t L*(η/den q)
```

### [`Test.lean`](lean/unverified/Test.lean)

**unverified (not standalone, imports `salvage.lean`) — fails.**

First error

> `Sun262982.Escape.inert` has already been declared

- `inert` · line 5 · unverified · axioms unavailable

```lean
lemma inert {p a b : ℕ} (hp : p.Prime) (hr : p % 8 = 5) (h : p ∣ a^2+2*b^2) :
    p^2 ∣ a^2+2*b^2
```

- `exclude` · line 23 · unverified · axioms unavailable

```lean
lemma exclude {p w n : ℕ} (hp : p.Prime) (hl : 5 < p) (hr : p % 8 = 5)
    (hn : n ≡ w + (5*p-1)/8 [MOD p^2]) (x z : ℕ) : n ≠ w+x^4+tri z
```

- `avoid_finite` · line 38 · unverified · axioms unavailable

```lean
theorem avoid_finite (W : Finset ℕ) : ∃ m r : ℕ, 0 < m ∧
    ∀ n, n ≡ r [MOD m] → ∀ w ∈ W, ∀ x z, n ≠ w+x^4+tri z
```

- `unbounded_input` · line 55 · unverified · axioms unavailable

```lean
theorem unbounded_input (Y H B : ℕ) : ∃ n : ℕ, B+H < n ∧
    ∀ i : ℕ, i ≤ H → ∀ x y z, (x,y,z) ∈ reps (n-i) → Y < y
```

- `runs` · line 73 · unverified · axioms unavailable

```lean
theorem runs (k m r H B : ℕ) (hm : 0 < m) : ∃ n, B+H < n ∧ n ≡ r [MOD m] ∧
    ∀ i ≤ H, (n-i)^k < a (n-i)^(4*k+1)
```

- `large_runs` · line 107 · unverified · axioms unavailable

```lean
theorem large_runs (k Y H B : ℕ) : ∃ n, B+H < n ∧
    ∀ i ≤ H, (n-i)^k < a (n-i)^(4*k+1) ∧
      ∀ x y z, (x,y,z) ∈ reps (n-i) → Y < y
```

### [`Third.lean`](lean/unverified/Third.lean)

**unverified (not standalone, imports `Kit.lean`, `Second.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Second'

- `fourth_steps` · line 8 · unverified · axioms unavailable

```lean
lemma fourth_steps {d u t : ℕ} (hd : d ≤ u) (hu : u ≤ 2*t) :
    u^4 ≤ d^4 + 32*t^3*(u-d)
```

- `find_band` · line 18 · unverified · axioms unavailable

```lean
lemma find_band {t n Q M R : ℕ} (hl : 2*t^4 ≤ n) (hu : n+R < (2*t)^4)
    (hq : Q ≤ t^4) (hM : 32*t^3*M ≤ R) :
    ∃ d, ∀ x, d < x → x ≤ d+M → x ∈ xs t ∧ n < x^4+Q ∧ x^4+Q ≤ n+R
```

- `many_fibres` · line 42 · unverified · axioms unavailable

```lean
lemma many_fibres {α β : Type} [DecidableEq β] {s : Finset α} (f : α → β)
    (b : Finset β) (k : ℕ) (hk : ∀ j ∈ b, k ≤ #{i ∈ s | f i = j}) :
    #b * k ≤ #s
```

- `count_class` · line 50 · unverified · axioms unavailable

```lean
lemma count_class {α : Type} {m r : ℕ} (hr : r < m) (d X : ℕ)
    (s : Finset α) (f : ℕ → α) (hf : Function.Injective f)
    (h : ∀ x, d < x → x ≤ d+m*X → x%m = r → f x ∈ s) :
    X ≤ #s
```

- `label_prime` · line 79 · unverified · axioms unavailable

```lean
lemma label_prime {y m b : ℕ} (hy : y.Prime) (hb : b < m)
    (he : y ≡ b+1 [MOD m]) : (y-1)%m = b
```

- `pool_mem` · line 85 · unverified · axioms unavailable

```lean
lemma pool_mem {t w n L x y z : ℕ} (hx : x ∈ xs t) (hp : (y,z) ∈ P (t^2))
    (ho : OK n (2*w) (label (2*w) (x,y,z))) (hl : n < x^4+Q (y,z))
    (hu : x^4+Q (y,z) ≤ n+L*w) :
    (x,y,z) ∈ pool t w n L
```

- `small_pair` · line 101 · unverified · axioms unavailable

```lean
lemma small_pair {y z t : ℕ} (hy : 4*y ≤ t^2) (hz : 4*z ≤ t^2) (h : 0 < z) :
    Q (y,z) ≤ t^4
```

- `pool_bound` · line 108 · unverified · axioms unavailable

```lean
theorem pool_bound {t w n L X Z A : ℕ} (hl : 2*t^4 ≤ n) (hu : n+L*w < (2*t)^4)
    (hp : ∀ b < 2*w, (b+1).Coprime (2*w) → A ≤ #(ap t (2*w) b))
    (hz : 4*(2*w*Z) ≤ t^2) (hx : 32*t^3*(2*w*X) ≤ L*w) :
    #(loc n (2*w)) * (A*Z*X) ≤ #(pool t w n L)
```

- `count_le` · line 145 · unverified · axioms unavailable

```lean
lemma count_le (t n : ℕ) : count t n ≤ a n
```

- `pool_sum` · line 153 · unverified · axioms unavailable

```lean
lemma pool_sum {w : ℕ} (hw : 0 < w) (t n L : ℕ) :
    #(pool t w n L) = ∑ j ∈ Icc 1 L, count t (n+j*w)
```

- `amin_le` · line 183 · unverified · axioms unavailable

```lean
lemma amin_le {b m : ℕ} (t : ℕ) (hb : b < m) (hc : (b+1).Coprime m) :
    amin t m ≤ #(ap t m b)
```

- `amin_attained` · line 190 · unverified · axioms unavailable

```lean
lemma amin_attained (t m : ℕ) : ∃ b ∈ range (m+1), (b+1).Coprime m ∧
    amin t m = #(ap t m b)
```

- `ap_bound` · line 201 · unverified · axioms unavailable

```lean
lemma ap_bound (u m b : ℕ) :
    psiAP ((b+1:ℕ) : ZMod m) u - (Chebyshev.psi u - Chebyshev.theta u) ≤
      (#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}:ℝ)*Real.log u
```

- `eventual_class` · line 228 · unverified · axioms unavailable

```lean
lemma eventual_class {m b : ℕ} [NeZero m] (hb : (b+1).Coprime m) :
    ∀ᶠ u : ℕ in atTop, (u:ℝ) ≤ 2*m.totient*
      #{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u
```

- `amin_growth` · line 244 · unverified · axioms unavailable

```lean
lemma amin_growth (m : ℕ) [NeZero m] :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ 32*m.totient*amin t m*Real.log t
```

- `assemble` · line 273 · unverified · axioms unavailable

```lean
lemma assemble {C A m t Z X L S : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hC : m^2*m.totient^48 ≤ C*m^48)
    (hA : (t:ℝ)^2 ≤ 32*m.totient*A*Real.log t)
    (hZ : t^2 ≤ 8*m*Z) (hX : L ≤ 128*t^3*X) (hS : C*(A*Z*X) ≤ S) :
    (L:ℝ)*t*(m.totient:ℝ)^47 ≤ 32768*(m:ℝ)^47*S*Real.log t
```

- `twice_floor` · line 292 · unverified · axioms unavailable

```lean
lemma twice_floor {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2*b*(a/b)
```

- `local_mean` · line 300 · unverified · axioms unavailable

```lean
theorem local_mean {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, ∀ n L : ℕ, 2*t^4 ≤ n → n+L*w < (2*t)^4 → 64*t^3 ≤ L →
      (L:ℝ)*t*((2*w).totient:ℝ)^47 ≤
        32768*((2*w:ℕ):ℝ)^47*(∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ))*Real.log t
```

### [`Thirteenth.lean`](lean/unverified/Thirteenth.lean)

**unverified (not standalone, imports `Twelfth.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Twelfth'

- `phase_sym` · line 12 · unverified · axioms unavailable

```lean
lemma phase_sym (k : ZMod m) (u v : ℕ) :
    phase k (u*v) = phase (u:ZMod m) ((v:ZMod m)*k).val
```

- `small_inj` · line 17 · unverified · axioms unavailable

```lean
lemma small_inj {S : ℕ} {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ x+S)
    (he : (x:ZMod m)*k = y*k) : y ≤ x
```

- `bil_sq` · line 34 · unverified · axioms unavailable

```lean
lemma bil_sq {A B : Finset ℕ} {S : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) :
    ‖bil A B k‖^2 ≤ (#A:ℝ)*m*#B
```

- `geom_large` · line 70 · unverified · axioms unavailable

```lean
lemma geom_large {S : ℕ} {k : ZMod m} (hs : 1 < (S:ℝ)*‖phase k 1-1‖) (D : ℕ) :
    ‖geom D k‖ ≤ 2*S
```

- `point_bound` · line 83 · unverified · axioms unavailable

```lean
lemma point_bound {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3)
    {k : ZMod m} (hk : k ≠ 0) :
    4*(m:ℝ)*‖bil A B k‖*‖geom D k‖^2 ≤ (#A:ℝ)*#B*D^3
```

- `expansion` · line 120 · unverified · axioms unavailable

```lean
lemma expansion (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :
    component A B D n c k =
      ∑ u ∈ allSix A B D, phase k (total c u)*conj (phase k n)
```

- `ortho_total` · line 127 · unverified · axioms unavailable

```lean
lemma ortho_total (A B : Finset ℕ) (D n c : ℕ) :
    ∑ k : ZMod m, component A B D n c k = (m:ℂ)*#(hits A B D m n c)
```

- `count_hits` · line 136 · unverified · axioms unavailable

```lean
lemma count_hits {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D^4 ≤ 2*m*#(hits A B D m n c)
```

- `hit_cost` · line 184 · unverified · axioms unavailable

```lean
lemma hit_cost {D : ℕ} (hd : D ≤ m) (A B : Finset ℕ) (n c : ℕ) :
    #(hits A B D m n c) ≤ #(found A B D m n c)*D^3
```

- `many_pairs` · line 201 · unverified · axioms unavailable

```lean
theorem many_pairs {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m) (hp : 0 < D)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D ≤ 2*m*#(found A B D m n c)
```

- `found_mem` · line 210 · unverified · axioms unavailable

```lean
lemma found_mem {A B : Finset ℕ} {u v D n c : ℕ} (h : (u,v) ∈ found A B D m n c) :
    u ∈ A ∧ v ∈ B ∧ ∃ r ≤ 4*D, c+u*v+r ≡ n [MOD m]
```

### [`Twelfth.lean`](lean/unverified/Twelfth.lean)

**unverified (not standalone, imports `Eleventh.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Eleventh'

- `series_nn` · line 10 · unverified · axioms unavailable

```lean
lemma series_nn : 0 ≤ series
```

- `gain_pos` · line 11 · unverified · axioms unavailable

```lean
lemma gain_pos {K : ℕ} (hk : 0 < K) : 0 < gain K
```

- `gain_pow` · line 13 · unverified · axioms unavailable

```lean
lemma gain_pow (K : ℕ) : gain K ^ 112 = K
```

- `gain_mono` · line 17 · unverified · axioms unavailable

```lean
lemma gain_mono : Monotone gain
```

- `gain_ge` · line 21 · unverified · axioms unavailable

```lean
lemma gain_ge {K : ℕ} (h : 0 < K) : 1 ≤ gain K
```

- `eta_le` · line 24 · unverified · axioms unavailable

```lean
lemma eta_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
    gain K * eta K q ≤ gain q
```

- `sum_eta` · line 38 · unverified · axioms unavailable

```lean
lemma sum_eta {K : ℕ} (hK : 0 < K) (Q : ℕ) :
    gain K * (∑ q ∈ Icc 1 Q, eta K q / den q) ≤ series
```

- `size_conditions` · line 64 · unverified · axioms unavailable

```lean
lemma size_conditions {m t : ℕ} (hm : 1 ≤ m) (h : 432*m^1462 ≤ t) :
    64*(m^20)^4 ≤ t ∧ Q m ≤ t ∧ 2*R m ≤ t^4
```

- `remainder_small` · line 73 · unverified · axioms unavailable

```lean
lemma remainder_small {m t : ℕ} (ht : 1 < t) (h : 432*m^1462 ≤ t)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (htg : costConst*G ≤ t) :
    G*(Q m:ℝ)*remainder (Q m) (R m) t ≤ 1
```

- `log_factor` · line 87 · unverified · axioms unavailable

```lean
lemma log_factor {m t : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log t ≤ 2*m) :
    17+16*Real.log (2*(t:ℝ)^2) ≤ 100*m
```

- `minor_small` · line 95 · unverified · axioms unavailable

```lean
lemma minor_small {t m : ℕ} (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G δ : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (he : ((m^20:ℕ):ℝ)*δ^8 ≤ 1024*(t:ℝ)^8) :
    G*(Real.log t)^2*4*δ^2*(17+16*Real.log (2*t^2)) ≤ (t:ℝ)^2
```

- `bound_pos` · line 118 · unverified · axioms unavailable

```lean
lemma bound_pos : 0 < bound
```

- `minor_total` · line 123 · unverified · axioms unavailable

```lean
lemma minor_total {t m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (hs : 64*(m^20)^4 ≤ t) (w L : ℕ) :
    G * (Real.log t)^2 * ∑ k ∈ (arcs N t (m^20))ᶜ, ‖coeff t w L k‖^2 ≤ baseMass N t L
```

- `total` · line 133 · unverified · axioms unavailable

```lean
theorem total {t w L K m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hd : ∀ q ∈ Icc 1 (Q m), q ∣ N)
    (hm : 1 ≤ m) (hs : 432*m^1462 ≤ t) (hl : Real.log t ≤ 2*m)
    (hmg : 9600*gain K ≤ m) (htg : costConst*gain K ≤ t) :
    gain K*(Real.log t)^2*(∑ k : ZMod N, ‖coeff t w L k‖^2) ≤ baseMass N t L*bound
```

- `large_log` · line 156 · unverified · axioms unavailable

```lean
lemma large_log (G : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ 432*m^1462 ≤ t ∧ Real.log t ≤ 2*m ∧
      9600*G ≤ m ∧ costConst*G ≤ t
```

- `loss_pos` · line 180 · unverified · axioms unavailable

```lean
lemma loss_pos {w : ℕ} (hw : 0 < w) : 0 < loss w
```

- `loss_log` · line 185 · unverified · axioms unavailable

```lean
lemma loss_log {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, loss w*Real.log t ≤ t
```

- `surplus` · line 195 · unverified · axioms unavailable

```lean
lemma surplus {w t : ℕ} (hw : 0 < w) (ht : 1 < t)
    (hl : loss w*Real.log t ≤ t) (L : ℕ) :
    32768*((2*w:ℕ):ℝ)^47*((L:ℝ)+(L:ℝ)*t/(loss w*Real.log t))*Real.log t ≤
      (L:ℝ)*t*((2*w).totient:ℝ)^47
```

- `cancel` · line 209 · unverified · axioms unavailable

```lean
lemma cancel {t L w K s : ℕ} (ht : 1 < t) (hw : 0 < w) (hL : 0 < L)
    (h : gain K*(Real.log t)^2*((N:ℝ)*s*(L*t/(loss w*Real.log t))^2) ≤
      baseMass N t L*bound) :
    gain K*s ≤ (t:ℝ)^4*(loss w)^2*bound
```

- `scaled_count` · line 221 · unverified · axioms unavailable

```lean
theorem scaled_count {K w : ℕ} (hK : 0 < K) (hw : 0 < w)
    (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
      gain K*#S ≤ (t:ℝ)^4*(loss w)^2*bound
```

### [`bench.lean`](lean/unverified/bench.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `probe` · line 17 · unverified · axioms unavailable

```lean
theorem probe : (((multi (shifts (tris 1 11) 1100) 38).2 ||| failx) &&& mask 2000001) = mask 2000001
```

### [`bench2.lean`](lean/unverified/bench2.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `probe` · line 23 · unverified · axioms unavailable

```lean
theorem probe : (((multi (shifts (tris 1 11 <<< 1) 1100) 38).2 ||| failx) &&& mask 2000001) = mask 2000001
```

### [`bench8.lean`](lean/unverified/bench8.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `probe` · line 23 · unverified · axioms unavailable

```lean
theorem probe : (((multi (shifts (tris 1 12 <<< 1) 1700) 54).2 ||| failx) &&& mask 8388608) = mask 8388608
```

### [`bench8b.lean`](lean/unverified/bench8b.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `probe` · line 23 · unverified · axioms unavailable

```lean
theorem probe : (((multi (shifts (tris 1 12 <<< 1) 1900) 54).2 ||| failx) &&& mask 8388608) = mask 8388608
```

### [`density_proved.lean`](lean/unverified/density_proved.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `RI_eq_zero` · line 44 · unverified · axioms unavailable

```lean
theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0
```

- `integral_b_div_sq_add_sq` · line 50 · unverified · axioms unavailable

```lean
theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b)
```

- `inv_sub_inv_horiz` · line 65 · unverified · axioms unavailable

```lean
theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ)
```

- `inv_sub_inv_vert` · line 81 · unverified · axioms unavailable

```lean
theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ)
```

- `ii_inv_horiz` · line 98 · unverified · axioms unavailable

```lean
theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1
```

- `ii_inv_vert` · line 104 · unverified · axioms unavailable

```lean
theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1
```

- `RI_inv_sym` · line 110 · unverified · axioms unavailable

```lean
theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I
```

- `RIable_of_contOn` · line 144 · unverified · axioms unavailable

```lean
theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1
```

- `RI_add` · line 155 · unverified · axioms unavailable

```lean
theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1
```

- `RI_sub` · line 163 · unverified · axioms unavailable

```lean
theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1
```

- `RI_const_mul` · line 171 · unverified · axioms unavailable

```lean
theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1
```

- `RI_congr` · line 177 · unverified · axioms unavailable

```lean
theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1
```

- `RI_split` · line 187 · unverified · axioms unavailable

```lean
theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1
```

- `RI_inv` · line 198 · unverified · axioms unavailable

```lean
theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I
```

- `RI_pole` · line 210 · unverified · axioms unavailable

```lean
theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0
```

- `norm_integrand_le` · line 253 · unverified · axioms unavailable

```lean
theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1)
```

- `aesm_integrand` · line 259 · unverified · axioms unavailable

```lean
theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ
```

- `integrableOn_integrand` · line 264 · unverified · axioms unavailable

```lean
theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c)
```

- `tail_eq` · line 273 · unverified · axioms unavailable

```lean
theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
```

- `tail_bound` · line 283 · unverified · axioms unavailable

```lean
theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re)
```

- `head_bound` · line 298 · unverified · axioms unavailable

```lean
theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re))
```

- `rpow_neg_mul_exp` · line 319 · unverified · axioms unavailable

```lean
theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1
```

- `tail_bound_exp` · line 325 · unverified · axioms unavailable

```lean
theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re
```

- `head_bound_exp` · line 334 · unverified · axioms unavailable

```lean
theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re)
```

- `GX_differentiable` · line 343 · unverified · axioms unavailable

```lean
theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X)
```

- `KN_zero` · line 388 · unverified · axioms unavailable

```lean
theorem KN_zero (L R : ℝ) : KN L R 0 = 1
```

- `KN_differentiable` · line 390 · unverified · axioms unavailable

```lean
theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R)
```

- `norm_PK` · line 393 · unverified · axioms unavailable

```lean
theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖
```

- `pt_gen` · line 400 · unverified · axioms unavailable

```lean
theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e
```

- `q_top` · line 408 · unverified · axioms unavailable

```lean
theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R
```

- `q_box` · line 430 · unverified · axioms unavailable

```lean
theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5
```

- `abs_mul_exp_le` · line 445 · unverified · axioms unavailable

```lean
theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L
```

- `ii_h` · line 456 · unverified · axioms unavailable

```lean
theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q
```

- `ii_v` · line 461 · unverified · axioms unavailable

```lean
theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q
```

- `memh` · line 466 · unverified · axioms unavailable

```lean
theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0}
```

- `memv` · line 471 · unverified · axioms unavailable

```lean
theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0}
```

- `uIcc_sub` · line 476 · unverified · axioms unavailable

```lean
theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]]
```

- `nb` · line 480 · unverified · axioms unavailable

```lean
theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a)
```

- `norm9` · line 486 · unverified · axioms unavailable

```lean
theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖
```

- `newman_core` · line 505 · unverified · axioms unavailable

```lean
theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X))
```

- `newman` · line 756 · unverified · axioms unavailable

```lean
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0))
```

- `newman_real` · line 785 · unverified · axioms unavailable

```lean
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re)
```

- `taub` · line 805 · unverified · axioms unavailable

```lean
theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c)
```

- `psiAP_nonneg` · line 965 · unverified · axioms unavailable

```lean
theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x
```

- `psiAP_mono` · line 968 · unverified · axioms unavailable

```lean
theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b)
```

- `Icc_one_eq_Ioc_zero` · line 974 · unverified · axioms unavailable

```lean
theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n
```

- `psiAP_le` · line 977 · unverified · axioms unavailable

```lean
theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x
```

- `psiAP_measurable` · line 982 · unverified · axioms unavailable

```lean
theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b)
```

- `psiAP_div_bound` · line 986 · unverified · axioms unavailable

```lean
theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4
```

- `A_bound` · line 992 · unverified · axioms unavailable

```lean
theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹
```

- `A_measurable` · line 999 · unverified · axioms unavailable

```lean
theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹)
```

- `Uq_open` · line 1010 · unverified · axioms unavailable

```lean
theorem Uq_open : IsOpen (Uq q)
```

- `LFunctionTrivChar₁_ne_zero` · line 1018 · unverified · axioms unavailable

```lean
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0
```

- `mem_Uq` · line 1024 · unverified · axioms unavailable

```lean
theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q
```

- `aux_differentiableAt` · line 1036 · unverified · axioms unavailable

```lean
theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s
```

- `Gq_differentiableOn` · line 1050 · unverified · axioms unavailable

```lean
theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q)
```

- `Gq_eq` · line 1061 · unverified · axioms unavailable

```lean
theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z
```

- `tendsto_psiAP` · line 1117 · unverified · axioms unavailable

```lean
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹)
```

- `psiAP_one` · line 1132 · unverified · axioms unavailable

```lean
theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x
```

- `tendsto_psi_div` · line 1138 · unverified · axioms unavailable

```lean
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1)
```

- `tendsto_theta_div` · line 1143 · unverified · axioms unavailable

```lean
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1)
```

- `tendsto_primeCounting_div` · line 1164 · unverified · axioms unavailable

```lean
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1)
```

- `primeCounting_isEquivalent` · line 1191 · unverified · axioms unavailable

```lean
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x)
```

- `tendsto_primeCounting_nat` · line 1196 · unverified · axioms unavailable

```lean
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1)
```

- `sum_interval_neg_one_pow` · line 1232 · unverified · axioms unavailable

```lean
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `hFun_pos` · line 1272 · unverified · axioms unavailable

```lean
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p
```

- `prod_hFun_pos` · line 1275 · unverified · axioms unavailable

```lean
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p
```

- `one_le_selbergG` · line 1280 · unverified · axioms unavailable

```lean
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D
```

- `selbergWeight_mul_prod` · line 1287 · unverified · axioms unavailable

```lean
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p
```

- `selbergY` · line 1299 · unverified · axioms unavailable

```lean
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0
```

- `prod_union_eq` · line 1338 · unverified · axioms unavailable

```lean
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0
```

- `selberg_mainTerm` · line 1365 · unverified · axioms unavailable

```lean
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D
```

- `abs_selbergWeight_le` · line 1411 · unverified · axioms unavailable

```lean
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1
```

- `selbergWeight_empty` · line 1468 · unverified · axioms unavailable

```lean
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1
```

- `selberg_sieve_abstract` · line 1485 · unverified · axioms unavailable

```lean
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `count_periodic_mul` · line 1555 · unverified · axioms unavailable

```lean
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m
```

- `card_filter_range_periodic` · line 1570 · unverified · axioms unavailable

```lean
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card
```

- `card_filter_range_mul` · line 1601 · unverified · axioms unavailable

```lean
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card
```

- `card_filter_range_shift` · line 1629 · unverified · axioms unavailable

```lean
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card
```

- `card_filter_range_prod` · line 1665 · unverified · axioms unavailable

```lean
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card
```

- `card_residue_error` · line 1707 · unverified · axioms unavailable

```lean
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ)
```

- `selberg_residue` · line 1732 · unverified · axioms unavailable

```lean
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
```

- `levelFamily_subset` · line 1777 · unverified · axioms unavailable

```lean
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q
```

- `levelFamily_down` · line 1780 · unverified · axioms unavailable

```lean
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z
```

- `empty_mem_levelFamily` · line 1787 · unverified · axioms unavailable

```lean
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z
```

- `prod_injOn` · line 1791 · unverified · axioms unavailable

```lean
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `card_levelFamily_le` · line 1804 · unverified · axioms unavailable

```lean
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z
```

- `selberg_residue_level` · line 1819 · unverified · axioms unavailable

```lean
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4
```

- `selbergG_congr` · line 1859 · unverified · axioms unavailable

```lean
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D
```

- `hFun_inv_nonneg` · line 1866 · unverified · axioms unavailable

```lean
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `geom_le_hFun` · line 1873 · unverified · axioms unavailable

```lean
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `sum_fiber_le_prod` · line 1882 · unverified · axioms unavailable

```lean
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `harmonic_le_selbergG` · line 1939 · unverified · axioms unavailable

```lean
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `log_le_sum_Ico_inv` · line 1959 · unverified · axioms unavailable

```lean
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ)
```

- `log_le_selbergG` · line 1970 · unverified · axioms unavailable

```lean
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `selbergG_le_prod_mul` · line 1977 · unverified · axioms unavailable

```lean
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `prod_one_add_hFun_mul_totient` · line 2025 · unverified · axioms unavailable

```lean
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1
```

- `totient_mul_log_le_selbergG` · line 2041 · unverified · axioms unavailable

```lean
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `sifted_count` · line 2061 · unverified · axioms unavailable

```lean
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4
```

- `primes_AP_le_sieve` · line 2121 · unverified · axioms unavailable

```lean
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4
```

- `level_choice` · line 2161 · unverified · axioms unavailable

```lean
theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t
```

- `brun_titchmarsh_AP` · line 2194 · unverified · axioms unavailable

```lean
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q))
```

- `tri_twice` · line 2236 · unverified · axioms unavailable

```lean
lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1)
```

- `square_weight` · line 2245 · unverified · axioms unavailable

```lean
lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient
```

- `reps_finite` · line 2250 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `fastPhi_eq` · line 2292 · unverified · axioms unavailable

```lean
lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient
```

- `W_eq` · line 2317 · unverified · axioms unavailable

```lean
lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient
```

- `hit_shift` · line 2320 · unverified · axioms unavailable

```lean
lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n
```

- `hit_tri` · line 2325 · unverified · axioms unavailable

```lean
lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i
```

- `triangles_sound` · line 2341 · unverified · axioms unavailable

```lean
lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n
```

- `shifts_sound` · line 2353 · unverified · axioms unavailable

```lean
lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n
```

- `layer_sound` · line 2365 · unverified · axioms unavailable

```lean
lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x
```

- `multi_succ` · line 2373 · unverified · axioms unavailable

```lean
lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4)))
```

- `multi_sound` · line 2378 · unverified · axioms unavailable

```lean
lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n)
```

- `valid_mem` · line 2433 · unverified · axioms unavailable

```lean
lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n
```

- `bits_sound` · line 2442 · unverified · axioms unavailable

```lean
lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l
```

- `table_check` · line 2453 · unverified · axioms unavailable

```lean
lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true
```

- `table_sound` · line 2456 · unverified · axioms unavailable

```lean
lemma table_sound {n : ℕ} (hn : 1 < n) (h : failx.testBit n = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `range_from_bits` · line 2476 · unverified · axioms unavailable

```lean
lemma range_from_bits {b M : ℕ} (hc : ((b ||| failx) &&& mask M) = mask M)
    (hb : ∀ j, b.testBit j = true → 1 < a j)
    (n : ℕ) (hn : 1 < n) (hM : n < M) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `checked` · line 2491 · unverified · axioms unavailable

```lean
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001
```

- `finite_range` · line 2495 · unverified · axioms unavailable

```lean
theorem finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `reduce_to_tail` · line 2500 · unverified · axioms unavailable

```lean
theorem reduce_to_tail (h : ∀ n : ℕ, 18000000 < n → 1 < a n) :
    ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `conic` · line 2514 · unverified · axioms unavailable

```lean
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1
```

- `local_prime` · line 2548 · unverified · axioms unavailable

```lean
lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p
```

- `solve_mod` · line 2597 · unverified · axioms unavailable

```lean
lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p]
```

- `lift_linear` · line 2606 · unverified · axioms unavailable

```lean
lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p]
```

- `add_vanish` · line 2620 · unverified · axioms unavailable

```lean
lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p]
```

- `coprime_congr` · line 2625 · unverified · axioms unavailable

```lean
lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m
```

- `local_lift` · line 2628 · unverified · axioms unavailable

```lean
lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p)
```

- `form_congr` · line 2656 · unverified · axioms unavailable

```lean
lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m]
```

- `local_all` · line 2661 · unverified · axioms unavailable

```lean
lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m
```

- `first_prime` · line 2686 · unverified · axioms unavailable

```lean
lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d
```

- `second_prime` · line 2696 · unverified · axioms unavailable

```lean
lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d]
```

- `triangular_shift` · line 2724 · unverified · axioms unavailable

```lean
lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m]
```

- `collision` · line 2741 · unverified · axioms unavailable

```lean
lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d)
```

- `prime_weight` · line 2748 · unverified · axioms unavailable

```lean
lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b
```

- `two_in_progression` · line 2752 · unverified · axioms unavailable

```lean
theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N
```

- `floor_aux` · line 2788 · unverified · axioms unavailable

```lean
lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1)
```

- `tri_succ` · line 2801 · unverified · axioms unavailable

```lean
lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1
```

- `fourth_gap` · line 2804 · unverified · axioms unavailable

```lean
lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3
```

- `greedy` · line 2816 · unverified · axioms unavailable

```lean
lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n
```

- `short_interval` · line 2831 · unverified · axioms unavailable

```lean
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N
```

- `xs_card` · line 2867 · unverified · axioms unavailable

```lean
lemma xs_card (t : ℕ) : #(xs t) = t
```

- `ys_card` · line 2868 · unverified · axioms unavailable

```lean
lemma ys_card (t : ℕ) : #(ys t) = t^2
```

- `box_card` · line 2869 · unverified · axioms unavailable

```lean
lemma box_card (t : ℕ) : #(box t) = t^5
```

- `box_mem` · line 2871 · unverified · axioms unavailable

```lean
lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2
```

- `weight_le` · line 2875 · unverified · axioms unavailable

```lean
lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4
```

- `box_value` · line 2882 · unverified · axioms unavailable

```lean
lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4
```

- `diag_bound` · line 2896 · unverified · axioms unavailable

```lean
lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6
```

- `tri_diff` · line 2923 · unverified · axioms unavailable

```lean
lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b
```

- `tri_divisor` · line 2927 · unverified · axioms unavailable

```lean
lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors
```

- `tri_unique` · line 2941 · unverified · axioms unavailable

```lean
lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v
```

- `off_bound` · line 2950 · unverified · axioms unavailable

```lean
lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6
```

- `hits_bound` · line 2976 · unverified · axioms unavailable

```lean
lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6)
```

- `collision_cs` · line 2984 · unverified · axioms unavailable

```lean
lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t)
```

- `few_small` · line 3004 · unverified · axioms unavailable

```lean
lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4)
```

- `abundance` · line 3028 · unverified · axioms unavailable

```lean
theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k)
```

- `prime_power_bound` · line 3048 · unverified · axioms unavailable

```lean
lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e
```

- `divisor_power` · line 3068 · unverified · axioms unavailable

```lean
lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n
```

- `abundance_power` · line 3088 · unverified · axioms unavailable

```lean
theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j
```

- `half_add` · line 3112 · unverified · axioms unavailable

```lean
lemma half_add (d : ℕ) : (d : V d) + d = 0
```

- `half_ne` · line 3115 · unverified · axioms unavailable

```lean
lemma half_ne (d : ℕ) [NeZero d] : (d : V d) ≠ 0
```

- `exchange` · line 3119 · unverified · axioms unavailable

```lean
lemma exchange (hd : ∃ k : ℕ, d = 2^k) {r : V d} (hr : r ≠ 0) :
    ∃ s : V d, s*r = d
```

- `sign_shift` · line 3147 · unverified · axioms unavailable

```lean
lemma sign_shift (u : V d) : sign (u+(d : V d)) = -sign u
```

- `cancellation` · line 3156 · unverified · axioms unavailable

```lean
lemma cancellation (hd : ∃ k : ℕ, d = 2^k) (r s : Plane d) (h : r.1 ≠ s.1) :
    ∑ l : Plane d, incidence l r * incidence l s = 0
```

- `diagonal_sum` · line 3172 · unverified · axioms unavailable

```lean
lemma diagonal_sum (r : Plane d) :
    ∑ l : Plane d, incidence l r * incidence l r = 4*(d:ℤ)
```

- `correlation` · line 3188 · unverified · axioms unavailable

```lean
lemma correlation (hd : ∃ k : ℕ, d = 2^k) (r s : Plane d) :
    ∑ l : Plane d, incidence l r * incidence l s ≤ if r = s then 4*(d:ℤ) else 0
```

- `sumsq` · line 3201 · unverified · axioms unavailable

```lean
lemma sumsq (hd : ∃ k : ℕ, d = 2^k) (B : Finset (Plane d)) :
    ∑ l : Plane d, (∑ r ∈ B, incidence l r)^2 ≤ 4*(d:ℤ)*#B
```

- `imbalance_sq` · line 3215 · unverified · axioms unavailable

```lean
lemma imbalance_sq (hd : ∃ k : ℕ, d = 2^k) (A B : Finset (Plane d)) :
    (imbalance A B)^2 ≤ 4*(d:ℤ)*#A*#B
```

- `sign_ind` · line 3230 · unverified · axioms unavailable

```lean
lemma sign_ind (d : ℕ) [NeZero d] (n v : ℕ) :
    sign ((n : V d) - (v : V d)) = 2 * ind (2*d) n v - ind d n v
```

- `tri_add` · line 3265 · unverified · axioms unavailable

```lean
lemma tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b
```

- `incident` · line 3268 · unverified · axioms unavailable

```lean
lemma incident (d : ℕ) [NeZero d] (n : ℕ) (i j : Index) :
    incidence (leftPt d n i) (rightPt d j) =
      2*ind (2*d) n (total i j) - ind d n (total i j)
```

- `lift_bound` · line 3277 · unverified · axioms unavailable

```lean
theorem lift_bound (hd : ∃ k : ℕ, d = 2^k) {n : ℕ} {A B : Finset Index}
    (ha : Set.InjOn (leftPt d n) ↑A) (hb : Set.InjOn (rightPt d) ↑B) :
    (2*R (2*d) n A B - R d n A B)^2 ≤ 4*(d:ℤ)*#A*#B
```

- `ind_pair` · line 3287 · unverified · axioms unavailable

```lean
lemma ind_pair (d : ℕ) [NeZero d] (n c z : ℕ) :
    ind (2*d) n (c+tri z) + ind (2*d) n (c+tri (2*d+z)) = ind d n (c+tri z)
```

- `uniform_tri` · line 3311 · unverified · axioms unavailable

```lean
lemma uniform_tri (k n c b : ℕ) :
    ∑ a ∈ range (2*2^k), ind (2^k) n (c+tri (a+b)) = 2
```

- `uniform_start` · line 3323 · unverified · axioms unavailable

```lean
lemma uniform_start (X Y : Finset ℕ) (k n : ℕ) :
    R (2^k) n (leftBox X (2^k)) (rightBox Y (2^k)) =
      2*(#X:ℤ)*#Y*2^k
```

- `points_injective` · line 3347 · unverified · axioms unavailable

```lean
lemma points_injective {m : ℕ} {X Y : Finset ℕ} (S : Sep m X Y) (hm : m ∣ d) (n : ℕ) :
    Set.InjOn (leftPt d n) ↑(leftBox X m) ∧
    Set.InjOn (rightPt d) ↑(rightBox Y m)
```

- `iterate_step` · line 3373 · unverified · axioms unavailable

```lean
lemma iterate_step {r s L d : ℤ} (_hL : 0 ≤ L) (_hd : 0 ≤ d)
    (h : (d*r-L)^2 ≤ 2*d^3*L) (h' : (2*s-r)^2 ≤ 4*d*L) :
    (2*d*s-L)^2 ≤ 2*(2*d)^3*L
```

- `volume_eq` · line 3381 · unverified · axioms unavailable

```lean
lemma volume_eq (m : ℕ) (X Y : Finset ℕ) :
    volume m X Y = (#(leftBox X m):ℤ)*#(rightBox Y m)
```

- `iterated_bound` · line 3386 · unverified · axioms unavailable

```lean
lemma iterated_bound {m : ℕ} (hm : ∃ k : ℕ, m = 2^k) {X Y : Finset ℕ}
    (S : Sep m X Y) (j n : ℕ) :
    ((↑(2^j*m : ℕ):ℤ)*R (2^j*m) n (leftBox X m) (rightBox Y m) - volume m X Y)^2 ≤
      2 * (↑(2^j*m : ℕ):ℤ)^3 * volume m X Y
```

- `Xs_card` · line 3411 · unverified · axioms unavailable

```lean
lemma Xs_card (t : ℕ) : #(Xs t) = t
```

- `Ps_card` · line 3417 · unverified · axioms unavailable

```lean
lemma Ps_card {m : ℕ} (hm : 2 ≤ m) : #(Ps m) = m.primeCounting - 1
```

- `prime_mem` · line 3421 · unverified · axioms unavailable

```lean
lemma prime_mem {y m : ℕ} (h : y ∈ Ps m) : Odd y ∧ y.Prime ∧ y ≤ m
```

- `cancel_odd` · line 3426 · unverified · axioms unavailable

```lean
lemma cancel_odd {m a b c : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hc : Odd c)
    (he : c*a ≡ c*b [MOD m]) : a ≡ b [MOD m]
```

- `square_cancel` · line 3431 · unverified · axioms unavailable

```lean
lemma square_cancel {m a b : ℕ} (hm : ∃ k : ℕ, m = 2^k)
    (ha : ∃ j, a = 4*j+1) (hb : ∃ j, b = 4*j+1) (he : a^2 ≡ b^2 [MOD 2*m]) :
    a ≡ b [MOD m]
```

- `square_residue` · line 3444 · unverified · axioms unavailable

```lean
lemma square_residue (i : ℕ) : ∃ j : ℕ, (4*i+1)^2 = 4*j+1
```

- `box_sep` · line 3447 · unverified · axioms unavailable

```lean
lemma box_sep {t : ℕ} (ht : ∃ k : ℕ, t = 2^k) : Sep (16*t^2) (Xs t) (Ps (16*t^2))
```

- `R_eq` · line 3485 · unverified · axioms unavailable

```lean
lemma R_eq (d n : ℕ) (A B : Finset Index) :
    R d n A B = (↑(#{p ∈ A ×ˢ B | n ≡ total p.1 p.2 [MOD d]}) : ℤ)
```

- `pool_bound` · line 3490 · unverified · axioms unavailable

```lean
lemma pool_bound {t m : ℕ} (hm : m = 16*t^2) (d n : ℕ) :
    R d n (leftBox (Xs t) m) (rightBox (Ps m) m) ≤ (#(pool m d n):ℤ)*m
```

- `pool_sound` · line 3513 · unverified · axioms unavailable

```lean
lemma pool_sound {m q n x y z : ℕ} (hm : 3 ≤ m) (h : (x,y,z) ∈ pool m q n) :
    ∃ v ≤ 7*m^2, n ≡ v [MOD q] ∧ (x,y,z) ∈ reps v
```

- `high_count` · line 3524 · unverified · axioms unavailable

```lean
lemma high_count {L d r : ℤ} (hd : 0 < d) (hL : 8*d^3 ≤ L)
    (h : (d*r-L)^2 ≤ 2*d^3*L) : 4*d^2 ≤ r
```

- `many_modular` · line 3533 · unverified · axioms unavailable

```lean
theorem many_modular {t m q : ℕ} (ht : ∃ k : ℕ, t = 2^k) (hm : m = 16*t^2)
    (hq : ∃ j : ℕ, q = 2^j*m)
    (hlarge : 4*q^3 ≤ t*(m.primeCounting-1)*m^2) (n : ℕ) :
    4*q^2 ≤ #(pool m q n)*m
```

- `block_mem` · line 3567 · unverified · axioms unavailable

```lean
lemma block_mem {L g r s u : ℕ} (hg : 0 < g) (hs : 0 < s) (hr : 0 < r)
    (hu : 0 < u) (hle : s ≤ r) (ha : g*r ≤ L) (hd : r*u ≤ L) :
    (g*r,s*u,g*s,r*u) ∈ models L
```

- `parametrize` · line 3576 · unverified · axioms unavailable

```lean
lemma parametrize {L a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ L) (hb' : b ≤ L) (hc' : c ≤ L) (hd' : d ≤ L) (he : a*b = c*d) :
    (a,b,c,d) ∈ allModels L
```

- `model_card` · line 3602 · unverified · axioms unavailable

```lean
lemma model_card (L : ℕ) : (#(models L) : ℝ) ≤ (L:ℝ)^2 * harmonic L
```

- `all_card` · line 3617 · unverified · axioms unavailable

```lean
lemma all_card (L : ℕ) : (#(allModels L) : ℝ) ≤ 2*(L:ℝ)^2 * harmonic L
```

- `pair_mem` · line 3631 · unverified · axioms unavailable

```lean
lemma pair_mem {m y z : ℕ} :
    (y,z) ∈ P m ↔ (y ≤ m ∧ y.Prime) ∧ 1 ≤ z ∧ z ≤ m
```

- `pair_twice` · line 3635 · unverified · axioms unavailable

```lean
lemma pair_twice {m y z : ℕ} (h : (y,z) ∈ P m) :
    2*Q (y,z)+2*y = 2*y^2 + z^2+z
```

- `positive_facts` · line 3642 · unverified · axioms unavailable

```lean
lemma positive_facts {m y z p q : ℕ} (h : ((y,z),(p,q)) ∈ positive m) :
    z < q ∧ (q-z)*(q+z+1) = 2*(y-p)*(y+p-1)
```

- `positive_card` · line 3662 · unverified · axioms unavailable

```lean
lemma positive_card (m : ℕ) : #(positive m) ≤ #(allModels (2*m))
```

- `collision_card` · line 3680 · unverified · axioms unavailable

```lean
lemma collision_card (m : ℕ) : #(E m) ≤ m^2 + 2*#(allModels (2*m))
```

- `slice_bound` · line 3710 · unverified · axioms unavailable

```lean
lemma slice_bound (x m : ℕ) (S : Finset ℕ) :
    #{p ∈ P m | value (x,p) ∈ S}^2 ≤ #S*#(E m)
```

- `whole_bound` · line 3730 · unverified · axioms unavailable

```lean
lemma whole_bound (t m : ℕ) (S : Finset ℕ) :
    #{u ∈ xs t ×ˢ P m | value u ∈ S}^2 ≤ t^2*#S*#(E m)
```

- `common_lower` · line 3743 · unverified · axioms unavailable

```lean
lemma common_lower {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    t*t^2*(t^2).primeCounting ≤
       2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k}
```

- `estimate_nat` · line 3766 · unverified · axioms unavailable

```lean
lemma estimate_nat {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    (t^2)^2 * (t^2).primeCounting^2 ≤
      4*#(abundant t k)*((t^2)^2 + 2*#(allModels (2*t^2)))
```

- `log_abundance` · line 3780 · unverified · axioms unavailable

```lean
theorem log_abundance {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    ((t^2).primeCounting : ℝ)^2 ≤
      4*(#(abundant t k):ℝ)*(17+16*Real.log (2*t^2))
```

- `ortho` · line 3804 · unverified · axioms unavailable

```lean
lemma ortho {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ k : ZMod N, phase k x * conj (phase k y) = if x = y then (N:ℂ) else 0
```

- `wave_inner` · line 3816 · unverified · axioms unavailable

```lean
lemma wave_inner (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
    ∑ k : ZMod N, wave A f k * conj (wave B g k) =
    (N:ℂ)*#{p ∈ A ×ˢ B | f p.1 = g p.2}
```

- `wave_energy` · line 3829 · unverified · axioms unavailable

```lean
lemma wave_energy (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
    ∑ k : ZMod N, ‖wave A f k‖^2 = (N:ℝ)*#{p ∈ A ×ˢ A | f p.1 = f p.2}
```

- `full_wave` · line 3841 · unverified · axioms unavailable

```lean
lemma full_wave (t : ℕ) (k : ZMod N) :
    quartic t k * binary t k = wave (xs t ×ˢ P (t^2)) value k
```

- `prime_box` · line 3848 · unverified · axioms unavailable

```lean
lemma prime_box {t : ℕ} : xs t ×ˢ P (t^2) ⊆ box t
```

- `upper_full` · line 3854 · unverified · axioms unavailable

```lean
lemma upper_full {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) :
    (∑ k : ZMod N, term t S k).re ≤ (N:ℝ)*#S
```

- `binary_energy` · line 3883 · unverified · axioms unavailable

```lean
lemma binary_energy {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖binary t k‖^2 = (N:ℝ)*#(E (t^2))
```

- `target_energy` · line 3893 · unverified · axioms unavailable

```lean
lemma target_energy {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
    ∑ k : ZMod N, ‖wave S id k‖^2 = (N:ℝ)*#S
```

- `minor_estimate` · line 3902 · unverified · axioms unavailable

```lean
lemma minor_estimate {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
    (hk : ∀ k ∈ K, ‖quartic t k‖ ≤ δ) :
    ‖∑ k ∈ K, term t S k‖^2 ≤ δ^2 * ((N:ℝ)*#(E (t^2))) * (N*#S)
```

- `few_exceptions` · line 3918 · unverified · axioms unavailable

```lean
theorem few_exceptions {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ) (hH : 0 < H)
    (hsmall : ∀ k ∈ Jᶜ, ‖quartic t k‖ ≤ δ)
    (hmain : (N:ℝ)*#S*(1+H) ≤ (∑ k ∈ J, term t S k).re) :
    (#S:ℝ)*H^2 ≤ δ^2 * #(E (t^2))
```

- `phase_add` · line 3940 · unverified · axioms unavailable

```lean
lemma phase_add (k : ZMod N) (u v : ℕ) :
    phase k (u+v) = phase k u * phase k v
```

- `phase_mul` · line 3944 · unverified · axioms unavailable

```lean
lemma phase_mul (k : ZMod N) (u v : ℕ) :
    phase k (u*v) = phase k u ^ v
```

- `phase_norm` · line 3950 · unverified · axioms unavailable

```lean
lemma phase_norm (k : ZMod N) (u : ℕ) : ‖phase k u‖ = 1
```

- `telescoping` · line 3953 · unverified · axioms unavailable

```lean
lemma telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n*‖w-1‖
```

- `phase_separation` · line 3960 · unverified · axioms unavailable

```lean
lemma phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : n*‖w-1‖ ≤ 1) :
    n*‖w-1‖ ≤ 2*‖w^n-1‖
```

- `close_sub` · line 3978 · unverified · axioms unavailable

```lean
lemma close_sub (k : ZMod N) (a b c : ℕ) {ε : ℝ}
    (ha : ‖phase k a - 1‖ ≤ ε) (hb : ‖phase k b - 1‖ ≤ ε) (he : a = b+c) :
    ‖phase k c - 1‖ ≤ 2*ε
```

- `shifts_intersect` · line 3986 · unverified · axioms unavailable

```lean
lemma shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ range t)
    (hsize : 2*t < H*#A) (hv : H*v ≤ t) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Icc 1 H, a = b + l*v
```

- `inverse` · line 4015 · unverified · axioms unavailable

```lean
lemma inverse (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range t)
    (hclose : ∀ a ∈ A, ‖phase k a-1‖ ≤ ε)
    (hsize : 2*t < H*#A) :
    ∃ q ∈ Icc 1 H, (t:ℝ)*‖phase k q-1‖ ≤ 6*H^2*ε
```

- `phase_scale` · line 4070 · unverified · axioms unavailable

```lean
lemma phase_scale (k : ZMod N) (c a : ℕ) : phase ((c:ZMod N)*k) a = phase k (c*a)
```

- `mass_step` · line 4074 · unverified · axioms unavailable

```lean
lemma mass_step (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1) (r : ℕ) :
    H*mass k t ε c (r+1) ≤ 2*t^(r+1) +
    H*t*∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) r
```

- `many_step` · line 4109 · unverified · axioms unavailable

```lean
lemma many_step (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    (hbig : 2*(r+1)*t^(r+1) < H*mass k t ε c (r+1)) :
    ∃ q ∈ Icc 1 H, 2*r*t^r < H^2*mass k t (6*H^2*ε/t) (c*q) r
```

- `inverse_three` · line 4132 · unverified · axioms unavailable

```lean
lemma inverse_three (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (h : ¬ Near k t H) :
    H * mass k t (H/t) 24 3 ≤ 6*t^3
```

- `upper_succ` · line 4194 · unverified · axioms unavailable

```lean
lemma upper_succ (f : ℕ → ℂ) (m : ℕ) :
    upper f (m+1) = upper f m + f m * conj (∑ x ∈ range (m+1), f x)
```

- `upper_bound` · line 4208 · unverified · axioms unavailable

```lean
lemma upper_bound (f : ℕ → ℂ) (m : ℕ) : (size f m)^2 ≤ 2*(upper f m).re
```

- `differencing` · line 4218 · unverified · axioms unavailable

```lean
lemma differencing (f : ℕ → ℂ) {m t : ℕ} (h : m ≤ t) :
    (size f m)^2 ≤ 2 * ∑ a ∈ range t, size (diff f a) (m-a)
```

- `cauchy_range` · line 4228 · unverified · axioms unavailable

```lean
lemma cauchy_range (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range t, f i)^2 ≤ t*∑ i ∈ range t, f i^2
```

- `diff4` · line 4232 · unverified · axioms unavailable

```lean
lemma diff4 (f : ℕ → ℂ) {t m : ℕ} (h : m ≤ t) :
    (size f m)^4 ≤ 8*t*∑ a ∈ range t, ∑ b ∈ range t,
       size (diff (diff f a) b) (m-a-b)
```

- `diff8` · line 4247 · unverified · axioms unavailable

```lean
lemma diff8 (f : ℕ → ℂ) (t : ℕ) :
    (size f t)^8 ≤ 128*(t:ℝ)^4*∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c)
```

- `quartic_size` · line 4277 · unverified · axioms unavailable

```lean
lemma quartic_size (k : ZMod N) (t : ℕ) :
    ‖quartic t k‖ = size (monomial k t) t
```

- `third_formula` · line 4283 · unverified · axioms unavailable

```lean
lemma third_formula (k : ZMod N) (t a b c x : ℕ) :
    third k t a b c x = third k t a b c 0 * phase k (24*a*b*c)^x
```

- `third_norm` · line 4292 · unverified · axioms unavailable

```lean
lemma third_norm (k : ZMod N) (t a b c x : ℕ) :
    ‖third k t a b c x‖ = 1
```

- `linear_sum` · line 4296 · unverified · axioms unavailable

```lean
lemma linear_sum (k : ZMod N) (t a b c m : ℕ) :
    size (third k t a b c) m * ‖phase k (24*a*b*c)-1‖ ≤ 2
```

- `linear_pointwise` · line 4304 · unverified · axioms unavailable

```lean
lemma linear_pointwise (k : ZMod N) {t : ℕ} (ht : 0 < t) (a b c H : ℕ) :
    H * size (third k t a b c) (t-a-b-c) ≤
      2*t+(H:ℝ)*t*mass k t (H/t) (24*a*b*c) 0
```

- `linear_total` · line 4325 · unverified · axioms unavailable

```lean
lemma linear_total (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    H * (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (third k t a b c) (t-a-b-c)) ≤ 8*(t:ℝ)^4
```

- `weyl_bound` · line 4341 · unverified · axioms unavailable

```lean
theorem weyl_bound (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    (H:ℝ)*‖quartic t k‖^8 ≤ 1024*(t:ℝ)^8
```

- `arcs_max` · line 4358 · unverified · axioms unavailable

```lean
lemma arcs_max {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t) (N : ℕ) [NeZero N] :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
      ∀ k ∈ (arcs N t H)ᶜ, ‖quartic t k‖ ≤ δ
```

- `major_sum` · line 4373 · unverified · axioms unavailable

```lean
lemma major_sum (S : Finset ℕ) (N : ℕ) [NeZero N] (t H : ℕ) :
    ∑ n ∈ S, major N t H n = (∑ k ∈ arcs N t H, term t S k).re
```

- `energy_log` · line 4378 · unverified · axioms unavailable

```lean
lemma energy_log (t : ℕ) :
    (#(E (t^2)):ℝ) ≤ (t:ℝ)^4 * (17+16*Real.log (2*t^2))
```

- `arc_bound` · line 4387 · unverified · axioms unavailable

```lean
theorem arc_bound {t H : ℕ} (hN : 18*t^4 < N) (hH : 0 < H) (ht : 64*H^4 ≤ t)
    {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hmain : ∀ n ∈ S, (N:ℝ)*(1+B) ≤ major N t H n) :
    H*((#S:ℝ)*B^2)^4 ≤ 1024*(t:ℝ)^24*(17+16*Real.log (2*t^2))^4
```

- `sq_fibre` · line 4418 · unverified · axioms unavailable

```lean
lemma sq_fibre {s : Finset (ZMod p)} (h : ∀ u ∈ s, ∀ v ∈ s, u^2 = v^2) :
    #s ≤ 2
```

- `lines_count` · line 4425 · unverified · axioms unavailable

```lean
lemma lines_count {a b : ZMod p} (ha : a ≠ 0) (h2 : (2:ZMod p) ≠ 0) :
    p-3 ≤ #(lines a b)
```

- `conic_count` · line 4453 · unverified · axioms unavailable

```lean
lemma conic_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-3 ≤ #(conicPts c)
```

- `good_count` · line 4474 · unverified · axioms unavailable

```lean
lemma good_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-7 ≤ #(goodPts c)
```

- `goodX_count` · line 4501 · unverified · axioms unavailable

```lean
lemma goodX_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) : p-4 ≤ #(goodX p n)
```

- `loc_mem` · line 4527 · unverified · axioms unavailable

```lean
lemma loc_mem {n m x b z : ℕ} : (x,b,z) ∈ loc n m ↔
    (x < m ∧ b < m ∧ z < m) ∧ OK n m (x,b,z)
```

- `to_loc` · line 4531 · unverified · axioms unavailable

```lean
lemma to_loc {n : ℕ} (x t u : ZMod p) (h : (t,u) ∈ goodPts (C n x))
    (h2 : (2:ZMod p) ≠ 0) :
    (x.val,((t-1)/2).val,((u-1)/2).val) ∈ loc n p
```

- `prime_count` · line 4562 · unverified · axioms unavailable

```lean
lemma prime_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0) :
    (p-4)*(p-7) ≤ #(loc n p)
```

- `ok_congr` · line 4581 · unverified · axioms unavailable

```lean
lemma ok_congr {n m x b z x' b' z' : ℕ} (h : OK n m (x,b,z))
    (hx : x' ≡ x [MOD m]) (hb : b' ≡ b [MOD m]) (hz : z' ≡ z [MOD m]) :
    OK n m (x',b',z')
```

- `red_mem` · line 4589 · unverified · axioms unavailable

```lean
lemma red_mem {m n x b z : ℕ} (hm : 0 < m) (h : OK n m (x,b,z)) :
    red m (x,b,z) ∈ loc n m
```

- `count_pos` · line 4594 · unverified · axioms unavailable

```lean
lemma count_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 1 ≤ #(loc n m)
```

- `extend` · line 4598 · unverified · axioms unavailable

```lean
lemma extend {n m p x b z : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : OK n m (x,b,z)) :
    ∃ u v : ℕ, (if p = 2 then u else v) = 0 ∧
      OK n (m*p) (x,b+m*u,z+m*v)
```

- `digit` · line 4633 · unverified · axioms unavailable

```lean
lemma digit {x m p i : ℕ} (hx : x < m) (hi : i < p) :
    (x+m*i)%(m*p)/m = i
```

- `residue` · line 4642 · unverified · axioms unavailable

```lean
lemma residue {x m : ℕ} (p i j : ℕ) (hx : x < m) :
    ((x+m*i+m*j)%(m*p))%m = x
```

- `lift_count` · line 4647 · unverified · axioms unavailable

```lean
lemma lift_count {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hm' : 0 < m) :
    #(loc n m)*p^2 ≤ #(loc n (m*p))
```

- `red_crt` · line 4671 · unverified · axioms unavailable

```lean
lemma red_crt {a b x y : ℕ} (h : a.Coprime b) (hx : x < a) (hy : y < b) :
    ∃ k, k ≡ x [MOD a] ∧ k ≡ y [MOD b] ∧
      k%(a*b)%a = x ∧ k%(a*b)%b = y
```

- `crt_count` · line 4681 · unverified · axioms unavailable

```lean
lemma crt_count {a b n : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    #(loc n a)*#(loc n b) ≤ #(loc n (a*b))
```

- `power_linear` · line 4698 · unverified · axioms unavailable

```lean
lemma power_linear (a r : ℕ) : a^r*(a+(r+1)) ≤ (a+1)^(r+1)
```

- `small_power` · line 4709 · unverified · axioms unavailable

```lean
lemma small_power (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 10) :
    p^2*(p-1)^48 ≤ p^48
```

- `large_power` · line 4713 · unverified · axioms unavailable

```lean
lemma large_power (p : ℕ) (hp : 10 < p) :
    p*(p-1)^24 ≤ (p-7)*p^24
```

- `prime_density` · line 4727 · unverified · axioms unavailable

```lean
lemma prime_density (p n : ℕ) (hp : p.Prime) :
    p^2*p.totient^48 ≤ #(loc n p)*p^48
```

- `prime_power_density` · line 4747 · unverified · axioms unavailable

```lean
lemma prime_power_density (p n j : ℕ) (hp : p.Prime) :
    (p^(j+1))^2*(p^(j+1)).totient^48 ≤ #(loc n (p^(j+1)))*(p^(j+1))^48
```

- `uniform_density` · line 4766 · unverified · axioms unavailable

```lean
theorem uniform_density (m n : ℕ) (hm : 0 < m) :
    m^2*m.totient^48 ≤ #(loc n m)*m^48
```

- `fourth_steps` · line 4788 · unverified · axioms unavailable

```lean
lemma fourth_steps {d u t : ℕ} (hd : d ≤ u) (hu : u ≤ 2*t) :
    u^4 ≤ d^4 + 32*t^3*(u-d)
```

- `find_band` · line 4798 · unverified · axioms unavailable

```lean
lemma find_band {t n Q M R : ℕ} (hl : 2*t^4 ≤ n) (hu : n+R < (2*t)^4)
    (hq : Q ≤ t^4) (hM : 32*t^3*M ≤ R) :
    ∃ d, ∀ x, d < x → x ≤ d+M → x ∈ xs t ∧ n < x^4+Q ∧ x^4+Q ≤ n+R
```

- `many_fibres` · line 4822 · unverified · axioms unavailable

```lean
lemma many_fibres {α β : Type} [DecidableEq β] {s : Finset α} (f : α → β)
    (b : Finset β) (k : ℕ) (hk : ∀ j ∈ b, k ≤ #{i ∈ s | f i = j}) :
    #b * k ≤ #s
```

- `count_class` · line 4830 · unverified · axioms unavailable

```lean
lemma count_class {α : Type} {m r : ℕ} (hr : r < m) (d X : ℕ)
    (s : Finset α) (f : ℕ → α) (hf : Function.Injective f)
    (h : ∀ x, d < x → x ≤ d+m*X → x%m = r → f x ∈ s) :
    X ≤ #s
```

- `label_prime` · line 4859 · unverified · axioms unavailable

```lean
lemma label_prime {y m b : ℕ} (hy : y.Prime) (hb : b < m)
    (he : y ≡ b+1 [MOD m]) : (y-1)%m = b
```

- `pool_mem` · line 4865 · unverified · axioms unavailable

```lean
lemma pool_mem {t w n L x y z : ℕ} (hx : x ∈ xs t) (hp : (y,z) ∈ P (t^2))
    (ho : OK n (2*w) (label (2*w) (x,y,z))) (hl : n < x^4+Q (y,z))
    (hu : x^4+Q (y,z) ≤ n+L*w) :
    (x,y,z) ∈ pool t w n L
```

- `small_pair` · line 4881 · unverified · axioms unavailable

```lean
lemma small_pair {y z t : ℕ} (hy : 4*y ≤ t^2) (hz : 4*z ≤ t^2) (h : 0 < z) :
    Q (y,z) ≤ t^4
```

- `pool_bound` · line 4888 · unverified · axioms unavailable

```lean
theorem pool_bound {t w n L X Z A : ℕ} (hl : 2*t^4 ≤ n) (hu : n+L*w < (2*t)^4)
    (hp : ∀ b < 2*w, (b+1).Coprime (2*w) → A ≤ #(ap t (2*w) b))
    (hz : 4*(2*w*Z) ≤ t^2) (hx : 32*t^3*(2*w*X) ≤ L*w) :
    #(loc n (2*w)) * (A*Z*X) ≤ #(pool t w n L)
```

- `count_le` · line 4925 · unverified · axioms unavailable

```lean
lemma count_le (t n : ℕ) : count t n ≤ a n
```

- `pool_sum` · line 4933 · unverified · axioms unavailable

```lean
lemma pool_sum {w : ℕ} (hw : 0 < w) (t n L : ℕ) :
    #(pool t w n L) = ∑ j ∈ Icc 1 L, count t (n+j*w)
```

- `amin_le` · line 4963 · unverified · axioms unavailable

```lean
lemma amin_le {b m : ℕ} (t : ℕ) (hb : b < m) (hc : (b+1).Coprime m) :
    amin t m ≤ #(ap t m b)
```

- `amin_attained` · line 4970 · unverified · axioms unavailable

```lean
lemma amin_attained (t m : ℕ) : ∃ b ∈ range (m+1), (b+1).Coprime m ∧
    amin t m = #(ap t m b)
```

- `ap_bound` · line 4981 · unverified · axioms unavailable

```lean
lemma ap_bound (u m b : ℕ) :
    psiAP ((b+1:ℕ) : ZMod m) u - (Chebyshev.psi u - Chebyshev.theta u) ≤
      (#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}:ℝ)*Real.log u
```

- `eventual_class` · line 5008 · unverified · axioms unavailable

```lean
lemma eventual_class {m b : ℕ} [NeZero m] (hb : (b+1).Coprime m) :
    ∀ᶠ u : ℕ in atTop, (u:ℝ) ≤ 2*m.totient*
      #{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u
```

- `amin_growth` · line 5024 · unverified · axioms unavailable

```lean
lemma amin_growth (m : ℕ) [NeZero m] :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ 32*m.totient*amin t m*Real.log t
```

- `assemble` · line 5053 · unverified · axioms unavailable

```lean
lemma assemble {C A m t Z X L S : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hC : m^2*m.totient^48 ≤ C*m^48)
    (hA : (t:ℝ)^2 ≤ 32*m.totient*A*Real.log t)
    (hZ : t^2 ≤ 8*m*Z) (hX : L ≤ 128*t^3*X) (hS : C*(A*Z*X) ≤ S) :
    (L:ℝ)*t*(m.totient:ℝ)^47 ≤ 32768*(m:ℝ)^47*S*Real.log t
```

- `twice_floor` · line 5072 · unverified · axioms unavailable

```lean
lemma twice_floor {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2*b*(a/b)
```

- `local_mean` · line 5080 · unverified · axioms unavailable

```lean
theorem local_mean {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, ∀ n L : ℕ, 2*t^4 ≤ n → n+L*w < (2*t)^4 → 64*t^3 ≤ L →
      (L:ℝ)*t*((2*w).totient:ℝ)^47 ≤
        32768*((2*w:ℕ):ℝ)^47*(∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ))*Real.log t
```

- `inversion` · line 5114 · unverified · axioms unavailable

```lean
lemma inversion {t n : ℕ} (hN : 18*t^4 < N) (hn : n < N) :
    ∑ k : ZMod N, quartic t k * binary t k * conj (phase k n) = N * (count t n:ℂ)
```

- `one_shift` · line 5122 · unverified · axioms unavailable

```lean
lemma one_shift {n w L t : ℕ} (hN : 18*t^4 < N) (hn : n+L*w < N) :
    ∑ k : ZMod N, coeff t w L k * conj (phase k n) =
      (N:ℂ)*((∑ j ∈ Icc 1 L, (count t (n+j*w):ℂ)) - L*count t n)
```

- `lower` · line 5140 · unverified · axioms unavailable

```lean
lemma lower {C : ℝ} {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n+L*w < N)
    (hbad : ∀ n ∈ S, (a n:ℝ) ≤ C) {B : ℝ}
    (hh : ∀ n ∈ S, (L:ℝ)*C+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (#S:ℝ)*(N*B) ≤ (∑ k : ZMod N, coeff t w L k * conj (wave S id k)).re
```

- `variance` · line 5154 · unverified · axioms unavailable

```lean
theorem variance {C : ℝ} {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n+L*w < N) (hbad : ∀ n ∈ S, (a n:ℝ) ≤ C) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ n ∈ S, (L:ℝ)*C+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2
```

- `kernel_norm` · line 5171 · unverified · axioms unavailable

```lean
lemma kernel_norm (w L : ℕ) (k : ZMod N) : ‖kernel w L k‖ ≤ 2*L
```

- `outside` · line 5179 · unverified · axioms unavailable

```lean
theorem outside {t H : ℕ} (hN : 18*t^4 < N) (ht : 64*H^4 ≤ t) (hH : 0 < H) (w L : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
    ∑ k ∈ (arcs N t H)ᶜ, ‖coeff t w L k‖^2 ≤
      (2*L*δ)^2 * (N*((t:ℝ)^4 * (17+16*Real.log (2*t^2))))
```

- `all_variance` · line 5201 · unverified · axioms unavailable

```lean
theorem all_variance {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ C : ℝ, ∀ {N : ℕ} [NeZero N], 18*t^4 < N →
      ∀ {L : ℕ}, 64*t^3 ≤ L → L*w < t^4 → ∀ {S : Finset ℕ},
        (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ (a n:ℝ) ≤ C) →
        ∀ {B : ℝ}, 0 ≤ B →
        32768*((2*w:ℕ):ℝ)^47*((L:ℝ)*C+B)*Real.log t ≤ (L:ℝ)*t*((2*w).totient:ℝ)^47 →
        (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2
```

- `grid_bound` · line 5231 · unverified · axioms unavailable

```lean
lemma grid_bound (q : ℕ) : #(q.divisorsAntidiagonal.biUnion grid) ≤ 6*q*#q.divisors
```

- `pair_bound` · line 5258 · unverified · axioms unavailable

```lean
lemma pair_bound (q : ℕ) (hq : 0 < q) : #(pairs q) ≤ 6*q*#q.divisors
```

- `totient_lower` · line 5288 · unverified · axioms unavailable

```lean
lemma totient_lower (q : ℕ) (hq : 0 < q) : q ≤ #q.divisors*q.totient
```

- `pg_bound` · line 5299 · unverified · axioms unavailable

```lean
lemma pg_bound {t q : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) (a : ℕ) :
    (q:ℝ)*#(pg t q a)*Real.log t ≤ 170*(t:ℝ)^2*#q.divisors
```

- `coll_residue` · line 5327 · unverified · axioms unavailable

```lean
lemma coll_residue {q t p r : ℕ} (hq : 0 < q) (h : (p,r) ∈ pcoll t q) :
    (p%q,r%q) ∈ pairs q
```

- `pcoll_bound` · line 5344 · unverified · axioms unavailable

```lean
lemma pcoll_bound {q t : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) :
    (q:ℝ)*#(pcoll t q)*(Real.log t)^2 ≤ 173400*(t:ℝ)^4*(#q.divisors:ℝ)^3
```

- `centre_phase` · line 5378 · unverified · axioms unavailable

```lean
lemma centre_phase (hd : q ∣ N) (a : ZMod q) (j : ℕ) :
    phase (centre N a) j = phase a j
```

- `phase_freq` · line 5389 · unverified · axioms unavailable

```lean
lemma phase_freq (k l : ZMod N) (j : ℕ) :
    phase (k+l) j = phase k j * phase l j
```

- `phase_reduced` · line 5393 · unverified · axioms unavailable

```lean
lemma phase_reduced (k : ZMod N) (x : ℕ) : phase k (x%N) = phase k x
```

- `ortho_mod` · line 5396 · unverified · axioms unavailable

```lean
lemma ortho_mod (x y : ℕ) :
    ∑ k : ZMod q, phase k x * conj (phase k y) = if x ≡ y [MOD q] then (q:ℂ) else 0
```

- `binary_split` · line 5407 · unverified · axioms unavailable

```lean
lemma binary_split (t : ℕ) (k : ZMod N) : binary t k = primeSum t k * triSum t k
```

- `prime_pair` · line 5410 · unverified · axioms unavailable

```lean
lemma prime_pair (hd : q ∣ N) (b : ZMod N) (x y : ℕ) :
    ‖∑ a : ZMod q, phase (centre N a + b) x * conj (phase (centre N a + b) y)‖ =
    if x ≡ y [MOD q] then (q:ℝ) else 0
```

- `prime_average` · line 5422 · unverified · axioms unavailable

```lean
lemma prime_average (hd : q ∣ N) (b : ZMod N) (t : ℕ) :
    ∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2 ≤ (q:ℝ)*#(pcoll t q)
```

- `primes_on_arcs` · line 5441 · unverified · axioms unavailable

```lean
theorem primes_on_arcs (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2)*(Real.log t)^2 ≤
      173400*(t:ℝ)^4*(#q.divisors:ℝ)^3
```

- `translate` · line 5453 · unverified · axioms unavailable

```lean
lemma translate (f : ℕ → ℂ) (d n : ℕ) :
    (∑ j ∈ range n, f (d+j)) + ∑ j ∈ range d, f j =
    (∑ j ∈ range d, f (n+j)) + ∑ j ∈ range n, f j
```

- `period_sum` · line 5458 · unverified · axioms unavailable

```lean
lemma period_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range n, f (d+j) = ∑ j ∈ range n, f j
```

- `repeat_sum` · line 5464 · unverified · axioms unavailable

```lean
lemma repeat_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range (d*n), f j = (d:ℂ)*∑ j ∈ range n, f j
```

- `is_periodic` · line 5476 · unverified · axioms unavailable

```lean
lemma is_periodic (a : ZMod q) {x y : ℕ} (h : x ≡ y [MOD q]) :
    phase a x = phase a y
```

- `four_period` · line 5479 · unverified · axioms unavailable

```lean
lemma four_period (a : ZMod q) (j : ℕ) : phase a ((q+j)^4) = phase a (j^4)
```

- `tri_add` · line 5482 · unverified · axioms unavailable

```lean
lemma tri_add (i j : ℕ) : tri (i+j) = tri i+tri j+i*j
```

- `tri_period` · line 5485 · unverified · axioms unavailable

```lean
lemma tri_period (a : ZMod q) (j : ℕ) : phase a (tri (2*q+j)) = phase a (tri j)
```

- `phase_one` · line 5492 · unverified · axioms unavailable

```lean
lemma phase_one {a : ZMod q} (ha : IsUnit a) (h : ℕ) :
    phase a h = 1 ↔ q ∣ h
```

- `triangular_corr` · line 5498 · unverified · axioms unavailable

```lean
lemma triangular_corr (a : ZMod q) (h : ℕ) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) =
    phase a (tri h) * ∑ z ∈ range (2*q), phase a h ^ z
```

- `triangular_zero` · line 5508 · unverified · axioms unavailable

```lean
lemma triangular_zero {a : ZMod q} (ha : IsUnit a) (h : ℕ) (hh : ¬q ∣ h) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) = 0
```

- `triangular_energy` · line 5516 · unverified · axioms unavailable

```lean
lemma triangular_energy (a : ZMod q) :
    ((‖∑ j ∈ range (2*q), phase a (tri j)‖^2:ℝ):ℂ) =
    ∑ h ∈ range (2*q), ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z))
```

- `triangular_bound` · line 5525 · unverified · axioms unavailable

```lean
lemma triangular_bound {a : ZMod q} (ha : IsUnit a) :
    q*‖G2 a‖^2 ≤ 1
```

- `avg_bound` · line 5553 · unverified · axioms unavailable

```lean
lemma avg_bound {n : ℕ} {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖average n f‖ ≤ 1
```

- `quartic_period` · line 5561 · unverified · axioms unavailable

```lean
lemma quartic_period (a : ZMod q) {t : ℕ} (hd : q ∣ t) :
    quartic t a = (t:ℂ)*G4 a
```

- `large_multiple` · line 5575 · unverified · axioms unavailable

```lean
lemma large_multiple {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H) (hhq : 24*H^7 < q) :
    ∃ t, 64*H^4 ≤ t ∧ q ∣ t ∧ ¬ Near a t H
```

- `small_denominator` · line 5596 · unverified · axioms unavailable

```lean
lemma small_denominator {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
    (hhq : 24*H^7 < q) : (H:ℝ)*‖G4 a‖^8 ≤ 1024
```

- `complete_fourth` · line 5607 · unverified · axioms unavailable

```lean
theorem complete_fourth {a : ZMod q} (ha : IsUnit a) :
    (q:ℝ)*‖G4 a‖^56 ≤ scale
```

- `norm_sum_unit` · line 5637 · unverified · axioms unavailable

```lean
lemma norm_sum_unit {α : Type} {f : α → ℂ} (s : Finset α) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ #s
```

- `shift` · line 5641 · unverified · axioms unavailable

```lean
lemma shift (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) (d n : ℕ) :
    ‖(∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j)‖ ≤ 2*d
```

- `shift_slow` · line 5654 · unverified · axioms unavailable

```lean
lemma shift_slow (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    (d n : ℕ) {E : ℝ} (hn : 0 < n)
    (he : ∀ j < n, (n:ℝ)*‖g (d+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - ∑ j ∈ range n, f (d+j)*g j‖ ≤ 2*d+E
```

- `blocks` · line 5670 · unverified · axioms unavailable

```lean
lemma blocks (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hp : ∀ i, f (d+i) = f i)
    {E : ℝ} (he : ∀ h < d, ∀ j < n, (n:ℝ)*‖g (h+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - average d f * ∑ j ∈ range n, g j‖ ≤ 2*d+E
```

- `phase_step` · line 5693 · unverified · axioms unavailable

```lean
lemma phase_step (k : ZMod N) {x y : ℕ} (h : x ≤ y) :
    ‖phase k y-phase k x‖ ≤ ((y-x:ℕ):ℝ)*‖phase k 1-1‖
```

- `phase_error` · line 5700 · unverified · axioms unavailable

```lean
lemma phase_error (k : ZMod N) {n t x y A : ℕ} {R : ℝ}
    (h : x ≤ y) (hxy : n*(y-x) ≤ A*t^4)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) :
    (n:ℝ)*‖phase k y-phase k x‖ ≤ A*R
```

- `wave_blocks` · line 5712 · unverified · axioms unavailable

```lean
lemma wave_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) (p : ℕ → ℕ)
    {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (l : ℕ)
    (hp : ∀ i, phase a (p (T+i)) = phase a (p i)) {E : ℝ}
    (he : ∀ h < T, ∀ j < n, (n:ℝ)*‖phase b (p (l+(h+j)))-phase b (p (l+j))‖ ≤ E) :
    ‖wave (Ico l (l+n)) p (centre N a+b) -
       average T (fun i => phase a (p i))*wave (Ico l (l+n)) p b‖ ≤ 2*T+E
```

- `quartic_blocks` · line 5724 · unverified · axioms unavailable

```lean
lemma quartic_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖quartic t (centre N a+b)-G4 a*quartic t b‖ ≤ 2*q+↑(256*q:ℕ)*R
```

- `triangular_blocks` · line 5739 · unverified · axioms unavailable

```lean
lemma triangular_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖triSum t (centre N a+b)-G2 a*triSum t b‖ ≤ 2*↑(2*q:ℕ)+↑(6*q:ℕ)*R
```

- `wave_norm` · line 5758 · unverified · axioms unavailable

```lean
lemma wave_norm {α : Type} (A : Finset α) (f : α → ℕ) (k : ZMod N) :
    ‖wave A f k‖ ≤ #A
```

- `quartic_norm` · line 5761 · unverified · axioms unavailable

```lean
lemma quartic_norm (t : ℕ) (k : ZMod N) : ‖quartic t k‖ ≤ t
```

- `tri_norm` · line 5764 · unverified · axioms unavailable

```lean
lemma tri_norm (t : ℕ) (k : ZMod N) : ‖triSum t k‖ ≤ (t:ℝ)^2
```

- `prime_norm` · line 5768 · unverified · axioms unavailable

```lean
lemma prime_norm (t : ℕ) (k : ZMod N) : ‖primeSum t k‖ ≤ (t:ℝ)^2
```

- `delta_formula` · line 5789 · unverified · axioms unavailable

```lean
lemma delta_formula (x : ℕ) : delta x = 4*x^3+6*x^2+4*x+1
```

- `delta_pos` · line 5793 · unverified · axioms unavailable

```lean
lemma delta_pos (x : ℕ) : 0 < delta x
```

- `delta_lower` · line 5795 · unverified · axioms unavailable

```lean
lemma delta_lower (x : ℕ) : x^3 ≤ delta x
```

- `delta_mono` · line 5797 · unverified · axioms unavailable

```lean
lemma delta_mono : Monotone delta
```

- `slab_size` · line 5802 · unverified · axioms unavailable

```lean
lemma slab_size (x : ℕ) : #(slab x) = delta x
```

- `part_norm` · line 5804 · unverified · axioms unavailable

```lean
lemma part_norm (x : ℕ) (k : ZMod N) : ‖part x k‖ ≤ 1
```

- `smooth_norm` · line 5809 · unverified · axioms unavailable

```lean
lemma smooth_norm (t : ℕ) (k : ZMod N) : ‖smooth t k‖ ≤ t
```

- `smooth_error` · line 5812 · unverified · axioms unavailable

```lean
lemma smooth_error {t : ℕ} (k : ZMod N) {R : ℝ} (ht : 0 < t)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) : ‖quartic t k - smooth t k‖ ≤ 32*R
```

- `disjoint_slabs` · line 5842 · unverified · axioms unavailable

```lean
lemma disjoint_slabs {x y i : ℕ} (hx : i ∈ slab x) (hy : i ∈ slab y) : x = y
```

- `slab_N` · line 5851 · unverified · axioms unavailable

```lean
lemma slab_N {t x : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t) :
    ∀ i ∈ slab x, i < N
```

- `part_disjoint` · line 5858 · unverified · axioms unavailable

```lean
lemma part_disjoint {t x y : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t)
    (hy : y ∈ xs t) (he : y ≠ x) :
    ∑ k : ZMod N, part x k * conj (part y k) = 0
```

- `smooth_inner` · line 5872 · unverified · axioms unavailable

```lean
lemma smooth_inner {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖smooth t k‖^2 = ∑ x ∈ xs t, ∑ k : ZMod N, ‖part x k‖^2
```

- `smooth_energy` · line 5882 · unverified · axioms unavailable

```lean
lemma smooth_energy {t : ℕ} (hN : 18*t^4 < N) (ht : 0 < t) :
    (t:ℝ)^2*∑ k : ZMod N, ‖smooth t k‖^2 ≤ N
```

- `endpoints` · line 5899 · unverified · axioms unavailable

```lean
lemma endpoints (k : ZMod N) (x : ℕ) : part x k*(phase k 1-1) =
    (phase k ((x+1)^4)-phase k (x^4))/(delta x:ℂ)
```

- `variation` · line 5907 · unverified · axioms unavailable

```lean
lemma variation {t u : ℕ} (hu : t ≤ u) (k : ZMod N) :
    ‖(∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ)‖ ≤
      2/(delta t:ℝ) - 1/(delta u:ℝ)
```

- `smooth_derivative` · line 5934 · unverified · axioms unavailable

```lean
lemma smooth_derivative (t : ℕ) (k : ZMod N) :
    (t:ℝ)^3*‖smooth t k*(phase k 1-1)‖ ≤ 2
```

- `shift_est` · line 5948 · unverified · axioms unavailable

```lean
lemma shift_est {s : ℕ} (hs : s < N) (t : ℕ) :
    (t:ℝ)^6*∑ k : ZMod N, ‖smooth t k*(phase k s-1)‖^2 ≤ 4*N*s
```

- `small_kernel` · line 5968 · unverified · axioms unavailable

```lean
lemma small_kernel {t L w : ℕ} (hw : L*w < N) :
    (t:ℝ)^6 * ∑ b : ZMod N, ‖smooth t b*kernel w L b‖^2 ≤ 4*N*(L:ℝ)^2*(L*w:ℝ)
```

- `centre_kernel` · line 5988 · unverified · axioms unavailable

```lean
lemma centre_kernel (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {w : ℕ}
    (hw : q ∣ w) (L : ℕ) : kernel w L (centre N a+b) = kernel w L b
```

- `div_exists` · line 6003 · unverified · axioms unavailable

```lean
lemma div_exists (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ q : ℕ, 0 < j → (#q.divisors:ℝ)^j ≤ c*q
```

- `rc_nonneg` · line 6012 · unverified · axioms unavailable

```lean
lemma rc_nonneg (j : ℕ) : 0 ≤ rc j
```

- `C_nonneg` · line 6013 · unverified · axioms unavailable

```lean
lemma C_nonneg : 0 ≤ C
```

- `root_pos` · line 6015 · unverified · axioms unavailable

```lean
lemma root_pos (q : ℕ) (hq : 0 < q) : 0 < root q
```

- `den_pos` · line 6016 · unverified · axioms unavailable

```lean
lemma den_pos (q : ℕ) (hq : 0 < q) : 0 < den q
```

- `root_pow` · line 6018 · unverified · axioms unavailable

```lean
lemma root_pow (q : ℕ) : (root q)^56 = q
```

- `div_cast` · line 6022 · unverified · axioms unavailable

```lean
lemma div_cast (q j : ℕ) (hj : 0 < j) : (#q.divisors:ℝ)^j ≤ rc j*q
```

- `absorb` · line 6025 · unverified · axioms unavailable

```lean
lemma absorb {x D : ℝ} (hx : 0 ≤ x) (_hD : 0 ≤ D)
    (hd : D^168 ≤ rc 168*q) (hh : q*x^56 ≤ scale) :
    root q*D^3*x^2 ≤ C
```

- `complete` · line 6044 · unverified · axioms unavailable

```lean
lemma complete {a : ZMod q} (ha : IsUnit a) :
    den q * (#q.divisors:ℝ)^3 * (‖G4 a‖^2*‖G2 a‖^2) ≤ C
```

- `units_mem` · line 6059 · unverified · axioms unavailable

```lean
lemma units_mem {a : ZMod q} : a ∈ units q ↔ IsUnit a
```

- `local_bound` · line 6066 · unverified · axioms unavailable

```lean
theorem local_bound (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖localTerm t a b‖^2 ≤
      173400*C*(t:ℝ)^4
```

- `combine_error` · line 6093 · unverified · axioms unavailable

```lean
lemma combine_error {u v r s : ℂ} {A B X Y : ℝ} (ha : ‖u-r‖ ≤ A)
    (hb : ‖v-s‖ ≤ B) (hx : ‖r‖ ≤ X) (hy : ‖v‖ ≤ Y) :
    ‖u*v-r*s‖ ≤ A*Y+X*B
```

- `model_error` · line 6105 · unverified · axioms unavailable

```lean
lemma model_error {t : ℕ} (w L : ℕ) (hd : q ∣ N) (a : ZMod q) (b : ZMod N)
    (hqt : q ≤ t) {R : ℝ} (hr : 1 ≤ R) (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖coeff t w L (centre N a+b)-model t w L a b‖ ≤ 600*q*R*(t:ℝ)^4*L
```

- `fluctuation_nn` · line 6152 · unverified · axioms unavailable

```lean
lemma fluctuation_nn (t w L q : ℕ) (b : ZMod N) : 0 ≤ fluctuation t w L q b
```

- `fluctuation_le` · line 6156 · unverified · axioms unavailable

```lean
lemma fluctuation_le (hd : q ∣ N) (t w L : ℕ) (b : ZMod N) (a : ZMod q) :
    ‖model t w L a b‖^2 ≤ ‖localTerm t a b‖^2*(t:ℝ)^4*fluctuation t w L q b
```

- `fluctuation_energy` · line 6171 · unverified · axioms unavailable

```lean
lemma fluctuation_energy {t w L : ℕ} (hN : 18*t^4 < N) (ht : 0 < t)
    (hw : L*w < t^4) {q : ℕ} {η : ℝ} (_hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (t:ℝ)^2 * ∑ b : ZMod N, fluctuation t w L q b ≤ 4*N*(L:ℝ)^2*η
```

- `model_at_offset` · line 6197 · unverified · axioms unavailable

```lean
lemma model_at_offset {t : ℕ} (ht : 1 < t) (w L : ℕ) (hd : q ∣ N)
    (hqt : q ≤ t) (b : ZMod N) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖model t w L a b‖^2 ≤
      173400*C*(t:ℝ)^8*fluctuation t w L q b
```

- `baseMass_nn` · line 6212 · unverified · axioms unavailable

```lean
lemma baseMass_nn (N t L : ℕ) : 0 ≤ baseMass N t L
```

- `model_total` · line 6214 · unverified · axioms unavailable

```lean
theorem model_total {t w L : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hd : q ∣ N) (hqt : q ≤ t) {η : ℝ} (hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * (∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) ≤
      693600*C*baseMass N t L*(η/den q)
```

- `phase_sub` · line 6234 · unverified · axioms unavailable

```lean
lemma phase_sub (k l : ZMod N) (j : ℕ) :
    phase (k-l) j = phase k j * conj (phase l j)
```

- `mean_geom` · line 6238 · unverified · axioms unavailable

```lean
lemma mean_geom (hd : q ∣ N) (k : ZMod N) :
    ∑ a : ZMod q, wave (range q) id (k-centre N a) = q
```

- `approx` · line 6251 · unverified · axioms unavailable

```lean
lemma approx (hd : q ∣ N) (k : ZMod N) :
    ∃ a : ZMod q, ‖phase (k-centre N a) 1-1‖ ≤ ‖phase k q-1‖
```

- `reduce_centre` · line 6272 · unverified · axioms unavailable

```lean
lemma reduce_centre (hd : q ∣ N) (a : ZMod q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ∃ u : ZMod r, IsUnit u ∧ centre N u = centre N a
```

- `piece_eq` · line 6299 · unverified · axioms unavailable

```lean
lemma piece_eq (t R : ℕ) : piece N t R q =
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1
```

- `cover` · line 6303 · unverified · axioms unavailable

```lean
lemma cover {t H : ℕ} (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    arcs N t H ⊆ (Icc 1 (24*H^7)).biUnion (fun d => piece N t (216*H^15) d)
```

- `offset_large` · line 6321 · unverified · axioms unavailable

```lean
lemma offset_large {t R D : ℕ} (ht : 0 < t) (hD : 2*R*D ≤ t^4)
    (b : ZMod N) (hb : b ∈ offsets N t R) :
    (D:ℝ) ≤ 2*‖wave (range D) id b‖
```

- `offset_count` · line 6341 · unverified · axioms unavailable

```lean
lemma offset_count {t R : ℕ} (hN : 18*t^4 < N) (hr : 0 < R) (ht : 2*R ≤ t^4) :
    (#(offsets N t R):ℝ)*(t:ℝ)^4 ≤ 16*N*R
```

- `sum_cover` · line 6370 · unverified · axioms unavailable

```lean
lemma sum_cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α)
    (U : α → Finset β) (h : s ⊆ I.biUnion U) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s, f b ≤ ∑ i ∈ I, ∑ b ∈ U i, f b
```

- `sum_over_image` · line 6385 · unverified · axioms unavailable

```lean
lemma sum_over_image {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a)
```

- `cost` · line 6392 · unverified · axioms unavailable

```lean
lemma cost {t w L R : ℕ} (hd : q ∣ N) (hqt : q ≤ t) (hr : 0 < R) :
    ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
     2*(∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) +
     2*#(offsets N t R)*q*(600*q*R*(t:ℝ)^4*L)^2
```

- `piece_bound` · line 6426 · unverified · axioms unavailable

```lean
lemma piece_bound {t w L R Q : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hw : L*w < t^4)
    (hd : q ∣ N) (hqQ : q ≤ Q) (hQt : Q ≤ t) (hr : 0 < R) (hr' : 2*R ≤ t^4)
    {η : ℝ} (hη : 0 ≤ η) (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(η/den q)+remainder Q R t)
```

- `eta_nn` · line 6446 · unverified · axioms unavailable

```lean
lemma eta_nn (K q : ℕ) : 0 ≤ eta K q
```

- `major_sum_bound` · line 6448 · unverified · axioms unavailable

```lean
theorem major_sum_bound {t w L H K : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hQt : 24*H^7 ≤ t) (hH : 0 < H)
    (hr : 2*(216*H^15) ≤ t^4) (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    (Real.log t)^2 * ∑ k ∈ arcs N t H, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(∑ q ∈ Icc 1 (24*H^7), eta K q/den q)+
        ↑(24*H^7:ℕ)*remainder (24*H^7) (216*H^15) t)
```

- `series_nn` · line 6490 · unverified · axioms unavailable

```lean
lemma series_nn : 0 ≤ series
```

- `gain_pos` · line 6491 · unverified · axioms unavailable

```lean
lemma gain_pos {K : ℕ} (hk : 0 < K) : 0 < gain K
```

- `gain_pow` · line 6493 · unverified · axioms unavailable

```lean
lemma gain_pow (K : ℕ) : gain K ^ 112 = K
```

- `gain_mono` · line 6497 · unverified · axioms unavailable

```lean
lemma gain_mono : Monotone gain
```

- `gain_ge` · line 6501 · unverified · axioms unavailable

```lean
lemma gain_ge {K : ℕ} (h : 0 < K) : 1 ≤ gain K
```

- `eta_le` · line 6504 · unverified · axioms unavailable

```lean
lemma eta_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
    gain K * eta K q ≤ gain q
```

- `sum_eta` · line 6518 · unverified · axioms unavailable

```lean
lemma sum_eta {K : ℕ} (hK : 0 < K) (Q : ℕ) :
    gain K * (∑ q ∈ Icc 1 Q, eta K q / den q) ≤ series
```

- `size_conditions` · line 6544 · unverified · axioms unavailable

```lean
lemma size_conditions {m t : ℕ} (hm : 1 ≤ m) (h : 432*m^1462 ≤ t) :
    64*(m^20)^4 ≤ t ∧ Q m ≤ t ∧ 2*R m ≤ t^4
```

- `remainder_small` · line 6553 · unverified · axioms unavailable

```lean
lemma remainder_small {m t : ℕ} (ht : 1 < t) (h : 432*m^1462 ≤ t)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (htg : costConst*G ≤ t) :
    G*(Q m:ℝ)*remainder (Q m) (R m) t ≤ 1
```

- `log_factor` · line 6567 · unverified · axioms unavailable

```lean
lemma log_factor {m t : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log t ≤ 2*m) :
    17+16*Real.log (2*(t:ℝ)^2) ≤ 100*m
```

- `minor_small` · line 6575 · unverified · axioms unavailable

```lean
lemma minor_small {t m : ℕ} (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G δ : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (he : ((m^20:ℕ):ℝ)*δ^8 ≤ 1024*(t:ℝ)^8) :
    G*(Real.log t)^2*4*δ^2*(17+16*Real.log (2*t^2)) ≤ (t:ℝ)^2
```

- `bound_pos` · line 6598 · unverified · axioms unavailable

```lean
lemma bound_pos : 0 < bound
```

- `minor_total` · line 6603 · unverified · axioms unavailable

```lean
lemma minor_total {t m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (hs : 64*(m^20)^4 ≤ t) (w L : ℕ) :
    G * (Real.log t)^2 * ∑ k ∈ (arcs N t (m^20))ᶜ, ‖coeff t w L k‖^2 ≤ baseMass N t L
```

- `total` · line 6613 · unverified · axioms unavailable

```lean
theorem total {t w L K m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hd : ∀ q ∈ Icc 1 (Q m), q ∣ N)
    (hm : 1 ≤ m) (hs : 432*m^1462 ≤ t) (hl : Real.log t ≤ 2*m)
    (hmg : 9600*gain K ≤ m) (htg : costConst*gain K ≤ t) :
    gain K*(Real.log t)^2*(∑ k : ZMod N, ‖coeff t w L k‖^2) ≤ baseMass N t L*bound
```

- `large_log` · line 6636 · unverified · axioms unavailable

```lean
lemma large_log (G : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ 432*m^1462 ≤ t ∧ Real.log t ≤ 2*m ∧
      9600*G ≤ m ∧ costConst*G ≤ t
```

- `loss_pos` · line 6660 · unverified · axioms unavailable

```lean
lemma loss_pos {w : ℕ} (hw : 0 < w) : 0 < loss w
```

- `loss_log` · line 6665 · unverified · axioms unavailable

```lean
lemma loss_log {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, loss w*Real.log t ≤ t
```

- `threshold` · line 6676 · unverified · axioms unavailable

```lean
lemma threshold {w : ℕ} (hw : 0 < w) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ 15*t^4 → a n ^ (4*k+1) ≤ n^k →
      (a n : ℝ) ≤ t/(loss w*Real.log t)
```

- `surplus` · line 6702 · unverified · axioms unavailable

```lean
lemma surplus {w t : ℕ} (hw : 0 < w) (ht : 1 < t)
    (L : ℕ) :
    32768*((2*w:ℕ):ℝ)^47*((L:ℝ)*(t/(loss w*Real.log t))+(L:ℝ)*t/(loss w*Real.log t))*Real.log t ≤
      (L:ℝ)*t*((2*w).totient:ℝ)^47
```

- `cancel` · line 6714 · unverified · axioms unavailable

```lean
lemma cancel {t L w K s : ℕ} (ht : 1 < t) (hw : 0 < w) (hL : 0 < L)
    (h : gain K*(Real.log t)^2*((N:ℝ)*s*(L*t/(loss w*Real.log t))^2) ≤
      baseMass N t L*bound) :
    gain K*s ≤ (t:ℝ)^4*(loss w)^2*bound
```

- `scaled_count` · line 6726 · unverified · axioms unavailable

```lean
theorem scaled_count (k : ℕ) {K w : ℕ} (hK : 0 < K) (hw : 0 < w)
    (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ^ (4*k+1) ≤ n^k) →
      gain K*#S ≤ (t:ℝ)^4*(loss w)^2*bound
```

- `find_A` · line 6759 · unverified · axioms unavailable

```lean
lemma find_A (u : ℝ) : ∃ A : ℕ, 0 < A ∧ u ≤ harmonic A
```

- `harmonic_sum` · line 6767 · unverified · axioms unavailable

```lean
lemma harmonic_sum (A : ℕ) : ∑ i ∈ Icc 1 A, 1/(i:ℝ) = harmonic A
```

- `large_primes` · line 6772 · unverified · axioms unavailable

```lean
lemma large_primes {A K : ℕ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ A < p ∧ p ≤ K) :
    (∑ p ∈ P, 1/(p:ℝ))*(harmonic A:ℝ) ≤ 1+Real.log ↑(K*A)
```

- `euler` · line 6804 · unverified · axioms unavailable

```lean
lemma euler (m : ℕ) (hm : 0 < m) :
    Real.log ((m:ℝ)/m.totient) =
      ∑ p ∈ m.primeFactors, Real.log ((p:ℝ)/((p-1:ℕ):ℝ))
```

- `log_factor_le` · line 6821 · unverified · axioms unavailable

```lean
lemma log_factor_le {p : ℕ} (h : p.Prime) :
    Real.log ((p:ℝ)/((p-1:ℕ):ℝ)) ≤ 2*(1/(p:ℝ))
```

- `harmonic_total` · line 6830 · unverified · axioms unavailable

```lean
lemma harmonic_total {A K : ℕ} (hK : 2 ≤ K) (hA : 0 < A)
    (J : ℕ) (hJ : 2*J ≤ (harmonic A:ℝ)) :
    (2:ℝ)*J*(∑ p ∈ (2*K.factorial).primeFactors, 1/(p:ℝ)) ≤
      2*J*(harmonic A:ℝ)+1+Real.log A+Real.log K
```

- `ratio_pos` · line 6858 · unverified · axioms unavailable

```lean
lemma ratio_pos (K : ℕ) : 0 < ratio K
```

- `ratio_growth` · line 6863 · unverified · axioms unavailable

```lean
theorem ratio_growth (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 2 ≤ K → (ratio K)^J ≤ c*K
```

- `choose_K` · line 6882 · unverified · axioms unavailable

```lean
lemma choose_K {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ (loss K.factorial)^2*bound ≤ ε*gain K
```

- `sparse_in_box` · line 6910 · unverified · axioms unavailable

```lean
theorem sparse_in_box (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ^ (4*k+1) ≤ n^k) →
      (#S:ℝ) ≤ ε*(t:ℝ)^4
```

- `choose_box` · line 6927 · unverified · axioms unavailable

```lean
lemma choose_box {T n : ℕ} (hT : 3 ≤ T) (h : 3*T^4 ≤ n) :
    ∃ t, T ≤ t ∧ 3*t^4 ≤ n ∧ n ≤ 15*t^4
```

- `interval_count` · line 6941 · unverified · axioms unavailable

```lean
lemma interval_count (k : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ B : ℝ, ∀ n : ℕ, (#(bad k n):ℝ) ≤ B+ε*n
```

- `growth_density` · line 6972 · unverified · axioms unavailable

```lean
theorem growth_density (k : ℕ) :
    Tendsto (fun n : ℕ => (#(bad k n):ℝ)/n) atTop (𝓝 0)
```

- `density_zero` · line 6984 · unverified · axioms unavailable

```lean
theorem density_zero :
    Tendsto (fun n : ℕ => (#{i ∈ range n | a i ≤ 1}:ℝ)/n) atTop (𝓝 0)
```

- `phase_sym` · line 6998 · unverified · axioms unavailable

```lean
lemma phase_sym (k : ZMod m) (u v : ℕ) :
    phase k (u*v) = phase (u:ZMod m) ((v:ZMod m)*k).val
```

- `small_inj` · line 7003 · unverified · axioms unavailable

```lean
lemma small_inj {S : ℕ} {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ x+S)
    (he : (x:ZMod m)*k = y*k) : y ≤ x
```

- `bil_sq` · line 7020 · unverified · axioms unavailable

```lean
lemma bil_sq {A B : Finset ℕ} {S : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) :
    ‖bil A B k‖^2 ≤ (#A:ℝ)*m*#B
```

- `geom_large` · line 7056 · unverified · axioms unavailable

```lean
lemma geom_large {S : ℕ} {k : ZMod m} (hs : 1 < (S:ℝ)*‖phase k 1-1‖) (D : ℕ) :
    ‖geom D k‖ ≤ 2*S
```

- `point_bound` · line 7069 · unverified · axioms unavailable

```lean
lemma point_bound {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3)
    {k : ZMod m} (hk : k ≠ 0) :
    4*(m:ℝ)*‖bil A B k‖*‖geom D k‖^2 ≤ (#A:ℝ)*#B*D^3
```

- `expansion` · line 7106 · unverified · axioms unavailable

```lean
lemma expansion (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :
    component A B D n c k =
      ∑ u ∈ allSix A B D, phase k (total c u)*conj (phase k n)
```

- `ortho_total` · line 7113 · unverified · axioms unavailable

```lean
lemma ortho_total (A B : Finset ℕ) (D n c : ℕ) :
    ∑ k : ZMod m, component A B D n c k = (m:ℂ)*#(hits A B D m n c)
```

- `count_hits` · line 7122 · unverified · axioms unavailable

```lean
lemma count_hits {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D^4 ≤ 2*m*#(hits A B D m n c)
```

- `hit_cost` · line 7170 · unverified · axioms unavailable

```lean
lemma hit_cost {D : ℕ} (hd : D ≤ m) (A B : Finset ℕ) (n c : ℕ) :
    #(hits A B D m n c) ≤ #(found A B D m n c)*D^3
```

- `many_pairs` · line 7187 · unverified · axioms unavailable

```lean
theorem many_pairs {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m) (hp : 0 < D)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D ≤ 2*m*#(found A B D m n c)
```

- `found_mem` · line 7196 · unverified · axioms unavailable

```lean
lemma found_mem {A B : Finset ℕ} {u v D n c : ℕ} (h : (u,v) ∈ found A B D m n c) :
    u ∈ A ∧ v ∈ B ∧ ∃ r ≤ 4*D, c+u*v+r ≡ n [MOD m]
```

- `save` · line 7211 · unverified · axioms unavailable

```lean
lemma save {c t i j : ℕ} (ht : 10^10 ≤ t) (hc : c ≤ 10^10) (h : i < j) :
    c*t^i ≤ t^j
```

- `U_eq` · line 7218 · unverified · axioms unavailable

```lean
lemma U_eq {p : ℕ} (h : 0 < p) : U p+p=p^2
```

- `U_le` · line 7221 · unverified · axioms unavailable

```lean
lemma U_le (p : ℕ) : U p ≤ p^2
```

- `U_mono` · line 7223 · unverified · axioms unavailable

```lean
lemma U_mono : Monotone U
```

- `U_gap` · line 7225 · unverified · axioms unavailable

```lean
lemma U_gap {x y w : ℕ} (h : x < y) (hw : w ≤ x) : U x+w ≤ U y
```

- `U_diff` · line 7230 · unverified · axioms unavailable

```lean
lemma U_diff {a p t : ℕ} (ha : a ≤ p) (hp : p ≤ 4*t^78) (hg : p ≤ a+t^62) :
    U p ≤ U a+8*t^140
```

- `fat_card` · line 7250 · unverified · axioms unavailable

```lean
lemma fat_card {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    #(fat t P) = #P*t^42
```

- `fat_mem` · line 7265 · unverified · axioms unavailable

```lean
lemma fat_mem {t a x : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t)
    (hx : x ∈ fat t P) :
    x ≤ 17*t^156 ∧ U a ≤ x ∧ x ≤ U a+9*t^140
```

- `choose_modulus` · line 7282 · unverified · axioms unavailable

```lean
lemma choose_modulus {t n a b : ℕ} (ht : 10^10 ≤ t) (hl : t^400 ≤ n)
    (hu : n ≤ 2*t^400) (ha : U a ≤ 17*t^156) (hb : U b ≤ 17*t^156) :
    ∃ m : ℕ, t^200 ≤ m ∧ m ≤ 4*t^200 ∧
      tri m+U a*U b ≤ n ∧ n ≤ tri m+U a*U b+m
```

- `loss_product` · line 7303 · unverified · axioms unavailable

```lean
lemma loss_product {x y a b L R : ℕ} (ha : a ≤ x) (_hb : b ≤ y)
    (hx : x ≤ a+R) (hy : y ≤ b+R) (hxl : x ≤ L) (hyl : y ≤ L) :
    x*y ≤ a*b+2*L*R
```

- `lower_shift` · line 7310 · unverified · axioms unavailable

```lean
lemma lower_shift {t m n B V W s : ℕ} (ht : 10^10 ≤ t)
    (hm : t^200 ≤ m) (h₁ : tri m+B ≤ n) (h₂ : n ≤ tri m+B+m)
    (hB : B ≤ V) (hv : V ≤ B+306*t^296)
    (hw : W ≤ V) (hv' : V ≤ W+34*t^198) (hs : s ≤ 4*t^198)
    (he : tri m+t^198+V+s ≡ n [MOD m]) :
    ∃ z, 0 < z ∧ W+tri z ≤ n ∧ n ≤ W+tri z+39*t^198
```

- `ways_mem` · line 7354 · unverified · axioms unavailable

```lean
lemma ways_mem {t n : ℕ} {P Q : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ ways t n P Q ↔ (u.1 ∈ P ∧ u.2 ∈ Q) ∧ Good t n u
```

- `thick_hits` · line 7359 · unverified · axioms unavailable

```lean
lemma thick_hits {t n m a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hm : t^200 ≤ m)
    (h₁ : tri m+U a*U b ≤ n) (h₂ : n ≤ tri m+U a*U b+m) :
    #(found (fat t P) (fat t Q) (t^198) m n (tri m+t^198)) ≤ #(ways t n P Q)*(t^42)^2
```

- `fat_many` · line 7391 · unverified · axioms unavailable

```lean
lemma fat_many {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    t^103 ≤ #(fat t P)
```

- `base_small` · line 7396 · unverified · axioms unavailable

```lean
lemma base_small {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    U a ≤ 17*t^156
```

- `block_estimate` · line 7402 · unverified · axioms unavailable

```lean
lemma block_estimate {t n a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hl : t^400 ≤ n) (hu : n ≤ 2*t^400) :
    #P * #Q ≤ 8*t^2*#(ways t n P Q)
```

- `band_mem` · line 7445 · unverified · axioms unavailable

```lean
lemma band_mem {x p : ℕ} : p ∈ band x ↔ x < p ∧ p ≤ 2*x ∧ p.Prime
```

- `weighted_band` · line 7449 · unverified · axioms unavailable

```lean
lemma weighted_band (x : ℕ) :
    Chebyshev.theta (↑(2*x:ℕ)) - Chebyshev.theta x ≤ (#(band x):ℝ)*Real.log ↑(2*x:ℕ)
```

- `many_band` · line 7462 · unverified · axioms unavailable

```lean
lemma many_band : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 2*#(band x)*Real.log ↑(2*x:ℕ)
```

- `bands_large` · line 7476 · unverified · axioms unavailable

```lean
lemma bands_large : ∀ᶠ t : ℕ in atTop, ∀ x, t^78 ≤ x → x ≤ 2*t^78 →
    6*t^77 ≤ #(band x)
```

- `group_block` · line 7511 · unverified · axioms unavailable

```lean
lemma group_block {t x i : ℕ} (ht : 10^10 ≤ t) (hx : t^78 ≤ x) (hx' : x ≤ 2*t^78)
    (hi : i ∈ dense t (band x)) :
    Block t (i*t^62) (group t (band x) i)
```

- `retained` · line 7524 · unverified · axioms unavailable

```lean
lemma retained {t x : ℕ} (ht : 10^10 ≤ t) (hx : x ≤ 2*t^78)
    (h : 6*t^77 ≤ #(band x)) :
    t^77 ≤ ∑ i ∈ dense t (band x), #(group t (band x) i)
```

- `sum_pairs` · line 7556 · unverified · axioms unavailable

```lean
lemma sum_pairs (t n : ℕ) (P Q : Finset ℕ) :
    (∑ i ∈ dense t P, ∑ j ∈ dense t Q, #(ways t n (group t P i) (group t Q j))) ≤
      #(ways t n P Q)
```

- `count_near` · line 7576 · unverified · axioms unavailable

```lean
theorem count_near :
    ∀ᶠ t : ℕ in atTop, ∀ n, t^400 ≤ n → n ≤ 2*t^400 →
      t^154 ≤ 8*t^2*#(near t n)
```

- `band_pair` · line 7596 · unverified · axioms unavailable

```lean
lemma band_pair {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ near t n) :
    u.1.Prime ∧ u.2.Prime ∧ u.1 ≤ 2*t^78 ∧ 2*t^78 < u.2
```

- `semi_inj` · line 7603 · unverified · axioms unavailable

```lean
lemma semi_inj (t n : ℕ) : Set.InjOn semi (near t n)
```

- `semi_weight` · line 7617 · unverified · axioms unavailable

```lean
lemma semi_weight {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ near t n) :
    ((semi u)^2).totient = U u.1*U u.2
```

- `round_four` · line 7626 · unverified · axioms unavailable

```lean
lemma round_four {t r : ℕ} (ht : 10^10 ≤ t) (hr : r ≤ 39*t^198) :
    ∃ x e, x^4+e=r ∧ e<t^149
```

- `near_witness` · line 7654 · unverified · axioms unavailable

```lean
lemma near_witness {t n : ℕ} (ht : 10^10 ≤ t) (u : ℕ × ℕ) (hu : u ∈ near t n) :
    ∃ x z e, 0 < z ∧ e < t^149 ∧ x^4+((semi u)^2).totient+tri z+e = n
```

- `improved_gap` · line 7660 · unverified · axioms unavailable

```lean
theorem improved_gap : ∀ᶠ t : ℕ in atTop, ∀ n, t^400 ≤ n → n ≤ 2*t^400 →
    ∃ N ≤ n, n < N+t^149 ∧ 2*t^2 < a N
```

- `elementary_growth` · line 7689 · unverified · axioms unavailable

```lean
lemma elementary_growth (t j : ℕ) : (t+1)^(j+1) ≤ (t+1)*t^j + j*(t+1)^j
```

- `growth` · line 7700 · unverified · axioms unavailable

```lean
lemma growth {t j : ℕ} (ht : 2*j ≤ t) : (t+1)^j ≤ 2*t^j
```

- `uniform_gap` · line 7707 · unverified · axioms unavailable

```lean
theorem uniform_gap :
    ∀ᶠ n : ℕ in atTop, ∃ N ≤ n, (n-N)^400 < n^149 ∧ n < (a N)^200
```

- `factor_prod` · line 7733 · unverified · axioms unavailable

```lean
lemma factor_prod (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≤ 2*(∏ p ∈ s, (p-1))^2
```

- `totient_bound` · line 7749 · unverified · axioms unavailable

```lean
lemma totient_bound {y : ℕ} (hy : 0 < y) : y ≤ 2*y.totient^2
```

- `bounds` · line 7763 · unverified · axioms unavailable

```lean
lemma bounds {n x y z : ℕ} (hn : n ≤ 90285) (h : (x,y,z) ∈ reps n) :
    x < 18 ∧ y ≤ 3000 ∧ z ≤ 512
```

- `tris_complete` · line 7780 · unverified · axioms unavailable

```lean
lemma tris_complete {i k z : ℕ} (hi : i ≤ z) (hu : z < i+2^k) :
    (tris i k).testBit (tri z-tri i) = true
```

- `tBits_hit` · line 7804 · unverified · axioms unavailable

```lean
lemma tBits_hit {z : ℕ} (hz : 0 < z) (hu : z ≤ 512) :
    tBits.testBit (tri z) = true
```

- `xBits_hit` · line 7811 · unverified · axioms unavailable

```lean
lemma xBits_hit {x z : ℕ} (hx : x < 18) (hz : 0 < z) (hu : z ≤ 512) :
    xBits.testBit (x^4+tri z) = true
```

- `onlyCheck` · line 7837 · unverified · axioms unavailable

```lean
lemma onlyCheck : excRows.all (fun v => uniqueXY v.1 v.2.1.1 v.2.1.2.1) = true
```

- `rowsCheck` · line 7840 · unverified · axioms unavailable

```lean
lemma rowsCheck : exceptional = (excRows.map Prod.fst).toFinset
```

- `sameXY` · line 7843 · unverified · axioms unavailable

```lean
lemma sameXY {n x y r s z : ℕ} (hn : n ≤ 90285) (hu : uniqueXY n x y = true)
    (h : (r,s,z) ∈ reps n) : r=x ∧ s=y
```

- `listed_singleton` · line 7864 · unverified · axioms unavailable

```lean
theorem listed_singleton {n : ℕ} (hn : n ∈ exceptional) : a n = 1
```

- `unique_in_range` · line 7892 · unverified · axioms unavailable

```lean
theorem unique_in_range {n : ℕ} (hn : 1 < n) (hu : n ≤ 18000000) :
    a n = 1 ↔ n ∈ Certificate.exceptional
```

- `avoid` · line 7898 · unverified · axioms unavailable

```lean
lemma avoid {n x y z : ℕ} (hn : n ≡ 8 [MOD 25]) (h : (x,y,z) ∈ reps n) :
    ¬25 ∣ (y^2).totient
```

- `avoid_prod` · line 7915 · unverified · axioms unavailable

```lean
lemma avoid_prod {y j : ℕ} (h : ¬25 ∣ (y^2).totient) :
    (∏ p ∈ goodP j, p).Coprime y
```

- `band_term` · line 7928 · unverified · axioms unavailable

```lean
lemma band_term :
    ∀ᶠ j : ℕ in atTop, 1/(j:ℝ) ≤ 40*#(goodP j)*((1:ℝ)/2)^j
```

- `tail_cost` · line 7943 · unverified · axioms unavailable

```lean
lemma tail_cost {p J : ℕ} (hp : 0 < p) :
    (∑ j ∈ Icc 1 J, if p ∈ goodP j then ((1:ℝ)/2)^j else 0) ≤ 2/(p:ℝ)
```

- `upper_cost` · line 7963 · unverified · axioms unavailable

```lean
lemma upper_cost (J : ℕ) :
    (∑ j ∈ Icc 1 J, (#(goodP j):ℝ)*((1:ℝ)/2)^j) ≤
      2*∑ p ∈ goodP J, 1/(p:ℝ)
```

- `inverse_large` · line 7982 · unverified · axioms unavailable

```lean
lemma inverse_large (X : ℝ) :
    ∃ J : ℕ, X ≤ ∑ p ∈ goodP J, 1/(p:ℝ)
```

- `ratio_lower` · line 8006 · unverified · axioms unavailable

```lean
lemma ratio_lower (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1/(p:ℝ))*(∏ p ∈ P, p : ℕ).totient ≤ (∏ p ∈ P, p : ℕ)
```

- `sparse_input` · line 8037 · unverified · axioms unavailable

```lean
lemma sparse_input (X : ℝ) : ∃ d : ℕ, 0 < d ∧ X*d.totient ≤ d ∧
    ∀ y : ℕ, ¬25 ∣ (y^2).totient → d.Coprime y
```

- `blocks_coprime` · line 8044 · unverified · axioms unavailable

```lean
lemma blocks_coprime (d k : ℕ) :
    #{x ∈ range (k*d) | d.Coprime x} = k*d.totient
```

- `zero_input` · line 8057 · unverified · axioms unavailable

```lean
theorem zero_input : Tendsto (fun Y : ℕ => (#(admissible Y):ℝ)/Y) atTop (𝓝 0)
```

### [`incomplete.lean`](lean/unverified/incomplete.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `tri_twice` · line 13 · unverified · axioms unavailable

```lean
lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1)
```

- `square_weight` · line 22 · unverified · axioms unavailable

```lean
lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient
```

- `reps_finite` · line 27 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `fastPhi_eq` · line 69 · unverified · axioms unavailable

```lean
lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient
```

- `W_eq` · line 94 · unverified · axioms unavailable

```lean
lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient
```

- `hit_shift` · line 97 · unverified · axioms unavailable

```lean
lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n
```

- `hit_tri` · line 102 · unverified · axioms unavailable

```lean
lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i
```

- `triangles_sound` · line 118 · unverified · axioms unavailable

```lean
lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n
```

- `shifts_sound` · line 130 · unverified · axioms unavailable

```lean
lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n
```

- `layer_sound` · line 142 · unverified · axioms unavailable

```lean
lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x
```

- `multi_succ` · line 150 · unverified · axioms unavailable

```lean
lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4)))
```

- `multi_sound` · line 155 · unverified · axioms unavailable

```lean
lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n)
```

- `valid_mem` · line 210 · unverified · axioms unavailable

```lean
lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n
```

- `bits_sound` · line 219 · unverified · axioms unavailable

```lean
lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l
```

- `table_check` · line 230 · unverified · axioms unavailable

```lean
lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true
```

- `table_sound` · line 233 · unverified · axioms unavailable

```lean
lemma table_sound {n : ℕ} (hn : 1 < n) (h : failx.testBit n = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `range_from_bits` · line 253 · unverified · axioms unavailable

```lean
lemma range_from_bits {b M : ℕ} (hc : ((b ||| failx) &&& mask M) = mask M)
    (hb : ∀ j, b.testBit j = true → 1 < a j)
    (n : ℕ) (hn : 1 < n) (hM : n < M) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `checked` · line 268 · unverified · axioms unavailable

```lean
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001
```

- `finite_range` · line 272 · unverified · axioms unavailable

```lean
theorem finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `reduce_to_tail` · line 277 · unverified · axioms unavailable

```lean
theorem reduce_to_tail (h : ∀ n : ℕ, 18000000 < n → 1 < a n) :
    ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `factor_prod` · line 288 · unverified · axioms unavailable

```lean
lemma factor_prod (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≤ 2*(∏ p ∈ s, (p-1))^2
```

- `totient_bound` · line 304 · unverified · axioms unavailable

```lean
lemma totient_bound {y : ℕ} (hy : 0 < y) : y ≤ 2*y.totient^2
```

- `bounds` · line 318 · unverified · axioms unavailable

```lean
lemma bounds {n x y z : ℕ} (hn : n ≤ 90285) (h : (x,y,z) ∈ reps n) :
    x < 18 ∧ y ≤ 3000 ∧ z ≤ 512
```

- `tris_complete` · line 335 · unverified · axioms unavailable

```lean
lemma tris_complete {i k z : ℕ} (hi : i ≤ z) (hu : z < i+2^k) :
    (tris i k).testBit (tri z-tri i) = true
```

- `tBits_hit` · line 359 · unverified · axioms unavailable

```lean
lemma tBits_hit {z : ℕ} (hz : 0 < z) (hu : z ≤ 512) :
    tBits.testBit (tri z) = true
```

- `xBits_hit` · line 366 · unverified · axioms unavailable

```lean
lemma xBits_hit {x z : ℕ} (hx : x < 18) (hz : 0 < z) (hu : z ≤ 512) :
    xBits.testBit (x^4+tri z) = true
```

- `onlyCheck` · line 392 · unverified · axioms unavailable

```lean
lemma onlyCheck : excRows.all (fun v => uniqueXY v.1 v.2.1.1 v.2.1.2.1) = true
```

- `rowsCheck` · line 395 · unverified · axioms unavailable

```lean
lemma rowsCheck : exceptional = (excRows.map Prod.fst).toFinset
```

- `sameXY` · line 398 · unverified · axioms unavailable

```lean
lemma sameXY {n x y r s z : ℕ} (hn : n ≤ 90285) (hu : uniqueXY n x y = true)
    (h : (r,s,z) ∈ reps n) : r=x ∧ s=y
```

- `listed_singleton` · line 419 · unverified · axioms unavailable

```lean
theorem listed_singleton {n : ℕ} (hn : n ∈ exceptional) : a n = 1
```

- `unique_in_range` · line 447 · unverified · axioms unavailable

```lean
theorem unique_in_range {n : ℕ} (hn : 1 < n) (hu : n ≤ 18000000) :
    a n = 1 ↔ n ∈ Certificate.exceptional
```

- `OMA.solution` · line 452 · unverified · axioms unavailable

```lean
theorem OMA.solution : type_of% @OMA.S_oeis_a262982.main
```

### [`prev.lean`](lean/unverified/prev.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `RI_eq_zero` · line 44 · unverified · axioms unavailable

```lean
theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0
```

- `integral_b_div_sq_add_sq` · line 50 · unverified · axioms unavailable

```lean
theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b)
```

- `inv_sub_inv_horiz` · line 65 · unverified · axioms unavailable

```lean
theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ)
```

- `inv_sub_inv_vert` · line 81 · unverified · axioms unavailable

```lean
theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ)
```

- `ii_inv_horiz` · line 98 · unverified · axioms unavailable

```lean
theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1
```

- `ii_inv_vert` · line 104 · unverified · axioms unavailable

```lean
theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1
```

- `RI_inv_sym` · line 110 · unverified · axioms unavailable

```lean
theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I
```

- `RIable_of_contOn` · line 144 · unverified · axioms unavailable

```lean
theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1
```

- `RI_add` · line 155 · unverified · axioms unavailable

```lean
theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1
```

- `RI_sub` · line 163 · unverified · axioms unavailable

```lean
theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1
```

- `RI_const_mul` · line 171 · unverified · axioms unavailable

```lean
theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1
```

- `RI_congr` · line 177 · unverified · axioms unavailable

```lean
theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1
```

- `RI_split` · line 187 · unverified · axioms unavailable

```lean
theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1
```

- `RI_inv` · line 198 · unverified · axioms unavailable

```lean
theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I
```

- `RI_pole` · line 210 · unverified · axioms unavailable

```lean
theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0
```

- `norm_integrand_le` · line 253 · unverified · axioms unavailable

```lean
theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1)
```

- `aesm_integrand` · line 259 · unverified · axioms unavailable

```lean
theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ
```

- `integrableOn_integrand` · line 264 · unverified · axioms unavailable

```lean
theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c)
```

- `tail_eq` · line 273 · unverified · axioms unavailable

```lean
theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
```

- `tail_bound` · line 283 · unverified · axioms unavailable

```lean
theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re)
```

- `head_bound` · line 298 · unverified · axioms unavailable

```lean
theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re))
```

- `rpow_neg_mul_exp` · line 319 · unverified · axioms unavailable

```lean
theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1
```

- `tail_bound_exp` · line 325 · unverified · axioms unavailable

```lean
theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re
```

- `head_bound_exp` · line 334 · unverified · axioms unavailable

```lean
theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re)
```

- `GX_differentiable` · line 343 · unverified · axioms unavailable

```lean
theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X)
```

- `KN_zero` · line 388 · unverified · axioms unavailable

```lean
theorem KN_zero (L R : ℝ) : KN L R 0 = 1
```

- `KN_differentiable` · line 390 · unverified · axioms unavailable

```lean
theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R)
```

- `norm_PK` · line 393 · unverified · axioms unavailable

```lean
theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖
```

- `pt_gen` · line 400 · unverified · axioms unavailable

```lean
theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e
```

- `q_top` · line 408 · unverified · axioms unavailable

```lean
theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R
```

- `q_box` · line 430 · unverified · axioms unavailable

```lean
theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5
```

- `abs_mul_exp_le` · line 445 · unverified · axioms unavailable

```lean
theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L
```

- `ii_h` · line 456 · unverified · axioms unavailable

```lean
theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q
```

- `ii_v` · line 461 · unverified · axioms unavailable

```lean
theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q
```

- `memh` · line 466 · unverified · axioms unavailable

```lean
theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0}
```

- `memv` · line 471 · unverified · axioms unavailable

```lean
theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0}
```

- `uIcc_sub` · line 476 · unverified · axioms unavailable

```lean
theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]]
```

- `nb` · line 480 · unverified · axioms unavailable

```lean
theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a)
```

- `norm9` · line 486 · unverified · axioms unavailable

```lean
theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖
```

- `newman_core` · line 505 · unverified · axioms unavailable

```lean
theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X))
```

- `newman` · line 756 · unverified · axioms unavailable

```lean
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0))
```

- `newman_real` · line 785 · unverified · axioms unavailable

```lean
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re)
```

- `taub` · line 805 · unverified · axioms unavailable

```lean
theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c)
```

- `psiAP_nonneg` · line 965 · unverified · axioms unavailable

```lean
theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x
```

- `psiAP_mono` · line 968 · unverified · axioms unavailable

```lean
theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b)
```

- `Icc_one_eq_Ioc_zero` · line 974 · unverified · axioms unavailable

```lean
theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n
```

- `psiAP_le` · line 977 · unverified · axioms unavailable

```lean
theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x
```

- `psiAP_measurable` · line 982 · unverified · axioms unavailable

```lean
theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b)
```

- `psiAP_div_bound` · line 986 · unverified · axioms unavailable

```lean
theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4
```

- `A_bound` · line 992 · unverified · axioms unavailable

```lean
theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹
```

- `A_measurable` · line 999 · unverified · axioms unavailable

```lean
theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹)
```

- `Uq_open` · line 1010 · unverified · axioms unavailable

```lean
theorem Uq_open : IsOpen (Uq q)
```

- `LFunctionTrivChar₁_ne_zero` · line 1018 · unverified · axioms unavailable

```lean
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0
```

- `mem_Uq` · line 1024 · unverified · axioms unavailable

```lean
theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q
```

- `aux_differentiableAt` · line 1036 · unverified · axioms unavailable

```lean
theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s
```

- `Gq_differentiableOn` · line 1050 · unverified · axioms unavailable

```lean
theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q)
```

- `Gq_eq` · line 1061 · unverified · axioms unavailable

```lean
theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z
```

- `tendsto_psiAP` · line 1117 · unverified · axioms unavailable

```lean
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹)
```

- `psiAP_one` · line 1132 · unverified · axioms unavailable

```lean
theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x
```

- `tendsto_psi_div` · line 1138 · unverified · axioms unavailable

```lean
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1)
```

- `tendsto_theta_div` · line 1143 · unverified · axioms unavailable

```lean
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1)
```

- `tendsto_primeCounting_div` · line 1164 · unverified · axioms unavailable

```lean
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1)
```

- `primeCounting_isEquivalent` · line 1191 · unverified · axioms unavailable

```lean
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x)
```

- `tendsto_primeCounting_nat` · line 1196 · unverified · axioms unavailable

```lean
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1)
```

- `sum_interval_neg_one_pow` · line 1232 · unverified · axioms unavailable

```lean
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `hFun_pos` · line 1272 · unverified · axioms unavailable

```lean
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p
```

- `prod_hFun_pos` · line 1275 · unverified · axioms unavailable

```lean
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p
```

- `one_le_selbergG` · line 1280 · unverified · axioms unavailable

```lean
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D
```

- `selbergWeight_mul_prod` · line 1287 · unverified · axioms unavailable

```lean
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p
```

- `selbergY` · line 1299 · unverified · axioms unavailable

```lean
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0
```

- `prod_union_eq` · line 1338 · unverified · axioms unavailable

```lean
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0
```

- `selberg_mainTerm` · line 1365 · unverified · axioms unavailable

```lean
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D
```

- `abs_selbergWeight_le` · line 1411 · unverified · axioms unavailable

```lean
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1
```

- `selbergWeight_empty` · line 1468 · unverified · axioms unavailable

```lean
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1
```

- `selberg_sieve_abstract` · line 1485 · unverified · axioms unavailable

```lean
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `count_periodic_mul` · line 1555 · unverified · axioms unavailable

```lean
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m
```

- `card_filter_range_periodic` · line 1570 · unverified · axioms unavailable

```lean
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card
```

- `card_filter_range_mul` · line 1601 · unverified · axioms unavailable

```lean
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card
```

- `card_filter_range_shift` · line 1629 · unverified · axioms unavailable

```lean
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card
```

- `card_filter_range_prod` · line 1665 · unverified · axioms unavailable

```lean
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card
```

- `card_residue_error` · line 1707 · unverified · axioms unavailable

```lean
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ)
```

- `selberg_residue` · line 1732 · unverified · axioms unavailable

```lean
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
```

- `levelFamily_subset` · line 1777 · unverified · axioms unavailable

```lean
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q
```

- `levelFamily_down` · line 1780 · unverified · axioms unavailable

```lean
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z
```

- `empty_mem_levelFamily` · line 1787 · unverified · axioms unavailable

```lean
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z
```

- `prod_injOn` · line 1791 · unverified · axioms unavailable

```lean
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `card_levelFamily_le` · line 1804 · unverified · axioms unavailable

```lean
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z
```

- `selberg_residue_level` · line 1819 · unverified · axioms unavailable

```lean
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4
```

- `selbergG_congr` · line 1859 · unverified · axioms unavailable

```lean
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D
```

- `hFun_inv_nonneg` · line 1866 · unverified · axioms unavailable

```lean
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `geom_le_hFun` · line 1873 · unverified · axioms unavailable

```lean
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `sum_fiber_le_prod` · line 1882 · unverified · axioms unavailable

```lean
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `harmonic_le_selbergG` · line 1939 · unverified · axioms unavailable

```lean
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `log_le_sum_Ico_inv` · line 1959 · unverified · axioms unavailable

```lean
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ)
```

- `log_le_selbergG` · line 1970 · unverified · axioms unavailable

```lean
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `selbergG_le_prod_mul` · line 1977 · unverified · axioms unavailable

```lean
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `prod_one_add_hFun_mul_totient` · line 2025 · unverified · axioms unavailable

```lean
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1
```

- `totient_mul_log_le_selbergG` · line 2041 · unverified · axioms unavailable

```lean
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `sifted_count` · line 2061 · unverified · axioms unavailable

```lean
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4
```

- `primes_AP_le_sieve` · line 2121 · unverified · axioms unavailable

```lean
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4
```

- `level_choice` · line 2161 · unverified · axioms unavailable

```lean
theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t
```

- `brun_titchmarsh_AP` · line 2194 · unverified · axioms unavailable

```lean
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q))
```

- `tri_twice` · line 2236 · unverified · axioms unavailable

```lean
lemma tri_twice (z : ℕ) : 2 * tri z = z * (z + 1)
```

- `square_weight` · line 2245 · unverified · axioms unavailable

```lean
lemma square_weight (y : ℕ) (hy : 0 < y) : (y^2).totient = y * y.totient
```

- `reps_finite` · line 2250 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `fastPhi_eq` · line 2292 · unverified · axioms unavailable

```lean
lemma fastPhi_eq (k n : ℕ) (hn : n ≤ 2^k) : fastPhi k n = n.totient
```

- `W_eq` · line 2317 · unverified · axioms unavailable

```lean
lemma W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2^20) : W y = (y^2).totient
```

- `hit_shift` · line 2320 · unverified · axioms unavailable

```lean
lemma hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) :
    ∃ r, b.testBit r = true ∧ r+d = n
```

- `hit_tri` · line 2325 · unverified · axioms unavailable

```lean
lemma hit_tri {i k n : ℕ} (hi : 0 < i) (h : (tris i k).testBit n = true) :
    ∃ z > 0, tri z = n + tri i
```

- `triangles_sound` · line 2341 · unverified · axioms unavailable

```lean
lemma triangles_sound {n : ℕ} (h : triangles.testBit n = true) :
    ∃ z > 0, tri z = n
```

- `shifts_sound` · line 2353 · unverified · axioms unavailable

```lean
lemma shifts_sound {j m n : ℕ} (h : (shifts m j).testBit n = true) :
    ∃ i < j, ∃ r, m.testBit r = true ∧ r+W (i+1) = n
```

- `layer_sound` · line 2365 · unverified · axioms unavailable

```lean
lemma layer_sound {x n : ℕ} (h : (yz <<< x^4).testBit n = true) :
    ∃ u ∈ reps n, u.1 = x
```

- `multi_succ` · line 2373 · unverified · axioms unavailable

```lean
lemma multi_succ (m k : ℕ) : multi m (k+1) =
    ((multi m k).1 ||| (m <<< k^4),
     (multi m k).2 ||| ((multi m k).1 &&& (m <<< k^4)))
```

- `multi_sound` · line 2378 · unverified · axioms unavailable

```lean
lemma multi_sound {n k : ℕ} :
    ((multi yz k).1.testBit n = true → ∃ u ∈ reps n, u.1 < k) ∧
    ((multi yz k).2.testBit n = true → 1 < a n)
```

- `valid_mem` · line 2433 · unverified · axioms unavailable

```lean
lemma valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : valid n t) : t ∈ reps n
```

- `bits_sound` · line 2442 · unverified · axioms unavailable

```lean
lemma bits_sound {n : ℕ} {l : List ℕ} (h : (bits l).testBit n = true) : n ∈ l
```

- `table_check` · line 2453 · unverified · axioms unavailable

```lean
lemma table_check : small.all (fun v => valid v.1 v.2.1 && valid v.1 v.2.2 &&
    decide (v.1 ∈ exceptional ∨ v.2.1 ≠ v.2.2)) = true
```

- `table_sound` · line 2456 · unverified · axioms unavailable

```lean
lemma table_sound {n : ℕ} (hn : 1 < n) (h : failx.testBit n = true) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `range_from_bits` · line 2476 · unverified · axioms unavailable

```lean
lemma range_from_bits {b M : ℕ} (hc : ((b ||| failx) &&& mask M) = mask M)
    (hb : ∀ j, b.testBit j = true → 1 < a j)
    (n : ℕ) (hn : 1 < n) (hM : n < M) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `checked` · line 2491 · unverified · axioms unavailable

```lean
theorem checked : ((exactBits ||| failx) &&& mask 18000001) = mask 18000001
```

- `finite_range` · line 2495 · unverified · axioms unavailable

```lean
theorem finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `reduce_to_tail` · line 2500 · unverified · axioms unavailable

```lean
theorem reduce_to_tail (h : ∀ n : ℕ, 18000000 < n → 1 < a n) :
    ∀ n : ℕ, 1 < n → 0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `conic` · line 2514 · unverified · axioms unavailable

```lean
lemma conic {p : ℕ} [hp : Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (h₃ : (3 : ZMod p) ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
    ∃ t u : ZMod p, 2*t^2 + u^2 = c ∧ t ≠ 0 ∧ t ≠ -1
```

- `local_prime` · line 2548 · unverified · axioms unavailable

```lean
lemma local_prime (n p : ℕ) (hp : p.Prime) : LocalRep n p
```

- `solve_mod` · line 2597 · unverified · axioms unavailable

```lean
lemma solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) :
    ∃ k : ℕ, a+c*k ≡ b [MOD p]
```

- `lift_linear` · line 2606 · unverified · axioms unavailable

```lean
lemma lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p)
    (h : a ≡ b [MOD m]) :
    ∃ k : ℕ, a + m*k*c ≡ b [MOD m*p]
```

- `add_vanish` · line 2620 · unverified · axioms unavailable

```lean
lemma add_vanish (a m p k : ℕ) (hpm : p ∣ m) :
    a + m^2*k ≡ a [MOD m*p]
```

- `coprime_congr` · line 2625 · unverified · axioms unavailable

```lean
lemma coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m
```

- `local_lift` · line 2628 · unverified · axioms unavailable

```lean
lemma local_lift {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : LocalRep n m) : LocalRep n (m*p)
```

- `form_congr` · line 2656 · unverified · axioms unavailable

```lean
lemma form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m])
    (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
    form x b z ≡ form x' b' z' [MOD m]
```

- `local_all` · line 2661 · unverified · axioms unavailable

```lean
lemma local_all (n m : ℕ) (hm : m ≠ 0) : LocalRep n m
```

- `first_prime` · line 2686 · unverified · axioms unavailable

```lean
lemma first_prime (n d : ℕ) (hd : d ≠ 0) :
    ∃ x b z, form x b z ≡ 2*n [MOD d] ∧ (b+1).Prime ∧
      (b+1).Coprime d ∧ (2*b+1).Coprime d
```

- `second_prime` · line 2696 · unverified · axioms unavailable

```lean
lemma second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b+1).Coprime d)
    (hb' : (2*b+1).Coprime d) :
    ∃ w, B < w ∧ (b+d*w+1).Prime ∧ w*(2*b+1+d*w) ≡ 2*z+1 [MOD d]
```

- `triangular_shift` · line 2724 · unverified · axioms unavailable

```lean
lemma triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2*z+1+2*(4*m) < W)
    (he : W ≡ 2*z+1 [MOD 4*m]) :
    ∃ s, 0 < s ∧ W = 2*s + 2*(4*m)+1 ∧ s+2*(4*m) ≡ z [MOD 2*m]
```

- `collision` · line 2741 · unverified · axioms unavailable

```lean
lemma collision {b d w s : ℕ} (h : w*(2*b+1+d*w) = 2*s+2*d+1) :
    (b+d*w+1)*(b+d*w)+tri s = (b+1)*b+tri (s+2*d)
```

- `prime_weight` · line 2748 · unverified · axioms unavailable

```lean
lemma prime_weight {b : ℕ} (hb : (b+1).Prime) :
    ((b+1)^2).totient = (b+1)*b
```

- `two_in_progression` · line 2752 · unverified · axioms unavailable

```lean
theorem two_in_progression (n m B : ℕ) (hm : 0 < m) :
    ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N
```

- `floor_aux` · line 2788 · unverified · axioms unavailable

```lean
lemma floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ i, f i < f (i+1))
    (r t : ℕ) (hr : r ≤ f t) :
    ∃ i ≤ t, f i ≤ r ∧ r < f (i+1)
```

- `tri_succ` · line 2801 · unverified · axioms unavailable

```lean
lemma tri_succ (z : ℕ) : tri (z+1) = tri z + z + 1
```

- `fourth_gap` · line 2804 · unverified · axioms unavailable

```lean
lemma fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t^4) :
    ∃ x e, x^4 + e = r ∧ e < 4*t^3
```

- `greedy` · line 2816 · unverified · axioms unavailable

```lean
lemma greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4)) (hy : y^2 < n) :
    ∃ x z e, 0 < z ∧ e < 4*t^3 ∧ x^4 + (y^2).totient + tri z + e = n
```

- `short_interval` · line 2831 · unverified · axioms unavailable

```lean
theorem short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ tri (t^4))
    (hY : Y^2 < n) (hk : 4*t^3*k < Y) :
    ∃ N ≤ n, n < N + 4*t^3 ∧ k < a N
```

- `xs_card` · line 2867 · unverified · axioms unavailable

```lean
lemma xs_card (t : ℕ) : #(xs t) = t
```

- `ys_card` · line 2868 · unverified · axioms unavailable

```lean
lemma ys_card (t : ℕ) : #(ys t) = t^2
```

- `box_card` · line 2869 · unverified · axioms unavailable

```lean
lemma box_card (t : ℕ) : #(box t) = t^5
```

- `box_mem` · line 2871 · unverified · axioms unavailable

```lean
lemma box_mem {t x y z : ℕ} : (x,y,z) ∈ box t ↔
    (t ≤ x ∧ x < 2*t) ∧ (1 ≤ y ∧ y ≤ t^2) ∧ 1 ≤ z ∧ z ≤ t^2
```

- `weight_le` · line 2875 · unverified · axioms unavailable

```lean
lemma weight_le {t x y : ℕ} (hx : x ∈ xs t) (hy : y ∈ ys t) :
    weight x y ≤ 17*t^4
```

- `box_value` · line 2882 · unverified · axioms unavailable

```lean
lemma box_value {t : ℕ} {u : Triple} (h : u ∈ box t) :
    t^4 ≤ value u ∧ value u ≤ 18*t^4
```

- `diag_bound` · line 2896 · unverified · axioms unavailable

```lean
lemma diag_bound {t D : ℕ} (h : DivBound t D) : #(diagonal t) ≤ D*t^6
```

- `tri_diff` · line 2923 · unverified · axioms unavailable

```lean
lemma tri_diff {a b z w : ℕ} (he : a+tri z = b+tri w) :
    (z+w+1)*z + 2*a = (z+w+1)*w + 2*b
```

- `tri_divisor` · line 2927 · unverified · axioms unavailable

```lean
lemma tri_divisor {a b z w : ℕ} (he : a+tri z = b+tri w) (hne : z ≠ w) :
    z+w+1 ∈ (2*(a-b+(b-a))).divisors
```

- `tri_unique` · line 2941 · unverified · axioms unavailable

```lean
lemma tri_unique {a b z w u v : ℕ} (he : a+tri z = b+tri w) (he' : a+tri u = b+tri v)
    (hs : z+w+1 = u+v+1) : z = u ∧ w = v
```

- `off_bound` · line 2950 · unverified · axioms unavailable

```lean
lemma off_bound {t D : ℕ} (h : DivBound t D) : #(offdiag t) ≤ D*t^6
```

- `hits_bound` · line 2976 · unverified · axioms unavailable

```lean
lemma hits_bound {t D : ℕ} (h : DivBound t D) : #(hits t) ≤ 2*(D*t^6)
```

- `collision_cs` · line 2984 · unverified · axioms unavailable

```lean
lemma collision_cs (t : ℕ) (s : Finset ℕ) :
    #{u ∈ box t | value u ∈ s}^2 ≤ #s * #(hits t)
```

- `few_small` · line 3004 · unverified · axioms unavailable

```lean
lemma few_small {t k : ℕ} (ht : 0 < t) :
    #{u ∈ box t | value u ∉ abundant t k} ≤ k*(18*t^4)
```

- `abundance` · line 3028 · unverified · axioms unavailable

```lean
theorem abundance {t k D : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hD : DivBound t D) :
    t^4 ≤ 8*D*#(abundant t k)
```

- `prime_power_bound` · line 3048 · unverified · axioms unavailable

```lean
lemma prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e
```

- `divisor_power` · line 3068 · unverified · axioms unavailable

```lean
lemma divisor_power (n j : ℕ) (hj : 0 < j) :
    (#n.divisors)^j ≤ (j^j)^(2^j)*n
```

- `abundance_power` · line 3088 · unverified · axioms unavailable

```lean
theorem abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36*k ≤ t) (hj : 0 < j) :
    (t^4)^(j-1) ≤ 8^j*(j^j)^(2^j)*36*(#(abundant t k))^j
```

- `half_add` · line 3112 · unverified · axioms unavailable

```lean
lemma half_add (d : ℕ) : (d : V d) + d = 0
```

- `half_ne` · line 3115 · unverified · axioms unavailable

```lean
lemma half_ne (d : ℕ) [NeZero d] : (d : V d) ≠ 0
```

- `exchange` · line 3119 · unverified · axioms unavailable

```lean
lemma exchange (hd : ∃ k : ℕ, d = 2^k) {r : V d} (hr : r ≠ 0) :
    ∃ s : V d, s*r = d
```

- `sign_shift` · line 3147 · unverified · axioms unavailable

```lean
lemma sign_shift (u : V d) : sign (u+(d : V d)) = -sign u
```

- `cancellation` · line 3156 · unverified · axioms unavailable

```lean
lemma cancellation (hd : ∃ k : ℕ, d = 2^k) (r s : Plane d) (h : r.1 ≠ s.1) :
    ∑ l : Plane d, incidence l r * incidence l s = 0
```

- `diagonal_sum` · line 3172 · unverified · axioms unavailable

```lean
lemma diagonal_sum (r : Plane d) :
    ∑ l : Plane d, incidence l r * incidence l r = 4*(d:ℤ)
```

- `correlation` · line 3188 · unverified · axioms unavailable

```lean
lemma correlation (hd : ∃ k : ℕ, d = 2^k) (r s : Plane d) :
    ∑ l : Plane d, incidence l r * incidence l s ≤ if r = s then 4*(d:ℤ) else 0
```

- `sumsq` · line 3201 · unverified · axioms unavailable

```lean
lemma sumsq (hd : ∃ k : ℕ, d = 2^k) (B : Finset (Plane d)) :
    ∑ l : Plane d, (∑ r ∈ B, incidence l r)^2 ≤ 4*(d:ℤ)*#B
```

- `imbalance_sq` · line 3215 · unverified · axioms unavailable

```lean
lemma imbalance_sq (hd : ∃ k : ℕ, d = 2^k) (A B : Finset (Plane d)) :
    (imbalance A B)^2 ≤ 4*(d:ℤ)*#A*#B
```

- `sign_ind` · line 3230 · unverified · axioms unavailable

```lean
lemma sign_ind (d : ℕ) [NeZero d] (n v : ℕ) :
    sign ((n : V d) - (v : V d)) = 2 * ind (2*d) n v - ind d n v
```

- `tri_add` · line 3265 · unverified · axioms unavailable

```lean
lemma tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b
```

- `incident` · line 3268 · unverified · axioms unavailable

```lean
lemma incident (d : ℕ) [NeZero d] (n : ℕ) (i j : Index) :
    incidence (leftPt d n i) (rightPt d j) =
      2*ind (2*d) n (total i j) - ind d n (total i j)
```

- `lift_bound` · line 3277 · unverified · axioms unavailable

```lean
theorem lift_bound (hd : ∃ k : ℕ, d = 2^k) {n : ℕ} {A B : Finset Index}
    (ha : Set.InjOn (leftPt d n) ↑A) (hb : Set.InjOn (rightPt d) ↑B) :
    (2*R (2*d) n A B - R d n A B)^2 ≤ 4*(d:ℤ)*#A*#B
```

- `ind_pair` · line 3287 · unverified · axioms unavailable

```lean
lemma ind_pair (d : ℕ) [NeZero d] (n c z : ℕ) :
    ind (2*d) n (c+tri z) + ind (2*d) n (c+tri (2*d+z)) = ind d n (c+tri z)
```

- `uniform_tri` · line 3311 · unverified · axioms unavailable

```lean
lemma uniform_tri (k n c b : ℕ) :
    ∑ a ∈ range (2*2^k), ind (2^k) n (c+tri (a+b)) = 2
```

- `uniform_start` · line 3323 · unverified · axioms unavailable

```lean
lemma uniform_start (X Y : Finset ℕ) (k n : ℕ) :
    R (2^k) n (leftBox X (2^k)) (rightBox Y (2^k)) =
      2*(#X:ℤ)*#Y*2^k
```

- `points_injective` · line 3347 · unverified · axioms unavailable

```lean
lemma points_injective {m : ℕ} {X Y : Finset ℕ} (S : Sep m X Y) (hm : m ∣ d) (n : ℕ) :
    Set.InjOn (leftPt d n) ↑(leftBox X m) ∧
    Set.InjOn (rightPt d) ↑(rightBox Y m)
```

- `iterate_step` · line 3373 · unverified · axioms unavailable

```lean
lemma iterate_step {r s L d : ℤ} (_hL : 0 ≤ L) (_hd : 0 ≤ d)
    (h : (d*r-L)^2 ≤ 2*d^3*L) (h' : (2*s-r)^2 ≤ 4*d*L) :
    (2*d*s-L)^2 ≤ 2*(2*d)^3*L
```

- `volume_eq` · line 3381 · unverified · axioms unavailable

```lean
lemma volume_eq (m : ℕ) (X Y : Finset ℕ) :
    volume m X Y = (#(leftBox X m):ℤ)*#(rightBox Y m)
```

- `iterated_bound` · line 3386 · unverified · axioms unavailable

```lean
lemma iterated_bound {m : ℕ} (hm : ∃ k : ℕ, m = 2^k) {X Y : Finset ℕ}
    (S : Sep m X Y) (j n : ℕ) :
    ((↑(2^j*m : ℕ):ℤ)*R (2^j*m) n (leftBox X m) (rightBox Y m) - volume m X Y)^2 ≤
      2 * (↑(2^j*m : ℕ):ℤ)^3 * volume m X Y
```

- `Xs_card` · line 3411 · unverified · axioms unavailable

```lean
lemma Xs_card (t : ℕ) : #(Xs t) = t
```

- `Ps_card` · line 3417 · unverified · axioms unavailable

```lean
lemma Ps_card {m : ℕ} (hm : 2 ≤ m) : #(Ps m) = m.primeCounting - 1
```

- `prime_mem` · line 3421 · unverified · axioms unavailable

```lean
lemma prime_mem {y m : ℕ} (h : y ∈ Ps m) : Odd y ∧ y.Prime ∧ y ≤ m
```

- `cancel_odd` · line 3426 · unverified · axioms unavailable

```lean
lemma cancel_odd {m a b c : ℕ} (hm : ∃ k : ℕ, m = 2^k) (hc : Odd c)
    (he : c*a ≡ c*b [MOD m]) : a ≡ b [MOD m]
```

- `square_cancel` · line 3431 · unverified · axioms unavailable

```lean
lemma square_cancel {m a b : ℕ} (hm : ∃ k : ℕ, m = 2^k)
    (ha : ∃ j, a = 4*j+1) (hb : ∃ j, b = 4*j+1) (he : a^2 ≡ b^2 [MOD 2*m]) :
    a ≡ b [MOD m]
```

- `square_residue` · line 3444 · unverified · axioms unavailable

```lean
lemma square_residue (i : ℕ) : ∃ j : ℕ, (4*i+1)^2 = 4*j+1
```

- `box_sep` · line 3447 · unverified · axioms unavailable

```lean
lemma box_sep {t : ℕ} (ht : ∃ k : ℕ, t = 2^k) : Sep (16*t^2) (Xs t) (Ps (16*t^2))
```

- `R_eq` · line 3485 · unverified · axioms unavailable

```lean
lemma R_eq (d n : ℕ) (A B : Finset Index) :
    R d n A B = (↑(#{p ∈ A ×ˢ B | n ≡ total p.1 p.2 [MOD d]}) : ℤ)
```

- `pool_bound` · line 3490 · unverified · axioms unavailable

```lean
lemma pool_bound {t m : ℕ} (hm : m = 16*t^2) (d n : ℕ) :
    R d n (leftBox (Xs t) m) (rightBox (Ps m) m) ≤ (#(pool m d n):ℤ)*m
```

- `pool_sound` · line 3513 · unverified · axioms unavailable

```lean
lemma pool_sound {m q n x y z : ℕ} (hm : 3 ≤ m) (h : (x,y,z) ∈ pool m q n) :
    ∃ v ≤ 7*m^2, n ≡ v [MOD q] ∧ (x,y,z) ∈ reps v
```

- `high_count` · line 3524 · unverified · axioms unavailable

```lean
lemma high_count {L d r : ℤ} (hd : 0 < d) (hL : 8*d^3 ≤ L)
    (h : (d*r-L)^2 ≤ 2*d^3*L) : 4*d^2 ≤ r
```

- `many_modular` · line 3533 · unverified · axioms unavailable

```lean
theorem many_modular {t m q : ℕ} (ht : ∃ k : ℕ, t = 2^k) (hm : m = 16*t^2)
    (hq : ∃ j : ℕ, q = 2^j*m)
    (hlarge : 4*q^3 ≤ t*(m.primeCounting-1)*m^2) (n : ℕ) :
    4*q^2 ≤ #(pool m q n)*m
```

- `block_mem` · line 3567 · unverified · axioms unavailable

```lean
lemma block_mem {L g r s u : ℕ} (hg : 0 < g) (hs : 0 < s) (hr : 0 < r)
    (hu : 0 < u) (hle : s ≤ r) (ha : g*r ≤ L) (hd : r*u ≤ L) :
    (g*r,s*u,g*s,r*u) ∈ models L
```

- `parametrize` · line 3576 · unverified · axioms unavailable

```lean
lemma parametrize {L a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ L) (hb' : b ≤ L) (hc' : c ≤ L) (hd' : d ≤ L) (he : a*b = c*d) :
    (a,b,c,d) ∈ allModels L
```

- `model_card` · line 3602 · unverified · axioms unavailable

```lean
lemma model_card (L : ℕ) : (#(models L) : ℝ) ≤ (L:ℝ)^2 * harmonic L
```

- `all_card` · line 3617 · unverified · axioms unavailable

```lean
lemma all_card (L : ℕ) : (#(allModels L) : ℝ) ≤ 2*(L:ℝ)^2 * harmonic L
```

- `pair_mem` · line 3631 · unverified · axioms unavailable

```lean
lemma pair_mem {m y z : ℕ} :
    (y,z) ∈ P m ↔ (y ≤ m ∧ y.Prime) ∧ 1 ≤ z ∧ z ≤ m
```

- `pair_twice` · line 3635 · unverified · axioms unavailable

```lean
lemma pair_twice {m y z : ℕ} (h : (y,z) ∈ P m) :
    2*Q (y,z)+2*y = 2*y^2 + z^2+z
```

- `positive_facts` · line 3642 · unverified · axioms unavailable

```lean
lemma positive_facts {m y z p q : ℕ} (h : ((y,z),(p,q)) ∈ positive m) :
    z < q ∧ (q-z)*(q+z+1) = 2*(y-p)*(y+p-1)
```

- `positive_card` · line 3662 · unverified · axioms unavailable

```lean
lemma positive_card (m : ℕ) : #(positive m) ≤ #(allModels (2*m))
```

- `collision_card` · line 3680 · unverified · axioms unavailable

```lean
lemma collision_card (m : ℕ) : #(E m) ≤ m^2 + 2*#(allModels (2*m))
```

- `slice_bound` · line 3710 · unverified · axioms unavailable

```lean
lemma slice_bound (x m : ℕ) (S : Finset ℕ) :
    #{p ∈ P m | value (x,p) ∈ S}^2 ≤ #S*#(E m)
```

- `whole_bound` · line 3730 · unverified · axioms unavailable

```lean
lemma whole_bound (t m : ℕ) (S : Finset ℕ) :
    #{u ∈ xs t ×ˢ P m | value u ∈ S}^2 ≤ t^2*#S*#(E m)
```

- `common_lower` · line 3743 · unverified · axioms unavailable

```lean
lemma common_lower {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    t*t^2*(t^2).primeCounting ≤
       2*#{u ∈ xs t ×ˢ P (t^2) | value u ∈ abundant t k}
```

- `estimate_nat` · line 3766 · unverified · axioms unavailable

```lean
lemma estimate_nat {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    (t^2)^2 * (t^2).primeCounting^2 ≤
      4*#(abundant t k)*((t^2)^2 + 2*#(allModels (2*t^2)))
```

- `log_abundance` · line 3780 · unverified · axioms unavailable

```lean
theorem log_abundance {t k : ℕ} (ht : 0 < t)
    (hk : 36*t*k ≤ (t^2).primeCounting) :
    ((t^2).primeCounting : ℝ)^2 ≤
      4*(#(abundant t k):ℝ)*(17+16*Real.log (2*t^2))
```

- `ortho` · line 3804 · unverified · axioms unavailable

```lean
lemma ortho {x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ k : ZMod N, phase k x * conj (phase k y) = if x = y then (N:ℂ) else 0
```

- `wave_inner` · line 3816 · unverified · axioms unavailable

```lean
lemma wave_inner (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
    (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
    ∑ k : ZMod N, wave A f k * conj (wave B g k) =
    (N:ℂ)*#{p ∈ A ×ˢ B | f p.1 = g p.2}
```

- `wave_energy` · line 3829 · unverified · axioms unavailable

```lean
lemma wave_energy (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
    ∑ k : ZMod N, ‖wave A f k‖^2 = (N:ℝ)*#{p ∈ A ×ˢ A | f p.1 = f p.2}
```

- `full_wave` · line 3841 · unverified · axioms unavailable

```lean
lemma full_wave (t : ℕ) (k : ZMod N) :
    quartic t k * binary t k = wave (xs t ×ˢ P (t^2)) value k
```

- `prime_box` · line 3848 · unverified · axioms unavailable

```lean
lemma prime_box {t : ℕ} : xs t ×ˢ P (t^2) ⊆ box t
```

- `upper_full` · line 3854 · unverified · axioms unavailable

```lean
lemma upper_full {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) :
    (∑ k : ZMod N, term t S k).re ≤ (N:ℝ)*#S
```

- `binary_energy` · line 3883 · unverified · axioms unavailable

```lean
lemma binary_energy {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖binary t k‖^2 = (N:ℝ)*#(E (t^2))
```

- `target_energy` · line 3893 · unverified · axioms unavailable

```lean
lemma target_energy {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
    ∑ k : ZMod N, ‖wave S id k‖^2 = (N:ℝ)*#S
```

- `minor_estimate` · line 3902 · unverified · axioms unavailable

```lean
lemma minor_estimate {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
    (hk : ∀ k ∈ K, ‖quartic t k‖ ≤ δ) :
    ‖∑ k ∈ K, term t S k‖^2 ≤ δ^2 * ((N:ℝ)*#(E (t^2))) * (N*#S)
```

- `few_exceptions` · line 3918 · unverified · axioms unavailable

```lean
theorem few_exceptions {t : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ) (hH : 0 < H)
    (hsmall : ∀ k ∈ Jᶜ, ‖quartic t k‖ ≤ δ)
    (hmain : (N:ℝ)*#S*(1+H) ≤ (∑ k ∈ J, term t S k).re) :
    (#S:ℝ)*H^2 ≤ δ^2 * #(E (t^2))
```

- `phase_add` · line 3940 · unverified · axioms unavailable

```lean
lemma phase_add (k : ZMod N) (u v : ℕ) :
    phase k (u+v) = phase k u * phase k v
```

- `phase_mul` · line 3944 · unverified · axioms unavailable

```lean
lemma phase_mul (k : ZMod N) (u v : ℕ) :
    phase k (u*v) = phase k u ^ v
```

- `phase_norm` · line 3950 · unverified · axioms unavailable

```lean
lemma phase_norm (k : ZMod N) (u : ℕ) : ‖phase k u‖ = 1
```

- `telescoping` · line 3953 · unverified · axioms unavailable

```lean
lemma telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ‖w^n-1‖ ≤ n*‖w-1‖
```

- `phase_separation` · line 3960 · unverified · axioms unavailable

```lean
lemma phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : n*‖w-1‖ ≤ 1) :
    n*‖w-1‖ ≤ 2*‖w^n-1‖
```

- `close_sub` · line 3978 · unverified · axioms unavailable

```lean
lemma close_sub (k : ZMod N) (a b c : ℕ) {ε : ℝ}
    (ha : ‖phase k a - 1‖ ≤ ε) (hb : ‖phase k b - 1‖ ≤ ε) (he : a = b+c) :
    ‖phase k c - 1‖ ≤ 2*ε
```

- `shifts_intersect` · line 3986 · unverified · axioms unavailable

```lean
lemma shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ range t)
    (hsize : 2*t < H*#A) (hv : H*v ≤ t) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Icc 1 H, a = b + l*v
```

- `inverse` · line 4015 · unverified · axioms unavailable

```lean
lemma inverse (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range t)
    (hclose : ∀ a ∈ A, ‖phase k a-1‖ ≤ ε)
    (hsize : 2*t < H*#A) :
    ∃ q ∈ Icc 1 H, (t:ℝ)*‖phase k q-1‖ ≤ 6*H^2*ε
```

- `phase_scale` · line 4070 · unverified · axioms unavailable

```lean
lemma phase_scale (k : ZMod N) (c a : ℕ) : phase ((c:ZMod N)*k) a = phase k (c*a)
```

- `mass_step` · line 4074 · unverified · axioms unavailable

```lean
lemma mass_step (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1) (r : ℕ) :
    H*mass k t ε c (r+1) ≤ 2*t^(r+1) +
    H*t*∑ q ∈ Icc 1 H, mass k t (6*H^2*ε/t) (c*q) r
```

- `many_step` · line 4109 · unverified · axioms unavailable

```lean
lemma many_step (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : 12*H*ε ≤ 1)
    (hbig : 2*(r+1)*t^(r+1) < H*mass k t ε c (r+1)) :
    ∃ q ∈ Icc 1 H, 2*r*t^r < H^2*mass k t (6*H^2*ε/t) (c*q) r
```

- `inverse_three` · line 4132 · unverified · axioms unavailable

```lean
lemma inverse_three (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (h : ¬ Near k t H) :
    H * mass k t (H/t) 24 3 ≤ 6*t^3
```

- `upper_succ` · line 4194 · unverified · axioms unavailable

```lean
lemma upper_succ (f : ℕ → ℂ) (m : ℕ) :
    upper f (m+1) = upper f m + f m * conj (∑ x ∈ range (m+1), f x)
```

- `upper_bound` · line 4208 · unverified · axioms unavailable

```lean
lemma upper_bound (f : ℕ → ℂ) (m : ℕ) : (size f m)^2 ≤ 2*(upper f m).re
```

- `differencing` · line 4218 · unverified · axioms unavailable

```lean
lemma differencing (f : ℕ → ℂ) {m t : ℕ} (h : m ≤ t) :
    (size f m)^2 ≤ 2 * ∑ a ∈ range t, size (diff f a) (m-a)
```

- `cauchy_range` · line 4228 · unverified · axioms unavailable

```lean
lemma cauchy_range (t : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range t, f i)^2 ≤ t*∑ i ∈ range t, f i^2
```

- `diff4` · line 4232 · unverified · axioms unavailable

```lean
lemma diff4 (f : ℕ → ℂ) {t m : ℕ} (h : m ≤ t) :
    (size f m)^4 ≤ 8*t*∑ a ∈ range t, ∑ b ∈ range t,
       size (diff (diff f a) b) (m-a-b)
```

- `diff8` · line 4247 · unverified · axioms unavailable

```lean
lemma diff8 (f : ℕ → ℂ) (t : ℕ) :
    (size f t)^8 ≤ 128*(t:ℝ)^4*∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (diff (diff (diff f a) b) c) (t-a-b-c)
```

- `quartic_size` · line 4277 · unverified · axioms unavailable

```lean
lemma quartic_size (k : ZMod N) (t : ℕ) :
    ‖quartic t k‖ = size (monomial k t) t
```

- `third_formula` · line 4283 · unverified · axioms unavailable

```lean
lemma third_formula (k : ZMod N) (t a b c x : ℕ) :
    third k t a b c x = third k t a b c 0 * phase k (24*a*b*c)^x
```

- `third_norm` · line 4292 · unverified · axioms unavailable

```lean
lemma third_norm (k : ZMod N) (t a b c x : ℕ) :
    ‖third k t a b c x‖ = 1
```

- `linear_sum` · line 4296 · unverified · axioms unavailable

```lean
lemma linear_sum (k : ZMod N) (t a b c m : ℕ) :
    size (third k t a b c) m * ‖phase k (24*a*b*c)-1‖ ≤ 2
```

- `linear_pointwise` · line 4304 · unverified · axioms unavailable

```lean
lemma linear_pointwise (k : ZMod N) {t : ℕ} (ht : 0 < t) (a b c H : ℕ) :
    H * size (third k t a b c) (t-a-b-c) ≤
      2*t+(H:ℝ)*t*mass k t (H/t) (24*a*b*c) 0
```

- `linear_total` · line 4325 · unverified · axioms unavailable

```lean
lemma linear_total (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    H * (∑ a ∈ range t, ∑ b ∈ range t, ∑ c ∈ range t,
       size (third k t a b c) (t-a-b-c)) ≤ 8*(t:ℝ)^4
```

- `weyl_bound` · line 4341 · unverified · axioms unavailable

```lean
theorem weyl_bound (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t)
    (hn : ¬ Near k t H) :
    (H:ℝ)*‖quartic t k‖^8 ≤ 1024*(t:ℝ)^8
```

- `arcs_max` · line 4358 · unverified · axioms unavailable

```lean
lemma arcs_max {t H : ℕ} (hH : 0 < H) (ht : 64*H^4 ≤ t) (N : ℕ) [NeZero N] :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
      ∀ k ∈ (arcs N t H)ᶜ, ‖quartic t k‖ ≤ δ
```

- `major_sum` · line 4373 · unverified · axioms unavailable

```lean
lemma major_sum (S : Finset ℕ) (N : ℕ) [NeZero N] (t H : ℕ) :
    ∑ n ∈ S, major N t H n = (∑ k ∈ arcs N t H, term t S k).re
```

- `energy_log` · line 4378 · unverified · axioms unavailable

```lean
lemma energy_log (t : ℕ) :
    (#(E (t^2)):ℝ) ≤ (t:ℝ)^4 * (17+16*Real.log (2*t^2))
```

- `arc_bound` · line 4387 · unverified · axioms unavailable

```lean
theorem arc_bound {t H : ℕ} (hN : 18*t^4 < N) (hH : 0 < H) (ht : 64*H^4 ≤ t)
    {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, a n ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hmain : ∀ n ∈ S, (N:ℝ)*(1+B) ≤ major N t H n) :
    H*((#S:ℝ)*B^2)^4 ≤ 1024*(t:ℝ)^24*(17+16*Real.log (2*t^2))^4
```

- `sq_fibre` · line 4418 · unverified · axioms unavailable

```lean
lemma sq_fibre {s : Finset (ZMod p)} (h : ∀ u ∈ s, ∀ v ∈ s, u^2 = v^2) :
    #s ≤ 2
```

- `lines_count` · line 4425 · unverified · axioms unavailable

```lean
lemma lines_count {a b : ZMod p} (ha : a ≠ 0) (h2 : (2:ZMod p) ≠ 0) :
    p-3 ≤ #(lines a b)
```

- `conic_count` · line 4453 · unverified · axioms unavailable

```lean
lemma conic_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-3 ≤ #(conicPts c)
```

- `good_count` · line 4474 · unverified · axioms unavailable

```lean
lemma good_count (c : ZMod p) (hc : c ≠ 0) (h2 : (2:ZMod p) ≠ 0)
    (h3 : (3:ZMod p) ≠ 0) : p-7 ≤ #(goodPts c)
```

- `goodX_count` · line 4501 · unverified · axioms unavailable

```lean
lemma goodX_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) : p-4 ≤ #(goodX p n)
```

- `loc_mem` · line 4527 · unverified · axioms unavailable

```lean
lemma loc_mem {n m x b z : ℕ} : (x,b,z) ∈ loc n m ↔
    (x < m ∧ b < m ∧ z < m) ∧ OK n m (x,b,z)
```

- `to_loc` · line 4531 · unverified · axioms unavailable

```lean
lemma to_loc {n : ℕ} (x t u : ZMod p) (h : (t,u) ∈ goodPts (C n x))
    (h2 : (2:ZMod p) ≠ 0) :
    (x.val,((t-1)/2).val,((u-1)/2).val) ∈ loc n p
```

- `prime_count` · line 4562 · unverified · axioms unavailable

```lean
lemma prime_count (n : ℕ) (h2 : (2:ZMod p) ≠ 0) (h3 : (3:ZMod p) ≠ 0) :
    (p-4)*(p-7) ≤ #(loc n p)
```

- `ok_congr` · line 4581 · unverified · axioms unavailable

```lean
lemma ok_congr {n m x b z x' b' z' : ℕ} (h : OK n m (x,b,z))
    (hx : x' ≡ x [MOD m]) (hb : b' ≡ b [MOD m]) (hz : z' ≡ z [MOD m]) :
    OK n m (x',b',z')
```

- `red_mem` · line 4589 · unverified · axioms unavailable

```lean
lemma red_mem {m n x b z : ℕ} (hm : 0 < m) (h : OK n m (x,b,z)) :
    red m (x,b,z) ∈ loc n m
```

- `count_pos` · line 4594 · unverified · axioms unavailable

```lean
lemma count_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 1 ≤ #(loc n m)
```

- `extend` · line 4598 · unverified · axioms unavailable

```lean
lemma extend {n m p x b z : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (h : OK n m (x,b,z)) :
    ∃ u v : ℕ, (if p = 2 then u else v) = 0 ∧
      OK n (m*p) (x,b+m*u,z+m*v)
```

- `digit` · line 4633 · unverified · axioms unavailable

```lean
lemma digit {x m p i : ℕ} (hx : x < m) (hi : i < p) :
    (x+m*i)%(m*p)/m = i
```

- `residue` · line 4642 · unverified · axioms unavailable

```lean
lemma residue {x m : ℕ} (p i j : ℕ) (hx : x < m) :
    ((x+m*i+m*j)%(m*p))%m = x
```

- `lift_count` · line 4647 · unverified · axioms unavailable

```lean
lemma lift_count {n m p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hm' : 0 < m) :
    #(loc n m)*p^2 ≤ #(loc n (m*p))
```

- `red_crt` · line 4671 · unverified · axioms unavailable

```lean
lemma red_crt {a b x y : ℕ} (h : a.Coprime b) (hx : x < a) (hy : y < b) :
    ∃ k, k ≡ x [MOD a] ∧ k ≡ y [MOD b] ∧
      k%(a*b)%a = x ∧ k%(a*b)%b = y
```

- `crt_count` · line 4681 · unverified · axioms unavailable

```lean
lemma crt_count {a b n : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    #(loc n a)*#(loc n b) ≤ #(loc n (a*b))
```

- `power_linear` · line 4698 · unverified · axioms unavailable

```lean
lemma power_linear (a r : ℕ) : a^r*(a+(r+1)) ≤ (a+1)^(r+1)
```

- `small_power` · line 4709 · unverified · axioms unavailable

```lean
lemma small_power (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 10) :
    p^2*(p-1)^48 ≤ p^48
```

- `large_power` · line 4713 · unverified · axioms unavailable

```lean
lemma large_power (p : ℕ) (hp : 10 < p) :
    p*(p-1)^24 ≤ (p-7)*p^24
```

- `prime_density` · line 4727 · unverified · axioms unavailable

```lean
lemma prime_density (p n : ℕ) (hp : p.Prime) :
    p^2*p.totient^48 ≤ #(loc n p)*p^48
```

- `prime_power_density` · line 4747 · unverified · axioms unavailable

```lean
lemma prime_power_density (p n j : ℕ) (hp : p.Prime) :
    (p^(j+1))^2*(p^(j+1)).totient^48 ≤ #(loc n (p^(j+1)))*(p^(j+1))^48
```

- `uniform_density` · line 4766 · unverified · axioms unavailable

```lean
theorem uniform_density (m n : ℕ) (hm : 0 < m) :
    m^2*m.totient^48 ≤ #(loc n m)*m^48
```

- `fourth_steps` · line 4788 · unverified · axioms unavailable

```lean
lemma fourth_steps {d u t : ℕ} (hd : d ≤ u) (hu : u ≤ 2*t) :
    u^4 ≤ d^4 + 32*t^3*(u-d)
```

- `find_band` · line 4798 · unverified · axioms unavailable

```lean
lemma find_band {t n Q M R : ℕ} (hl : 2*t^4 ≤ n) (hu : n+R < (2*t)^4)
    (hq : Q ≤ t^4) (hM : 32*t^3*M ≤ R) :
    ∃ d, ∀ x, d < x → x ≤ d+M → x ∈ xs t ∧ n < x^4+Q ∧ x^4+Q ≤ n+R
```

- `many_fibres` · line 4822 · unverified · axioms unavailable

```lean
lemma many_fibres {α β : Type} [DecidableEq β] {s : Finset α} (f : α → β)
    (b : Finset β) (k : ℕ) (hk : ∀ j ∈ b, k ≤ #{i ∈ s | f i = j}) :
    #b * k ≤ #s
```

- `count_class` · line 4830 · unverified · axioms unavailable

```lean
lemma count_class {α : Type} {m r : ℕ} (hr : r < m) (d X : ℕ)
    (s : Finset α) (f : ℕ → α) (hf : Function.Injective f)
    (h : ∀ x, d < x → x ≤ d+m*X → x%m = r → f x ∈ s) :
    X ≤ #s
```

- `label_prime` · line 4859 · unverified · axioms unavailable

```lean
lemma label_prime {y m b : ℕ} (hy : y.Prime) (hb : b < m)
    (he : y ≡ b+1 [MOD m]) : (y-1)%m = b
```

- `pool_mem` · line 4865 · unverified · axioms unavailable

```lean
lemma pool_mem {t w n L x y z : ℕ} (hx : x ∈ xs t) (hp : (y,z) ∈ P (t^2))
    (ho : OK n (2*w) (label (2*w) (x,y,z))) (hl : n < x^4+Q (y,z))
    (hu : x^4+Q (y,z) ≤ n+L*w) :
    (x,y,z) ∈ pool t w n L
```

- `small_pair` · line 4881 · unverified · axioms unavailable

```lean
lemma small_pair {y z t : ℕ} (hy : 4*y ≤ t^2) (hz : 4*z ≤ t^2) (h : 0 < z) :
    Q (y,z) ≤ t^4
```

- `pool_bound` · line 4888 · unverified · axioms unavailable

```lean
theorem pool_bound {t w n L X Z A : ℕ} (hl : 2*t^4 ≤ n) (hu : n+L*w < (2*t)^4)
    (hp : ∀ b < 2*w, (b+1).Coprime (2*w) → A ≤ #(ap t (2*w) b))
    (hz : 4*(2*w*Z) ≤ t^2) (hx : 32*t^3*(2*w*X) ≤ L*w) :
    #(loc n (2*w)) * (A*Z*X) ≤ #(pool t w n L)
```

- `count_le` · line 4925 · unverified · axioms unavailable

```lean
lemma count_le (t n : ℕ) : count t n ≤ a n
```

- `pool_sum` · line 4933 · unverified · axioms unavailable

```lean
lemma pool_sum {w : ℕ} (hw : 0 < w) (t n L : ℕ) :
    #(pool t w n L) = ∑ j ∈ Icc 1 L, count t (n+j*w)
```

- `amin_le` · line 4963 · unverified · axioms unavailable

```lean
lemma amin_le {b m : ℕ} (t : ℕ) (hb : b < m) (hc : (b+1).Coprime m) :
    amin t m ≤ #(ap t m b)
```

- `amin_attained` · line 4970 · unverified · axioms unavailable

```lean
lemma amin_attained (t m : ℕ) : ∃ b ∈ range (m+1), (b+1).Coprime m ∧
    amin t m = #(ap t m b)
```

- `ap_bound` · line 4981 · unverified · axioms unavailable

```lean
lemma ap_bound (u m b : ℕ) :
    psiAP ((b+1:ℕ) : ZMod m) u - (Chebyshev.psi u - Chebyshev.theta u) ≤
      (#{p ∈ u.primesLE | p ≡ b+1 [MOD m]}:ℝ)*Real.log u
```

- `eventual_class` · line 5008 · unverified · axioms unavailable

```lean
lemma eventual_class {m b : ℕ} [NeZero m] (hb : (b+1).Coprime m) :
    ∀ᶠ u : ℕ in atTop, (u:ℝ) ≤ 2*m.totient*
      #{p ∈ u.primesLE | p ≡ b+1 [MOD m]}*Real.log u
```

- `amin_growth` · line 5024 · unverified · axioms unavailable

```lean
lemma amin_growth (m : ℕ) [NeZero m] :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^2 ≤ 32*m.totient*amin t m*Real.log t
```

- `assemble` · line 5053 · unverified · axioms unavailable

```lean
lemma assemble {C A m t Z X L S : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (hC : m^2*m.totient^48 ≤ C*m^48)
    (hA : (t:ℝ)^2 ≤ 32*m.totient*A*Real.log t)
    (hZ : t^2 ≤ 8*m*Z) (hX : L ≤ 128*t^3*X) (hS : C*(A*Z*X) ≤ S) :
    (L:ℝ)*t*(m.totient:ℝ)^47 ≤ 32768*(m:ℝ)^47*S*Real.log t
```

- `twice_floor` · line 5072 · unverified · axioms unavailable

```lean
lemma twice_floor {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2*b*(a/b)
```

- `local_mean` · line 5080 · unverified · axioms unavailable

```lean
theorem local_mean {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, ∀ n L : ℕ, 2*t^4 ≤ n → n+L*w < (2*t)^4 → 64*t^3 ≤ L →
      (L:ℝ)*t*((2*w).totient:ℝ)^47 ≤
        32768*((2*w:ℕ):ℝ)^47*(∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ))*Real.log t
```

- `inversion` · line 5114 · unverified · axioms unavailable

```lean
lemma inversion {t n : ℕ} (hN : 18*t^4 < N) (hn : n < N) :
    ∑ k : ZMod N, quartic t k * binary t k * conj (phase k n) = N * (count t n:ℂ)
```

- `one_shift` · line 5122 · unverified · axioms unavailable

```lean
lemma one_shift {n w L t : ℕ} (hN : 18*t^4 < N) (hn : n+L*w < N) :
    ∑ k : ZMod N, coeff t w L k * conj (phase k n) =
      (N:ℂ)*((∑ j ∈ Icc 1 L, (count t (n+j*w):ℂ)) - L*count t n)
```

- `lower` · line 5140 · unverified · axioms unavailable

```lean
lemma lower {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n+L*w < N)
    (hbad : ∀ n ∈ S, a n ≤ 1) {B : ℝ}
    (hh : ∀ n ∈ S, (L:ℝ)+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (#S:ℝ)*(N*B) ≤ (∑ k : ZMod N, coeff t w L k * conj (wave S id k)).re
```

- `variance` · line 5154 · unverified · axioms unavailable

```lean
theorem variance {t w L : ℕ} (hN : 18*t^4 < N) {S : Finset ℕ}
    (hs : ∀ n ∈ S, n+L*w < N) (hbad : ∀ n ∈ S, a n ≤ 1) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ n ∈ S, (L:ℝ)+B ≤ ∑ j ∈ Icc 1 L, (count t (n+j*w):ℝ)) :
    (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2
```

- `kernel_norm` · line 5171 · unverified · axioms unavailable

```lean
lemma kernel_norm (w L : ℕ) (k : ZMod N) : ‖kernel w L k‖ ≤ 2*L
```

- `outside` · line 5179 · unverified · axioms unavailable

```lean
theorem outside {t H : ℕ} (hN : 18*t^4 < N) (ht : 64*H^4 ≤ t) (hH : 0 < H) (w L : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ (H:ℝ)*δ^8 ≤ 1024*(t:ℝ)^8 ∧
    ∑ k ∈ (arcs N t H)ᶜ, ‖coeff t w L k‖^2 ≤
      (2*L*δ)^2 * (N*((t:ℝ)^4 * (17+16*Real.log (2*t^2))))
```

- `variance_local` · line 5201 · unverified · axioms unavailable

```lean
theorem variance_local {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ {N : ℕ} [NeZero N], 18*t^4 < N →
      ∀ {L : ℕ}, 64*t^3 ≤ L → L*w < t^4 → ∀ {S : Finset ℕ},
        (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
        ∀ {B : ℝ}, 0 ≤ B →
        32768*((2*w:ℕ):ℝ)^47*((L:ℝ)+B)*Real.log t ≤ (L:ℝ)*t*((2*w).totient:ℝ)^47 →
        (N:ℝ)*#S*B^2 ≤ ∑ k : ZMod N, ‖coeff t w L k‖^2
```

- `grid_bound` · line 5231 · unverified · axioms unavailable

```lean
lemma grid_bound (q : ℕ) : #(q.divisorsAntidiagonal.biUnion grid) ≤ 6*q*#q.divisors
```

- `pair_bound` · line 5258 · unverified · axioms unavailable

```lean
lemma pair_bound (q : ℕ) (hq : 0 < q) : #(pairs q) ≤ 6*q*#q.divisors
```

- `totient_lower` · line 5288 · unverified · axioms unavailable

```lean
lemma totient_lower (q : ℕ) (hq : 0 < q) : q ≤ #q.divisors*q.totient
```

- `pg_bound` · line 5299 · unverified · axioms unavailable

```lean
lemma pg_bound {t q : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) (a : ℕ) :
    (q:ℝ)*#(pg t q a)*Real.log t ≤ 170*(t:ℝ)^2*#q.divisors
```

- `coll_residue` · line 5327 · unverified · axioms unavailable

```lean
lemma coll_residue {q t p r : ℕ} (hq : 0 < q) (h : (p,r) ∈ pcoll t q) :
    (p%q,r%q) ∈ pairs q
```

- `pcoll_bound` · line 5344 · unverified · axioms unavailable

```lean
lemma pcoll_bound {q t : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) :
    (q:ℝ)*#(pcoll t q)*(Real.log t)^2 ≤ 173400*(t:ℝ)^4*(#q.divisors:ℝ)^3
```

- `centre_phase` · line 5378 · unverified · axioms unavailable

```lean
lemma centre_phase (hd : q ∣ N) (a : ZMod q) (j : ℕ) :
    phase (centre N a) j = phase a j
```

- `phase_freq` · line 5389 · unverified · axioms unavailable

```lean
lemma phase_freq (k l : ZMod N) (j : ℕ) :
    phase (k+l) j = phase k j * phase l j
```

- `phase_reduced` · line 5393 · unverified · axioms unavailable

```lean
lemma phase_reduced (k : ZMod N) (x : ℕ) : phase k (x%N) = phase k x
```

- `ortho_mod` · line 5396 · unverified · axioms unavailable

```lean
lemma ortho_mod (x y : ℕ) :
    ∑ k : ZMod q, phase k x * conj (phase k y) = if x ≡ y [MOD q] then (q:ℂ) else 0
```

- `binary_split` · line 5407 · unverified · axioms unavailable

```lean
lemma binary_split (t : ℕ) (k : ZMod N) : binary t k = primeSum t k * triSum t k
```

- `prime_pair` · line 5410 · unverified · axioms unavailable

```lean
lemma prime_pair (hd : q ∣ N) (b : ZMod N) (x y : ℕ) :
    ‖∑ a : ZMod q, phase (centre N a + b) x * conj (phase (centre N a + b) y)‖ =
    if x ≡ y [MOD q] then (q:ℝ) else 0
```

- `prime_average` · line 5422 · unverified · axioms unavailable

```lean
lemma prime_average (hd : q ∣ N) (b : ZMod N) (t : ℕ) :
    ∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2 ≤ (q:ℝ)*#(pcoll t q)
```

- `primes_on_arcs` · line 5441 · unverified · axioms unavailable

```lean
theorem primes_on_arcs (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    (∑ a : ZMod q, ‖primeSum t (centre N a+b)‖^2)*(Real.log t)^2 ≤
      173400*(t:ℝ)^4*(#q.divisors:ℝ)^3
```

- `translate` · line 5453 · unverified · axioms unavailable

```lean
lemma translate (f : ℕ → ℂ) (d n : ℕ) :
    (∑ j ∈ range n, f (d+j)) + ∑ j ∈ range d, f j =
    (∑ j ∈ range d, f (n+j)) + ∑ j ∈ range n, f j
```

- `period_sum` · line 5458 · unverified · axioms unavailable

```lean
lemma period_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range n, f (d+j) = ∑ j ∈ range n, f j
```

- `repeat_sum` · line 5464 · unverified · axioms unavailable

```lean
lemma repeat_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range (d*n), f j = (d:ℂ)*∑ j ∈ range n, f j
```

- `is_periodic` · line 5476 · unverified · axioms unavailable

```lean
lemma is_periodic (a : ZMod q) {x y : ℕ} (h : x ≡ y [MOD q]) :
    phase a x = phase a y
```

- `four_period` · line 5479 · unverified · axioms unavailable

```lean
lemma four_period (a : ZMod q) (j : ℕ) : phase a ((q+j)^4) = phase a (j^4)
```

- `tri_add` · line 5482 · unverified · axioms unavailable

```lean
lemma tri_add (i j : ℕ) : tri (i+j) = tri i+tri j+i*j
```

- `tri_period` · line 5485 · unverified · axioms unavailable

```lean
lemma tri_period (a : ZMod q) (j : ℕ) : phase a (tri (2*q+j)) = phase a (tri j)
```

- `phase_one` · line 5492 · unverified · axioms unavailable

```lean
lemma phase_one {a : ZMod q} (ha : IsUnit a) (h : ℕ) :
    phase a h = 1 ↔ q ∣ h
```

- `triangular_corr` · line 5498 · unverified · axioms unavailable

```lean
lemma triangular_corr (a : ZMod q) (h : ℕ) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) =
    phase a (tri h) * ∑ z ∈ range (2*q), phase a h ^ z
```

- `triangular_zero` · line 5508 · unverified · axioms unavailable

```lean
lemma triangular_zero {a : ZMod q} (ha : IsUnit a) (h : ℕ) (hh : ¬q ∣ h) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) = 0
```

- `triangular_energy` · line 5516 · unverified · axioms unavailable

```lean
lemma triangular_energy (a : ZMod q) :
    ((‖∑ j ∈ range (2*q), phase a (tri j)‖^2:ℝ):ℂ) =
    ∑ h ∈ range (2*q), ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z))
```

- `triangular_bound` · line 5525 · unverified · axioms unavailable

```lean
lemma triangular_bound {a : ZMod q} (ha : IsUnit a) :
    q*‖G2 a‖^2 ≤ 1
```

- `avg_bound` · line 5553 · unverified · axioms unavailable

```lean
lemma avg_bound {n : ℕ} {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖average n f‖ ≤ 1
```

- `quartic_period` · line 5561 · unverified · axioms unavailable

```lean
lemma quartic_period (a : ZMod q) {t : ℕ} (hd : q ∣ t) :
    quartic t a = (t:ℂ)*G4 a
```

- `large_multiple` · line 5575 · unverified · axioms unavailable

```lean
lemma large_multiple {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H) (hhq : 24*H^7 < q) :
    ∃ t, 64*H^4 ≤ t ∧ q ∣ t ∧ ¬ Near a t H
```

- `small_denominator` · line 5596 · unverified · axioms unavailable

```lean
lemma small_denominator {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
    (hhq : 24*H^7 < q) : (H:ℝ)*‖G4 a‖^8 ≤ 1024
```

- `complete_fourth` · line 5607 · unverified · axioms unavailable

```lean
theorem complete_fourth {a : ZMod q} (ha : IsUnit a) :
    (q:ℝ)*‖G4 a‖^56 ≤ scale
```

- `norm_sum_unit` · line 5637 · unverified · axioms unavailable

```lean
lemma norm_sum_unit {α : Type} {f : α → ℂ} (s : Finset α) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ #s
```

- `shift` · line 5641 · unverified · axioms unavailable

```lean
lemma shift (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) (d n : ℕ) :
    ‖(∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j)‖ ≤ 2*d
```

- `shift_slow` · line 5654 · unverified · axioms unavailable

```lean
lemma shift_slow (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    (d n : ℕ) {E : ℝ} (hn : 0 < n)
    (he : ∀ j < n, (n:ℝ)*‖g (d+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - ∑ j ∈ range n, f (d+j)*g j‖ ≤ 2*d+E
```

- `blocks` · line 5670 · unverified · axioms unavailable

```lean
lemma blocks (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hp : ∀ i, f (d+i) = f i)
    {E : ℝ} (he : ∀ h < d, ∀ j < n, (n:ℝ)*‖g (h+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - average d f * ∑ j ∈ range n, g j‖ ≤ 2*d+E
```

- `phase_step` · line 5693 · unverified · axioms unavailable

```lean
lemma phase_step (k : ZMod N) {x y : ℕ} (h : x ≤ y) :
    ‖phase k y-phase k x‖ ≤ ((y-x:ℕ):ℝ)*‖phase k 1-1‖
```

- `phase_error` · line 5700 · unverified · axioms unavailable

```lean
lemma phase_error (k : ZMod N) {n t x y A : ℕ} {R : ℝ}
    (h : x ≤ y) (hxy : n*(y-x) ≤ A*t^4)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) :
    (n:ℝ)*‖phase k y-phase k x‖ ≤ A*R
```

- `wave_blocks` · line 5712 · unverified · axioms unavailable

```lean
lemma wave_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) (p : ℕ → ℕ)
    {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (l : ℕ)
    (hp : ∀ i, phase a (p (T+i)) = phase a (p i)) {E : ℝ}
    (he : ∀ h < T, ∀ j < n, (n:ℝ)*‖phase b (p (l+(h+j)))-phase b (p (l+j))‖ ≤ E) :
    ‖wave (Ico l (l+n)) p (centre N a+b) -
       average T (fun i => phase a (p i))*wave (Ico l (l+n)) p b‖ ≤ 2*T+E
```

- `quartic_blocks` · line 5724 · unverified · axioms unavailable

```lean
lemma quartic_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖quartic t (centre N a+b)-G4 a*quartic t b‖ ≤ 2*q+↑(256*q:ℕ)*R
```

- `triangular_blocks` · line 5739 · unverified · axioms unavailable

```lean
lemma triangular_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖triSum t (centre N a+b)-G2 a*triSum t b‖ ≤ 2*↑(2*q:ℕ)+↑(6*q:ℕ)*R
```

- `wave_norm` · line 5758 · unverified · axioms unavailable

```lean
lemma wave_norm {α : Type} (A : Finset α) (f : α → ℕ) (k : ZMod N) :
    ‖wave A f k‖ ≤ #A
```

- `quartic_norm` · line 5761 · unverified · axioms unavailable

```lean
lemma quartic_norm (t : ℕ) (k : ZMod N) : ‖quartic t k‖ ≤ t
```

- `tri_norm` · line 5764 · unverified · axioms unavailable

```lean
lemma tri_norm (t : ℕ) (k : ZMod N) : ‖triSum t k‖ ≤ (t:ℝ)^2
```

- `prime_norm` · line 5768 · unverified · axioms unavailable

```lean
lemma prime_norm (t : ℕ) (k : ZMod N) : ‖primeSum t k‖ ≤ (t:ℝ)^2
```

- `delta_formula` · line 5789 · unverified · axioms unavailable

```lean
lemma delta_formula (x : ℕ) : delta x = 4*x^3+6*x^2+4*x+1
```

- `delta_pos` · line 5793 · unverified · axioms unavailable

```lean
lemma delta_pos (x : ℕ) : 0 < delta x
```

- `delta_lower` · line 5795 · unverified · axioms unavailable

```lean
lemma delta_lower (x : ℕ) : x^3 ≤ delta x
```

- `delta_mono` · line 5797 · unverified · axioms unavailable

```lean
lemma delta_mono : Monotone delta
```

- `slab_size` · line 5802 · unverified · axioms unavailable

```lean
lemma slab_size (x : ℕ) : #(slab x) = delta x
```

- `part_norm` · line 5804 · unverified · axioms unavailable

```lean
lemma part_norm (x : ℕ) (k : ZMod N) : ‖part x k‖ ≤ 1
```

- `smooth_norm` · line 5809 · unverified · axioms unavailable

```lean
lemma smooth_norm (t : ℕ) (k : ZMod N) : ‖smooth t k‖ ≤ t
```

- `smooth_error` · line 5812 · unverified · axioms unavailable

```lean
lemma smooth_error {t : ℕ} (k : ZMod N) {R : ℝ} (ht : 0 < t)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) : ‖quartic t k - smooth t k‖ ≤ 32*R
```

- `disjoint_slabs` · line 5842 · unverified · axioms unavailable

```lean
lemma disjoint_slabs {x y i : ℕ} (hx : i ∈ slab x) (hy : i ∈ slab y) : x = y
```

- `slab_N` · line 5851 · unverified · axioms unavailable

```lean
lemma slab_N {t x : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t) :
    ∀ i ∈ slab x, i < N
```

- `part_disjoint` · line 5858 · unverified · axioms unavailable

```lean
lemma part_disjoint {t x y : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t)
    (hy : y ∈ xs t) (he : y ≠ x) :
    ∑ k : ZMod N, part x k * conj (part y k) = 0
```

- `smooth_inner` · line 5872 · unverified · axioms unavailable

```lean
lemma smooth_inner {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖smooth t k‖^2 = ∑ x ∈ xs t, ∑ k : ZMod N, ‖part x k‖^2
```

- `smooth_energy` · line 5882 · unverified · axioms unavailable

```lean
lemma smooth_energy {t : ℕ} (hN : 18*t^4 < N) (ht : 0 < t) :
    (t:ℝ)^2*∑ k : ZMod N, ‖smooth t k‖^2 ≤ N
```

- `endpoints` · line 5899 · unverified · axioms unavailable

```lean
lemma endpoints (k : ZMod N) (x : ℕ) : part x k*(phase k 1-1) =
    (phase k ((x+1)^4)-phase k (x^4))/(delta x:ℂ)
```

- `variation` · line 5907 · unverified · axioms unavailable

```lean
lemma variation {t u : ℕ} (hu : t ≤ u) (k : ZMod N) :
    ‖(∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ)‖ ≤
      2/(delta t:ℝ) - 1/(delta u:ℝ)
```

- `smooth_derivative` · line 5934 · unverified · axioms unavailable

```lean
lemma smooth_derivative (t : ℕ) (k : ZMod N) :
    (t:ℝ)^3*‖smooth t k*(phase k 1-1)‖ ≤ 2
```

- `shift_est` · line 5948 · unverified · axioms unavailable

```lean
lemma shift_est {s : ℕ} (hs : s < N) (t : ℕ) :
    (t:ℝ)^6*∑ k : ZMod N, ‖smooth t k*(phase k s-1)‖^2 ≤ 4*N*s
```

- `small_kernel` · line 5968 · unverified · axioms unavailable

```lean
lemma small_kernel {t L w : ℕ} (hw : L*w < N) :
    (t:ℝ)^6 * ∑ b : ZMod N, ‖smooth t b*kernel w L b‖^2 ≤ 4*N*(L:ℝ)^2*(L*w:ℝ)
```

- `centre_kernel` · line 5988 · unverified · axioms unavailable

```lean
lemma centre_kernel (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {w : ℕ}
    (hw : q ∣ w) (L : ℕ) : kernel w L (centre N a+b) = kernel w L b
```

- `div_exists` · line 6003 · unverified · axioms unavailable

```lean
lemma div_exists (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ q : ℕ, 0 < j → (#q.divisors:ℝ)^j ≤ c*q
```

- `rc_nonneg` · line 6012 · unverified · axioms unavailable

```lean
lemma rc_nonneg (j : ℕ) : 0 ≤ rc j
```

- `C_nonneg` · line 6013 · unverified · axioms unavailable

```lean
lemma C_nonneg : 0 ≤ C
```

- `root_pos` · line 6015 · unverified · axioms unavailable

```lean
lemma root_pos (q : ℕ) (hq : 0 < q) : 0 < root q
```

- `den_pos` · line 6016 · unverified · axioms unavailable

```lean
lemma den_pos (q : ℕ) (hq : 0 < q) : 0 < den q
```

- `root_pow` · line 6018 · unverified · axioms unavailable

```lean
lemma root_pow (q : ℕ) : (root q)^56 = q
```

- `div_cast` · line 6022 · unverified · axioms unavailable

```lean
lemma div_cast (q j : ℕ) (hj : 0 < j) : (#q.divisors:ℝ)^j ≤ rc j*q
```

- `absorb` · line 6025 · unverified · axioms unavailable

```lean
lemma absorb {x D : ℝ} (hx : 0 ≤ x) (_hD : 0 ≤ D)
    (hd : D^168 ≤ rc 168*q) (hh : q*x^56 ≤ scale) :
    root q*D^3*x^2 ≤ C
```

- `complete` · line 6044 · unverified · axioms unavailable

```lean
lemma complete {a : ZMod q} (ha : IsUnit a) :
    den q * (#q.divisors:ℝ)^3 * (‖G4 a‖^2*‖G2 a‖^2) ≤ C
```

- `units_mem` · line 6059 · unverified · axioms unavailable

```lean
lemma units_mem {a : ZMod q} : a ∈ units q ↔ IsUnit a
```

- `local_bound` · line 6066 · unverified · axioms unavailable

```lean
theorem local_bound (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖localTerm t a b‖^2 ≤
      173400*C*(t:ℝ)^4
```

- `combine_error` · line 6093 · unverified · axioms unavailable

```lean
lemma combine_error {u v r s : ℂ} {A B X Y : ℝ} (ha : ‖u-r‖ ≤ A)
    (hb : ‖v-s‖ ≤ B) (hx : ‖r‖ ≤ X) (hy : ‖v‖ ≤ Y) :
    ‖u*v-r*s‖ ≤ A*Y+X*B
```

- `model_error` · line 6105 · unverified · axioms unavailable

```lean
lemma model_error {t : ℕ} (w L : ℕ) (hd : q ∣ N) (a : ZMod q) (b : ZMod N)
    (hqt : q ≤ t) {R : ℝ} (hr : 1 ≤ R) (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖coeff t w L (centre N a+b)-model t w L a b‖ ≤ 600*q*R*(t:ℝ)^4*L
```

- `fluctuation_nn` · line 6152 · unverified · axioms unavailable

```lean
lemma fluctuation_nn (t w L q : ℕ) (b : ZMod N) : 0 ≤ fluctuation t w L q b
```

- `fluctuation_le` · line 6156 · unverified · axioms unavailable

```lean
lemma fluctuation_le (hd : q ∣ N) (t w L : ℕ) (b : ZMod N) (a : ZMod q) :
    ‖model t w L a b‖^2 ≤ ‖localTerm t a b‖^2*(t:ℝ)^4*fluctuation t w L q b
```

- `fluctuation_energy` · line 6171 · unverified · axioms unavailable

```lean
lemma fluctuation_energy {t w L : ℕ} (hN : 18*t^4 < N) (ht : 0 < t)
    (hw : L*w < t^4) {q : ℕ} {η : ℝ} (_hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (t:ℝ)^2 * ∑ b : ZMod N, fluctuation t w L q b ≤ 4*N*(L:ℝ)^2*η
```

- `model_at_offset` · line 6197 · unverified · axioms unavailable

```lean
lemma model_at_offset {t : ℕ} (ht : 1 < t) (w L : ℕ) (hd : q ∣ N)
    (hqt : q ≤ t) (b : ZMod N) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖model t w L a b‖^2 ≤
      173400*C*(t:ℝ)^8*fluctuation t w L q b
```

- `baseMass_nn` · line 6212 · unverified · axioms unavailable

```lean
lemma baseMass_nn (N t L : ℕ) : 0 ≤ baseMass N t L
```

- `model_total` · line 6214 · unverified · axioms unavailable

```lean
theorem model_total {t w L : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hd : q ∣ N) (hqt : q ≤ t) {η : ℝ} (hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * (∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) ≤
      693600*C*baseMass N t L*(η/den q)
```

- `phase_sub` · line 6234 · unverified · axioms unavailable

```lean
lemma phase_sub (k l : ZMod N) (j : ℕ) :
    phase (k-l) j = phase k j * conj (phase l j)
```

- `mean_geom` · line 6238 · unverified · axioms unavailable

```lean
lemma mean_geom (hd : q ∣ N) (k : ZMod N) :
    ∑ a : ZMod q, wave (range q) id (k-centre N a) = q
```

- `approx` · line 6251 · unverified · axioms unavailable

```lean
lemma approx (hd : q ∣ N) (k : ZMod N) :
    ∃ a : ZMod q, ‖phase (k-centre N a) 1-1‖ ≤ ‖phase k q-1‖
```

- `reduce_centre` · line 6272 · unverified · axioms unavailable

```lean
lemma reduce_centre (hd : q ∣ N) (a : ZMod q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ∃ u : ZMod r, IsUnit u ∧ centre N u = centre N a
```

- `piece_eq` · line 6299 · unverified · axioms unavailable

```lean
lemma piece_eq (t R : ℕ) : piece N t R q =
    (offsets N t R ×ˢ units q).image fun u => centre N u.2+u.1
```

- `cover` · line 6303 · unverified · axioms unavailable

```lean
lemma cover {t H : ℕ} (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    arcs N t H ⊆ (Icc 1 (24*H^7)).biUnion (fun d => piece N t (216*H^15) d)
```

- `offset_large` · line 6321 · unverified · axioms unavailable

```lean
lemma offset_large {t R D : ℕ} (ht : 0 < t) (hD : 2*R*D ≤ t^4)
    (b : ZMod N) (hb : b ∈ offsets N t R) :
    (D:ℝ) ≤ 2*‖wave (range D) id b‖
```

- `offset_count` · line 6341 · unverified · axioms unavailable

```lean
lemma offset_count {t R : ℕ} (hN : 18*t^4 < N) (hr : 0 < R) (ht : 2*R ≤ t^4) :
    (#(offsets N t R):ℝ)*(t:ℝ)^4 ≤ 16*N*R
```

- `sum_cover` · line 6370 · unverified · axioms unavailable

```lean
lemma sum_cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α)
    (U : α → Finset β) (h : s ⊆ I.biUnion U) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s, f b ≤ ∑ i ∈ I, ∑ b ∈ U i, f b
```

- `sum_over_image` · line 6385 · unverified · axioms unavailable

```lean
lemma sum_over_image {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β)
    {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a)
```

- `cost` · line 6392 · unverified · axioms unavailable

```lean
lemma cost {t w L R : ℕ} (hd : q ∣ N) (hqt : q ≤ t) (hr : 0 < R) :
    ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
     2*(∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) +
     2*#(offsets N t R)*q*(600*q*R*(t:ℝ)^4*L)^2
```

- `piece_bound` · line 6426 · unverified · axioms unavailable

```lean
lemma piece_bound {t w L R Q : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hw : L*w < t^4)
    (hd : q ∣ N) (hqQ : q ≤ Q) (hQt : Q ≤ t) (hr : 0 < R) (hr' : 2*R ≤ t^4)
    {η : ℝ} (hη : 0 ≤ η) (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * ∑ k ∈ piece N t R q, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(η/den q)+remainder Q R t)
```

- `eta_nn` · line 6446 · unverified · axioms unavailable

```lean
lemma eta_nn (K q : ℕ) : 0 ≤ eta K q
```

- `major_sum_bound` · line 6448 · unverified · axioms unavailable

```lean
theorem major_sum_bound {t w L H K : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hQt : 24*H^7 ≤ t) (hH : 0 < H)
    (hr : 2*(216*H^15) ≤ t^4) (hd : ∀ q ∈ Icc 1 (24*H^7), q ∣ N) :
    (Real.log t)^2 * ∑ k ∈ arcs N t H, ‖coeff t w L k‖^2 ≤
      baseMass N t L*(1387200*C*(∑ q ∈ Icc 1 (24*H^7), eta K q/den q)+
        ↑(24*H^7:ℕ)*remainder (24*H^7) (216*H^15) t)
```

- `series_nn` · line 6490 · unverified · axioms unavailable

```lean
lemma series_nn : 0 ≤ series
```

- `gain_pos` · line 6491 · unverified · axioms unavailable

```lean
lemma gain_pos {K : ℕ} (hk : 0 < K) : 0 < gain K
```

- `gain_pow` · line 6493 · unverified · axioms unavailable

```lean
lemma gain_pow (K : ℕ) : gain K ^ 112 = K
```

- `gain_mono` · line 6497 · unverified · axioms unavailable

```lean
lemma gain_mono : Monotone gain
```

- `gain_ge` · line 6501 · unverified · axioms unavailable

```lean
lemma gain_ge {K : ℕ} (h : 0 < K) : 1 ≤ gain K
```

- `eta_le` · line 6504 · unverified · axioms unavailable

```lean
lemma eta_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
    gain K * eta K q ≤ gain q
```

- `sum_eta` · line 6518 · unverified · axioms unavailable

```lean
lemma sum_eta {K : ℕ} (hK : 0 < K) (Q : ℕ) :
    gain K * (∑ q ∈ Icc 1 Q, eta K q / den q) ≤ series
```

- `size_conditions` · line 6544 · unverified · axioms unavailable

```lean
lemma size_conditions {m t : ℕ} (hm : 1 ≤ m) (h : 432*m^1462 ≤ t) :
    64*(m^20)^4 ≤ t ∧ Q m ≤ t ∧ 2*R m ≤ t^4
```

- `remainder_small` · line 6553 · unverified · axioms unavailable

```lean
lemma remainder_small {m t : ℕ} (ht : 1 < t) (h : 432*m^1462 ≤ t)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (htg : costConst*G ≤ t) :
    G*(Q m:ℝ)*remainder (Q m) (R m) t ≤ 1
```

- `log_factor` · line 6567 · unverified · axioms unavailable

```lean
lemma log_factor {m t : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log t ≤ 2*m) :
    17+16*Real.log (2*(t:ℝ)^2) ≤ 100*m
```

- `minor_small` · line 6575 · unverified · axioms unavailable

```lean
lemma minor_small {t m : ℕ} (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G δ : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (he : ((m^20:ℕ):ℝ)*δ^8 ≤ 1024*(t:ℝ)^8) :
    G*(Real.log t)^2*4*δ^2*(17+16*Real.log (2*t^2)) ≤ (t:ℝ)^2
```

- `bound_pos` · line 6598 · unverified · axioms unavailable

```lean
lemma bound_pos : 0 < bound
```

- `minor_total` · line 6603 · unverified · axioms unavailable

```lean
lemma minor_total {t m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t) (hm : 1 ≤ m)
    (hl : Real.log t ≤ 2*m) {G : ℝ} (hg : 0 ≤ G) (hmg : 9600*G ≤ m)
    (hs : 64*(m^20)^4 ≤ t) (w L : ℕ) :
    G * (Real.log t)^2 * ∑ k ∈ (arcs N t (m^20))ᶜ, ‖coeff t w L k‖^2 ≤ baseMass N t L
```

- `total` · line 6613 · unverified · axioms unavailable

```lean
theorem total {t w L K m : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hK : 0 < K) (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w)
    (hL : L*w*K ≤ t^4) (hd : ∀ q ∈ Icc 1 (Q m), q ∣ N)
    (hm : 1 ≤ m) (hs : 432*m^1462 ≤ t) (hl : Real.log t ≤ 2*m)
    (hmg : 9600*gain K ≤ m) (htg : costConst*gain K ≤ t) :
    gain K*(Real.log t)^2*(∑ k : ZMod N, ‖coeff t w L k‖^2) ≤ baseMass N t L*bound
```

- `large_log` · line 6636 · unverified · axioms unavailable

```lean
lemma large_log (G : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ 432*m^1462 ≤ t ∧ Real.log t ≤ 2*m ∧
      9600*G ≤ m ∧ costConst*G ≤ t
```

- `loss_pos` · line 6660 · unverified · axioms unavailable

```lean
lemma loss_pos {w : ℕ} (hw : 0 < w) : 0 < loss w
```

- `loss_log` · line 6665 · unverified · axioms unavailable

```lean
lemma loss_log {w : ℕ} (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, loss w*Real.log t ≤ t
```

- `surplus` · line 6675 · unverified · axioms unavailable

```lean
lemma surplus {w t : ℕ} (hw : 0 < w) (ht : 1 < t)
    (hl : loss w*Real.log t ≤ t) (L : ℕ) :
    32768*((2*w:ℕ):ℝ)^47*((L:ℝ)+(L:ℝ)*t/(loss w*Real.log t))*Real.log t ≤
      (L:ℝ)*t*((2*w).totient:ℝ)^47
```

- `cancel` · line 6689 · unverified · axioms unavailable

```lean
lemma cancel {t L w K s : ℕ} (ht : 1 < t) (hw : 0 < w) (hL : 0 < L)
    (h : gain K*(Real.log t)^2*((N:ℝ)*s*(L*t/(loss w*Real.log t))^2) ≤
      baseMass N t L*bound) :
    gain K*s ≤ (t:ℝ)^4*(loss w)^2*bound
```

- `scaled_count` · line 6701 · unverified · axioms unavailable

```lean
theorem scaled_count {K w : ℕ} (hK : 0 < K) (hw : 0 < w)
    (hwK : ∀ q, 0 < q → q ≤ K → q ∣ w) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
      gain K*#S ≤ (t:ℝ)^4*(loss w)^2*bound
```

- `find_A` · line 6732 · unverified · axioms unavailable

```lean
lemma find_A (u : ℝ) : ∃ A : ℕ, 0 < A ∧ u ≤ harmonic A
```

- `harmonic_sum` · line 6740 · unverified · axioms unavailable

```lean
lemma harmonic_sum (A : ℕ) : ∑ i ∈ Icc 1 A, 1/(i:ℝ) = harmonic A
```

- `large_primes` · line 6745 · unverified · axioms unavailable

```lean
lemma large_primes {A K : ℕ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ A < p ∧ p ≤ K) :
    (∑ p ∈ P, 1/(p:ℝ))*(harmonic A:ℝ) ≤ 1+Real.log ↑(K*A)
```

- `euler` · line 6777 · unverified · axioms unavailable

```lean
lemma euler (m : ℕ) (hm : 0 < m) :
    Real.log ((m:ℝ)/m.totient) =
      ∑ p ∈ m.primeFactors, Real.log ((p:ℝ)/((p-1:ℕ):ℝ))
```

- `log_factor_le` · line 6794 · unverified · axioms unavailable

```lean
lemma log_factor_le {p : ℕ} (h : p.Prime) :
    Real.log ((p:ℝ)/((p-1:ℕ):ℝ)) ≤ 2*(1/(p:ℝ))
```

- `harmonic_total` · line 6803 · unverified · axioms unavailable

```lean
lemma harmonic_total {A K : ℕ} (hK : 2 ≤ K) (hA : 0 < A)
    (J : ℕ) (hJ : 2*J ≤ (harmonic A:ℝ)) :
    (2:ℝ)*J*(∑ p ∈ (2*K.factorial).primeFactors, 1/(p:ℝ)) ≤
      2*J*(harmonic A:ℝ)+1+Real.log A+Real.log K
```

- `ratio_pos` · line 6831 · unverified · axioms unavailable

```lean
lemma ratio_pos (K : ℕ) : 0 < ratio K
```

- `ratio_growth` · line 6836 · unverified · axioms unavailable

```lean
theorem ratio_growth (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 2 ≤ K → (ratio K)^J ≤ c*K
```

- `choose_K` · line 6855 · unverified · axioms unavailable

```lean
lemma choose_K {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ (loss K.factorial)^2*bound ≤ ε*gain K
```

- `sparse_in_box` · line 6883 · unverified · axioms unavailable

```lean
theorem sparse_in_box {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, 2*t^4 ≤ n ∧ n ≤ 15*t^4 ∧ a n ≤ 1) →
      (#S:ℝ) ≤ ε*(t:ℝ)^4
```

- `choose_box` · line 6900 · unverified · axioms unavailable

```lean
lemma choose_box {T n : ℕ} (hT : 3 ≤ T) (h : 3*T^4 ≤ n) :
    ∃ t, T ≤ t ∧ 3*t^4 ≤ n ∧ n ≤ 15*t^4
```

- `interval_count` · line 6914 · unverified · axioms unavailable

```lean
lemma interval_count {ε : ℝ} (he : 0 < ε) : ∃ B : ℝ, ∀ n : ℕ, (#(bad n):ℝ) ≤ B+ε*n
```

- `density_zero` · line 6945 · unverified · axioms unavailable

```lean
theorem density_zero :
    Tendsto (fun n : ℕ => (#(bad n):ℝ)/n) atTop (𝓝 0)
```

- `phase_sym` · line 6967 · unverified · axioms unavailable

```lean
lemma phase_sym (k : ZMod m) (u v : ℕ) :
    phase k (u*v) = phase (u:ZMod m) ((v:ZMod m)*k).val
```

- `small_inj` · line 6972 · unverified · axioms unavailable

```lean
lemma small_inj {S : ℕ} {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ x+S)
    (he : (x:ZMod m)*k = y*k) : y ≤ x
```

- `bil_sq` · line 6989 · unverified · axioms unavailable

```lean
lemma bil_sq {A B : Finset ℕ} {S : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) {k : ZMod m} (hk : k ≠ 0)
    (hs : (S:ℝ)*‖phase k 1-1‖ ≤ 1) :
    ‖bil A B k‖^2 ≤ (#A:ℝ)*m*#B
```

- `geom_large` · line 7025 · unverified · axioms unavailable

```lean
lemma geom_large {S : ℕ} {k : ZMod m} (hs : 1 < (S:ℝ)*‖phase k 1-1‖) (D : ℕ) :
    ‖geom D k‖ ≤ 2*S
```

- `point_bound` · line 7038 · unverified · axioms unavailable

```lean
lemma point_bound {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3)
    {k : ZMod m} (hk : k ≠ 0) :
    4*(m:ℝ)*‖bil A B k‖*‖geom D k‖^2 ≤ (#A:ℝ)*#B*D^3
```

- `expansion` · line 7075 · unverified · axioms unavailable

```lean
lemma expansion (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :
    component A B D n c k =
      ∑ u ∈ allSix A B D, phase k (total c u)*conj (phase k n)
```

- `ortho_total` · line 7082 · unverified · axioms unavailable

```lean
lemma ortho_total (A B : Finset ℕ) (D n c : ℕ) :
    ∑ k : ZMod m, component A B D n c k = (m:ℂ)*#(hits A B D m n c)
```

- `count_hits` · line 7091 · unverified · axioms unavailable

```lean
lemma count_hits {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D^4 ≤ 2*m*#(hits A B D m n c)
```

- `hit_cost` · line 7139 · unverified · axioms unavailable

```lean
lemma hit_cost {D : ℕ} (hd : D ≤ m) (A B : Finset ℕ) (n c : ℕ) :
    #(hits A B D m n c) ≤ #(found A B D m n c)*D^3
```

- `many_pairs` · line 7156 · unverified · axioms unavailable

```lean
theorem many_pairs {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ range m)
    (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x+S) (hd : D ≤ m) (hp : 0 < D)
    (h₁ : 16*m^3 ≤ #A*#B*D^2) (h₂ : 16*S^2*m ≤ D^3) (n c : ℕ) :
    #A*#B*D ≤ 2*m*#(found A B D m n c)
```

- `found_mem` · line 7165 · unverified · axioms unavailable

```lean
lemma found_mem {A B : Finset ℕ} {u v D n c : ℕ} (h : (u,v) ∈ found A B D m n c) :
    u ∈ A ∧ v ∈ B ∧ ∃ r ≤ 4*D, c+u*v+r ≡ n [MOD m]
```

- `save` · line 7180 · unverified · axioms unavailable

```lean
lemma save {c t i j : ℕ} (ht : 10^10 ≤ t) (hc : c ≤ 10^10) (h : i < j) :
    c*t^i ≤ t^j
```

- `U_eq` · line 7187 · unverified · axioms unavailable

```lean
lemma U_eq {p : ℕ} (h : 0 < p) : U p+p=p^2
```

- `U_le` · line 7190 · unverified · axioms unavailable

```lean
lemma U_le (p : ℕ) : U p ≤ p^2
```

- `U_mono` · line 7192 · unverified · axioms unavailable

```lean
lemma U_mono : Monotone U
```

- `U_gap` · line 7194 · unverified · axioms unavailable

```lean
lemma U_gap {x y w : ℕ} (h : x < y) (hw : w ≤ x) : U x+w ≤ U y
```

- `U_diff` · line 7199 · unverified · axioms unavailable

```lean
lemma U_diff {a p t : ℕ} (ha : a ≤ p) (hp : p ≤ 4*t^78) (hg : p ≤ a+t^62) :
    U p ≤ U a+8*t^140
```

- `fat_card` · line 7219 · unverified · axioms unavailable

```lean
lemma fat_card {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    #(fat t P) = #P*t^42
```

- `fat_mem` · line 7234 · unverified · axioms unavailable

```lean
lemma fat_mem {t a x : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t)
    (hx : x ∈ fat t P) :
    x ≤ 17*t^156 ∧ U a ≤ x ∧ x ≤ U a+9*t^140
```

- `choose_modulus` · line 7251 · unverified · axioms unavailable

```lean
lemma choose_modulus {t n a b : ℕ} (ht : 10^10 ≤ t) (hl : t^400 ≤ n)
    (hu : n ≤ 2*t^400) (ha : U a ≤ 17*t^156) (hb : U b ≤ 17*t^156) :
    ∃ m : ℕ, t^200 ≤ m ∧ m ≤ 4*t^200 ∧
      tri m+U a*U b ≤ n ∧ n ≤ tri m+U a*U b+m
```

- `loss_product` · line 7272 · unverified · axioms unavailable

```lean
lemma loss_product {x y a b L R : ℕ} (ha : a ≤ x) (_hb : b ≤ y)
    (hx : x ≤ a+R) (hy : y ≤ b+R) (hxl : x ≤ L) (hyl : y ≤ L) :
    x*y ≤ a*b+2*L*R
```

- `lower_shift` · line 7279 · unverified · axioms unavailable

```lean
lemma lower_shift {t m n B V W s : ℕ} (ht : 10^10 ≤ t)
    (hm : t^200 ≤ m) (h₁ : tri m+B ≤ n) (h₂ : n ≤ tri m+B+m)
    (hB : B ≤ V) (hv : V ≤ B+306*t^296)
    (hw : W ≤ V) (hv' : V ≤ W+34*t^198) (hs : s ≤ 4*t^198)
    (he : tri m+t^198+V+s ≡ n [MOD m]) :
    ∃ z, 0 < z ∧ W+tri z ≤ n ∧ n ≤ W+tri z+39*t^198
```

- `ways_mem` · line 7323 · unverified · axioms unavailable

```lean
lemma ways_mem {t n : ℕ} {P Q : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ ways t n P Q ↔ (u.1 ∈ P ∧ u.2 ∈ Q) ∧ Good t n u
```

- `thick_hits` · line 7328 · unverified · axioms unavailable

```lean
lemma thick_hits {t n m a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hm : t^200 ≤ m)
    (h₁ : tri m+U a*U b ≤ n) (h₂ : n ≤ tri m+U a*U b+m) :
    #(found (fat t P) (fat t Q) (t^198) m n (tri m+t^198)) ≤ #(ways t n P Q)*(t^42)^2
```

- `fat_many` · line 7360 · unverified · axioms unavailable

```lean
lemma fat_many {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    t^103 ≤ #(fat t P)
```

- `base_small` · line 7365 · unverified · axioms unavailable

```lean
lemma base_small {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    U a ≤ 17*t^156
```

- `block_estimate` · line 7371 · unverified · axioms unavailable

```lean
lemma block_estimate {t n a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hl : t^400 ≤ n) (hu : n ≤ 2*t^400) :
    #P * #Q ≤ 8*t^2*#(ways t n P Q)
```

- `band_mem` · line 7414 · unverified · axioms unavailable

```lean
lemma band_mem {x p : ℕ} : p ∈ band x ↔ x < p ∧ p ≤ 2*x ∧ p.Prime
```

- `weighted_band` · line 7418 · unverified · axioms unavailable

```lean
lemma weighted_band (x : ℕ) :
    Chebyshev.theta (↑(2*x:ℕ)) - Chebyshev.theta x ≤ (#(band x):ℝ)*Real.log ↑(2*x:ℕ)
```

- `many_band` · line 7431 · unverified · axioms unavailable

```lean
lemma many_band : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 2*#(band x)*Real.log ↑(2*x:ℕ)
```

- `bands_large` · line 7445 · unverified · axioms unavailable

```lean
lemma bands_large : ∀ᶠ t : ℕ in atTop, ∀ x, t^78 ≤ x → x ≤ 2*t^78 →
    6*t^77 ≤ #(band x)
```

- `group_block` · line 7480 · unverified · axioms unavailable

```lean
lemma group_block {t x i : ℕ} (ht : 10^10 ≤ t) (hx : t^78 ≤ x) (hx' : x ≤ 2*t^78)
    (hi : i ∈ dense t (band x)) :
    Block t (i*t^62) (group t (band x) i)
```

- `retained` · line 7493 · unverified · axioms unavailable

```lean
lemma retained {t x : ℕ} (ht : 10^10 ≤ t) (hx : x ≤ 2*t^78)
    (h : 6*t^77 ≤ #(band x)) :
    t^77 ≤ ∑ i ∈ dense t (band x), #(group t (band x) i)
```

- `sum_pairs` · line 7525 · unverified · axioms unavailable

```lean
lemma sum_pairs (t n : ℕ) (P Q : Finset ℕ) :
    (∑ i ∈ dense t P, ∑ j ∈ dense t Q, #(ways t n (group t P i) (group t Q j))) ≤
      #(ways t n P Q)
```

- `count_near` · line 7545 · unverified · axioms unavailable

```lean
theorem count_near :
    ∀ᶠ t : ℕ in atTop, ∀ n, t^400 ≤ n → n ≤ 2*t^400 →
      t^154 ≤ 8*t^2*#(near t n)
```

- `band_pair` · line 7565 · unverified · axioms unavailable

```lean
lemma band_pair {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ near t n) :
    u.1.Prime ∧ u.2.Prime ∧ u.1 ≤ 2*t^78 ∧ 2*t^78 < u.2
```

- `semi_inj` · line 7572 · unverified · axioms unavailable

```lean
lemma semi_inj (t n : ℕ) : Set.InjOn semi (near t n)
```

- `semi_weight` · line 7586 · unverified · axioms unavailable

```lean
lemma semi_weight {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ near t n) :
    ((semi u)^2).totient = U u.1*U u.2
```

- `round_four` · line 7595 · unverified · axioms unavailable

```lean
lemma round_four {t r : ℕ} (ht : 10^10 ≤ t) (hr : r ≤ 39*t^198) :
    ∃ x e, x^4+e=r ∧ e<t^149
```

- `near_witness` · line 7623 · unverified · axioms unavailable

```lean
lemma near_witness {t n : ℕ} (ht : 10^10 ≤ t) (u : ℕ × ℕ) (hu : u ∈ near t n) :
    ∃ x z e, 0 < z ∧ e < t^149 ∧ x^4+((semi u)^2).totient+tri z+e = n
```

- `improved_gap` · line 7629 · unverified · axioms unavailable

```lean
theorem improved_gap : ∀ᶠ t : ℕ in atTop, ∀ n, t^400 ≤ n → n ≤ 2*t^400 →
    ∃ N ≤ n, n < N+t^149 ∧ 2*t^2 < a N
```

- `elementary_growth` · line 7658 · unverified · axioms unavailable

```lean
lemma elementary_growth (t j : ℕ) : (t+1)^(j+1) ≤ (t+1)*t^j + j*(t+1)^j
```

- `growth` · line 7669 · unverified · axioms unavailable

```lean
lemma growth {t j : ℕ} (ht : 2*j ≤ t) : (t+1)^j ≤ 2*t^j
```

- `uniform_gap` · line 7676 · unverified · axioms unavailable

```lean
theorem uniform_gap :
    ∀ᶠ n : ℕ in atTop, ∃ N ≤ n, (n-N)^400 < n^149 ∧ n < (a N)^200
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMAPNT.RI_eq_zero` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (H : DifferentiableOn ℂ f (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1)) :
  OMAPNT.RI f x0 x1 y0 y1 = 0
```

- `OMAPNT.integral_b_div_sq_add_sq` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
  ∫ (x : ℝ) in -a..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b)
```

- `OMAPNT.inv_sub_inv_horiz` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
  (↑x + ↑(-b) * Complex.I)⁻¹ - (↑x + ↑b * Complex.I)⁻¹ = 2 * Complex.I * ↑(b / (x ^ 2 + b ^ 2))
```

- `OMAPNT.inv_sub_inv_vert` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
  Complex.I * (↑a + ↑y * Complex.I)⁻¹ - Complex.I * (↑(-a) + ↑y * Complex.I)⁻¹ = 2 * Complex.I * ↑(a / (y ^ 2 + a ^ 2))
```

- `OMAPNT.ii_inv_horiz` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
  IntervalIntegrable (fun x => (↑x + ↑c * Complex.I)⁻¹) MeasureTheory.volume x0 x1
```

- `OMAPNT.ii_inv_vert` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
  IntervalIntegrable (fun y => (↑c + ↑y * Complex.I)⁻¹) MeasureTheory.volume y0 y1
```

- `OMAPNT.RI_inv_sym` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
  OMAPNT.RI (fun z => z⁻¹) (-a) a (-b) b = 2 * ↑Real.pi * Complex.I
```

- `OMAPNT.RIable_of_contOn` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : ContinuousOn f (Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1 \ {0}))
  (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : OMAPNT.RIable f x0 x1 y0 y1
```

- `OMAPNT.RI_add` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : OMAPNT.RIable f x0 x1 y0 y1) (hg : OMAPNT.RIable g x0 x1 y0 y1) :
  OMAPNT.RI (fun z => f z + g z) x0 x1 y0 y1 = OMAPNT.RI f x0 x1 y0 y1 + OMAPNT.RI g x0 x1 y0 y1
```

- `OMAPNT.RI_sub` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : OMAPNT.RIable f x0 x1 y0 y1) (hg : OMAPNT.RIable g x0 x1 y0 y1) :
  OMAPNT.RI (fun z => f z - g z) x0 x1 y0 y1 = OMAPNT.RI f x0 x1 y0 y1 - OMAPNT.RI g x0 x1 y0 y1
```

- `OMAPNT.RI_const_mul` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
  OMAPNT.RI (fun z => k * f z) x0 x1 y0 y1 = k * OMAPNT.RI f x0 x1 y0 y1
```

- `OMAPNT.RI_congr` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ (z : ℂ), z ≠ 0 → f z = g z) (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0)
  (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : OMAPNT.RI f x0 x1 y0 y1 = OMAPNT.RI g x0 x1 y0 y1
```

- `OMAPNT.RI_split` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
  (h1 : IntervalIntegrable (fun x => f (↑x + ↑y0 * Complex.I)) MeasureTheory.volume x0 m)
  (h2 : IntervalIntegrable (fun x => f (↑x + ↑y0 * Complex.I)) MeasureTheory.volume m x1)
  (h3 : IntervalIntegrable (fun x => f (↑x + ↑y1 * Complex.I)) MeasureTheory.volume x0 m)
  (h4 : IntervalIntegrable (fun x => f (↑x + ↑y1 * Complex.I)) MeasureTheory.volume m x1) :
  OMAPNT.RI f x0 x1 y0 y1 = OMAPNT.RI f x0 m y0 y1 + OMAPNT.RI f m x1 y0 y1
```

- `OMAPNT.RI_inv` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
  OMAPNT.RI (fun z => z⁻¹) (-a) c (-b) b = 2 * ↑Real.pi * Complex.I
```

- `OMAPNT.RI_pole` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hV : IsOpen V)
  (hR : Set.uIcc (-a) c ×ℂ Set.uIcc (-b) b ⊆ V) (hH : DifferentiableOn ℂ H V) :
  OMAPNT.RI (fun z => H z / z) (-a) c (-b) b = 2 * ↑Real.pi * Complex.I * H 0
```

- `OMAPNT.norm_integrand_le` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.norm_integrand_le {a : ℝ → ℝ} {B : ℝ} (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
  ‖↑(a x) * ↑x ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1)
```

- `OMAPNT.aesm_integrand` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.aesm_integrand {a : ℝ → ℝ} (hmeas : Measurable a) (z : ℂ) (μ : MeasureTheory.Measure ℝ) :
  MeasureTheory.AEStronglyMeasurable (fun x => ↑(a x) * ↑x ^ (-z - 1)) μ
```

- `OMAPNT.integrableOn_integrand` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.integrableOn_integrand {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {z : ℂ}
  (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
  MeasureTheory.IntegrableOn (fun x => ↑(a x) * ↑x ^ (-z - 1)) (Set.Ioi c) MeasureTheory.volume
```

- `OMAPNT.tail_eq` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tail_eq {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {z : ℂ} (hz : 0 < z.re)
  {X : ℝ} (hX : 1 ≤ X) : OMAPNT.Gint a z - OMAPNT.GX a X z = ∫ (x : ℝ) in Set.Ioi X, ↑(a x) * ↑x ^ (-z - 1)
```

- `OMAPNT.tail_bound` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tail_bound {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {z : ℂ}
  (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) : ‖OMAPNT.Gint a z - OMAPNT.GX a X z‖ ≤ B * (X ^ (-z.re) / z.re)
```

- `OMAPNT.head_bound` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.head_bound {a : ℝ → ℝ} {B : ℝ} (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {z : ℂ} (hz : z.re < 0) {X : ℝ}
  (hX : 1 ≤ X) : ‖OMAPNT.GX a X z‖ ≤ B * (X ^ (-z.re) / -z.re)
```

- `OMAPNT.rpow_neg_mul_exp` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) : X ^ (-σ) * Real.exp (σ * Real.log X) = 1
```

- `OMAPNT.tail_bound_exp` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tail_bound_exp {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {z : ℂ}
  (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) : ‖OMAPNT.Gint a z - OMAPNT.GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re
```

- `OMAPNT.head_bound_exp` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.head_bound_exp {a : ℝ → ℝ} {B : ℝ} (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {z : ℂ} (hz : z.re < 0) {X : ℝ}
  (hX : 1 ≤ X) : ‖OMAPNT.GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / -z.re
```

- `OMAPNT.GX_differentiable` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.GX_differentiable {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {X : ℝ}
  (hX : 1 ≤ X) : Differentiable ℂ (OMAPNT.GX a X)
```

- `OMAPNT.KN_zero` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.KN_zero (L R : ℝ) : OMAPNT.KN L R 0 = 1
```

- `OMAPNT.KN_differentiable` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.KN_differentiable (L R : ℝ) : Differentiable ℂ (OMAPNT.KN L R)
```

- `OMAPNT.norm_PK` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.norm_PK (P z : ℂ) (L R : ℝ) : ‖P * OMAPNT.KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / ↑R ^ 2‖ / ‖z‖
```

- `OMAPNT.pt_gen` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c) (hq : ‖1 + z ^ 2 / ↑R ^ 2‖ ≤ d)
  (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) : ‖P * OMAPNT.KN L R z / z‖ ≤ c * d / e
```

- `OMAPNT.q_top` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) : ‖1 + z ^ 2 / ↑R ^ 2‖ ≤ 3 * |z.re| / R
```

- `OMAPNT.q_box` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) : ‖1 + z ^ 2 / ↑R ^ 2‖ ≤ 5
```

- `OMAPNT.abs_mul_exp_le` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) : |x| * Real.exp (x * L) ≤ 1 / L
```

- `OMAPNT.ii_h` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
  (h : ∀ x ∈ Set.uIcc p q, ↑x + ↑c * Complex.I ∈ S) :
  IntervalIntegrable (fun x => F (↑x + ↑c * Complex.I)) MeasureTheory.volume p q
```

- `OMAPNT.ii_v` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
  (h : ∀ y ∈ Set.uIcc p q, ↑c + ↑y * Complex.I ∈ S) :
  IntervalIntegrable (fun y => F (↑c + ↑y * Complex.I)) MeasureTheory.volume p q
```

- `OMAPNT.memh` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ Set.uIcc x0 x1) (hc : c ∈ Set.uIcc y0 y1) (hc0 : c ≠ 0) :
  ↑x + ↑c * Complex.I ∈ Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1 \ {0}
```

- `OMAPNT.memv` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ Set.uIcc x0 x1) (hy : y ∈ Set.uIcc y0 y1) (hc0 : c ≠ 0) :
  ↑c + ↑y * Complex.I ∈ Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1 \ {0}
```

- `OMAPNT.uIcc_sub` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d) (hx : x ∈ Set.uIcc a b) :
  x ∈ Set.uIcc c d
```

- `OMAPNT.nb` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Set.Ioc a b, ‖F x‖ ≤ C) :
  ‖∫ (x : ℝ) in a..b, F x‖ ≤ C * (b - a)
```

- `OMAPNT.norm9` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
  ‖a1 - a2 + Complex.I * a3 + (f1 - f2 - Complex.I * f3) - (h1 - h2 - Complex.I * h3)‖ ≤
    ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖
```

- `OMAPNT.newman_core` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.newman_core {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {G : ℂ → ℂ}
  {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ (z : ℂ), 0 ≤ z.re → z ∈ U) (hG : DifferentiableOn ℂ G U)
  (hGeq : ∀ (z : ℂ), 0 < z.re → G z = OMAPNT.Gint a z) {R : ℝ} (hR : 0 < R) :
  ∃ C δ,
    0 < δ ∧
      ∀ (X : ℝ),
        1 < X → 2 * Real.pi * ‖G 0 - OMAPNT.GX a X 0‖ ≤ 32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X))
```

- `OMAPNT.newman` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.newman {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {G : ℂ → ℂ} {U : Set ℂ}
  (hU : IsOpen U) (hHP : ∀ (z : ℂ), 0 ≤ z.re → z ∈ U) (hG : DifferentiableOn ℂ G U)
  (hGeq : ∀ (z : ℂ), 0 < z.re → G z = OMAPNT.Gint a z) :
  Filter.Tendsto (fun X => OMAPNT.GX a X 0) Filter.atTop (nhds (G 0))
```

- `OMAPNT.newman_real` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.newman_real {a : ℝ → ℝ} {B : ℝ} (hmeas : Measurable a) (hbd : ∀ (x : ℝ), 1 ≤ x → |a x| ≤ B) {G : ℂ → ℂ}
  {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ (z : ℂ), 0 ≤ z.re → z ∈ U) (hG : DifferentiableOn ℂ G U)
  (hGeq : ∀ (z : ℂ), 0 < z.re → G z = OMAPNT.Gint a z) :
  Filter.Tendsto (fun X => ∫ (x : ℝ) in 1..X, a x / x) Filter.atTop (nhds (G 0).re)
```

- `OMAPNT.taub` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
  (hI : Filter.Tendsto (fun X => ∫ (x : ℝ) in 1..X, (S x / x - c) / x) Filter.atTop (nhds l)) :
  Filter.Tendsto (fun x => S x / x) Filter.atTop (nhds c)
```

- `OMAPNT.psiAP_nonneg` · line 965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.psiAP_nonneg {q : ℕ} (b : ZMod q) (x : ℝ) : 0 ≤ OMAPNT.psiAP b x
```

- `OMAPNT.psiAP_mono` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.psiAP_mono {q : ℕ} (b : ZMod q) : Monotone (OMAPNT.psiAP b)
```

- `OMAPNT.Icc_one_eq_Ioc_zero` · line 974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n
```

- `OMAPNT.psiAP_le` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.psiAP_le {q : ℕ} (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : OMAPNT.psiAP b x ≤ (Real.log 4 + 4) * x
```

- `OMAPNT.psiAP_measurable` · line 982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.psiAP_measurable {q : ℕ} (b : ZMod q) : Measurable (OMAPNT.psiAP b)
```

- `OMAPNT.psiAP_div_bound` · line 986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.psiAP_div_bound {q : ℕ} (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) : |OMAPNT.psiAP b x / x| ≤ Real.log 4 + 4
```

- `OMAPNT.A_bound` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.A_bound {q : ℕ} (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
  |OMAPNT.psiAP b x / x - (↑q.totient)⁻¹| ≤ Real.log 4 + 4 + (↑q.totient)⁻¹
```

- `OMAPNT.A_measurable` · line 999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.A_measurable {q : ℕ} (b : ZMod q) : Measurable fun x => OMAPNT.psiAP b x / x - (↑q.totient)⁻¹
```

- `OMAPNT.Uq_open` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.Uq_open {q : ℕ} [NeZero q] : IsOpen (OMAPNT.Uq q)
```

- `OMAPNT.LFunctionTrivChar₁_ne_zero` · line 1018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.LFunctionTrivChar₁_ne_zero {q : ℕ} [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) :
  DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0
```

- `OMAPNT.mem_Uq` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.mem_Uq {q : ℕ} [NeZero q] {z : ℂ} (hz : 0 ≤ z.re) : z ∈ OMAPNT.Uq q
```

- `OMAPNT.aux_differentiableAt` · line 1036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.aux_differentiableAt {q : ℕ} [NeZero q] (b : ZMod q) {s : ℂ} (h1 : DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0)
  (h2 : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) :
  DifferentiableAt ℂ (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux b) s
```

- `OMAPNT.Gq_differentiableOn` · line 1050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.Gq_differentiableOn {q : ℕ} [NeZero q] (b : ZMod q) : DifferentiableOn ℂ (OMAPNT.Gq b) (OMAPNT.Uq q)
```

- `OMAPNT.Gq_eq` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.Gq_eq {q : ℕ} [NeZero q] (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
  OMAPNT.Gq b z = OMAPNT.Gint (fun x => OMAPNT.psiAP b x / x - (↑q.totient)⁻¹) z
```

- `OMAPNT.tendsto_psiAP` · line 1116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tendsto_psiAP {q : ℕ} [NeZero q] (b : ZMod q) (hb : IsUnit b) :
  Filter.Tendsto (fun x => OMAPNT.psiAP b x / x) Filter.atTop (nhds (↑q.totient)⁻¹)
```

- `OMAPNT.psiAP_one` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.psiAP_one (x : ℝ) : OMAPNT.psiAP 1 x = Chebyshev.psi x
```

- `OMAPNT.tendsto_psi_div` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tendsto_psi_div : Filter.Tendsto (fun x => Chebyshev.psi x / x) Filter.atTop (nhds 1)
```

- `OMAPNT.tendsto_theta_div` · line 1142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tendsto_theta_div : Filter.Tendsto (fun x => Chebyshev.theta x / x) Filter.atTop (nhds 1)
```

- `OMAPNT.tendsto_primeCounting_div` · line 1163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tendsto_primeCounting_div :
  Filter.Tendsto (fun x => ↑⌊x⌋₊.primeCounting / (x / Real.log x)) Filter.atTop (nhds 1)
```

- `OMAPNT.primeCounting_isEquivalent` · line 1190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.primeCounting_isEquivalent :
  Asymptotics.IsEquivalent Filter.atTop (fun x => ↑⌊x⌋₊.primeCounting) fun x => x / Real.log x
```

- `OMAPNT.tendsto_primeCounting_nat` · line 1195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMAPNT.tendsto_primeCounting_nat : Filter.Tendsto (fun n => ↑n.primeCounting / (↑n / Real.log ↑n)) Filter.atTop (nhds 1)
```

- `HilbertDB.BrunTitchmarsh.sum_interval_neg_one_pow` · line 1231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.sum_interval_neg_one_pow.{u_1} {ι : Type u_1} [DecidableEq ι] {U T : Finset ι} (hUT : U ⊆ T) :
  ∑ S ∈ T.powerset with U ⊆ S, (-1) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `HilbertDB.BrunTitchmarsh.hFun_pos` · line 1272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.hFun_pos.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) : 0 < HilbertDB.BrunTitchmarsh.hFun g p
```

- `HilbertDB.BrunTitchmarsh.prod_hFun_pos` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_hFun_pos.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι} (hS : S ⊆ Q) :
  0 < ∏ p ∈ S, HilbertDB.BrunTitchmarsh.hFun g p
```

- `HilbertDB.BrunTitchmarsh.one_le_selbergG` · line 1279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.one_le_selbergG.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) :
  1 ≤ HilbertDB.BrunTitchmarsh.selbergG g D
```

- `HilbertDB.BrunTitchmarsh.selbergWeight_mul_prod` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergWeight_mul_prod.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
  HilbertDB.BrunTitchmarsh.selbergWeight g D S * ∏ p ∈ S, g p =
    (-1) ^ S.card / HilbertDB.BrunTitchmarsh.selbergG g D *
      ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, HilbertDB.BrunTitchmarsh.hFun g p
```

- `HilbertDB.BrunTitchmarsh.selbergY` · line 1298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergY.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
  (U : Finset ι) :
  ∑ S ∈ D with U ⊆ S, HilbertDB.BrunTitchmarsh.selbergWeight g D S * ∏ p ∈ S, g p =
    if U ∈ D then ((-1) ^ U.card * ∏ p ∈ U, HilbertDB.BrunTitchmarsh.hFun g p) / HilbertDB.BrunTitchmarsh.selbergG g D
    else 0
```

- `HilbertDB.BrunTitchmarsh.prod_union_eq` · line 1338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_union_eq.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι} (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
  ∏ p ∈ S₁ ∪ S₂, g p =
    ((∏ p ∈ S₁, g p) * ∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, HilbertDB.BrunTitchmarsh.hFun g p)⁻¹ else 0
```

- `HilbertDB.BrunTitchmarsh.selberg_mainTerm` · line 1364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selberg_mainTerm.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q)
  (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
  ∑ S₁ ∈ D,
      ∑ S₂ ∈ D,
        HilbertDB.BrunTitchmarsh.selbergWeight g D S₁ * HilbertDB.BrunTitchmarsh.selbergWeight g D S₂ *
          ∏ p ∈ S₁ ∪ S₂, g p =
    1 / HilbertDB.BrunTitchmarsh.selbergG g D
```

- `HilbertDB.BrunTitchmarsh.abs_selbergWeight_le` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.abs_selbergWeight_le.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q)
  (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) {S : Finset ι} (hS : S ∈ D) :
  |HilbertDB.BrunTitchmarsh.selbergWeight g D S| ≤ 1
```

- `HilbertDB.BrunTitchmarsh.selbergWeight_empty` · line 1468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergWeight_empty.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) :
  HilbertDB.BrunTitchmarsh.selbergWeight g D ∅ = 1
```

- `HilbertDB.BrunTitchmarsh.selberg_sieve_abstract` · line 1477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selberg_sieve_abstract.{u_1, u_2} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} {α : Type u_2} (A : Finset α) (E : α → Finset ι) (hg0 : ∀ p ∈ Q, 0 < g p)
  (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) (X : ℝ)
  (r : Finset ι → ℝ) (hr : ∀ S ⊆ Q, ↑{a ∈ A | S ⊆ E a}.card = X * ∏ p ∈ S, g p + r S) :
  ↑{a ∈ A | Disjoint Q (E a)}.card ≤ X / HilbertDB.BrunTitchmarsh.selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `HilbertDB.BrunTitchmarsh.count_periodic_mul` · line 1555 · verified · axioms `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ (n : ℕ), P n ↔ P (n % m))
  (q : ℕ) : Nat.count P (m * q) = q * Nat.count P m
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_periodic` · line 1568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
  (hper : ∀ (n : ℕ), P n ↔ P (n % m)) (N : ℕ) :
  |↑(Finset.filter P (Finset.range N)).card - ↑N * ↑(Finset.filter P (Finset.range m)).card / ↑m| ≤
    ↑(Finset.filter P (Finset.range m)).card
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_mul` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
  (Finset.filter F (Finset.range (p * m))).card = ∑ j ∈ Finset.range p, {t ∈ Finset.range m | F (j + p * t)}.card
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_shift` · line 1629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m)
  (hpm : p.Coprime m) (hper : ∀ (n : ℕ), P n ↔ P (n % m)) (j : ℕ) :
  {t ∈ Finset.range m | P (j + p * t)}.card = (Finset.filter P (Finset.range m)).card
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_prod` · line 1663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p))
  (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (↑S).Pairwise Nat.Coprime) :
  {r ∈ Finset.range (∏ p ∈ S, p) | ∀ p ∈ S, C p r}.card = ∏ p ∈ S, (Finset.filter (C p) (Finset.range p)).card
```

- `HilbertDB.BrunTitchmarsh.card_residue_error` · line 1705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p)) (S : Finset ℕ)
  (hS : ∀ p ∈ S, 0 < p) (hSc : (↑S).Pairwise Nat.Coprime) (N : ℕ) :
  |↑{n ∈ Finset.range N | ∀ p ∈ S, C p n}.card - ↑N * ∏ p ∈ S, ↑(HilbertDB.BrunTitchmarsh.omega C p) / ↑p| ≤
    ∏ p ∈ S, ↑(HilbertDB.BrunTitchmarsh.omega C p)
```

- `HilbertDB.BrunTitchmarsh.selberg_residue` · line 1727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (hQc : (↑Q).Pairwise Nat.Coprime)
  (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p)) (hω0 : ∀ p ∈ Q, 0 < HilbertDB.BrunTitchmarsh.omega C p)
  (hω1 : ∀ p ∈ Q, HilbertDB.BrunTitchmarsh.omega C p < p) (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q)
  (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
  ↑{n ∈ Finset.range N | ∀ p ∈ Q, ¬C p n}.card ≤
    ↑N / HilbertDB.BrunTitchmarsh.selbergG (fun p => ↑(HilbertDB.BrunTitchmarsh.omega C p) / ↑p) D +
      ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, ↑(HilbertDB.BrunTitchmarsh.omega C p)
```

- `HilbertDB.BrunTitchmarsh.levelFamily_subset` · line 1777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.levelFamily_subset {Q : Finset ℕ} {z : ℕ} (S : Finset ℕ) :
  S ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z → S ⊆ Q
```

- `HilbertDB.BrunTitchmarsh.levelFamily_down` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} (S : Finset ℕ) :
  S ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z → ∀ T ⊆ S, T ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z
```

- `HilbertDB.BrunTitchmarsh.empty_mem_levelFamily` · line 1787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) :
  ∅ ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z
```

- `HilbertDB.BrunTitchmarsh.prod_injOn` · line 1790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (↑Q).Pairwise Nat.Coprime)
  {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `HilbertDB.BrunTitchmarsh.card_levelFamily_le` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (↑Q).Pairwise Nat.Coprime)
  (z : ℕ) : (HilbertDB.BrunTitchmarsh.levelFamily Q z).card ≤ z
```

- `HilbertDB.BrunTitchmarsh.selberg_residue_level` · line 1816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
  (hQc : (↑Q).Pairwise Nat.Coprime) (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p))
  (hω0 : ∀ p ∈ Q, 0 < HilbertDB.BrunTitchmarsh.omega C p) (hω1 : ∀ p ∈ Q, HilbertDB.BrunTitchmarsh.omega C p < p) :
  ↑{n ∈ Finset.range N | ∀ p ∈ Q, ¬C p n}.card ≤
    ↑N /
        HilbertDB.BrunTitchmarsh.selbergG (fun p => ↑(HilbertDB.BrunTitchmarsh.omega C p) / ↑p)
          (HilbertDB.BrunTitchmarsh.levelFamily Q z) +
      ↑z ^ 4
```

- `HilbertDB.BrunTitchmarsh.selbergG_congr` · line 1858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q) {g g' : ℕ → ℝ}
  (h : ∀ p ∈ Q, g p = g' p) : HilbertDB.BrunTitchmarsh.selbergG g D = HilbertDB.BrunTitchmarsh.selbergG g' D
```

- `HilbertDB.BrunTitchmarsh.hFun_inv_nonneg` · line 1866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p
```

- `HilbertDB.BrunTitchmarsh.geom_le_hFun` · line 1872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
  ∑ k ∈ Finset.Ico 1 K, (1 / ↑p) ^ k ≤ HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p
```

- `HilbertDB.BrunTitchmarsh.sum_fiber_le_prod` · line 1880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (z : ℕ) :
  ∑ m ∈ Finset.Ico 1 z with m.primeFactors = S, 1 / ↑m ≤ ∏ p ∈ S, HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p
```

- `HilbertDB.BrunTitchmarsh.harmonic_le_selbergG` · line 1936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (z : ℕ)
  (hQz : ∀ (p : ℕ), Nat.Prime p → p < z → p ∈ Q) :
  ∑ m ∈ Finset.Ico 1 z, 1 / ↑m ≤
    HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p) (HilbertDB.BrunTitchmarsh.levelFamily Q z)
```

- `HilbertDB.BrunTitchmarsh.log_le_sum_Ico_inv` · line 1958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) : Real.log ↑z ≤ ∑ m ∈ Finset.Ico 1 z, 1 / ↑m
```

- `HilbertDB.BrunTitchmarsh.log_le_selbergG` · line 1968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (z : ℕ) (hz : 1 ≤ z)
  (hQz : ∀ (p : ℕ), Nat.Prime p → p < z → p ∈ Q) :
  Real.log ↑z ≤ HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p) (HilbertDB.BrunTitchmarsh.levelFamily Q z)
```

- `HilbertDB.BrunTitchmarsh.selbergG_le_prod_mul` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
  HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
      (HilbertDB.BrunTitchmarsh.levelFamily (Finset.filter Nat.Prime (Finset.range z)) z) ≤
    (∏ p ∈ q.primeFactors, (1 + HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p)) *
      HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
        (HilbertDB.BrunTitchmarsh.levelFamily ({p ∈ Finset.range z | Nat.Prime p ∧ ¬p ∣ q}) z)
```

- `HilbertDB.BrunTitchmarsh.prod_one_add_hFun_mul_totient` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
  (∏ p ∈ q.primeFactors, (1 + HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p)) * (↑q.totient / ↑q) = 1
```

- `HilbertDB.BrunTitchmarsh.totient_mul_log_le_selbergG` · line 2039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
  ↑q.totient / ↑q * Real.log ↑z ≤
    HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
      (HilbertDB.BrunTitchmarsh.levelFamily ({p ∈ Finset.range z | Nat.Prime p ∧ ¬p ∣ q}) z)
```

- `HilbertDB.BrunTitchmarsh.sifted_count` · line 2059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
  ↑{j ∈ Finset.range N | Nat.Prime (r + q * j) ∧ z ≤ r + q * j}.card ≤
    ↑N /
        HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
          (HilbertDB.BrunTitchmarsh.levelFamily ({p ∈ Finset.range z | Nat.Prime p ∧ ¬p ∣ q}) z) +
      ↑z ^ 4
```

- `HilbertDB.BrunTitchmarsh.primes_AP_le_sieve` · line 2119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
  ↑{p ∈ Finset.range (x + 1) | Nat.Prime p ∧ p % q = a % q}.card ≤
    ↑z + (↑(x / q) + 1) / (↑q.totient / ↑q * Real.log ↑z) + ↑z ^ 4
```

- `HilbertDB.BrunTitchmarsh.level_choice` · line 2161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.level_choice (t : ℝ) (ht : 1 < t) :
  2 ≤ ⌈t ^ (1 / 5)⌉₊ ∧
    Real.log t / 5 ≤ Real.log ↑⌈t ^ (1 / 5)⌉₊ ∧ ↑⌈t ^ (1 / 5)⌉₊ + ↑⌈t ^ (1 / 5)⌉₊ ^ 4 ≤ 160 * t / Real.log t
```

- `HilbertDB.BrunTitchmarsh.brun_titchmarsh_AP` · line 2192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
  ↑{p ∈ Finset.range (x + 1) | Nat.Prime p ∧ p % q = a % q}.card ≤ 170 * ↑x / (↑q.totient * Real.log (↑x / ↑q))
```

- `Sun262982.tri_twice` · line 2236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.tri_twice (z : ℕ) : 2 * Sun262982.tri z = z * (z + 1)
```

- `Sun262982.square_weight` · line 2245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.square_weight (y : ℕ) (hy : 0 < y) : (y ^ 2).totient = y * y.totient
```

- `Sun262982.reps_finite` · line 2250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.reps_finite (n : ℕ) : (Sun262982.reps n).Finite
```

- `Sun262982.Certificate.fastPhi_eq` · line 2292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.fastPhi_eq (k n : ℕ) (hn : n ≤ 2 ^ k) : Sun262982.Certificate.fastPhi k n = n.totient
```

- `Sun262982.Certificate.W_eq` · line 2317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.W_eq {y : ℕ} (hy : 0 < y) (hy' : y ≤ 2 ^ 20) : Sun262982.Certificate.W y = (y ^ 2).totient
```

- `Sun262982.Certificate.hit_shift` · line 2320 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Certificate.hit_shift {b d n : ℕ} (h : (b <<< d).testBit n = true) : ∃ r, b.testBit r = true ∧ r + d = n
```

- `Sun262982.Certificate.hit_tri` · line 2325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.hit_tri {i k n : ℕ} (hi : 0 < i) (h : (Sun262982.Certificate.tris i k).testBit n = true) :
  ∃ z > 0, Sun262982.tri z = n + Sun262982.tri i
```

- `Sun262982.Certificate.triangles_sound` · line 2341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.triangles_sound {n : ℕ} (h : Sun262982.Certificate.triangles.testBit n = true) :
  ∃ z > 0, Sun262982.tri z = n
```

- `Sun262982.Certificate.shifts_sound` · line 2353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.shifts_sound {j m n : ℕ} (h : (Sun262982.Certificate.shifts m j).testBit n = true) :
  ∃ i < j, ∃ r, m.testBit r = true ∧ r + Sun262982.Certificate.W (i + 1) = n
```

- `Sun262982.Certificate.layer_sound` · line 2365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.layer_sound {x n : ℕ} (h : (Sun262982.Certificate.yz <<< x ^ 4).testBit n = true) :
  ∃ u ∈ Sun262982.reps n, u.1 = x
```

- `Sun262982.Certificate.multi_succ` · line 2373 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Certificate.multi_succ (m k : ℕ) :
  Sun262982.Certificate.multi m (k + 1) =
    ((Sun262982.Certificate.multi m k).1 ||| m <<< k ^ 4,
      (Sun262982.Certificate.multi m k).2 ||| (Sun262982.Certificate.multi m k).1 &&& m <<< k ^ 4)
```

- `Sun262982.Certificate.multi_sound` · line 2378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.multi_sound {n k : ℕ} :
  ((Sun262982.Certificate.multi Sun262982.Certificate.yz k).1.testBit n = true → ∃ u ∈ Sun262982.reps n, u.1 < k) ∧
    ((Sun262982.Certificate.multi Sun262982.Certificate.yz k).2.testBit n = true → 1 < OMA.S_oeis_a262982.a n)
```

- `Sun262982.Certificate.valid_mem` · line 2433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.valid_mem {n : ℕ} {t : ℕ × ℕ × ℕ} (h : Sun262982.Certificate.valid n t = true) :
  t ∈ Sun262982.reps n
```

- `Sun262982.Certificate.bits_sound` · line 2442 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Certificate.bits_sound {n : ℕ} {l : List ℕ} (h : (Sun262982.Certificate.bits l).testBit n = true) : n ∈ l
```

- `Sun262982.Certificate.table_check` · line 2453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.table_check :
  (Sun262982.Certificate.small.all fun v =>
      Sun262982.Certificate.valid v.1 v.2.1 && Sun262982.Certificate.valid v.1 v.2.2 &&
        decide (v.1 ∈ Sun262982.Certificate.exceptional ∨ v.2.1 ≠ v.2.2)) =
    true
```

- `Sun262982.Certificate.table_sound` · line 2456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.table_sound {n : ℕ} (hn : 1 < n) (h : Sun262982.Certificate.failx.testBit n = true) :
  0 < a n ∧ (a n = 1 → n ∈ Sun262982.Certificate.exceptional)
```

- `Sun262982.Certificate.range_from_bits` · line 2476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.range_from_bits {b M : ℕ}
  (hc : (b ||| Sun262982.Certificate.failx) &&& Sun262982.Certificate.mask M = Sun262982.Certificate.mask M)
  (hb : ∀ (j : ℕ), b.testBit j = true → 1 < OMA.S_oeis_a262982.a j) (n : ℕ) (hn : 1 < n) (hM : n < M) :
  0 < a n ∧ (a n = 1 → n ∈ Sun262982.Certificate.exceptional)
```

- `Sun262982.Certificate.checked` · line 2491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.checked :
  (Sun262982.Certificate.exactBits ||| Sun262982.Certificate.failx) &&& Sun262982.Certificate.mask 18000001 =
    Sun262982.Certificate.mask 18000001
```

- `Sun262982.Certificate.finite_range` · line 2495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.finite_range (n : ℕ) (hn : 1 < n) (hmax : n ≤ 18000000) :
  0 < a n ∧ (a n = 1 → n ∈ Sun262982.Certificate.exceptional)
```

- `Sun262982.Certificate.reduce_to_tail` · line 2500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Certificate.reduce_to_tail (h : ∀ (n : ℕ), 18000000 < n → 1 < OMA.S_oeis_a262982.a n) (n : ℕ) :
  1 < n → 0 < OMA.S_oeis_a262982.a n ∧ (OMA.S_oeis_a262982.a n = 1 → n ∈ Sun262982.Certificate.exceptional)
```

- `Sun262982.conic` · line 2514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.conic {p : ℕ} [hp : Fact (Nat.Prime p)] (h₂ : 2 ≠ 0) (h₃ : 3 ≠ 0) (c : ZMod p) (hc : c ≠ 0) :
  ∃ t u, 2 * t ^ 2 + u ^ 2 = c ∧ t ≠ 0 ∧ t ≠ -1
```

- `Sun262982.local_prime` · line 2548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.local_prime (n p : ℕ) (hp : Nat.Prime p) : Sun262982.LocalRep n p
```

- `Sun262982.solve_mod` · line 2597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.solve_mod (a b : ℕ) {c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) : ∃ k, a + c * k ≡ b [MOD p]
```

- `Sun262982.lift_linear` · line 2606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.lift_linear {a b m c p : ℕ} (hp : p ≠ 0) (hc : c.Coprime p) (h : a ≡ b [MOD m]) :
  ∃ k, a + m * k * c ≡ b [MOD m * p]
```

- `Sun262982.add_vanish` · line 2620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.add_vanish (a m p k : ℕ) (hpm : p ∣ m) : a + m ^ 2 * k ≡ a [MOD m * p]
```

- `Sun262982.coprime_congr` · line 2625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.coprime_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : b.Coprime m) : a.Coprime m
```

- `Sun262982.local_lift` · line 2628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.local_lift {n m p : ℕ} (hp : Nat.Prime p) (hm : p ∣ m) (h : Sun262982.LocalRep n m) :
  Sun262982.LocalRep n (m * p)
```

- `Sun262982.form_congr` · line 2656 · verified · axioms `propext`

```lean
Sun262982.form_congr {x b z x' b' z' m : ℕ} (hx : x ≡ x' [MOD m]) (hb : b ≡ b' [MOD m]) (hz : z ≡ z' [MOD m]) :
  Sun262982.form x b z ≡ Sun262982.form x' b' z' [MOD m]
```

- `Sun262982.local_all` · line 2661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.local_all (n m : ℕ) (hm : m ≠ 0) : Sun262982.LocalRep n m
```

- `Sun262982.first_prime` · line 2686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.first_prime (n d : ℕ) (hd : d ≠ 0) :
  ∃ x b z, Sun262982.form x b z ≡ 2 * n [MOD d] ∧ Nat.Prime (b + 1) ∧ (b + 1).Coprime d ∧ (2 * b + 1).Coprime d
```

- `Sun262982.second_prime` · line 2696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.second_prime (b z d B : ℕ) (hd : d ≠ 0) (hb : (b + 1).Coprime d) (hb' : (2 * b + 1).Coprime d) :
  ∃ w, B < w ∧ Nat.Prime (b + d * w + 1) ∧ w * (2 * b + 1 + d * w) ≡ 2 * z + 1 [MOD d]
```

- `Sun262982.triangular_shift` · line 2724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.triangular_shift {m z W : ℕ} (hm : 0 < m) (hW : 2 * z + 1 + 2 * (4 * m) < W)
  (he : W ≡ 2 * z + 1 [MOD 4 * m]) : ∃ s, 0 < s ∧ W = 2 * s + 2 * (4 * m) + 1 ∧ s + 2 * (4 * m) ≡ z [MOD 2 * m]
```

- `Sun262982.collision` · line 2741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.collision {b d w s : ℕ} (h : w * (2 * b + 1 + d * w) = 2 * s + 2 * d + 1) :
  (b + d * w + 1) * (b + d * w) + Sun262982.tri s = (b + 1) * b + Sun262982.tri (s + 2 * d)
```

- `Sun262982.prime_weight` · line 2748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.prime_weight {b : ℕ} (hb : Nat.Prime (b + 1)) : ((b + 1) ^ 2).totient = (b + 1) * b
```

- `Sun262982.two_in_progression` · line 2752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.two_in_progression (n m B : ℕ) (hm : 0 < m) : ∃ N > B, N ≡ n [MOD m] ∧ 1 < a N
```

- `Sun262982.floor_aux` · line 2788 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.floor_aux (f : ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ (i : ℕ), f i < f (i + 1)) (r t : ℕ) (hr : r ≤ f t) :
  ∃ i ≤ t, f i ≤ r ∧ r < f (i + 1)
```

- `Sun262982.tri_succ` · line 2801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.tri_succ (z : ℕ) : Sun262982.tri (z + 1) = Sun262982.tri z + z + 1
```

- `Sun262982.fourth_gap` · line 2804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.fourth_gap {r t : ℕ} (ht : 0 < t) (hr : r ≤ t ^ 4) : ∃ x e, x ^ 4 + e = r ∧ e < 4 * t ^ 3
```

- `Sun262982.greedy` · line 2816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.greedy {n t y : ℕ} (ht : 0 < t) (hn : n ≤ Sun262982.tri (t ^ 4)) (hy : y ^ 2 < n) :
  ∃ x z e, 0 < z ∧ e < 4 * t ^ 3 ∧ x ^ 4 + (y ^ 2).totient + Sun262982.tri z + e = n
```

- `Sun262982.short_interval` · line 2831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.short_interval {n t Y k : ℕ} (ht : 0 < t) (hn : n ≤ Sun262982.tri (t ^ 4)) (hY : Y ^ 2 < n)
  (hk : 4 * t ^ 3 * k < Y) : ∃ N ≤ n, n < N + 4 * t ^ 3 ∧ k < a N
```

- `Sun262982.xs_card` · line 2867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.xs_card (t : ℕ) : (Sun262982.xs t).card = t
```

- `Sun262982.ys_card` · line 2868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.ys_card (t : ℕ) : (Sun262982.ys t).card = t ^ 2
```

- `Sun262982.box_card` · line 2869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.box_card (t : ℕ) : (Sun262982.box t).card = t ^ 5
```

- `Sun262982.box_mem` · line 2871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.box_mem {t x y z : ℕ} :
  (x, y, z) ∈ Sun262982.box t ↔ (t ≤ x ∧ x < 2 * t) ∧ (1 ≤ y ∧ y ≤ t ^ 2) ∧ 1 ≤ z ∧ z ≤ t ^ 2
```

- `Sun262982.weight_le` · line 2875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.weight_le {t x y : ℕ} (hx : x ∈ Sun262982.xs t) (hy : y ∈ Sun262982.ys t) : Sun262982.weight x y ≤ 17 * t ^ 4
```

- `Sun262982.box_value` · line 2882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.box_value {t : ℕ} {u : Sun262982.Triple} (h : u ∈ Sun262982.box t) :
  t ^ 4 ≤ Sun262982.value u ∧ Sun262982.value u ≤ 18 * t ^ 4
```

- `Sun262982.diag_bound` · line 2896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.diag_bound {t D : ℕ} (h : Sun262982.DivBound t D) : (Sun262982.diagonal t).card ≤ D * t ^ 6
```

- `Sun262982.tri_diff` · line 2923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.tri_diff {a b z w : ℕ} (he : a + Sun262982.tri z = b + Sun262982.tri w) :
  (z + w + 1) * z + 2 * a = (z + w + 1) * w + 2 * b
```

- `Sun262982.tri_divisor` · line 2927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.tri_divisor {a b z w : ℕ} (he : a + Sun262982.tri z = b + Sun262982.tri w) (hne : z ≠ w) :
  z + w + 1 ∈ (2 * (a - b + (b - a))).divisors
```

- `Sun262982.tri_unique` · line 2941 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.tri_unique {a b z w u v : ℕ} (he : a + Sun262982.tri z = b + Sun262982.tri w)
  (he' : a + Sun262982.tri u = b + Sun262982.tri v) (hs : z + w + 1 = u + v + 1) : z = u ∧ w = v
```

- `Sun262982.off_bound` · line 2950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.off_bound {t D : ℕ} (h : Sun262982.DivBound t D) : (Sun262982.offdiag t).card ≤ D * t ^ 6
```

- `Sun262982.hits_bound` · line 2976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.hits_bound {t D : ℕ} (h : Sun262982.DivBound t D) : (Sun262982.hits t).card ≤ 2 * (D * t ^ 6)
```

- `Sun262982.collision_cs` · line 2984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.collision_cs (t : ℕ) (s : Finset ℕ) :
  {u ∈ Sun262982.box t | Sun262982.value u ∈ s}.card ^ 2 ≤ s.card * (Sun262982.hits t).card
```

- `Sun262982.few_small` · line 3004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.few_small {t k : ℕ} (ht : 0 < t) :
  {u ∈ Sun262982.box t | Sun262982.value u ∉ Sun262982.abundant t k}.card ≤ k * (18 * t ^ 4)
```

- `Sun262982.abundance` · line 3028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.abundance {t k D : ℕ} (ht : 0 < t) (hk : 36 * k ≤ t) (hD : Sun262982.DivBound t D) :
  t ^ 4 ≤ 8 * D * (Sun262982.abundant t k).card
```

- `Sun262982.prime_power_bound` · line 3048 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.prime_power_bound (p e j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
  (e + 1) ^ j ≤ (if p < 2 ^ j then j ^ j else 1) * p ^ e
```

- `Sun262982.divisor_power` · line 3068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.divisor_power (n j : ℕ) (hj : 0 < j) : n.divisors.card ^ j ≤ (j ^ j) ^ 2 ^ j * n
```

- `Sun262982.abundance_power` · line 3088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.abundance_power {t k j : ℕ} (ht : 0 < t) (hk : 36 * k ≤ t) (hj : 0 < j) :
  (t ^ 4) ^ (j - 1) ≤ 8 ^ j * (j ^ j) ^ 2 ^ j * 36 * (Sun262982.abundant t k).card ^ j
```

- `Sun262982.Lift.half_add` · line 3112 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Lift.half_add (d : ℕ) : ↑d + ↑d = 0
```

- `Sun262982.Lift.half_ne` · line 3115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.half_ne (d : ℕ) [NeZero d] : ↑d ≠ 0
```

- `Sun262982.Lift.exchange` · line 3119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.exchange {d : ℕ} [NeZero d] (hd : ∃ k, d = 2 ^ k) {r : Sun262982.Lift.V d} (hr : r ≠ 0) : ∃ s, s * r = ↑d
```

- `Sun262982.Lift.sign_shift` · line 3147 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Lift.sign_shift {d : ℕ} (u : Sun262982.Lift.V d) : Sun262982.Lift.sign (u + ↑d) = -Sun262982.Lift.sign u
```

- `Sun262982.Lift.cancellation` · line 3156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.cancellation {d : ℕ} [NeZero d] (hd : ∃ k, d = 2 ^ k) (r s : Sun262982.Lift.Plane d) (h : r.1 ≠ s.1) :
  ∑ l, Sun262982.Lift.incidence l r * Sun262982.Lift.incidence l s = 0
```

- `Sun262982.Lift.diagonal_sum` · line 3172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.diagonal_sum {d : ℕ} [NeZero d] (r : Sun262982.Lift.Plane d) :
  ∑ l, Sun262982.Lift.incidence l r * Sun262982.Lift.incidence l r = 4 * ↑d
```

- `Sun262982.Lift.correlation` · line 3188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.correlation {d : ℕ} [NeZero d] (hd : ∃ k, d = 2 ^ k) (r s : Sun262982.Lift.Plane d) :
  ∑ l, Sun262982.Lift.incidence l r * Sun262982.Lift.incidence l s ≤ if r = s then 4 * ↑d else 0
```

- `Sun262982.Lift.sumsq` · line 3201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.sumsq {d : ℕ} [NeZero d] (hd : ∃ k, d = 2 ^ k) (B : Finset (Sun262982.Lift.Plane d)) :
  ∑ l, (∑ r ∈ B, Sun262982.Lift.incidence l r) ^ 2 ≤ 4 * ↑d * ↑B.card
```

- `Sun262982.Lift.imbalance_sq` · line 3215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.imbalance_sq {d : ℕ} [NeZero d] (hd : ∃ k, d = 2 ^ k) (A B : Finset (Sun262982.Lift.Plane d)) :
  Sun262982.Lift.imbalance A B ^ 2 ≤ 4 * ↑d * ↑A.card * ↑B.card
```

- `Sun262982.Lift.sign_ind` · line 3230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.sign_ind (d : ℕ) [NeZero d] (n v : ℕ) :
  Sun262982.Lift.sign (↑n - ↑v) = 2 * Sun262982.Lift.ind (2 * d) n v - Sun262982.Lift.ind d n v
```

- `Sun262982.Lift.tri_add` · line 3265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.tri_add (a b : ℕ) : Sun262982.tri (a + b) = Sun262982.tri a + Sun262982.tri b + a * b
```

- `Sun262982.Lift.incident` · line 3268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.incident (d : ℕ) [NeZero d] (n : ℕ) (i j : Sun262982.Lift.Index) :
  Sun262982.Lift.incidence (Sun262982.Lift.leftPt d n i) (Sun262982.Lift.rightPt d j) =
    2 * Sun262982.Lift.ind (2 * d) n (Sun262982.Lift.total i j) - Sun262982.Lift.ind d n (Sun262982.Lift.total i j)
```

- `Sun262982.Lift.lift_bound` · line 3277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.lift_bound {d : ℕ} [NeZero d] (hd : ∃ k, d = 2 ^ k) {n : ℕ} {A B : Finset Sun262982.Lift.Index}
  (ha : Set.InjOn (Sun262982.Lift.leftPt d n) ↑A) (hb : Set.InjOn (Sun262982.Lift.rightPt d) ↑B) :
  (2 * Sun262982.Lift.R (2 * d) n A B - Sun262982.Lift.R d n A B) ^ 2 ≤ 4 * ↑d * ↑A.card * ↑B.card
```

- `Sun262982.Lift.ind_pair` · line 3287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.ind_pair (d : ℕ) [NeZero d] (n c z : ℕ) :
  Sun262982.Lift.ind (2 * d) n (c + Sun262982.tri z) + Sun262982.Lift.ind (2 * d) n (c + Sun262982.tri (2 * d + z)) =
    Sun262982.Lift.ind d n (c + Sun262982.tri z)
```

- `Sun262982.Lift.uniform_tri` · line 3311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.uniform_tri (k n c b : ℕ) :
  ∑ a ∈ Finset.range (2 * 2 ^ k), Sun262982.Lift.ind (2 ^ k) n (c + Sun262982.tri (a + b)) = 2
```

- `Sun262982.Lift.uniform_start` · line 3323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.uniform_start (X Y : Finset ℕ) (k n : ℕ) :
  Sun262982.Lift.R (2 ^ k) n (Sun262982.Lift.leftBox X (2 ^ k)) (Sun262982.Lift.rightBox Y (2 ^ k)) =
    2 * ↑X.card * ↑Y.card * 2 ^ k
```

- `Sun262982.Lift.points_injective` · line 3347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.points_injective {d : ℕ} [NeZero d] {m : ℕ} {X Y : Finset ℕ} (S : Sun262982.Lift.Sep m X Y) (hm : m ∣ d)
  (n : ℕ) :
  Set.InjOn (Sun262982.Lift.leftPt d n) ↑(Sun262982.Lift.leftBox X m) ∧
    Set.InjOn (Sun262982.Lift.rightPt d) ↑(Sun262982.Lift.rightBox Y m)
```

- `Sun262982.Lift.iterate_step` · line 3373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.iterate_step {r s L d : ℤ} (_hL : 0 ≤ L) (_hd : 0 ≤ d) (h : (d * r - L) ^ 2 ≤ 2 * d ^ 3 * L)
  (h' : (2 * s - r) ^ 2 ≤ 4 * d * L) : (2 * d * s - L) ^ 2 ≤ 2 * (2 * d) ^ 3 * L
```

- `Sun262982.Lift.volume_eq` · line 3381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.volume_eq (m : ℕ) (X Y : Finset ℕ) :
  Sun262982.Lift.volume m X Y = ↑(Sun262982.Lift.leftBox X m).card * ↑(Sun262982.Lift.rightBox Y m).card
```

- `Sun262982.Lift.iterated_bound` · line 3386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.iterated_bound {m : ℕ} (hm : ∃ k, m = 2 ^ k) {X Y : Finset ℕ} (S : Sun262982.Lift.Sep m X Y) (j n : ℕ) :
  (↑(2 ^ j * m) * Sun262982.Lift.R (2 ^ j * m) n (Sun262982.Lift.leftBox X m) (Sun262982.Lift.rightBox Y m) -
        Sun262982.Lift.volume m X Y) ^
      2 ≤
    2 * ↑(2 ^ j * m) ^ 3 * Sun262982.Lift.volume m X Y
```

- `Sun262982.Lift.Xs_card` · line 3411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.Xs_card (t : ℕ) : (Sun262982.Lift.Xs t).card = t
```

- `Sun262982.Lift.Ps_card` · line 3417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.Ps_card {m : ℕ} (hm : 2 ≤ m) : (Sun262982.Lift.Ps m).card = m.primeCounting - 1
```

- `Sun262982.Lift.prime_mem` · line 3421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.prime_mem {y m : ℕ} (h : y ∈ Sun262982.Lift.Ps m) : Odd y ∧ Nat.Prime y ∧ y ≤ m
```

- `Sun262982.Lift.cancel_odd` · line 3426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.cancel_odd {m a b c : ℕ} (hm : ∃ k, m = 2 ^ k) (hc : Odd c) (he : c * a ≡ c * b [MOD m]) : a ≡ b [MOD m]
```

- `Sun262982.Lift.square_cancel` · line 3431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.square_cancel {m a b : ℕ} (hm : ∃ k, m = 2 ^ k) (ha : ∃ j, a = 4 * j + 1) (hb : ∃ j, b = 4 * j + 1)
  (he : a ^ 2 ≡ b ^ 2 [MOD 2 * m]) : a ≡ b [MOD m]
```

- `Sun262982.Lift.square_residue` · line 3444 · verified · axioms `propext`

```lean
Sun262982.Lift.square_residue (i : ℕ) : ∃ j, (4 * i + 1) ^ 2 = 4 * j + 1
```

- `Sun262982.Lift.box_sep` · line 3447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.box_sep {t : ℕ} (ht : ∃ k, t = 2 ^ k) :
  Sun262982.Lift.Sep (16 * t ^ 2) (Sun262982.Lift.Xs t) (Sun262982.Lift.Ps (16 * t ^ 2))
```

- `Sun262982.Lift.R_eq` · line 3485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.R_eq (d n : ℕ) (A B : Finset Sun262982.Lift.Index) :
  Sun262982.Lift.R d n A B = ↑{p ∈ A ×ˢ B | n ≡ Sun262982.Lift.total p.1 p.2 [MOD d]}.card
```

- `Sun262982.Lift.pool_bound` · line 3490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.pool_bound {t m : ℕ} (hm : m = 16 * t ^ 2) (d n : ℕ) :
  Sun262982.Lift.R d n (Sun262982.Lift.leftBox (Sun262982.Lift.Xs t) m)
      (Sun262982.Lift.rightBox (Sun262982.Lift.Ps m) m) ≤
    ↑(Sun262982.Lift.pool m d n).card * ↑m
```

- `Sun262982.Lift.pool_sound` · line 3513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.pool_sound {m q n x y z : ℕ} (hm : 3 ≤ m) (h : (x, y, z) ∈ Sun262982.Lift.pool m q n) :
  ∃ v ≤ 7 * m ^ 2, n ≡ v [MOD q] ∧ (x, y, z) ∈ Sun262982.reps v
```

- `Sun262982.Lift.high_count` · line 3524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.high_count {L d r : ℤ} (hd : 0 < d) (hL : 8 * d ^ 3 ≤ L) (h : (d * r - L) ^ 2 ≤ 2 * d ^ 3 * L) :
  4 * d ^ 2 ≤ r
```

- `Sun262982.Lift.many_modular` · line 3533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Lift.many_modular {t m q : ℕ} (ht : ∃ k, t = 2 ^ k) (hm : m = 16 * t ^ 2) (hq : ∃ j, q = 2 ^ j * m)
  (hlarge : 4 * q ^ 3 ≤ t * (m.primeCounting - 1) * m ^ 2) (n : ℕ) : 4 * q ^ 2 ≤ (Sun262982.Lift.pool m q n).card * m
```

- `Sun262982.Products.block_mem` · line 3567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.block_mem {L g r s u : ℕ} (hg : 0 < g) (hs : 0 < s) (hr : 0 < r) (hu : 0 < u) (hle : s ≤ r)
  (ha : g * r ≤ L) (hd : r * u ≤ L) : (g * r, s * u, g * s, r * u) ∈ Sun262982.Products.models L
```

- `Sun262982.Products.parametrize` · line 3576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.parametrize {L a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : a ≤ L) (hb' : b ≤ L)
  (hc' : c ≤ L) (hd' : d ≤ L) (he : a * b = c * d) : (a, b, c, d) ∈ Sun262982.Products.allModels L
```

- `Sun262982.Products.model_card` · line 3602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.model_card (L : ℕ) : ↑(Sun262982.Products.models L).card ≤ ↑L ^ 2 * ↑(harmonic L)
```

- `Sun262982.Products.all_card` · line 3617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.all_card (L : ℕ) : ↑(Sun262982.Products.allModels L).card ≤ 2 * ↑L ^ 2 * ↑(harmonic L)
```

- `Sun262982.Products.pair_mem` · line 3631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.pair_mem {m y z : ℕ} : (y, z) ∈ Sun262982.Products.P m ↔ (y ≤ m ∧ Nat.Prime y) ∧ 1 ≤ z ∧ z ≤ m
```

- `Sun262982.Products.pair_twice` · line 3635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.pair_twice {m y z : ℕ} (h : (y, z) ∈ Sun262982.Products.P m) :
  2 * Sun262982.Products.Q (y, z) + 2 * y = 2 * y ^ 2 + z ^ 2 + z
```

- `Sun262982.Products.positive_facts` · line 3642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.positive_facts {m y z p q : ℕ} (h : ((y, z), p, q) ∈ Sun262982.Products.positive m) :
  z < q ∧ (q - z) * (q + z + 1) = 2 * (y - p) * (y + p - 1)
```

- `Sun262982.Products.positive_card` · line 3662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.positive_card (m : ℕ) :
  (Sun262982.Products.positive m).card ≤ (Sun262982.Products.allModels (2 * m)).card
```

- `Sun262982.Products.collision_card` · line 3680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.collision_card (m : ℕ) :
  (Sun262982.Products.E m).card ≤ m ^ 2 + 2 * (Sun262982.Products.allModels (2 * m)).card
```

- `Sun262982.Products.slice_bound` · line 3710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.slice_bound (x m : ℕ) (S : Finset ℕ) :
  {p ∈ Sun262982.Products.P m | Sun262982.value (x, p) ∈ S}.card ^ 2 ≤ S.card * (Sun262982.Products.E m).card
```

- `Sun262982.Products.whole_bound` · line 3730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.whole_bound (t m : ℕ) (S : Finset ℕ) :
  {u ∈ Sun262982.xs t ×ˢ Sun262982.Products.P m | Sun262982.value u ∈ S}.card ^ 2 ≤
    t ^ 2 * S.card * (Sun262982.Products.E m).card
```

- `Sun262982.Products.common_lower` · line 3743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.common_lower {t k : ℕ} (ht : 0 < t) (hk : 36 * t * k ≤ (t ^ 2).primeCounting) :
  t * t ^ 2 * (t ^ 2).primeCounting ≤
    2 * {u ∈ Sun262982.xs t ×ˢ Sun262982.Products.P (t ^ 2) | Sun262982.value u ∈ Sun262982.abundant t k}.card
```

- `Sun262982.Products.estimate_nat` · line 3766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.estimate_nat {t k : ℕ} (ht : 0 < t) (hk : 36 * t * k ≤ (t ^ 2).primeCounting) :
  (t ^ 2) ^ 2 * (t ^ 2).primeCounting ^ 2 ≤
    4 * (Sun262982.abundant t k).card * ((t ^ 2) ^ 2 + 2 * (Sun262982.Products.allModels (2 * t ^ 2)).card)
```

- `Sun262982.Products.log_abundance` · line 3780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Products.log_abundance {t k : ℕ} (ht : 0 < t) (hk : 36 * t * k ≤ (t ^ 2).primeCounting) :
  ↑(t ^ 2).primeCounting ^ 2 ≤ 4 * ↑(Sun262982.abundant t k).card * (17 + 16 * Real.log (2 * ↑t ^ 2))
```

- `Sun262982.Frequencies.ortho` · line 3804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.ortho {N : ℕ} [NeZero N] {x y : ℕ} (hx : x < N) (hy : y < N) :
  ∑ k, Sun262982.Frequencies.phase k x * (starRingEnd ℂ) (Sun262982.Frequencies.phase k y) = if x = y then ↑N else 0
```

- `Sun262982.Frequencies.wave_inner` · line 3816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.wave_inner {N : ℕ} [NeZero N] {α β : Type} (A : Finset α) (B : Finset β) (f : α → ℕ) (g : β → ℕ)
  (hf : ∀ a ∈ A, f a < N) (hg : ∀ b ∈ B, g b < N) :
  ∑ k, Sun262982.Frequencies.wave A f k * (starRingEnd ℂ) (Sun262982.Frequencies.wave B g k) =
    ↑N * ↑{p ∈ A ×ˢ B | f p.1 = g p.2}.card
```

- `Sun262982.Frequencies.wave_energy` · line 3829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.wave_energy {N : ℕ} [NeZero N] {α : Type} (A : Finset α) (f : α → ℕ) (hf : ∀ a ∈ A, f a < N) :
  ∑ k, ‖Sun262982.Frequencies.wave A f k‖ ^ 2 = ↑N * ↑{p ∈ A ×ˢ A | f p.1 = f p.2}.card
```

- `Sun262982.Frequencies.full_wave` · line 3841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.full_wave {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) :
  Sun262982.Frequencies.quartic t k * Sun262982.Frequencies.binary t k =
    Sun262982.Frequencies.wave (Sun262982.xs t ×ˢ Sun262982.Products.P (t ^ 2)) Sun262982.value k
```

- `Sun262982.Frequencies.prime_box` · line 3848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.prime_box {t : ℕ} : Sun262982.xs t ×ˢ Sun262982.Products.P (t ^ 2) ⊆ Sun262982.box t
```

- `Sun262982.Frequencies.upper_full` · line 3854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.upper_full {N : ℕ} [NeZero N] {t : ℕ} (hN : 18 * t ^ 4 < N) {S : Finset ℕ} (hs : ∀ n ∈ S, n < N)
  (hbad : ∀ n ∈ S, OMA.S_oeis_a262982.a n ≤ 1) : (∑ k, Sun262982.Frequencies.term t S k).re ≤ ↑N * ↑S.card
```

- `Sun262982.Frequencies.binary_energy` · line 3883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.binary_energy {N : ℕ} [NeZero N] {t : ℕ} (hN : 18 * t ^ 4 < N) :
  ∑ k, ‖Sun262982.Frequencies.binary t k‖ ^ 2 = ↑N * ↑(Sun262982.Products.E (t ^ 2)).card
```

- `Sun262982.Frequencies.target_energy` · line 3893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.target_energy {N : ℕ} [NeZero N] {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) :
  ∑ k, ‖Sun262982.Frequencies.wave S id k‖ ^ 2 = ↑N * ↑S.card
```

- `Sun262982.Frequencies.minor_estimate` · line 3902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.minor_estimate {N : ℕ} [NeZero N] {t : ℕ} (hN : 18 * t ^ 4 < N) {S : Finset ℕ}
  (hs : ∀ n ∈ S, n < N) (K : Finset (ZMod N)) {δ : ℝ} (hd : 0 ≤ δ)
  (hk : ∀ k ∈ K, ‖Sun262982.Frequencies.quartic t k‖ ≤ δ) :
  ‖∑ k ∈ K, Sun262982.Frequencies.term t S k‖ ^ 2 ≤ δ ^ 2 * (↑N * ↑(Sun262982.Products.E (t ^ 2)).card) * (↑N * ↑S.card)
```

- `Sun262982.Frequencies.few_exceptions` · line 3918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.few_exceptions {N : ℕ} [NeZero N] {t : ℕ} (hN : 18 * t ^ 4 < N) {S : Finset ℕ}
  (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, OMA.S_oeis_a262982.a n ≤ 1) (J : Finset (ZMod N)) {δ H : ℝ} (hd : 0 ≤ δ)
  (hH : 0 < H) (hsmall : ∀ k ∈ Jᶜ, ‖Sun262982.Frequencies.quartic t k‖ ≤ δ)
  (hmain : ↑N * ↑S.card * (1 + H) ≤ (∑ k ∈ J, Sun262982.Frequencies.term t S k).re) :
  ↑S.card * H ^ 2 ≤ δ ^ 2 * ↑(Sun262982.Products.E (t ^ 2)).card
```

- `Sun262982.Frequencies.phase_add` · line 3940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.phase_add {N : ℕ} [NeZero N] (k : ZMod N) (u v : ℕ) :
  Sun262982.Frequencies.phase k (u + v) = Sun262982.Frequencies.phase k u * Sun262982.Frequencies.phase k v
```

- `Sun262982.Frequencies.phase_mul` · line 3944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.phase_mul {N : ℕ} [NeZero N] (k : ZMod N) (u v : ℕ) :
  Sun262982.Frequencies.phase k (u * v) = Sun262982.Frequencies.phase k u ^ v
```

- `Sun262982.Frequencies.phase_norm` · line 3950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.phase_norm {N : ℕ} [NeZero N] (k : ZMod N) (u : ℕ) : ‖Sun262982.Frequencies.phase k u‖ = 1
```

- `Sun262982.Frequencies.telescoping` · line 3953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.telescoping {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) : ‖w ^ n - 1‖ ≤ ↑n * ‖w - 1‖
```

- `Sun262982.Frequencies.phase_separation` · line 3960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.phase_separation {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (h : ↑n * ‖w - 1‖ ≤ 1) :
  ↑n * ‖w - 1‖ ≤ 2 * ‖w ^ n - 1‖
```

- `Sun262982.Frequencies.close_sub` · line 3978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.close_sub {N : ℕ} [NeZero N] (k : ZMod N) (a b c : ℕ) {ε : ℝ}
  (ha : ‖Sun262982.Frequencies.phase k a - 1‖ ≤ ε) (hb : ‖Sun262982.Frequencies.phase k b - 1‖ ≤ ε) (he : a = b + c) :
  ‖Sun262982.Frequencies.phase k c - 1‖ ≤ 2 * ε
```

- `Sun262982.Frequencies.shifts_intersect` · line 3986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.shifts_intersect {t H v : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range t) (hsize : 2 * t < H * A.card)
  (hv : H * v ≤ t) : ∃ a ∈ A, ∃ b ∈ A, ∃ l ∈ Finset.Icc 1 H, a = b + l * v
```

- `Sun262982.Frequencies.inverse` · line 4015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.inverse {N : ℕ} [NeZero N] (k : ZMod N) {t H : ℕ} (hHt : H ≤ t) {ε : ℝ} (hε : 0 ≤ ε)
  (hs : 12 * ↑H * ε ≤ 1) {A : Finset ℕ} (hA : A ⊆ Finset.range t)
  (hclose : ∀ a ∈ A, ‖Sun262982.Frequencies.phase k a - 1‖ ≤ ε) (hsize : 2 * t < H * A.card) :
  ∃ q ∈ Finset.Icc 1 H, ↑t * ‖Sun262982.Frequencies.phase k q - 1‖ ≤ 6 * ↑H ^ 2 * ε
```

- `Sun262982.Frequencies.phase_scale` · line 4070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.phase_scale {N : ℕ} [NeZero N] (k : ZMod N) (c a : ℕ) :
  Sun262982.Frequencies.phase (↑c * k) a = Sun262982.Frequencies.phase k (c * a)
```

- `Sun262982.Frequencies.mass_step` · line 4074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.mass_step {N : ℕ} [NeZero N] (k : ZMod N) (c : ℕ) {t H : ℕ} (ht : 0 < t) (hHt : H ≤ t) {ε : ℝ}
  (hε : 0 ≤ ε) (hs : 12 * ↑H * ε ≤ 1) (r : ℕ) :
  H * Sun262982.Frequencies.mass k t ε c (r + 1) ≤
    2 * t ^ (r + 1) + H * t * ∑ q ∈ Finset.Icc 1 H, Sun262982.Frequencies.mass k t (6 * ↑H ^ 2 * ε / ↑t) (c * q) r
```

- `Sun262982.Frequencies.many_step` · line 4109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.many_step {N : ℕ} [NeZero N] (k : ZMod N) {c t H r : ℕ} (ht : 0 < t) (hHt : H ≤ t) {ε : ℝ}
  (hε : 0 ≤ ε) (hs : 12 * ↑H * ε ≤ 1)
  (hbig : 2 * (r + 1) * t ^ (r + 1) < H * Sun262982.Frequencies.mass k t ε c (r + 1)) :
  ∃ q ∈ Finset.Icc 1 H, 2 * r * t ^ r < H ^ 2 * Sun262982.Frequencies.mass k t (6 * ↑H ^ 2 * ε / ↑t) (c * q) r
```

- `Sun262982.Frequencies.inverse_three` · line 4132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.inverse_three {N : ℕ} [NeZero N] (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64 * H ^ 4 ≤ t)
  (h : ¬Sun262982.Frequencies.Near k t H) : H * Sun262982.Frequencies.mass k t (↑H / ↑t) 24 3 ≤ 6 * t ^ 3
```

- `Sun262982.Frequencies.upper_succ` · line 4194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.upper_succ (f : ℕ → ℂ) (m : ℕ) :
  Sun262982.Frequencies.upper f (m + 1) =
    Sun262982.Frequencies.upper f m + f m * (starRingEnd ℂ) (∑ x ∈ Finset.range (m + 1), f x)
```

- `Sun262982.Frequencies.upper_bound` · line 4208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.upper_bound (f : ℕ → ℂ) (m : ℕ) :
  Sun262982.Frequencies.size f m ^ 2 ≤ 2 * (Sun262982.Frequencies.upper f m).re
```

- `Sun262982.Frequencies.differencing` · line 4218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.differencing (f : ℕ → ℂ) {m t : ℕ} (h : m ≤ t) :
  Sun262982.Frequencies.size f m ^ 2 ≤
    2 * ∑ a ∈ Finset.range t, Sun262982.Frequencies.size (Sun262982.Frequencies.diff f a) (m - a)
```

- `Sun262982.Frequencies.cauchy_range` · line 4228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.cauchy_range (t : ℕ) (f : ℕ → ℝ) :
  (∑ i ∈ Finset.range t, f i) ^ 2 ≤ ↑t * ∑ i ∈ Finset.range t, f i ^ 2
```

- `Sun262982.Frequencies.diff4` · line 4232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.diff4 (f : ℕ → ℂ) {t m : ℕ} (h : m ≤ t) :
  Sun262982.Frequencies.size f m ^ 4 ≤
    8 * ↑t *
      ∑ a ∈ Finset.range t,
        ∑ b ∈ Finset.range t,
          Sun262982.Frequencies.size (Sun262982.Frequencies.diff (Sun262982.Frequencies.diff f a) b) (m - a - b)
```

- `Sun262982.Frequencies.diff8` · line 4247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.diff8 (f : ℕ → ℂ) (t : ℕ) :
  Sun262982.Frequencies.size f t ^ 8 ≤
    128 * ↑t ^ 4 *
      ∑ a ∈ Finset.range t,
        ∑ b ∈ Finset.range t,
          ∑ c ∈ Finset.range t,
            Sun262982.Frequencies.size
              (Sun262982.Frequencies.diff (Sun262982.Frequencies.diff (Sun262982.Frequencies.diff f a) b) c)
              (t - a - b - c)
```

- `Sun262982.Frequencies.quartic_size` · line 4277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.quartic_size {N : ℕ} [NeZero N] (k : ZMod N) (t : ℕ) :
  ‖Sun262982.Frequencies.quartic t k‖ = Sun262982.Frequencies.size (Sun262982.Frequencies.monomial k t) t
```

- `Sun262982.Frequencies.third_formula` · line 4283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.third_formula {N : ℕ} [NeZero N] (k : ZMod N) (t a b c x : ℕ) :
  Sun262982.Frequencies.third k t a b c x =
    Sun262982.Frequencies.third k t a b c 0 * Sun262982.Frequencies.phase k (24 * a * b * c) ^ x
```

- `Sun262982.Frequencies.third_norm` · line 4292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.third_norm {N : ℕ} [NeZero N] (k : ZMod N) (t a b c x : ℕ) :
  ‖Sun262982.Frequencies.third k t a b c x‖ = 1
```

- `Sun262982.Frequencies.linear_sum` · line 4296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.linear_sum {N : ℕ} [NeZero N] (k : ZMod N) (t a b c m : ℕ) :
  Sun262982.Frequencies.size (Sun262982.Frequencies.third k t a b c) m *
      ‖Sun262982.Frequencies.phase k (24 * a * b * c) - 1‖ ≤
    2
```

- `Sun262982.Frequencies.linear_pointwise` · line 4304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.linear_pointwise {N : ℕ} [NeZero N] (k : ZMod N) {t : ℕ} (ht : 0 < t) (a b c H : ℕ) :
  ↑H * Sun262982.Frequencies.size (Sun262982.Frequencies.third k t a b c) (t - a - b - c) ≤
    2 * ↑t + ↑H * ↑t * ↑(Sun262982.Frequencies.mass k t (↑H / ↑t) (24 * a * b * c) 0)
```

- `Sun262982.Frequencies.linear_total` · line 4325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.linear_total {N : ℕ} [NeZero N] (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64 * H ^ 4 ≤ t)
  (hn : ¬Sun262982.Frequencies.Near k t H) :
  ↑H *
      ∑ a ∈ Finset.range t,
        ∑ b ∈ Finset.range t,
          ∑ c ∈ Finset.range t, Sun262982.Frequencies.size (Sun262982.Frequencies.third k t a b c) (t - a - b - c) ≤
    8 * ↑t ^ 4
```

- `Sun262982.Frequencies.weyl_bound` · line 4341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.weyl_bound {N : ℕ} [NeZero N] (k : ZMod N) {t H : ℕ} (hH : 0 < H) (ht : 64 * H ^ 4 ≤ t)
  (hn : ¬Sun262982.Frequencies.Near k t H) : ↑H * ‖Sun262982.Frequencies.quartic t k‖ ^ 8 ≤ 1024 * ↑t ^ 8
```

- `Sun262982.Frequencies.arcs_max` · line 4358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.arcs_max {t H : ℕ} (hH : 0 < H) (ht : 64 * H ^ 4 ≤ t) (N : ℕ) [NeZero N] :
  ∃ δ,
    0 ≤ δ ∧
      ↑H * δ ^ 8 ≤ 1024 * ↑t ^ 8 ∧ ∀ k ∈ (Sun262982.Frequencies.arcs N t H)ᶜ, ‖Sun262982.Frequencies.quartic t k‖ ≤ δ
```

- `Sun262982.Frequencies.major_sum` · line 4373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.major_sum (S : Finset ℕ) (N : ℕ) [NeZero N] (t H : ℕ) :
  ∑ n ∈ S, Sun262982.Frequencies.major N t H n =
    (∑ k ∈ Sun262982.Frequencies.arcs N t H, Sun262982.Frequencies.term t S k).re
```

- `Sun262982.Frequencies.energy_log` · line 4378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.energy_log (t : ℕ) :
  ↑(Sun262982.Products.E (t ^ 2)).card ≤ ↑t ^ 4 * (17 + 16 * Real.log (2 * ↑t ^ 2))
```

- `Sun262982.Frequencies.arc_bound` · line 4387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Frequencies.arc_bound {N : ℕ} [NeZero N] {t H : ℕ} (hN : 18 * t ^ 4 < N) (hH : 0 < H) (ht : 64 * H ^ 4 ≤ t)
  {S : Finset ℕ} (hs : ∀ n ∈ S, n < N) (hbad : ∀ n ∈ S, OMA.S_oeis_a262982.a n ≤ 1) {B : ℝ} (hB : 0 < B)
  (hmain : ∀ n ∈ S, ↑N * (1 + B) ≤ Sun262982.Frequencies.major N t H n) :
  ↑H * (↑S.card * B ^ 2) ^ 4 ≤ 1024 * ↑t ^ 24 * (17 + 16 * Real.log (2 * ↑t ^ 2)) ^ 4
```

- `Sun262982.LocalCounts.sq_fibre` · line 4418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.sq_fibre {p : ℕ} [hp : Fact (Nat.Prime p)] {s : Finset (ZMod p)}
  (h : ∀ u ∈ s, ∀ v ∈ s, u ^ 2 = v ^ 2) : s.card ≤ 2
```

- `Sun262982.LocalCounts.lines_count` · line 4425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.lines_count {p : ℕ} [hp : Fact (Nat.Prime p)] {a b : ZMod p} (ha : a ≠ 0) (h2 : 2 ≠ 0) :
  p - 3 ≤ (Sun262982.LocalCounts.lines a b).card
```

- `Sun262982.LocalCounts.conic_count` · line 4453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.conic_count {p : ℕ} [hp : Fact (Nat.Prime p)] (c : ZMod p) (hc : c ≠ 0) (h2 : 2 ≠ 0)
  (h3 : 3 ≠ 0) : p - 3 ≤ (Sun262982.LocalCounts.conicPts c).card
```

- `Sun262982.LocalCounts.good_count` · line 4474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.good_count {p : ℕ} [hp : Fact (Nat.Prime p)] (c : ZMod p) (hc : c ≠ 0) (h2 : 2 ≠ 0) (h3 : 3 ≠ 0) :
  p - 7 ≤ (Sun262982.LocalCounts.goodPts c).card
```

- `Sun262982.LocalCounts.goodX_count` · line 4501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.goodX_count {p : ℕ} [hp : Fact (Nat.Prime p)] (n : ℕ) (h2 : 2 ≠ 0) :
  p - 4 ≤ (Sun262982.LocalCounts.goodX p n).card
```

- `Sun262982.LocalCounts.loc_mem` · line 4527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.loc_mem {n m x b z : ℕ} :
  (x, b, z) ∈ Sun262982.LocalCounts.loc n m ↔ (x < m ∧ b < m ∧ z < m) ∧ Sun262982.LocalCounts.OK n m (x, b, z)
```

- `Sun262982.LocalCounts.to_loc` · line 4531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.to_loc {p : ℕ} [hp : Fact (Nat.Prime p)] {n : ℕ} (x t u : ZMod p)
  (h : (t, u) ∈ Sun262982.LocalCounts.goodPts (Sun262982.LocalCounts.C n x)) (h2 : 2 ≠ 0) :
  (x.val, ((t - 1) / 2).val, ((u - 1) / 2).val) ∈ Sun262982.LocalCounts.loc n p
```

- `Sun262982.LocalCounts.prime_count` · line 4562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.prime_count {p : ℕ} [hp : Fact (Nat.Prime p)] (n : ℕ) (h2 : 2 ≠ 0) (h3 : 3 ≠ 0) :
  (p - 4) * (p - 7) ≤ (Sun262982.LocalCounts.loc n p).card
```

- `Sun262982.LocalCounts.ok_congr` · line 4581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.ok_congr {n m x b z x' b' z' : ℕ} (h : Sun262982.LocalCounts.OK n m (x, b, z))
  (hx : x' ≡ x [MOD m]) (hb : b' ≡ b [MOD m]) (hz : z' ≡ z [MOD m]) : Sun262982.LocalCounts.OK n m (x', b', z')
```

- `Sun262982.LocalCounts.red_mem` · line 4589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.red_mem {m n x b z : ℕ} (hm : 0 < m) (h : Sun262982.LocalCounts.OK n m (x, b, z)) :
  Sun262982.LocalCounts.red m (x, b, z) ∈ Sun262982.LocalCounts.loc n m
```

- `Sun262982.LocalCounts.count_pos` · line 4594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.count_pos {m : ℕ} (n : ℕ) (hm : 0 < m) : 1 ≤ (Sun262982.LocalCounts.loc n m).card
```

- `Sun262982.LocalCounts.extend` · line 4598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.extend {n m p x b z : ℕ} (hp : Nat.Prime p) (hm : p ∣ m)
  (h : Sun262982.LocalCounts.OK n m (x, b, z)) :
  ∃ u v, (if p = 2 then u else v) = 0 ∧ Sun262982.LocalCounts.OK n (m * p) (x, b + m * u, z + m * v)
```

- `Sun262982.LocalCounts.digit` · line 4633 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.digit {x m p i : ℕ} (hx : x < m) (hi : i < p) : (x + m * i) % (m * p) / m = i
```

- `Sun262982.LocalCounts.residue` · line 4642 · verified · axioms `propext`

```lean
Sun262982.LocalCounts.residue {x m : ℕ} (p i j : ℕ) (hx : x < m) : (x + m * i + m * j) % (m * p) % m = x
```

- `Sun262982.LocalCounts.lift_count` · line 4647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.lift_count {n m p : ℕ} (hp : Nat.Prime p) (hm : p ∣ m) (hm' : 0 < m) :
  (Sun262982.LocalCounts.loc n m).card * p ^ 2 ≤ (Sun262982.LocalCounts.loc n (m * p)).card
```

- `Sun262982.LocalCounts.red_crt` · line 4671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.red_crt {a b x y : ℕ} (h : a.Coprime b) (hx : x < a) (hy : y < b) :
  ∃ k, k ≡ x [MOD a] ∧ k ≡ y [MOD b] ∧ k % (a * b) % a = x ∧ k % (a * b) % b = y
```

- `Sun262982.LocalCounts.crt_count` · line 4681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.crt_count {a b n : ℕ} (h : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
  (Sun262982.LocalCounts.loc n a).card * (Sun262982.LocalCounts.loc n b).card ≤
    (Sun262982.LocalCounts.loc n (a * b)).card
```

- `Sun262982.LocalCounts.power_linear` · line 4698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.power_linear (a r : ℕ) : a ^ r * (a + (r + 1)) ≤ (a + 1) ^ (r + 1)
```

- `Sun262982.LocalCounts.small_power` · line 4709 · verified · axioms `propext`

```lean
Sun262982.LocalCounts.small_power (p : ℕ) (hp : 1 ≤ p) (hu : p ≤ 10) : p ^ 2 * (p - 1) ^ 48 ≤ p ^ 48
```

- `Sun262982.LocalCounts.large_power` · line 4713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.large_power (p : ℕ) (hp : 10 < p) : p * (p - 1) ^ 24 ≤ (p - 7) * p ^ 24
```

- `Sun262982.LocalCounts.prime_density` · line 4727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.prime_density (p n : ℕ) (hp : Nat.Prime p) :
  p ^ 2 * p.totient ^ 48 ≤ (Sun262982.LocalCounts.loc n p).card * p ^ 48
```

- `Sun262982.LocalCounts.prime_power_density` · line 4747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.prime_power_density (p n j : ℕ) (hp : Nat.Prime p) :
  (p ^ (j + 1)) ^ 2 * (p ^ (j + 1)).totient ^ 48 ≤ (Sun262982.LocalCounts.loc n (p ^ (j + 1))).card * (p ^ (j + 1)) ^ 48
```

- `Sun262982.LocalCounts.uniform_density` · line 4766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.LocalCounts.uniform_density (m n : ℕ) (hm : 0 < m) :
  m ^ 2 * m.totient ^ 48 ≤ (Sun262982.LocalCounts.loc n m).card * m ^ 48
```

- `Sun262982.Averages.fourth_steps` · line 4788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.fourth_steps {d u t : ℕ} (hd : d ≤ u) (hu : u ≤ 2 * t) : u ^ 4 ≤ d ^ 4 + 32 * t ^ 3 * (u - d)
```

- `Sun262982.Averages.find_band` · line 4798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.find_band {t n Q M R : ℕ} (hl : 2 * t ^ 4 ≤ n) (hu : n + R < (2 * t) ^ 4) (hq : Q ≤ t ^ 4)
  (hM : 32 * t ^ 3 * M ≤ R) : ∃ d, ∀ (x : ℕ), d < x → x ≤ d + M → x ∈ Sun262982.xs t ∧ n < x ^ 4 + Q ∧ x ^ 4 + Q ≤ n + R
```

- `Sun262982.Averages.many_fibres` · line 4822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.many_fibres {α β : Type} [DecidableEq β] {s : Finset α} (f : α → β) (b : Finset β) (k : ℕ)
  (hk : ∀ j ∈ b, k ≤ {i ∈ s | f i = j}.card) : b.card * k ≤ s.card
```

- `Sun262982.Averages.count_class` · line 4830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.count_class {α : Type} {m r : ℕ} (hr : r < m) (d X : ℕ) (s : Finset α) (f : ℕ → α)
  (hf : Function.Injective f) (h : ∀ (x : ℕ), d < x → x ≤ d + m * X → x % m = r → f x ∈ s) : X ≤ s.card
```

- `Sun262982.Averages.label_prime` · line 4859 · verified · axioms `propext`

```lean
Sun262982.Averages.label_prime {y m b : ℕ} (hy : Nat.Prime y) (hb : b < m) (he : y ≡ b + 1 [MOD m]) : (y - 1) % m = b
```

- `Sun262982.Averages.pool_mem` · line 4865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.pool_mem {t w n L x y z : ℕ} (hx : x ∈ Sun262982.xs t) (hp : (y, z) ∈ Sun262982.Products.P (t ^ 2))
  (ho : Sun262982.LocalCounts.OK n (2 * w) (Sun262982.Averages.label (2 * w) (x, y, z)))
  (hl : n < x ^ 4 + Sun262982.Products.Q (y, z)) (hu : x ^ 4 + Sun262982.Products.Q (y, z) ≤ n + L * w) :
  (x, y, z) ∈ Sun262982.Averages.pool t w n L
```

- `Sun262982.Averages.small_pair` · line 4881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.small_pair {y z t : ℕ} (hy : 4 * y ≤ t ^ 2) (hz : 4 * z ≤ t ^ 2) (h : 0 < z) :
  Sun262982.Products.Q (y, z) ≤ t ^ 4
```

- `Sun262982.Averages.pool_bound` · line 4888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.pool_bound {t w n L X Z A : ℕ} (hl : 2 * t ^ 4 ≤ n) (hu : n + L * w < (2 * t) ^ 4)
  (hp : ∀ b < 2 * w, (b + 1).Coprime (2 * w) → A ≤ (Sun262982.Averages.ap t (2 * w) b).card)
  (hz : 4 * (2 * w * Z) ≤ t ^ 2) (hx : 32 * t ^ 3 * (2 * w * X) ≤ L * w) :
  (Sun262982.LocalCounts.loc n (2 * w)).card * (A * Z * X) ≤ (Sun262982.Averages.pool t w n L).card
```

- `Sun262982.Averages.count_le` · line 4925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.count_le (t n : ℕ) : Sun262982.Averages.count t n ≤ a n
```

- `Sun262982.Averages.pool_sum` · line 4933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.pool_sum {w : ℕ} (hw : 0 < w) (t n L : ℕ) :
  (Sun262982.Averages.pool t w n L).card = ∑ j ∈ Finset.Icc 1 L, Sun262982.Averages.count t (n + j * w)
```

- `Sun262982.Averages.amin_le` · line 4963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.amin_le {b m : ℕ} (t : ℕ) (hb : b < m) (hc : (b + 1).Coprime m) :
  Sun262982.Averages.amin t m ≤ (Sun262982.Averages.ap t m b).card
```

- `Sun262982.Averages.amin_attained` · line 4970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.amin_attained (t m : ℕ) :
  ∃ b ∈ Finset.range (m + 1), (b + 1).Coprime m ∧ Sun262982.Averages.amin t m = (Sun262982.Averages.ap t m b).card
```

- `Sun262982.Averages.ap_bound` · line 4981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.ap_bound (u m b : ℕ) :
  OMAPNT.psiAP ↑(b + 1) ↑u - (Chebyshev.psi ↑u - Chebyshev.theta ↑u) ≤
    ↑{p ∈ u.primesLE | p ≡ b + 1 [MOD m]}.card * Real.log ↑u
```

- `Sun262982.Averages.eventual_class` · line 5008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.eventual_class {m b : ℕ} [NeZero m] (hb : (b + 1).Coprime m) :
  ∀ᶠ (u : ℕ) in Filter.atTop, ↑u ≤ 2 * ↑m.totient * ↑{p ∈ u.primesLE | p ≡ b + 1 [MOD m]}.card * Real.log ↑u
```

- `Sun262982.Averages.amin_growth` · line 5024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.amin_growth (m : ℕ) [NeZero m] :
  ∀ᶠ (t : ℕ) in Filter.atTop, ↑t ^ 2 ≤ 32 * ↑m.totient * ↑(Sun262982.Averages.amin t m) * Real.log ↑t
```

- `Sun262982.Averages.assemble` · line 5053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.assemble {C A m t Z X L S : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (hC : m ^ 2 * m.totient ^ 48 ≤ C * m ^ 48)
  (hA : ↑t ^ 2 ≤ 32 * ↑m.totient * ↑A * Real.log ↑t) (hZ : t ^ 2 ≤ 8 * m * Z) (hX : L ≤ 128 * t ^ 3 * X)
  (hS : C * (A * Z * X) ≤ S) : ↑L * ↑t * ↑m.totient ^ 47 ≤ 32768 * ↑m ^ 47 * ↑S * Real.log ↑t
```

- `Sun262982.Averages.twice_floor` · line 5072 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Averages.twice_floor {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b)
```

- `Sun262982.Averages.local_mean` · line 5080 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Averages.local_mean {w : ℕ} (hw : 0 < w) :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ (n L : ℕ),
      2 * t ^ 4 ≤ n →
        n + L * w < (2 * t) ^ 4 →
          64 * t ^ 3 ≤ L →
            ↑L * ↑t * ↑(2 * w).totient ^ 47 ≤
              (32768 * ↑(2 * w) ^ 47 * ∑ j ∈ Finset.Icc 1 L, ↑(Sun262982.Averages.count t (n + j * w))) * Real.log ↑t
```

- `Sun262982.Variance.inversion` · line 5114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.inversion {N : ℕ} [NeZero N] {t n : ℕ} (hN : 18 * t ^ 4 < N) (hn : n < N) :
  ∑ k,
      Sun262982.Frequencies.quartic t k * Sun262982.Frequencies.binary t k *
        (starRingEnd ℂ) (Sun262982.Frequencies.phase k n) =
    ↑N * ↑(Sun262982.Averages.count t n)
```

- `Sun262982.Variance.one_shift` · line 5122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.one_shift {N : ℕ} [NeZero N] {n w L t : ℕ} (hN : 18 * t ^ 4 < N) (hn : n + L * w < N) :
  ∑ k, Sun262982.Variance.coeff t w L k * (starRingEnd ℂ) (Sun262982.Frequencies.phase k n) =
    ↑N * (∑ j ∈ Finset.Icc 1 L, ↑(Sun262982.Averages.count t (n + j * w)) - ↑L * ↑(Sun262982.Averages.count t n))
```

- `Sun262982.Variance.lower` · line 5140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.lower {N : ℕ} [NeZero N] {C : ℝ} {t w L : ℕ} (hN : 18 * t ^ 4 < N) {S : Finset ℕ}
  (hs : ∀ n ∈ S, n + L * w < N) (hbad : ∀ n ∈ S, ↑(OMA.S_oeis_a262982.a n) ≤ C) {B : ℝ}
  (hh : ∀ n ∈ S, ↑L * C + B ≤ ∑ j ∈ Finset.Icc 1 L, ↑(Sun262982.Averages.count t (n + j * w))) :
  ↑S.card * (↑N * B) ≤ (∑ k, Sun262982.Variance.coeff t w L k * (starRingEnd ℂ) (Sun262982.Frequencies.wave S id k)).re
```

- `Sun262982.Variance.variance` · line 5154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.variance {N : ℕ} [NeZero N] {C : ℝ} {t w L : ℕ} (hN : 18 * t ^ 4 < N) {S : Finset ℕ}
  (hs : ∀ n ∈ S, n + L * w < N) (hbad : ∀ n ∈ S, ↑(OMA.S_oeis_a262982.a n) ≤ C) {B : ℝ} (hb : 0 ≤ B)
  (hh : ∀ n ∈ S, ↑L * C + B ≤ ∑ j ∈ Finset.Icc 1 L, ↑(Sun262982.Averages.count t (n + j * w))) :
  ↑N * ↑S.card * B ^ 2 ≤ ∑ k, ‖Sun262982.Variance.coeff t w L k‖ ^ 2
```

- `Sun262982.Variance.kernel_norm` · line 5171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.kernel_norm {N : ℕ} [NeZero N] (w L : ℕ) (k : ZMod N) : ‖Sun262982.Variance.kernel w L k‖ ≤ 2 * ↑L
```

- `Sun262982.Variance.outside` · line 5179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.outside {N : ℕ} [NeZero N] {t H : ℕ} (hN : 18 * t ^ 4 < N) (ht : 64 * H ^ 4 ≤ t) (hH : 0 < H)
  (w L : ℕ) :
  ∃ δ,
    0 ≤ δ ∧
      ↑H * δ ^ 8 ≤ 1024 * ↑t ^ 8 ∧
        ∑ k ∈ (Sun262982.Frequencies.arcs N t H)ᶜ, ‖Sun262982.Variance.coeff t w L k‖ ^ 2 ≤
          (2 * ↑L * δ) ^ 2 * (↑N * (↑t ^ 4 * (17 + 16 * Real.log (2 * ↑t ^ 2))))
```

- `Sun262982.Variance.all_variance` · line 5201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Variance.all_variance {w : ℕ} (hw : 0 < w) :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ (C : ℝ) {N : ℕ} [inst : NeZero N],
      18 * t ^ 4 < N →
        ∀ {L : ℕ},
          64 * t ^ 3 ≤ L →
            L * w < t ^ 4 →
              ∀ {S : Finset ℕ},
                (∀ n ∈ S, 2 * t ^ 4 ≤ n ∧ n ≤ 15 * t ^ 4 ∧ ↑(OMA.S_oeis_a262982.a n) ≤ C) →
                  ∀ {B : ℝ},
                    0 ≤ B →
                      32768 * ↑(2 * w) ^ 47 * (↑L * C + B) * Real.log ↑t ≤ ↑L * ↑t * ↑(2 * w).totient ^ 47 →
                        ↑N * ↑S.card * B ^ 2 ≤ ∑ k, ‖Sun262982.Variance.coeff t w L k‖ ^ 2
```

- `Sun262982.Residues.grid_bound` · line 5231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.grid_bound (q : ℕ) :
  (q.divisorsAntidiagonal.biUnion Sun262982.Residues.grid).card ≤ 6 * q * q.divisors.card
```

- `Sun262982.Residues.pair_bound` · line 5258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.pair_bound (q : ℕ) (hq : 0 < q) : (Sun262982.Residues.pairs q).card ≤ 6 * q * q.divisors.card
```

- `Sun262982.Residues.totient_lower` · line 5288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.totient_lower (q : ℕ) (hq : 0 < q) : q ≤ q.divisors.card * q.totient
```

- `Sun262982.Residues.pg_bound` · line 5299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.pg_bound {t q : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) (a : ℕ) :
  ↑q * ↑(Sun262982.Residues.pg t q a).card * Real.log ↑t ≤ 170 * ↑t ^ 2 * ↑q.divisors.card
```

- `Sun262982.Residues.coll_residue` · line 5327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.coll_residue {q t p r : ℕ} (hq : 0 < q) (h : (p, r) ∈ Sun262982.Residues.pcoll t q) :
  (p % q, r % q) ∈ Sun262982.Residues.pairs q
```

- `Sun262982.Residues.pcoll_bound` · line 5344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.pcoll_bound {q t : ℕ} (ht : 1 < t) (hq : 0 < q) (hqt : q ≤ t) :
  ↑q * ↑(Sun262982.Residues.pcoll t q).card * Real.log ↑t ^ 2 ≤ 173400 * ↑t ^ 4 * ↑q.divisors.card ^ 3
```

- `Sun262982.Residues.centre_phase` · line 5378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.centre_phase {N : ℕ} [NeZero N] {q : ℕ} [NeZero q] (hd : q ∣ N) (a : ZMod q) (j : ℕ) :
  Sun262982.Frequencies.phase (Sun262982.Residues.centre N a) j = Sun262982.Frequencies.phase a j
```

- `Sun262982.Residues.phase_freq` · line 5389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.phase_freq {N : ℕ} [NeZero N] (k l : ZMod N) (j : ℕ) :
  Sun262982.Frequencies.phase (k + l) j = Sun262982.Frequencies.phase k j * Sun262982.Frequencies.phase l j
```

- `Sun262982.Residues.phase_reduced` · line 5393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.phase_reduced {N : ℕ} [NeZero N] (k : ZMod N) (x : ℕ) :
  Sun262982.Frequencies.phase k (x % N) = Sun262982.Frequencies.phase k x
```

- `Sun262982.Residues.ortho_mod` · line 5396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.ortho_mod {q : ℕ} [NeZero q] (x y : ℕ) :
  ∑ k, Sun262982.Frequencies.phase k x * (starRingEnd ℂ) (Sun262982.Frequencies.phase k y) =
    if x ≡ y [MOD q] then ↑q else 0
```

- `Sun262982.Residues.binary_split` · line 5407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.binary_split {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) :
  Sun262982.Frequencies.binary t k = Sun262982.Residues.primeSum t k * Sun262982.Residues.triSum t k
```

- `Sun262982.Residues.prime_pair` · line 5410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.prime_pair {N : ℕ} [NeZero N] {q : ℕ} [NeZero q] (hd : q ∣ N) (b : ZMod N) (x y : ℕ) :
  ‖∑ a,
        Sun262982.Frequencies.phase (Sun262982.Residues.centre N a + b) x *
          (starRingEnd ℂ) (Sun262982.Frequencies.phase (Sun262982.Residues.centre N a + b) y)‖ =
    if x ≡ y [MOD q] then ↑q else 0
```

- `Sun262982.Residues.prime_average` · line 5422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.prime_average {N : ℕ} [NeZero N] {q : ℕ} [NeZero q] (hd : q ∣ N) (b : ZMod N) (t : ℕ) :
  ∑ a, ‖Sun262982.Residues.primeSum t (Sun262982.Residues.centre N a + b)‖ ^ 2 ≤
    ↑q * ↑(Sun262982.Residues.pcoll t q).card
```

- `Sun262982.Residues.primes_on_arcs` · line 5441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Residues.primes_on_arcs {N : ℕ} [NeZero N] {q : ℕ} [NeZero q] (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t)
  (hqt : q ≤ t) :
  (∑ a, ‖Sun262982.Residues.primeSum t (Sun262982.Residues.centre N a + b)‖ ^ 2) * Real.log ↑t ^ 2 ≤
    173400 * ↑t ^ 4 * ↑q.divisors.card ^ 3
```

- `Sun262982.Periods.translate` · line 5453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.translate (f : ℕ → ℂ) (d n : ℕ) :
  ∑ j ∈ Finset.range n, f (d + j) + ∑ j ∈ Finset.range d, f j =
    ∑ j ∈ Finset.range d, f (n + j) + ∑ j ∈ Finset.range n, f j
```

- `Sun262982.Periods.period_sum` · line 5458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.period_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ (j : ℕ), f (n + j) = f j) (d : ℕ) :
  ∑ j ∈ Finset.range n, f (d + j) = ∑ j ∈ Finset.range n, f j
```

- `Sun262982.Periods.repeat_sum` · line 5464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.repeat_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ (j : ℕ), f (n + j) = f j) (d : ℕ) :
  ∑ j ∈ Finset.range (d * n), f j = ↑d * ∑ j ∈ Finset.range n, f j
```

- `Sun262982.Periods.is_periodic` · line 5476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.is_periodic {q : ℕ} [NeZero q] (a : ZMod q) {x y : ℕ} (h : x ≡ y [MOD q]) :
  Sun262982.Frequencies.phase a x = Sun262982.Frequencies.phase a y
```

- `Sun262982.Periods.four_period` · line 5479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.four_period {q : ℕ} [NeZero q] (a : ZMod q) (j : ℕ) :
  Sun262982.Frequencies.phase a ((q + j) ^ 4) = Sun262982.Frequencies.phase a (j ^ 4)
```

- `Sun262982.Periods.tri_add` · line 5482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.tri_add (i j : ℕ) : Sun262982.tri (i + j) = Sun262982.tri i + Sun262982.tri j + i * j
```

- `Sun262982.Periods.tri_period` · line 5485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.tri_period {q : ℕ} [NeZero q] (a : ZMod q) (j : ℕ) :
  Sun262982.Frequencies.phase a (Sun262982.tri (2 * q + j)) = Sun262982.Frequencies.phase a (Sun262982.tri j)
```

- `Sun262982.Periods.phase_one` · line 5492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.phase_one {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (h : ℕ) :
  Sun262982.Frequencies.phase a h = 1 ↔ q ∣ h
```

- `Sun262982.Periods.triangular_corr` · line 5498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.triangular_corr {q : ℕ} [NeZero q] (a : ZMod q) (h : ℕ) :
  ∑ z ∈ Finset.range (2 * q),
      Sun262982.Frequencies.phase a (Sun262982.tri (h + z)) *
        (starRingEnd ℂ) (Sun262982.Frequencies.phase a (Sun262982.tri z)) =
    Sun262982.Frequencies.phase a (Sun262982.tri h) * ∑ z ∈ Finset.range (2 * q), Sun262982.Frequencies.phase a h ^ z
```

- `Sun262982.Periods.triangular_zero` · line 5508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.triangular_zero {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (h : ℕ) (hh : ¬q ∣ h) :
  ∑ z ∈ Finset.range (2 * q),
      Sun262982.Frequencies.phase a (Sun262982.tri (h + z)) *
        (starRingEnd ℂ) (Sun262982.Frequencies.phase a (Sun262982.tri z)) =
    0
```

- `Sun262982.Periods.triangular_energy` · line 5516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.triangular_energy {q : ℕ} [NeZero q] (a : ZMod q) :
  ↑(‖∑ j ∈ Finset.range (2 * q), Sun262982.Frequencies.phase a (Sun262982.tri j)‖ ^ 2) =
    ∑ h ∈ Finset.range (2 * q),
      ∑ z ∈ Finset.range (2 * q),
        Sun262982.Frequencies.phase a (Sun262982.tri (h + z)) *
          (starRingEnd ℂ) (Sun262982.Frequencies.phase a (Sun262982.tri z))
```

- `Sun262982.Periods.triangular_bound` · line 5525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.triangular_bound {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  ↑q * ‖Sun262982.Periods.G2 a‖ ^ 2 ≤ 1
```

- `Sun262982.Periods.avg_bound` · line 5553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.avg_bound {n : ℕ} {f : ℕ → ℂ} (hf : ∀ (j : ℕ), ‖f j‖ ≤ 1) : ‖Sun262982.Periods.average n f‖ ≤ 1
```

- `Sun262982.Periods.quartic_period` · line 5561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.quartic_period {q : ℕ} [NeZero q] (a : ZMod q) {t : ℕ} (hd : q ∣ t) :
  Sun262982.Frequencies.quartic t a = ↑t * Sun262982.Periods.G4 a
```

- `Sun262982.Periods.large_multiple` · line 5575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.large_multiple {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
  (hhq : 24 * H ^ 7 < q) : ∃ t, 64 * H ^ 4 ≤ t ∧ q ∣ t ∧ ¬Sun262982.Frequencies.Near a t H
```

- `Sun262982.Periods.small_denominator` · line 5596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.small_denominator {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
  (hhq : 24 * H ^ 7 < q) : ↑H * ‖Sun262982.Periods.G4 a‖ ^ 8 ≤ 1024
```

- `Sun262982.Periods.complete_fourth` · line 5607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Periods.complete_fourth {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  ↑q * ‖Sun262982.Periods.G4 a‖ ^ 56 ≤ ↑Sun262982.Periods.scale
```

- `Sun262982.Blocks.norm_sum_unit` · line 5637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.norm_sum_unit {α : Type} {f : α → ℂ} (s : Finset α) (h : ∀ (i : α), ‖f i‖ ≤ 1) :
  ‖∑ i ∈ s, f i‖ ≤ ↑s.card
```

- `Sun262982.Blocks.shift` · line 5641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.shift (f : ℕ → ℂ) (hf : ∀ (j : ℕ), ‖f j‖ ≤ 1) (d n : ℕ) :
  ‖∑ j ∈ Finset.range n, f j - ∑ j ∈ Finset.range n, f (d + j)‖ ≤ 2 * ↑d
```

- `Sun262982.Blocks.shift_slow` · line 5654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.shift_slow (f g : ℕ → ℂ) (hf : ∀ (j : ℕ), ‖f j‖ = 1) (hg : ∀ (j : ℕ), ‖g j‖ = 1) (d n : ℕ) {E : ℝ}
  (hn : 0 < n) (he : ∀ j < n, ↑n * ‖g (d + j) - g j‖ ≤ E) :
  ‖∑ j ∈ Finset.range n, f j * g j - ∑ j ∈ Finset.range n, f (d + j) * g j‖ ≤ 2 * ↑d + E
```

- `Sun262982.Blocks.blocks` · line 5670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.blocks (f g : ℕ → ℂ) (hf : ∀ (j : ℕ), ‖f j‖ = 1) (hg : ∀ (j : ℕ), ‖g j‖ = 1) {d n : ℕ} (hd : 0 < d)
  (hn : 0 < n) (hp : ∀ (i : ℕ), f (d + i) = f i) {E : ℝ} (he : ∀ h < d, ∀ j < n, ↑n * ‖g (h + j) - g j‖ ≤ E) :
  ‖∑ j ∈ Finset.range n, f j * g j - Sun262982.Periods.average d f * ∑ j ∈ Finset.range n, g j‖ ≤ 2 * ↑d + E
```

- `Sun262982.Blocks.phase_step` · line 5693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.phase_step {N : ℕ} [NeZero N] (k : ZMod N) {x y : ℕ} (h : x ≤ y) :
  ‖Sun262982.Frequencies.phase k y - Sun262982.Frequencies.phase k x‖ ≤ ↑(y - x) * ‖Sun262982.Frequencies.phase k 1 - 1‖
```

- `Sun262982.Blocks.phase_error` · line 5700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.phase_error {N : ℕ} [NeZero N] (k : ZMod N) {n t x y A : ℕ} {R : ℝ} (h : x ≤ y)
  (hxy : n * (y - x) ≤ A * t ^ 4) (hk : ↑t ^ 4 * ‖Sun262982.Frequencies.phase k 1 - 1‖ ≤ R) :
  ↑n * ‖Sun262982.Frequencies.phase k y - Sun262982.Frequencies.phase k x‖ ≤ ↑A * R
```

- `Sun262982.Blocks.wave_blocks` · line 5712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.wave_blocks {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (a : ZMod q) (b : ZMod N) (p : ℕ → ℕ)
  {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (l : ℕ)
  (hp : ∀ (i : ℕ), Sun262982.Frequencies.phase a (p (T + i)) = Sun262982.Frequencies.phase a (p i)) {E : ℝ}
  (he :
    ∀ h < T,
      ∀ j < n, ↑n * ‖Sun262982.Frequencies.phase b (p (l + (h + j))) - Sun262982.Frequencies.phase b (p (l + j))‖ ≤ E) :
  ‖Sun262982.Frequencies.wave (Finset.Ico l (l + n)) p (Sun262982.Residues.centre N a + b) -
        (Sun262982.Periods.average T fun i => Sun262982.Frequencies.phase a (p i)) *
          Sun262982.Frequencies.wave (Finset.Ico l (l + n)) p b‖ ≤
    2 * ↑T + E
```

- `Sun262982.Blocks.quartic_blocks` · line 5724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.quartic_blocks {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
  (hqt : q ≤ t) {R : ℝ} (hb : ↑t ^ 4 * ‖Sun262982.Frequencies.phase b 1 - 1‖ ≤ R) :
  ‖Sun262982.Frequencies.quartic t (Sun262982.Residues.centre N a + b) -
        Sun262982.Periods.G4 a * Sun262982.Frequencies.quartic t b‖ ≤
    2 * ↑q + ↑(256 * q) * R
```

- `Sun262982.Blocks.triangular_blocks` · line 5739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.triangular_blocks {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
  (hqt : q ≤ t) {R : ℝ} (hb : ↑t ^ 4 * ‖Sun262982.Frequencies.phase b 1 - 1‖ ≤ R) :
  ‖Sun262982.Residues.triSum t (Sun262982.Residues.centre N a + b) -
        Sun262982.Periods.G2 a * Sun262982.Residues.triSum t b‖ ≤
    2 * ↑(2 * q) + ↑(6 * q) * R
```

- `Sun262982.Blocks.wave_norm` · line 5758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.wave_norm {N : ℕ} [NeZero N] {α : Type} (A : Finset α) (f : α → ℕ) (k : ZMod N) :
  ‖Sun262982.Frequencies.wave A f k‖ ≤ ↑A.card
```

- `Sun262982.Blocks.quartic_norm` · line 5761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.quartic_norm {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) : ‖Sun262982.Frequencies.quartic t k‖ ≤ ↑t
```

- `Sun262982.Blocks.tri_norm` · line 5764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.tri_norm {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) : ‖Sun262982.Residues.triSum t k‖ ≤ ↑t ^ 2
```

- `Sun262982.Blocks.prime_norm` · line 5768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Blocks.prime_norm {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) : ‖Sun262982.Residues.primeSum t k‖ ≤ ↑t ^ 2
```

- `Sun262982.Spread.delta_formula` · line 5789 · verified · axioms `propext`

```lean
Sun262982.Spread.delta_formula (x : ℕ) : Sun262982.Spread.delta x = 4 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1
```

- `Sun262982.Spread.delta_pos` · line 5793 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Spread.delta_pos (x : ℕ) : 0 < Sun262982.Spread.delta x
```

- `Sun262982.Spread.delta_lower` · line 5795 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Spread.delta_lower (x : ℕ) : x ^ 3 ≤ Sun262982.Spread.delta x
```

- `Sun262982.Spread.delta_mono` · line 5797 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Spread.delta_mono : Monotone Sun262982.Spread.delta
```

- `Sun262982.Spread.slab_size` · line 5802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.slab_size (x : ℕ) : (Sun262982.Spread.slab x).card = Sun262982.Spread.delta x
```

- `Sun262982.Spread.part_norm` · line 5804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.part_norm {N : ℕ} [NeZero N] (x : ℕ) (k : ZMod N) : ‖Sun262982.Spread.part x k‖ ≤ 1
```

- `Sun262982.Spread.smooth_norm` · line 5809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.smooth_norm {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) : ‖Sun262982.Spread.smooth t k‖ ≤ ↑t
```

- `Sun262982.Spread.smooth_error` · line 5812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.smooth_error {N : ℕ} [NeZero N] {t : ℕ} (k : ZMod N) {R : ℝ} (ht : 0 < t)
  (hk : ↑t ^ 4 * ‖Sun262982.Frequencies.phase k 1 - 1‖ ≤ R) :
  ‖Sun262982.Frequencies.quartic t k - Sun262982.Spread.smooth t k‖ ≤ 32 * R
```

- `Sun262982.Spread.disjoint_slabs` · line 5842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.disjoint_slabs {x y i : ℕ} (hx : i ∈ Sun262982.Spread.slab x) (hy : i ∈ Sun262982.Spread.slab y) :
  x = y
```

- `Sun262982.Spread.slab_N` · line 5851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.slab_N {N t x : ℕ} (hN : 18 * t ^ 4 < N) (hx : x ∈ Sun262982.xs t) (i : ℕ) :
  i ∈ Sun262982.Spread.slab x → i < N
```

- `Sun262982.Spread.part_disjoint` · line 5858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.part_disjoint {N : ℕ} [NeZero N] {t x y : ℕ} (hN : 18 * t ^ 4 < N) (hx : x ∈ Sun262982.xs t)
  (hy : y ∈ Sun262982.xs t) (he : y ≠ x) :
  ∑ k, Sun262982.Spread.part x k * (starRingEnd ℂ) (Sun262982.Spread.part y k) = 0
```

- `Sun262982.Spread.smooth_inner` · line 5872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.smooth_inner {N : ℕ} [NeZero N] {t : ℕ} (hN : 18 * t ^ 4 < N) :
  ∑ k, ‖Sun262982.Spread.smooth t k‖ ^ 2 = ∑ x ∈ Sun262982.xs t, ∑ k, ‖Sun262982.Spread.part x k‖ ^ 2
```

- `Sun262982.Spread.smooth_energy` · line 5882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.smooth_energy {N : ℕ} [NeZero N] {t : ℕ} (hN : 18 * t ^ 4 < N) (ht : 0 < t) :
  ↑t ^ 2 * ∑ k, ‖Sun262982.Spread.smooth t k‖ ^ 2 ≤ ↑N
```

- `Sun262982.Spread.endpoints` · line 5899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.endpoints {N : ℕ} [NeZero N] (k : ZMod N) (x : ℕ) :
  Sun262982.Spread.part x k * (Sun262982.Frequencies.phase k 1 - 1) =
    (Sun262982.Frequencies.phase k ((x + 1) ^ 4) - Sun262982.Frequencies.phase k (x ^ 4)) / ↑(Sun262982.Spread.delta x)
```

- `Sun262982.Spread.variation` · line 5907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.variation {N : ℕ} [NeZero N] {t u : ℕ} (hu : t ≤ u) (k : ZMod N) :
  ‖∑ x ∈ Finset.Ico t u, Sun262982.Spread.part x k * (Sun262982.Frequencies.phase k 1 - 1) -
        Sun262982.Frequencies.phase k (u ^ 4) / ↑(Sun262982.Spread.delta u)‖ ≤
    2 / ↑(Sun262982.Spread.delta t) - 1 / ↑(Sun262982.Spread.delta u)
```

- `Sun262982.Spread.smooth_derivative` · line 5934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.smooth_derivative {N : ℕ} [NeZero N] (t : ℕ) (k : ZMod N) :
  ↑t ^ 3 * ‖Sun262982.Spread.smooth t k * (Sun262982.Frequencies.phase k 1 - 1)‖ ≤ 2
```

- `Sun262982.Spread.shift_est` · line 5948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.shift_est {N : ℕ} [NeZero N] {s : ℕ} (hs : s < N) (t : ℕ) :
  ↑t ^ 6 * ∑ k, ‖Sun262982.Spread.smooth t k * (Sun262982.Frequencies.phase k s - 1)‖ ^ 2 ≤ 4 * ↑N * ↑s
```

- `Sun262982.Spread.small_kernel` · line 5968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.small_kernel {N : ℕ} [NeZero N] {t L w : ℕ} (hw : L * w < N) :
  ↑t ^ 6 * ∑ b, ‖Sun262982.Spread.smooth t b * Sun262982.Variance.kernel w L b‖ ^ 2 ≤ 4 * ↑N * ↑L ^ 2 * (↑L * ↑w)
```

- `Sun262982.Spread.centre_kernel` · line 5988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Spread.centre_kernel {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {w : ℕ}
  (hw : q ∣ w) (L : ℕ) :
  Sun262982.Variance.kernel w L (Sun262982.Residues.centre N a + b) = Sun262982.Variance.kernel w L b
```

- `Sun262982.Major.div_exists` · line 6003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.div_exists (j : ℕ) : ∃ c, 0 ≤ c ∧ ∀ (q : ℕ), 0 < j → ↑q.divisors.card ^ j ≤ c * ↑q
```

- `Sun262982.Major.rc_nonneg` · line 6012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.rc_nonneg (j : ℕ) : 0 ≤ Sun262982.Major.rc j
```

- `Sun262982.Major.C_nonneg` · line 6013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.C_nonneg : 0 ≤ Sun262982.Major.C
```

- `Sun262982.Major.root_pos` · line 6015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.root_pos (q : ℕ) (hq : 0 < q) : 0 < Sun262982.Major.root q
```

- `Sun262982.Major.den_pos` · line 6016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.den_pos (q : ℕ) (hq : 0 < q) : 0 < Sun262982.Major.den q
```

- `Sun262982.Major.root_pow` · line 6018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.root_pow (q : ℕ) : Sun262982.Major.root q ^ 56 = ↑q
```

- `Sun262982.Major.div_cast` · line 6022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.div_cast (q j : ℕ) (hj : 0 < j) : ↑q.divisors.card ^ j ≤ Sun262982.Major.rc j * ↑q
```

- `Sun262982.Major.absorb` · line 6025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.absorb {q : ℕ} [NeZero q] {x D : ℝ} (hx : 0 ≤ x) (_hD : 0 ≤ D)
  (hd : D ^ 168 ≤ Sun262982.Major.rc 168 * ↑q) (hh : ↑q * x ^ 56 ≤ ↑Sun262982.Periods.scale) :
  Sun262982.Major.root q * D ^ 3 * x ^ 2 ≤ Sun262982.Major.C
```

- `Sun262982.Major.complete` · line 6044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.complete {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
  Sun262982.Major.den q * ↑q.divisors.card ^ 3 * (‖Sun262982.Periods.G4 a‖ ^ 2 * ‖Sun262982.Periods.G2 a‖ ^ 2) ≤
    Sun262982.Major.C
```

- `Sun262982.Major.units_mem` · line 6059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.units_mem {q : ℕ} [NeZero q] {a : ZMod q} : a ∈ Sun262982.Major.units q ↔ IsUnit a
```

- `Sun262982.Major.local_bound` · line 6066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.local_bound {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t)
  (hqt : q ≤ t) :
  Sun262982.Major.den q * Real.log ↑t ^ 2 * ∑ a ∈ Sun262982.Major.units q, ‖Sun262982.Major.localTerm t a b‖ ^ 2 ≤
    173400 * Sun262982.Major.C * ↑t ^ 4
```

- `Sun262982.Major.combine_error` · line 6093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.combine_error {u v r s : ℂ} {A B X Y : ℝ} (ha : ‖u - r‖ ≤ A) (hb : ‖v - s‖ ≤ B) (hx : ‖r‖ ≤ X)
  (hy : ‖v‖ ≤ Y) : ‖u * v - r * s‖ ≤ A * Y + X * B
```

- `Sun262982.Major.model_error` · line 6105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.model_error {N q : ℕ} [NeZero N] [NeZero q] {t : ℕ} (w L : ℕ) (hd : q ∣ N) (a : ZMod q) (b : ZMod N)
  (hqt : q ≤ t) {R : ℝ} (hr : 1 ≤ R) (hb : ↑t ^ 4 * ‖Sun262982.Frequencies.phase b 1 - 1‖ ≤ R) :
  ‖Sun262982.Variance.coeff t w L (Sun262982.Residues.centre N a + b) - Sun262982.Major.model t w L a b‖ ≤
    600 * ↑q * R * ↑t ^ 4 * ↑L
```

- `Sun262982.Major.fluctuation_nn` · line 6152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.fluctuation_nn {N : ℕ} [NeZero N] (t w L q : ℕ) (b : ZMod N) : 0 ≤ Sun262982.Major.fluctuation t w L q b
```

- `Sun262982.Major.fluctuation_le` · line 6156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.fluctuation_le {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (t w L : ℕ) (b : ZMod N) (a : ZMod q) :
  ‖Sun262982.Major.model t w L a b‖ ^ 2 ≤
    ‖Sun262982.Major.localTerm t a b‖ ^ 2 * ↑t ^ 4 * Sun262982.Major.fluctuation t w L q b
```

- `Sun262982.Major.fluctuation_energy` · line 6171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.fluctuation_energy {N : ℕ} [NeZero N] {t w L : ℕ} (hN : 18 * t ^ 4 < N) (ht : 0 < t)
  (hw : L * w < t ^ 4) {q : ℕ} {η : ℝ} (_hη : 0 ≤ η) (h : q ∣ w ∧ ↑L * ↑w ≤ η * ↑t ^ 4 ∨ 1 ≤ η) :
  ↑t ^ 2 * ∑ b, Sun262982.Major.fluctuation t w L q b ≤ 4 * ↑N * ↑L ^ 2 * η
```

- `Sun262982.Major.model_at_offset` · line 6197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.model_at_offset {N q : ℕ} [NeZero N] [NeZero q] {t : ℕ} (ht : 1 < t) (w L : ℕ) (hd : q ∣ N)
  (hqt : q ≤ t) (b : ZMod N) :
  Sun262982.Major.den q * Real.log ↑t ^ 2 * ∑ a ∈ Sun262982.Major.units q, ‖Sun262982.Major.model t w L a b‖ ^ 2 ≤
    173400 * Sun262982.Major.C * ↑t ^ 8 * Sun262982.Major.fluctuation t w L q b
```

- `Sun262982.Major.baseMass_nn` · line 6212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.baseMass_nn (N t L : ℕ) : 0 ≤ Sun262982.Major.baseMass N t L
```

- `Sun262982.Major.model_total` · line 6214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Major.model_total {N q : ℕ} [NeZero N] [NeZero q] {t w L : ℕ} (hN : 18 * t ^ 4 < N) (ht : 1 < t)
  (hw : L * w < t ^ 4) (hd : q ∣ N) (hqt : q ≤ t) {η : ℝ} (hη : 0 ≤ η) (h : q ∣ w ∧ ↑L * ↑w ≤ η * ↑t ^ 4 ∨ 1 ≤ η) :
  Real.log ↑t ^ 2 * ∑ b, ∑ a ∈ Sun262982.Major.units q, ‖Sun262982.Major.model t w L a b‖ ^ 2 ≤
    693600 * Sun262982.Major.C * Sun262982.Major.baseMass N t L * (η / Sun262982.Major.den q)
```

- `Sun262982.Cover.phase_sub` · line 6234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.phase_sub {N : ℕ} [NeZero N] (k l : ZMod N) (j : ℕ) :
  Sun262982.Frequencies.phase (k - l) j =
    Sun262982.Frequencies.phase k j * (starRingEnd ℂ) (Sun262982.Frequencies.phase l j)
```

- `Sun262982.Cover.mean_geom` · line 6238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.mean_geom {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (k : ZMod N) :
  ∑ a, Sun262982.Frequencies.wave (Finset.range q) id (k - Sun262982.Residues.centre N a) = ↑q
```

- `Sun262982.Cover.approx` · line 6251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.approx {N q : ℕ} [NeZero N] [NeZero q] (hd : q ∣ N) (k : ZMod N) :
  ∃ a, ‖Sun262982.Frequencies.phase (k - Sun262982.Residues.centre N a) 1 - 1‖ ≤ ‖Sun262982.Frequencies.phase k q - 1‖
```

- `Sun262982.Cover.reduce_centre` · line 6272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.reduce_centre {N q : ℕ} [NeZero q] (hd : q ∣ N) (a : ZMod q) :
  ∃ r, 0 < r ∧ r ≤ q ∧ ∃ u, IsUnit u ∧ Sun262982.Residues.centre N u = Sun262982.Residues.centre N a
```

- `Sun262982.Cover.piece_eq` · line 6299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.piece_eq {N q : ℕ} [NeZero N] [NeZero q] (t R : ℕ) :
  Sun262982.Cover.piece N t R q =
    Finset.image (fun u => Sun262982.Residues.centre N u.2 + u.1)
      (Sun262982.Cover.offsets N t R ×ˢ Sun262982.Major.units q)
```

- `Sun262982.Cover.cover` · line 6303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.cover {N : ℕ} [NeZero N] {t H : ℕ} (hd : ∀ q ∈ Finset.Icc 1 (24 * H ^ 7), q ∣ N) :
  Sun262982.Frequencies.arcs N t H ⊆
    (Finset.Icc 1 (24 * H ^ 7)).biUnion fun d => Sun262982.Cover.piece N t (216 * H ^ 15) d
```

- `Sun262982.Cover.offset_large` · line 6321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.offset_large {N : ℕ} [NeZero N] {t R D : ℕ} (ht : 0 < t) (hD : 2 * R * D ≤ t ^ 4) (b : ZMod N)
  (hb : b ∈ Sun262982.Cover.offsets N t R) : ↑D ≤ 2 * ‖Sun262982.Frequencies.wave (Finset.range D) id b‖
```

- `Sun262982.Cover.offset_count` · line 6341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.offset_count {N : ℕ} [NeZero N] {t R : ℕ} (hN : 18 * t ^ 4 < N) (hr : 0 < R) (ht : 2 * R ≤ t ^ 4) :
  ↑(Sun262982.Cover.offsets N t R).card * ↑t ^ 4 ≤ 16 * ↑N * ↑R
```

- `Sun262982.Cover.sum_cover` · line 6370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.sum_cover {α β : Type} [DecidableEq β] {s : Finset β} (I : Finset α) (U : α → Finset β)
  (h : s ⊆ I.biUnion U) {f : β → ℝ} (hf : ∀ (b : β), 0 ≤ f b) : ∑ b ∈ s, f b ≤ ∑ i ∈ I, ∑ b ∈ U i, f b
```

- `Sun262982.Cover.sum_over_image` · line 6385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.sum_over_image {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β) {f : β → ℝ}
  (hf : ∀ (b : β), 0 ≤ f b) : ∑ b ∈ Finset.image g s, f b ≤ ∑ a ∈ s, f (g a)
```

- `Sun262982.Cover.cost` · line 6392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.cost {N q : ℕ} [NeZero N] [NeZero q] {t w L R : ℕ} (hd : q ∣ N) (hqt : q ≤ t) (hr : 0 < R) :
  ∑ k ∈ Sun262982.Cover.piece N t R q, ‖Sun262982.Variance.coeff t w L k‖ ^ 2 ≤
    2 * ∑ b, ∑ a ∈ Sun262982.Major.units q, ‖Sun262982.Major.model t w L a b‖ ^ 2 +
      2 * ↑(Sun262982.Cover.offsets N t R).card * ↑q * (600 * ↑q * ↑R * ↑t ^ 4 * ↑L) ^ 2
```

- `Sun262982.Cover.piece_bound` · line 6426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.piece_bound {N q : ℕ} [NeZero N] [NeZero q] {t w L R Q : ℕ} (hN : 18 * t ^ 4 < N) (ht : 1 < t)
  (hw : L * w < t ^ 4) (hd : q ∣ N) (hqQ : q ≤ Q) (hQt : Q ≤ t) (hr : 0 < R) (hr' : 2 * R ≤ t ^ 4) {η : ℝ} (hη : 0 ≤ η)
  (h : q ∣ w ∧ ↑L * ↑w ≤ η * ↑t ^ 4 ∨ 1 ≤ η) :
  Real.log ↑t ^ 2 * ∑ k ∈ Sun262982.Cover.piece N t R q, ‖Sun262982.Variance.coeff t w L k‖ ^ 2 ≤
    Sun262982.Major.baseMass N t L *
      (1387200 * Sun262982.Major.C * (η / Sun262982.Major.den q) + Sun262982.Cover.remainder Q R t)
```

- `Sun262982.Cover.eta_nn` · line 6446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.eta_nn (K q : ℕ) : 0 ≤ Sun262982.Cover.eta K q
```

- `Sun262982.Cover.major_sum_bound` · line 6448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Cover.major_sum_bound {N : ℕ} [NeZero N] {t w L H K : ℕ} (hN : 18 * t ^ 4 < N) (ht : 1 < t)
  (hw : L * w < t ^ 4) (hK : 0 < K) (hwK : ∀ (q : ℕ), 0 < q → q ≤ K → q ∣ w) (hL : L * w * K ≤ t ^ 4)
  (hQt : 24 * H ^ 7 ≤ t) (hH : 0 < H) (hr : 2 * (216 * H ^ 15) ≤ t ^ 4) (hd : ∀ q ∈ Finset.Icc 1 (24 * H ^ 7), q ∣ N) :
  Real.log ↑t ^ 2 * ∑ k ∈ Sun262982.Frequencies.arcs N t H, ‖Sun262982.Variance.coeff t w L k‖ ^ 2 ≤
    Sun262982.Major.baseMass N t L *
      (1387200 * Sun262982.Major.C * ∑ q ∈ Finset.Icc 1 (24 * H ^ 7), Sun262982.Cover.eta K q / Sun262982.Major.den q +
        ↑(24 * H ^ 7) * Sun262982.Cover.remainder (24 * H ^ 7) (216 * H ^ 15) t)
```

- `Sun262982.Tail.series_nn` · line 6490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.series_nn : 0 ≤ Sun262982.Tail.series
```

- `Sun262982.Tail.gain_pos` · line 6491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.gain_pos {K : ℕ} (hk : 0 < K) : 0 < Sun262982.Tail.gain K
```

- `Sun262982.Tail.gain_pow` · line 6493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.gain_pow (K : ℕ) : Sun262982.Tail.gain K ^ 112 = ↑K
```

- `Sun262982.Tail.gain_mono` · line 6497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.gain_mono : Monotone Sun262982.Tail.gain
```

- `Sun262982.Tail.gain_ge` · line 6501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.gain_ge {K : ℕ} (h : 0 < K) : 1 ≤ Sun262982.Tail.gain K
```

- `Sun262982.Tail.eta_le` · line 6504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.eta_le {q K : ℕ} (hq : 0 < q) (hK : 0 < K) :
  Sun262982.Tail.gain K * Sun262982.Cover.eta K q ≤ Sun262982.Tail.gain q
```

- `Sun262982.Tail.sum_eta` · line 6518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.sum_eta {K : ℕ} (hK : 0 < K) (Q : ℕ) :
  Sun262982.Tail.gain K * ∑ q ∈ Finset.Icc 1 Q, Sun262982.Cover.eta K q / Sun262982.Major.den q ≤ Sun262982.Tail.series
```

- `Sun262982.Tail.size_conditions` · line 6544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.size_conditions {m t : ℕ} (hm : 1 ≤ m) (h : 432 * m ^ 1462 ≤ t) :
  64 * (m ^ 20) ^ 4 ≤ t ∧ Sun262982.Tail.Q m ≤ t ∧ 2 * Sun262982.Tail.R m ≤ t ^ 4
```

- `Sun262982.Tail.remainder_small` · line 6553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.remainder_small {m t : ℕ} (ht : 1 < t) (h : 432 * m ^ 1462 ≤ t) (hl : Real.log ↑t ≤ 2 * ↑m) {G : ℝ}
  (hg : 0 ≤ G) (htg : ↑Sun262982.Tail.costConst * G ≤ ↑t) :
  G * ↑(Sun262982.Tail.Q m) * Sun262982.Cover.remainder (Sun262982.Tail.Q m) (Sun262982.Tail.R m) t ≤ 1
```

- `Sun262982.Tail.log_factor` · line 6567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.log_factor {m t : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log ↑t ≤ 2 * ↑m) :
  17 + 16 * Real.log (2 * ↑t ^ 2) ≤ 100 * ↑m
```

- `Sun262982.Tail.minor_small` · line 6575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.minor_small {t m : ℕ} (ht : 1 < t) (hm : 1 ≤ m) (hl : Real.log ↑t ≤ 2 * ↑m) {G δ : ℝ} (hg : 0 ≤ G)
  (hmg : 9600 * G ≤ ↑m) (he : ↑(m ^ 20) * δ ^ 8 ≤ 1024 * ↑t ^ 8) :
  G * Real.log ↑t ^ 2 * 4 * δ ^ 2 * (17 + 16 * Real.log (2 * ↑t ^ 2)) ≤ ↑t ^ 2
```

- `Sun262982.Tail.bound_pos` · line 6598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.bound_pos : 0 < Sun262982.Tail.bound
```

- `Sun262982.Tail.minor_total` · line 6603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.minor_total {N : ℕ} [NeZero N] {t m : ℕ} (hN : 18 * t ^ 4 < N) (ht : 1 < t) (hm : 1 ≤ m)
  (hl : Real.log ↑t ≤ 2 * ↑m) {G : ℝ} (hg : 0 ≤ G) (hmg : 9600 * G ≤ ↑m) (hs : 64 * (m ^ 20) ^ 4 ≤ t) (w L : ℕ) :
  G * Real.log ↑t ^ 2 * ∑ k ∈ (Sun262982.Frequencies.arcs N t (m ^ 20))ᶜ, ‖Sun262982.Variance.coeff t w L k‖ ^ 2 ≤
    Sun262982.Major.baseMass N t L
```

- `Sun262982.Tail.total` · line 6613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.total {N : ℕ} [NeZero N] {t w L K m : ℕ} (hN : 18 * t ^ 4 < N) (ht : 1 < t) (hw : L * w < t ^ 4)
  (hK : 0 < K) (hwK : ∀ (q : ℕ), 0 < q → q ≤ K → q ∣ w) (hL : L * w * K ≤ t ^ 4)
  (hd : ∀ q ∈ Finset.Icc 1 (Sun262982.Tail.Q m), q ∣ N) (hm : 1 ≤ m) (hs : 432 * m ^ 1462 ≤ t)
  (hl : Real.log ↑t ≤ 2 * ↑m) (hmg : 9600 * Sun262982.Tail.gain K ≤ ↑m)
  (htg : ↑Sun262982.Tail.costConst * Sun262982.Tail.gain K ≤ ↑t) :
  Sun262982.Tail.gain K * Real.log ↑t ^ 2 * ∑ k, ‖Sun262982.Variance.coeff t w L k‖ ^ 2 ≤
    Sun262982.Major.baseMass N t L * Sun262982.Tail.bound
```

- `Sun262982.Tail.large_log` · line 6636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.large_log (G : ℝ) :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∃ m, 1 ≤ m ∧ 432 * m ^ 1462 ≤ t ∧ Real.log ↑t ≤ 2 * ↑m ∧ 9600 * G ≤ ↑m ∧ ↑Sun262982.Tail.costConst * G ≤ ↑t
```

- `Sun262982.Tail.loss_pos` · line 6660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.loss_pos {w : ℕ} (hw : 0 < w) : 0 < Sun262982.Tail.loss w
```

- `Sun262982.Tail.loss_log` · line 6665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.loss_log {w : ℕ} (hw : 0 < w) : ∀ᶠ (t : ℕ) in Filter.atTop, Sun262982.Tail.loss w * Real.log ↑t ≤ ↑t
```

- `Sun262982.Tail.threshold` · line 6676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.threshold {w : ℕ} (hw : 0 < w) (k : ℕ) :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ n ≤ 15 * t ^ 4,
      OMA.S_oeis_a262982.a n ^ (4 * k + 1) ≤ n ^ k →
        ↑(OMA.S_oeis_a262982.a n) ≤ ↑t / (Sun262982.Tail.loss w * Real.log ↑t)
```

- `Sun262982.Tail.surplus` · line 6702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.surplus {w t : ℕ} (hw : 0 < w) (ht : 1 < t) (L : ℕ) :
  32768 * ↑(2 * w) ^ 47 *
        (↑L * (↑t / (Sun262982.Tail.loss w * Real.log ↑t)) + ↑L * ↑t / (Sun262982.Tail.loss w * Real.log ↑t)) *
      Real.log ↑t ≤
    ↑L * ↑t * ↑(2 * w).totient ^ 47
```

- `Sun262982.Tail.cancel` · line 6714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.cancel {N : ℕ} [NeZero N] {t L w K s : ℕ} (ht : 1 < t) (hw : 0 < w) (hL : 0 < L)
  (h :
    Sun262982.Tail.gain K * Real.log ↑t ^ 2 * (↑N * ↑s * (↑L * ↑t / (Sun262982.Tail.loss w * Real.log ↑t)) ^ 2) ≤
      Sun262982.Major.baseMass N t L * Sun262982.Tail.bound) :
  Sun262982.Tail.gain K * ↑s ≤ ↑t ^ 4 * Sun262982.Tail.loss w ^ 2 * Sun262982.Tail.bound
```

- `Sun262982.Tail.scaled_count` · line 6726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Tail.scaled_count (k : ℕ) {K w : ℕ} (hK : 0 < K) (hw : 0 < w) (hwK : ∀ (q : ℕ), 0 < q → q ≤ K → q ∣ w) :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ (S : Finset ℕ),
      (∀ n ∈ S, 2 * t ^ 4 ≤ n ∧ n ≤ 15 * t ^ 4 ∧ OMA.S_oeis_a262982.a n ^ (4 * k + 1) ≤ n ^ k) →
        Sun262982.Tail.gain K * ↑S.card ≤ ↑t ^ 4 * Sun262982.Tail.loss w ^ 2 * Sun262982.Tail.bound
```

- `Sun262982.Factorial.find_A` · line 6759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.find_A (u : ℝ) : ∃ A, 0 < A ∧ u ≤ ↑(harmonic A)
```

- `Sun262982.Factorial.harmonic_sum` · line 6767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.harmonic_sum (A : ℕ) : ∑ i ∈ Finset.Icc 1 A, 1 / ↑i = ↑(harmonic A)
```

- `Sun262982.Factorial.large_primes` · line 6772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.large_primes {A K : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ A < p ∧ p ≤ K) :
  (∑ p ∈ P, 1 / ↑p) * ↑(harmonic A) ≤ 1 + Real.log ↑(K * A)
```

- `Sun262982.Factorial.euler` · line 6804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.euler (m : ℕ) (hm : 0 < m) :
  Real.log (↑m / ↑m.totient) = ∑ p ∈ m.primeFactors, Real.log (↑p / ↑(p - 1))
```

- `Sun262982.Factorial.log_factor_le` · line 6821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.log_factor_le {p : ℕ} (h : Nat.Prime p) : Real.log (↑p / ↑(p - 1)) ≤ 2 * (1 / ↑p)
```

- `Sun262982.Factorial.harmonic_total` · line 6830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.harmonic_total {A K : ℕ} (hK : 2 ≤ K) (hA : 0 < A) (J : ℕ) (hJ : 2 * ↑J ≤ ↑(harmonic A)) :
  2 * ↑J * ∑ p ∈ (2 * K.factorial).primeFactors, 1 / ↑p ≤ 2 * ↑J * ↑(harmonic A) + 1 + Real.log ↑A + Real.log ↑K
```

- `Sun262982.Factorial.ratio_pos` · line 6858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.ratio_pos (K : ℕ) : 0 < Sun262982.Factorial.ratio K
```

- `Sun262982.Factorial.ratio_growth` · line 6863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.ratio_growth (J : ℕ) : ∃ c, 0 < c ∧ ∀ (K : ℕ), 2 ≤ K → Sun262982.Factorial.ratio K ^ J ≤ c * ↑K
```

- `Sun262982.Factorial.choose_K` · line 6882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.choose_K {ε : ℝ} (he : 0 < ε) :
  ∃ K, 2 ≤ K ∧ Sun262982.Tail.loss K.factorial ^ 2 * Sun262982.Tail.bound ≤ ε * Sun262982.Tail.gain K
```

- `Sun262982.Factorial.sparse_in_box` · line 6910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.sparse_in_box (k : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ (S : Finset ℕ),
      (∀ n ∈ S, 2 * t ^ 4 ≤ n ∧ n ≤ 15 * t ^ 4 ∧ OMA.S_oeis_a262982.a n ^ (4 * k + 1) ≤ n ^ k) → ↑S.card ≤ ε * ↑t ^ 4
```

- `Sun262982.Factorial.choose_box` · line 6927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.choose_box {T n : ℕ} (hT : 3 ≤ T) (h : 3 * T ^ 4 ≤ n) : ∃ t, T ≤ t ∧ 3 * t ^ 4 ≤ n ∧ n ≤ 15 * t ^ 4
```

- `Sun262982.Factorial.interval_count` · line 6941 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.interval_count (k : ℕ) {ε : ℝ} (he : 0 < ε) :
  ∃ B, ∀ (n : ℕ), ↑(Sun262982.Factorial.bad k n).card ≤ B + ε * ↑n
```

- `Sun262982.Factorial.growth_density` · line 6972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.growth_density (k : ℕ) :
  Filter.Tendsto (fun n => ↑(Sun262982.Factorial.bad k n).card / ↑n) Filter.atTop (nhds 0)
```

- `Sun262982.Factorial.density_zero` · line 6984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Factorial.density_zero :
  Filter.Tendsto (fun n => ↑{i ∈ Finset.range n | a i ≤ 1}.card / ↑n) Filter.atTop (nhds 0)
```

- `Sun262982.Bilinear.phase_sym` · line 6998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.phase_sym {m : ℕ} [NeZero m] (k : ZMod m) (u v : ℕ) :
  Sun262982.Frequencies.phase k (u * v) = Sun262982.Frequencies.phase (↑u) (↑v * k).val
```

- `Sun262982.Bilinear.small_inj` · line 7003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.small_inj {m : ℕ} [NeZero m] {S : ℕ} {k : ZMod m} (hk : k ≠ 0)
  (hs : ↑S * ‖Sun262982.Frequencies.phase k 1 - 1‖ ≤ 1) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ x + S) (he : ↑x * k = ↑y * k) :
  y ≤ x
```

- `Sun262982.Bilinear.bil_sq` · line 7020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.bil_sq {m : ℕ} [NeZero m] {A B : Finset ℕ} {S : ℕ} (ha : A ⊆ Finset.range m)
  (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x + S) {k : ZMod m} (hk : k ≠ 0) (hs : ↑S * ‖Sun262982.Frequencies.phase k 1 - 1‖ ≤ 1) :
  ‖Sun262982.Bilinear.bil A B k‖ ^ 2 ≤ ↑A.card * ↑m * ↑B.card
```

- `Sun262982.Bilinear.geom_large` · line 7056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.geom_large {m : ℕ} [NeZero m] {S : ℕ} {k : ZMod m}
  (hs : 1 < ↑S * ‖Sun262982.Frequencies.phase k 1 - 1‖) (D : ℕ) : ‖Sun262982.Bilinear.geom D k‖ ≤ 2 * ↑S
```

- `Sun262982.Bilinear.point_bound` · line 7069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.point_bound {m : ℕ} [NeZero m] {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ Finset.range m)
  (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x + S) (h₁ : 16 * m ^ 3 ≤ A.card * B.card * D ^ 2) (h₂ : 16 * S ^ 2 * m ≤ D ^ 3)
  {k : ZMod m} (hk : k ≠ 0) :
  4 * ↑m * ‖Sun262982.Bilinear.bil A B k‖ * ‖Sun262982.Bilinear.geom D k‖ ^ 2 ≤ ↑A.card * ↑B.card * ↑D ^ 3
```

- `Sun262982.Bilinear.expansion` · line 7106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.expansion {m : ℕ} [NeZero m] (A B : Finset ℕ) (D n c : ℕ) (k : ZMod m) :
  Sun262982.Bilinear.component A B D n c k =
    ∑ u ∈ Sun262982.Bilinear.allSix A B D,
      Sun262982.Frequencies.phase k (Sun262982.Bilinear.total c u) * (starRingEnd ℂ) (Sun262982.Frequencies.phase k n)
```

- `Sun262982.Bilinear.ortho_total` · line 7113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.ortho_total {m : ℕ} [NeZero m] (A B : Finset ℕ) (D n c : ℕ) :
  ∑ k, Sun262982.Bilinear.component A B D n c k = ↑m * ↑(Sun262982.Bilinear.hits A B D m n c).card
```

- `Sun262982.Bilinear.count_hits` · line 7122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.count_hits {m : ℕ} [NeZero m] {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ Finset.range m)
  (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x + S) (hd : D ≤ m) (h₁ : 16 * m ^ 3 ≤ A.card * B.card * D ^ 2)
  (h₂ : 16 * S ^ 2 * m ≤ D ^ 3) (n c : ℕ) : A.card * B.card * D ^ 4 ≤ 2 * m * (Sun262982.Bilinear.hits A B D m n c).card
```

- `Sun262982.Bilinear.hit_cost` · line 7170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.hit_cost {m D : ℕ} (hd : D ≤ m) (A B : Finset ℕ) (n c : ℕ) :
  (Sun262982.Bilinear.hits A B D m n c).card ≤ (Sun262982.Bilinear.found A B D m n c).card * D ^ 3
```

- `Sun262982.Bilinear.many_pairs` · line 7187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.many_pairs {m : ℕ} [NeZero m] {A B : Finset ℕ} {S D : ℕ} (ha : A ⊆ Finset.range m)
  (hb : ∀ x ∈ B, ∀ y ∈ B, y ≤ x + S) (hd : D ≤ m) (hp : 0 < D) (h₁ : 16 * m ^ 3 ≤ A.card * B.card * D ^ 2)
  (h₂ : 16 * S ^ 2 * m ≤ D ^ 3) (n c : ℕ) : A.card * B.card * D ≤ 2 * m * (Sun262982.Bilinear.found A B D m n c).card
```

- `Sun262982.Bilinear.found_mem` · line 7196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Bilinear.found_mem {m : ℕ} {A B : Finset ℕ} {u v D n c : ℕ}
  (h : (u, v) ∈ Sun262982.Bilinear.found A B D m n c) : u ∈ A ∧ v ∈ B ∧ ∃ r ≤ 4 * D, c + u * v + r ≡ n [MOD m]
```

- `Sun262982.Short.save` · line 7211 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Short.save {c t i j : ℕ} (ht : 10 ^ 10 ≤ t) (hc : c ≤ 10 ^ 10) (h : i < j) : c * t ^ i ≤ t ^ j
```

- `Sun262982.Short.U_eq` · line 7218 · verified · axioms `propext`

```lean
Sun262982.Short.U_eq {p : ℕ} (h : 0 < p) : Sun262982.Short.U p + p = p ^ 2
```

- `Sun262982.Short.U_le` · line 7221 · verified · axioms `propext`

```lean
Sun262982.Short.U_le (p : ℕ) : Sun262982.Short.U p ≤ p ^ 2
```

- `Sun262982.Short.U_mono` · line 7223 · verified · axioms none

```lean
Sun262982.Short.U_mono : Monotone Sun262982.Short.U
```

- `Sun262982.Short.U_gap` · line 7225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.U_gap {x y w : ℕ} (h : x < y) (hw : w ≤ x) : Sun262982.Short.U x + w ≤ Sun262982.Short.U y
```

- `Sun262982.Short.U_diff` · line 7230 · verified · axioms `Quot.sound`, `propext`

```lean
Sun262982.Short.U_diff {a p t : ℕ} (ha : a ≤ p) (hp : p ≤ 4 * t ^ 78) (hg : p ≤ a + t ^ 62) :
  Sun262982.Short.U p ≤ Sun262982.Short.U a + 8 * t ^ 140
```

- `Sun262982.Short.Block.many` · line 7247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.Block.many {t a : ℕ} {P : Finset ℕ} (self : Sun262982.Short.Block t a P) : t ^ 61 ≤ P.card
```

- `Sun262982.Short.Block.valid` · line 7248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.Block.valid {t a : ℕ} {P : Finset ℕ} (self : Sun262982.Short.Block t a P) (p : ℕ) :
  p ∈ P → t ^ 78 ≤ p ∧ p ≤ 4 * t ^ 78 ∧ a ≤ p ∧ p ≤ a + t ^ 62
```

- `Sun262982.Short.fat_card` · line 7250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.fat_card {t a : ℕ} {P : Finset ℕ} (hp : Sun262982.Short.Block t a P) (ht : 10 ^ 10 ≤ t) :
  (Sun262982.Short.fat t P).card = P.card * t ^ 42
```

- `Sun262982.Short.fat_mem` · line 7265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.fat_mem {t a x : ℕ} {P : Finset ℕ} (hp : Sun262982.Short.Block t a P) (ht : 10 ^ 10 ≤ t)
  (hx : x ∈ Sun262982.Short.fat t P) :
  x ≤ 17 * t ^ 156 ∧ Sun262982.Short.U a ≤ x ∧ x ≤ Sun262982.Short.U a + 9 * t ^ 140
```

- `Sun262982.Short.choose_modulus` · line 7282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.choose_modulus {t n a b : ℕ} (ht : 10 ^ 10 ≤ t) (hl : t ^ 400 ≤ n) (hu : n ≤ 2 * t ^ 400)
  (ha : Sun262982.Short.U a ≤ 17 * t ^ 156) (hb : Sun262982.Short.U b ≤ 17 * t ^ 156) :
  ∃ m,
    t ^ 200 ≤ m ∧
      m ≤ 4 * t ^ 200 ∧
        Sun262982.tri m + Sun262982.Short.U a * Sun262982.Short.U b ≤ n ∧
          n ≤ Sun262982.tri m + Sun262982.Short.U a * Sun262982.Short.U b + m
```

- `Sun262982.Short.loss_product` · line 7303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.loss_product {x y a b L R : ℕ} (ha : a ≤ x) (_hb : b ≤ y) (hx : x ≤ a + R) (hy : y ≤ b + R)
  (hxl : x ≤ L) (hyl : y ≤ L) : x * y ≤ a * b + 2 * L * R
```

- `Sun262982.Short.lower_shift` · line 7310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.lower_shift {t m n B V W s : ℕ} (ht : 10 ^ 10 ≤ t) (hm : t ^ 200 ≤ m) (h₁ : Sun262982.tri m + B ≤ n)
  (h₂ : n ≤ Sun262982.tri m + B + m) (hB : B ≤ V) (hv : V ≤ B + 306 * t ^ 296) (hw : W ≤ V) (hv' : V ≤ W + 34 * t ^ 198)
  (hs : s ≤ 4 * t ^ 198) (he : Sun262982.tri m + t ^ 198 + V + s ≡ n [MOD m]) :
  ∃ z, 0 < z ∧ W + Sun262982.tri z ≤ n ∧ n ≤ W + Sun262982.tri z + 39 * t ^ 198
```

- `Sun262982.Short.ways_mem` · line 7354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.ways_mem {t n : ℕ} {P Q : Finset ℕ} {u : ℕ × ℕ} :
  u ∈ Sun262982.Short.ways t n P Q ↔ (u.1 ∈ P ∧ u.2 ∈ Q) ∧ Sun262982.Short.Good t n u
```

- `Sun262982.Short.thick_hits` · line 7359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.thick_hits {t n m a b : ℕ} {P Q : Finset ℕ} (hp : Sun262982.Short.Block t a P)
  (hq : Sun262982.Short.Block t b Q) (ht : 10 ^ 10 ≤ t) (hm : t ^ 200 ≤ m)
  (h₁ : Sun262982.tri m + Sun262982.Short.U a * Sun262982.Short.U b ≤ n)
  (h₂ : n ≤ Sun262982.tri m + Sun262982.Short.U a * Sun262982.Short.U b + m) :
  (Sun262982.Bilinear.found (Sun262982.Short.fat t P) (Sun262982.Short.fat t Q) (t ^ 198) m n
        (Sun262982.tri m + t ^ 198)).card ≤
    (Sun262982.Short.ways t n P Q).card * (t ^ 42) ^ 2
```

- `Sun262982.Short.fat_many` · line 7391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.fat_many {t a : ℕ} {P : Finset ℕ} (hp : Sun262982.Short.Block t a P) (ht : 10 ^ 10 ≤ t) :
  t ^ 103 ≤ (Sun262982.Short.fat t P).card
```

- `Sun262982.Short.base_small` · line 7396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.base_small {t a : ℕ} {P : Finset ℕ} (hp : Sun262982.Short.Block t a P) (ht : 10 ^ 10 ≤ t) :
  Sun262982.Short.U a ≤ 17 * t ^ 156
```

- `Sun262982.Short.block_estimate` · line 7402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Short.block_estimate {t n a b : ℕ} {P Q : Finset ℕ} (hp : Sun262982.Short.Block t a P)
  (hq : Sun262982.Short.Block t b Q) (ht : 10 ^ 10 ≤ t) (hl : t ^ 400 ≤ n) (hu : n ≤ 2 * t ^ 400) :
  P.card * Q.card ≤ 8 * t ^ 2 * (Sun262982.Short.ways t n P Q).card
```

- `Sun262982.Clusters.band_mem` · line 7445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.band_mem {x p : ℕ} : p ∈ Sun262982.Clusters.band x ↔ x < p ∧ p ≤ 2 * x ∧ Nat.Prime p
```

- `Sun262982.Clusters.weighted_band` · line 7449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.weighted_band (x : ℕ) :
  Chebyshev.theta ↑(2 * x) - Chebyshev.theta ↑x ≤ ↑(Sun262982.Clusters.band x).card * Real.log ↑(2 * x)
```

- `Sun262982.Clusters.many_band` · line 7462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.many_band :
  ∀ᶠ (x : ℕ) in Filter.atTop, ↑x ≤ 2 * ↑(Sun262982.Clusters.band x).card * Real.log ↑(2 * x)
```

- `Sun262982.Clusters.bands_large` · line 7476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.bands_large :
  ∀ᶠ (t : ℕ) in Filter.atTop, ∀ (x : ℕ), t ^ 78 ≤ x → x ≤ 2 * t ^ 78 → 6 * t ^ 77 ≤ (Sun262982.Clusters.band x).card
```

- `Sun262982.Clusters.group_block` · line 7511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.group_block {t x i : ℕ} (ht : 10 ^ 10 ≤ t) (hx : t ^ 78 ≤ x) (hx' : x ≤ 2 * t ^ 78)
  (hi : i ∈ Sun262982.Clusters.dense t (Sun262982.Clusters.band x)) :
  Sun262982.Short.Block t (i * t ^ 62) (Sun262982.Clusters.group t (Sun262982.Clusters.band x) i)
```

- `Sun262982.Clusters.retained` · line 7524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.retained {t x : ℕ} (ht : 10 ^ 10 ≤ t) (hx : x ≤ 2 * t ^ 78)
  (h : 6 * t ^ 77 ≤ (Sun262982.Clusters.band x).card) :
  t ^ 77 ≤
    ∑ i ∈ Sun262982.Clusters.dense t (Sun262982.Clusters.band x),
      (Sun262982.Clusters.group t (Sun262982.Clusters.band x) i).card
```

- `Sun262982.Clusters.sum_pairs` · line 7556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.sum_pairs (t n : ℕ) (P Q : Finset ℕ) :
  ∑ i ∈ Sun262982.Clusters.dense t P,
      ∑ j ∈ Sun262982.Clusters.dense t Q,
        (Sun262982.Short.ways t n (Sun262982.Clusters.group t P i) (Sun262982.Clusters.group t Q j)).card ≤
    (Sun262982.Short.ways t n P Q).card
```

- `Sun262982.Clusters.count_near` · line 7576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.count_near :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ (n : ℕ), t ^ 400 ≤ n → n ≤ 2 * t ^ 400 → t ^ 154 ≤ 8 * t ^ 2 * (Sun262982.Clusters.near t n).card
```

- `Sun262982.Clusters.band_pair` · line 7596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.band_pair {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ Sun262982.Clusters.near t n) :
  Nat.Prime u.1 ∧ Nat.Prime u.2 ∧ u.1 ≤ 2 * t ^ 78 ∧ 2 * t ^ 78 < u.2
```

- `Sun262982.Clusters.semi_inj` · line 7603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.semi_inj (t n : ℕ) : Set.InjOn Sun262982.Clusters.semi ↑(Sun262982.Clusters.near t n)
```

- `Sun262982.Clusters.semi_weight` · line 7617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.semi_weight {t n : ℕ} {u : ℕ × ℕ} (h : u ∈ Sun262982.Clusters.near t n) :
  (Sun262982.Clusters.semi u ^ 2).totient = Sun262982.Short.U u.1 * Sun262982.Short.U u.2
```

- `Sun262982.Clusters.round_four` · line 7626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.round_four {t r : ℕ} (ht : 10 ^ 10 ≤ t) (hr : r ≤ 39 * t ^ 198) : ∃ x e, x ^ 4 + e = r ∧ e < t ^ 149
```

- `Sun262982.Clusters.near_witness` · line 7654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.near_witness {t n : ℕ} (ht : 10 ^ 10 ≤ t) (u : ℕ × ℕ) (hu : u ∈ Sun262982.Clusters.near t n) :
  ∃ x z e, 0 < z ∧ e < t ^ 149 ∧ x ^ 4 + (Sun262982.Clusters.semi u ^ 2).totient + Sun262982.tri z + e = n
```

- `Sun262982.Clusters.improved_gap` · line 7660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.improved_gap :
  ∀ᶠ (t : ℕ) in Filter.atTop,
    ∀ (n : ℕ), t ^ 400 ≤ n → n ≤ 2 * t ^ 400 → ∃ N ≤ n, n < N + t ^ 149 ∧ 2 * t ^ 2 < OMA.S_oeis_a262982.a N
```

- `Sun262982.Clusters.elementary_growth` · line 7689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.elementary_growth (t j : ℕ) : (t + 1) ^ (j + 1) ≤ (t + 1) * t ^ j + j * (t + 1) ^ j
```

- `Sun262982.Clusters.growth` · line 7700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.growth {t j : ℕ} (ht : 2 * j ≤ t) : (t + 1) ^ j ≤ 2 * t ^ j
```

- `Sun262982.Clusters.uniform_gap` · line 7707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Clusters.uniform_gap : ∀ᶠ (n : ℕ) in Filter.atTop, ∃ N ≤ n, (n - N) ^ 400 < n ^ 149 ∧ n < a N ^ 200
```

- `Sun262982.Exact.factor_prod` · line 7733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.factor_prod (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) : ∏ p ∈ s, p ≤ 2 * (∏ p ∈ s, (p - 1)) ^ 2
```

- `Sun262982.Exact.totient_bound` · line 7749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.totient_bound {y : ℕ} (hy : 0 < y) : y ≤ 2 * y.totient ^ 2
```

- `Sun262982.Exact.bounds` · line 7763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.bounds {n x y z : ℕ} (hn : n ≤ 90285) (h : (x, y, z) ∈ Sun262982.reps n) : x < 18 ∧ y ≤ 3000 ∧ z ≤ 512
```

- `Sun262982.Exact.tris_complete` · line 7780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.tris_complete {i k z : ℕ} (hi : i ≤ z) (hu : z < i + 2 ^ k) :
  (Sun262982.Certificate.tris i k).testBit (Sun262982.tri z - Sun262982.tri i) = true
```

- `Sun262982.Exact.tBits_hit` · line 7804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.tBits_hit {z : ℕ} (hz : 0 < z) (hu : z ≤ 512) : Sun262982.Exact.tBits.testBit (Sun262982.tri z) = true
```

- `Sun262982.Exact.xBits_hit` · line 7811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.xBits_hit {x z : ℕ} (hx : x < 18) (hz : 0 < z) (hu : z ≤ 512) :
  Sun262982.Exact.xBits.testBit (x ^ 4 + Sun262982.tri z) = true
```

- `Sun262982.Exact.onlyCheck` · line 7837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.onlyCheck : (Sun262982.Exact.excRows.all fun v => Sun262982.Exact.uniqueXY v.1 v.2.1.1 v.2.1.2.1) = true
```

- `Sun262982.Exact.rowsCheck` · line 7840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.rowsCheck : Sun262982.Certificate.exceptional = (List.map Prod.fst Sun262982.Exact.excRows).toFinset
```

- `Sun262982.Exact.sameXY` · line 7843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.sameXY {n x y r s z : ℕ} (hn : n ≤ 90285) (hu : Sun262982.Exact.uniqueXY n x y = true)
  (h : (r, s, z) ∈ Sun262982.reps n) : r = x ∧ s = y
```

- `Sun262982.Exact.listed_singleton` · line 7864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exact.listed_singleton {n : ℕ} (hn : n ∈ Sun262982.Certificate.exceptional) : a n = 1
```

- `Sun262982.unique_in_range` · line 7892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.unique_in_range {n : ℕ} (hn : 1 < n) (hu : n ≤ 18000000) : a n = 1 ↔ n ∈ Sun262982.Certificate.exceptional
```

- `Sun262982.Exclusion.avoid` · line 7898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.avoid {n x y z : ℕ} (hn : n ≡ 8 [MOD 25]) (h : (x, y, z) ∈ Sun262982.reps n) : ¬25 ∣ (y ^ 2).totient
```

- `Sun262982.Exclusion.avoid_prod` · line 7915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.avoid_prod {y j : ℕ} (h : ¬25 ∣ (y ^ 2).totient) : (∏ p ∈ Sun262982.Exclusion.goodP j, p).Coprime y
```

- `Sun262982.Exclusion.band_term` · line 7928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.band_term :
  ∀ᶠ (j : ℕ) in Filter.atTop, 1 / ↑j ≤ 40 * ↑(Sun262982.Exclusion.goodP j).card * (1 / 2) ^ j
```

- `Sun262982.Exclusion.tail_cost` · line 7943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.tail_cost {p J : ℕ} (hp : 0 < p) :
  (∑ j ∈ Finset.Icc 1 J, if p ∈ Sun262982.Exclusion.goodP j then (1 / 2) ^ j else 0) ≤ 2 / ↑p
```

- `Sun262982.Exclusion.upper_cost` · line 7963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.upper_cost (J : ℕ) :
  ∑ j ∈ Finset.Icc 1 J, ↑(Sun262982.Exclusion.goodP j).card * (1 / 2) ^ j ≤
    2 * ∑ p ∈ Sun262982.Exclusion.goodP J, 1 / ↑p
```

- `Sun262982.Exclusion.inverse_large` · line 7982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.inverse_large (X : ℝ) : ∃ J, X ≤ ∑ p ∈ Sun262982.Exclusion.goodP J, 1 / ↑p
```

- `Sun262982.Exclusion.ratio_lower` · line 8006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.ratio_lower (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
  (∑ p ∈ P, 1 / ↑p) * ↑(∏ p ∈ P, p).totient ≤ ↑(∏ p ∈ P, p)
```

- `Sun262982.Exclusion.sparse_input` · line 8037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.sparse_input (X : ℝ) :
  ∃ d, 0 < d ∧ X * ↑d.totient ≤ ↑d ∧ ∀ (y : ℕ), ¬25 ∣ (y ^ 2).totient → d.Coprime y
```

- `Sun262982.Exclusion.blocks_coprime` · line 8044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.blocks_coprime (d k : ℕ) : {x ∈ Finset.range (k * d) | d.Coprime x}.card = k * d.totient
```

- `Sun262982.Exclusion.zero_input` · line 8057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Exclusion.zero_input :
  Filter.Tendsto (fun Y => ↑(Sun262982.Exclusion.admissible Y).card / ↑Y) Filter.atTop (nhds 0)
```

- `Sun262982.Escape.inert` · line 8087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Escape.inert {p a b : ℕ} (hp : Nat.Prime p) (hr : p % 8 = 5) (h : p ∣ a ^ 2 + 2 * b ^ 2) :
  p ^ 2 ∣ a ^ 2 + 2 * b ^ 2
```

- `Sun262982.Escape.exclude` · line 8105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Escape.exclude {p w n : ℕ} (hp : Nat.Prime p) (hl : 5 < p) (hr : p % 8 = 5)
  (hn : n ≡ w + (5 * p - 1) / 8 [MOD p ^ 2]) (x z : ℕ) : n ≠ w + x ^ 4 + Sun262982.tri z
```

- `Sun262982.Escape.avoid_finite` · line 8120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Escape.avoid_finite (W : Finset ℕ) :
  ∃ m r, 0 < m ∧ ∀ (n : ℕ), n ≡ r [MOD m] → ∀ w ∈ W, ∀ (x z : ℕ), n ≠ w + x ^ 4 + Sun262982.tri z
```

- `Sun262982.Escape.unbounded_input` · line 8137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Escape.unbounded_input (Y H B : ℕ) :
  ∃ n, B + H < n ∧ ∀ i ≤ H, ∀ (x y z : ℕ), (x, y, z) ∈ Sun262982.reps (n - i) → Y < y
```

- `Sun262982.Escape.runs` · line 8155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Escape.runs (k m r H B : ℕ) (hm : 0 < m) :
  ∃ n, B + H < n ∧ n ≡ r [MOD m] ∧ ∀ i ≤ H, (n - i) ^ k < OMA.S_oeis_a262982.a (n - i) ^ (4 * k + 1)
```

- `Sun262982.Escape.large_runs` · line 8189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun262982.Escape.large_runs (k Y H B : ℕ) :
  ∃ n,
    B + H < n ∧
      ∀ i ≤ H,
        (n - i) ^ k < OMA.S_oeis_a262982.a (n - i) ^ (4 * k + 1) ∧
          ∀ (x y z : ℕ), (x, y, z) ∈ Sun262982.reps (n - i) → Y < y
```

### [`sh.lean`](lean/sh.lean)

**verified.**

No named theorems or lemmas found.
