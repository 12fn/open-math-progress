# oeis-a282161

[Left to Solve](https://lefttosolve.com/p/oeis-a282161) · [OEIS A282161](https://oeis.org/A282161)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T14:18:29Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Lean files.** None published for this attempt.

### Attempt 2

- Date in UTC · 2026-12-15T09:35:50Z
- Time spent · 0 min
- Outcome · released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-15T09:35:50Z · released · 0m

**Lean files.** None published for this attempt.

### Attempt 3

- Date in UTC · 2026-12-15T11:43:46Z
- Time spent · 119 min
- Outcome · released (gap)

**Approach.** Descend by 16, apply the three-square theorem, verify the initial interval, and descend by fourth powers. Factor the hypotenuse equation and count solutions of u² + 5w² = 5n − 5t⁴ − D² using a signed divisor sum. Sieve out small inert primes and check small inert seed multiples by explicit certificates.

**Where it broke.** A282161.Pack.remaining requires hfree and hseed. For each fourth-power-free n ≥ 8388608 with n ≡ 7 mod 8 or n ≡ 28 mod 32, prove 1 < a n, for instance by finding M with A282161.Sum.enough n M. For each hard seed m and prime p > 1024 with Jacobi symbol (−5|p) = −1 and Hard (p^4*m), prove 1 < a (p^4*m). A282161.Sum.abundant gives many candidate pairs but A282161.Sum.profile still allows two distinct large inert divisors of odd exponent per pair, varying with the pair.

**Salvage.** `ThreeSquares.round_ex`, `ThreeSquares.red`, `ThreeSquares.of_sqrt`, `ThreeSquares.sqrt_of_jac`, `ThreeSquares.jacE`, `ThreeSquares.jacO`, `ThreeSquares.cop4`, `ThreeSquares.caseE`, `ThreeSquares.caseO`, `ThreeSquares.three_squares`, `A282161.finite_reps`, `A282161.square8`, `A282161.even_of_eight`, `A282161.even_of_four`, `A282161.cancel_sq16`, `A282161.scale_mem`, `A282161.scale_surj`, `A282161.count_scale`, `A282161.no_three`, `A282161.first_pos`, `A282161.pair_iff`, `A282161.norm_iff`, `A282161.encode_mem`, `A282161.encode_inj`, `A282161.encode_surj`, `A282161.count_codes`, `A282161.Obstruction.inert`, `A282161.Obstruction.inert_dvd`, `A282161.Obstruction.omit_shift`, `A282161.Obstruction.avoid`, `A282161.Obstruction.large_gap`, `A282161.Obstruction.shift_bound`, `A282161.Obstruction.no_bounded_first`, `A282161.ternary`, `A282161.unique_rep`, `A282161.pos_last`, `A282161.unique_shape`, `A282161.unique_coord`, `A282161.odd_factor`, `A282161.vector`, `A282161.reflect`, `A282161.unique_small`, `A282161.easy`, `A282161.seed_pos`, `A282161.seed_goal`, `A282161.scale_goal`, `A282161.easy_goal`, `A282161.finite_codes`, `A282161.equivalence`, `A282161.binary_reduce`, `A282161.residue5`, `A282161.root_norm`, `A282161.norm_of_root`, `A282161.two_norms`, `A282161.choose_sign`, `A282161.two_of_norm`, `A282161.odd_pow`, `A282161.sufficient`, `A282161.symbol_one`, `A282161.prime_root`, `A282161.squarefree_root`, `A282161.root_of_avoid`, `A282161.small_inert`, `A282161.inert_large`, `A282161.no_inert_root`, `A282161.prime_progression`, `A282161.shifts9`, `A282161.pair_scale`, `A282161.inert90`, `A282161.multiplier`, `A282161.local_shift`, `A282161.arrange`, `A282161.k_symbol`, `A282161.arbitrarily_large`, `A282161.Check.combine_sound`, `A282161.Check.sqBit`, `A282161.Check.point_sound`, `A282161.Check.line_sound`, `A282161.Check.cover_sound`, `A282161.Check.need_bit`, `A282161.Check.exempt_mem`, `A282161.Check.verified_sound`, `A282161.Check.checked`, `A282161.Check.interval`, `A282161.Check.wBits_sound`, `A282161.Check.cached_eq`, `A282161.Check.unit_sound`, `A282161.Check.addOne_eq`, `A282161.Check.pat_sound`, `A282161.Check.findPat_eq`, `A282161.Check.lane_point`, `A282161.Check.lane_sound`, `A282161.Check.lane_cover_sound`, `A282161.Check.extract_bit`, `A282161.Check.lane_interval`, `A282161.Check.lane7`, `A282161.Check.lane15`, `A282161.Check.lane23`, `A282161.Check.lane28`, `A282161.Check.lane31`, `A282161.Check.big_interval`, `A282161.available`, `A282161.obstruction`, `A282161.many_goal`, `A282161.below`, `A282161.not_seed`, `A282161.tail_iff`, `A282161.two_bad_primes`, `A282161.must_be_blocked`, `A282161.reduce_to_blocked`, `A282161.root_test`, `A282161.not_blocked`, `A282161.pos_norm`, `A282161.wide_norm`, `A282161.even_sum_norm`, `A282161.parity`, `A282161.product_norm`, `A282161.pass_code`, `A282161.pass_two`, `A282161.reduce_to_two`, `A282161.exp_vanish`, `A282161.Few.nonzero`, `A282161.Few.mul`, `A282161.few_eval`, `A282161.roots_indicator`, `A282161.few_indicator`, `A282161.finite_sieve`, `A282161.bounded_shifts`, `A282161.test_avoid`, `A282161.new_pair`, `A282161.threshold_mono`, `A282161.many_obstructions`, `A282161.round_down`, `A282161.round_up`, `A282161.residues`, `A282161.residue_step`, `A282161.pair_of_one`, `A282161.first_round`, `A282161.second_round`, `A282161.round_bound`, `A282161.last_round`, `A282161.nearby`, `A282161.Box.pack_bound`, `A282161.Box.unpack`, `A282161.Box.primitive`, `A282161.Box.equal_direction`, `A282161.Box.one_side`, `A282161.Box.both_sides`, `A282161.Box.dvd_three`, `A282161.Box.dvd_four`, `A282161.Box.dvd_five`, `A282161.Box.block_gap`, `A282161.Box.pick`, `A282161.Box.block_count`, `A282161.Box.roots_count`, `A282161.Box.one_interval`, `A282161.Box.large_divisors`, `A282161.Box.total_divisors`, `A282161.Box.reconstruct`, `A282161.Box.line_eq`, `A282161.Box.recover`, `A282161.Box.equation`, `A282161.Box.allowed`, `A282161.Box.diag`, `A282161.Box.limits`, `A282161.Box.gcd_bound`, `A282161.Box.fixed`, `A282161.Box.per_second`, `A282161.Box.per_divisor`, `A282161.Box.energy`, `A282161.Box.cs`, `A282161.Box.mass`, `A282161.Box.many_count`, `A282161.Box.grid_card`, `A282161.Box.grid_mem`, `A282161.Box.grid_bounds`, `A282161.Box.grid_energy`, `A282161.Box.grid_many`, `A282161.Box.grid_fiber`, `A282161.Box.successful`, `A282161.Box.density`, `A282161.fourth_mono`, `A282161.hard_fourth`, `A282161.hard_not_sixteen`, `A282161.reduce_fourth`, `A282161.Rotate.norm_prime`, `A282161.Rotate.rotor`, `A282161.Rotate.twice`, `A282161.Rotate.wide_rotor`, `A282161.Rotate.wide_bound`, `A282161.Rotate.rotate`, `A282161.Rotate.lift_pair`, `A282161.Rotate.distinct`, `A282161.Rotate.wide_seed`, `A282161.Rotate.code191`, `A282161.Rotate.special191`, `A282161.Rotate.explicit_two`, `A282161.Rotate.seed23_109`, `A282161.Rotate.seed28_67`, `A282161.Rotate.seed79_389`, `A282161.Rotate.seed119_541`, `A282161.Rotate.seed191_67`, `A282161.Rotate.seed223_1109`, `A282161.Rotate.seed263_829`, `A282161.Rotate.seed463_2309`, `A282161.Rotate.seed703_29`, `A282161.Rotate.seed860_487`, `A282161.Rotate.seed1052_607`, `A282161.Rotate.seed703_11`, `A282161.Rotate.split_seed`, `A282161.critical_iff`, `A282161.positive_iff`, `A282161.Brun.powers`, `A282161.Brun.prime_product`, `A282161.Brun.log_band`, `A282161.Brun.Rule.nonneg`, `A282161.Brun.Rule.half`, `A282161.Brun.Rule.weight_pos`, `A282161.Brun.Rule.weight_le`, `A282161.Brun.Rule.one_le`, `A282161.Brun.Rule.bound`, `A282161.Brun.Rule.base`, `A282161.Brun.Rule.sift_add`, `A282161.Brun.Rule.recurrence`, `A282161.Brun.Rule.expand`, `A282161.Brun.Rule.weight_union`, `A282161.Brun.Rule.start_layer`, `A282161.Brun.Rule.layer`, `A282161.Brun.ge_two`, `A282161.Brun.small_error`, `A282161.Brun.lower`, `A282161.Brun.Rule.accurate`, `A282161.Brun.Rule.survive`, `A282161.Brun.height_bound`, `A282161.Brun.qualify`, `A282161.Brun.banned_count`, `A282161.Brun.avoid`, `A282161.Brun.tight`, `A282161.Brun.preliminary`, `A282161.Brun.rough_test`, `A282161.Brun.length_limit`, `A282161.Brun.rough_obstruction`, `A282161.Brun.reduce_rough`, `A282161.Brun.Rule.prod_lower`, `A282161.Brun.Rule.lower_sieve`, `A282161.Brun.Rule.tail_count`, `A282161.Brun.Rule.tail_loss`, `A282161.Brun.Rule.polynomial`, `A282161.Brun.avoid_list`, `A282161.Brun.avoid_test`, `A282161.Brun.increased`, `A282161.Brun.candidate_count`, `A282161.Sum.chi_mul`, `A282161.Sum.chi_one`, `A282161.Sum.chi_pow`, `A282161.Sum.r_mul`, `A282161.Sum.r_one`, `A282161.Sum.r_prime`, `A282161.Sum.prime_step`, `A282161.Sum.mem_labels`, `A282161.Sum.mark_divisor`, `A282161.Sum.join`, `A282161.Sum.labels_mul`, `A282161.Sum.avoid_two`, `A282161.Sum.lift_one`, `A282161.Sum.roots_two`, `A282161.Sum.nonnegative`, `A282161.Sum.extra`, `A282161.Sum.pstep`, `A282161.Sum.prime_total`, `A282161.Sum.label_count`, `A282161.Sum.short`, `A282161.Sum.vector`, `A282161.Sum.mark_vector`, `A282161.Sum.scale_dvd`, `A282161.Sum.tag_unique`, `A282161.Sum.mem_norms`, `A282161.Sum.norm_lower`, `A282161.Sum.part`, `A282161.Sum.complementary`, `A282161.Sum.halve`, `A282161.Sum.kept_usable`, `A282161.Sum.line_bound`, `A282161.Sum.estimate`, `A282161.Sum.chi_mod`, `A282161.Sum.row_sum`, `A282161.Sum.rearrange`, `A282161.Sum.lower`, `A282161.Sum.reduce_balance`, `A282161.Brun.translated_count`, `A282161.Brun.quantitative`, `A282161.Brun.many_avoid`, `A282161.Sum.wide`, `A282161.Sum.line_kept`, `A282161.Sum.two_lines`, `A282161.Sum.size_ok`, `A282161.Sum.select_band`, `A282161.Sum.abundant`, `A282161.Sum.small_sign`, `A282161.Sum.cut`, `A282161.Sum.early_unit`, `A282161.Sum.initial_units`, `A282161.Sum.initial_lower`, `A282161.Sum.signed_bound`, `A282161.Sum.scale_exists`, `A282161.Sum.cancellation`, `A282161.Sum.reduce_cancellation`, `A282161.Sum.prime_cases`, `A282161.Sum.bad_extend`, `A282161.Sum.single_mul`, `A282161.Sum.classify`, `A282161.Sum.bad_blocked`, `A282161.Sum.row_data`, `A282161.Sum.unblocked`, `A282161.Sum.viable_bound`, `A282161.Sum.unique_shape`, `A282161.Sum.profile`, `A282161.Sum.code_first`, `A282161.Sum.seed_code`, `A282161.Sum.extra_blocked`, `A282161.Sum.two_viable`, `A282161.Sum.reduce_arithmetic`, `A282161.Pack.sound`, `A282161.Pack.batch_ok`, `A282161.Pack.cert23`, `A282161.Pack.cert28`, `A282161.Pack.cert79`, `A282161.Pack.cert119`, `A282161.Pack.cert191`, `A282161.Pack.cert223`, `A282161.Pack.cert263`, `A282161.Pack.cert463`, `A282161.Pack.cert703`, `A282161.Pack.cert860`, `A282161.Pack.cert1052`, `A282161.Pack.bounded`, `A282161.Pack.remaining`

**Closeness (self-estimate).** 22/100

**Recorded Lean result.** unsolved goals
case hfree
⊢ ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M

case hseed
⊢ ∀ m ∈ A282161.seeds,
    A282161.Hard m → ∀ (p : ℕ), A282161.Inert p → 1024 < p → A282161.Hard (p ^ 4 * m) → 1 < S_oeis_a282161.a (p ^ 4 * m)

**Dead-end summary.**

DEAD END: The sieve leaves two possible large inert prime factors in the squarefree part of each remaining norm. I could not rule out this obstruction for all the candidates at the same index.

For a positive index, first use a(16n) = a(n). The three-square argument handles the reduced indices outside n ≡ 7 (mod 8) and n ≡ 28 (mod 32). Call these two classes hard. The theorem A282161.below covers every positive n < 8388608. By A282161.critical_iff and A282161.Pack.bounded, it suffices to prove a(n) ≥ 2 for hard n ≥ 8388608 in the following families.

* The index n is fourth-power-free.
* The index n equals m p⁴ for a hard seed m and a prime p > 1024 with Jacobi symbol (−5|p) = −1.

Put x = t², d = y − 2z, D = |d| and u = 2y + z. Factoring the difference of squares gives AB = 144t⁴ and B − A = 10D. The remaining equation is u² + 5w² = K where K = 5n − 5t⁴ − D². For u ≥ 2D a choice of sign of d modulo 5 recovers nonnegative y and z.

A282161.Sum.profile shows why a lower bound for the number of candidates alone is insufficient. Write Z = ⌊n^(1/16500)⌋. There are at least max(2,Z^2020) screened pairs (t,D). If a(n) ≤ 1 then, with at most one exception, the odd part of each K has two distinct inert primes greater than Z in its squarefree part. The exceptional odd part must be a split prime times a square. The primes can vary with (t,D). Avoiding any fixed set of small primes gives no bound on how many pairs these larger primes obstruct.

In the signed divisor sum, one sufficient inequality is remainder > 1 − initial, in A282161.Sum.reduce_cancellation. Simply claiming remainder ≥ 0 fails numerically at n = 8388623, where initial = 56 and remainder = −33. This leaves a positive total of 23. A282161.Obstruction.no_bounded_first also rules out using a fixed finite list of first coordinates. No counterexample to the conjecture was found.

**Logged details.**

- 2026-12-15T11:43:46Z · released · 119m

**Lean files.** [`2026-12-15-03-AP.lean`](lean/2026-12-15-03-AP.lean), [`2026-12-15-03-API2.lean`](lean/unverified/2026-12-15-03-API2.lean), [`2026-12-15-03-APICard.lean`](lean/unverified/2026-12-15-03-APICard.lean), [`2026-12-15-03-APID.lean`](lean/unverified/2026-12-15-03-APID.lean), [`2026-12-15-03-APID2.lean`](lean/unverified/2026-12-15-03-APID2.lean), [`2026-12-15-03-APIDiv.lean`](lean/unverified/2026-12-15-03-APIDiv.lean), [`2026-12-15-03-APIF.lean`](lean/unverified/2026-12-15-03-APIF.lean), [`2026-12-15-03-APILeast.lean`](lean/unverified/2026-12-15-03-APILeast.lean), [`2026-12-15-03-APIS.lean`](lean/unverified/2026-12-15-03-APIS.lean), [`2026-12-15-03-APISieve.lean`](lean/unverified/2026-12-15-03-APISieve.lean), [`2026-12-15-03-APIroot.lean`](lean/unverified/2026-12-15-03-APIroot.lean), [`2026-12-15-03-AllAudit.lean`](lean/2026-12-15-03-AllAudit.lean), [`2026-12-15-03-Api.lean`](lean/unverified/2026-12-15-03-Api.lean), [`2026-12-15-03-Avoid.lean`](lean/2026-12-15-03-Avoid.lean), [`2026-12-15-03-Axis.lean`](lean/2026-12-15-03-Axis.lean), [`2026-12-15-03-Balance.lean`](lean/2026-12-15-03-Balance.lean), [`2026-12-15-03-Band.lean`](lean/2026-12-15-03-Band.lean), [`2026-12-15-03-Base.lean`](lean/2026-12-15-03-Base.lean), [`2026-12-15-03-Beyond.lean`](lean/2026-12-15-03-Beyond.lean), [`2026-12-15-03-Big.lean`](lean/2026-12-15-03-Big.lean), [`2026-12-15-03-Brun.lean`](lean/2026-12-15-03-Brun.lean), [`2026-12-15-03-Cert.lean`](lean/2026-12-15-03-Cert.lean), [`2026-12-15-03-Cert12.lean`](lean/2026-12-15-03-Cert12.lean), [`2026-12-15-03-Character.lean`](lean/2026-12-15-03-Character.lean), [`2026-12-15-03-Choice.lean`](lean/2026-12-15-03-Choice.lean), [`2026-12-15-03-Collide.lean`](lean/2026-12-15-03-Collide.lean), [`2026-12-15-03-Core.lean`](lean/2026-12-15-03-Core.lean), [`2026-12-15-03-CountNorm.lean`](lean/2026-12-15-03-CountNorm.lean), [`2026-12-15-03-Criterion.lean`](lean/2026-12-15-03-Criterion.lean), [`2026-12-15-03-Density.lean`](lean/2026-12-15-03-Density.lean), [`2026-12-15-03-Direction.lean`](lean/2026-12-15-03-Direction.lean), [`2026-12-15-03-Energy.lean`](lean/2026-12-15-03-Energy.lean), [`2026-12-15-03-Exponential.lean`](lean/2026-12-15-03-Exponential.lean), [`2026-12-15-03-Force.lean`](lean/2026-12-15-03-Force.lean), [`2026-12-15-03-Grid.lean`](lean/2026-12-15-03-Grid.lean), [`2026-12-15-03-Heavy.lean`](lean/2026-12-15-03-Heavy.lean), [`2026-12-15-03-Jacob.lean`](lean/2026-12-15-03-Jacob.lean), [`2026-12-15-03-L7.lean`](lean/2026-12-15-03-L7.lean), [`2026-12-15-03-Labels.lean`](lean/2026-12-15-03-Labels.lean), [`2026-12-15-03-Lane.lean`](lean/2026-12-15-03-Lane.lean), [`2026-12-15-03-Large.lean`](lean/2026-12-15-03-Large.lean), [`2026-12-15-03-Layer.lean`](lean/2026-12-15-03-Layer.lean), [`2026-12-15-03-Least.lean`](lean/2026-12-15-03-Least.lean), [`2026-12-15-03-Lifts.lean`](lean/2026-12-15-03-Lifts.lean), [`2026-12-15-03-Lines.lean`](lean/2026-12-15-03-Lines.lean), [`2026-12-15-03-Mask.lean`](lean/2026-12-15-03-Mask.lean), [`2026-12-15-03-Norm.lean`](lean/2026-12-15-03-Norm.lean), [`2026-12-15-03-Numerous.lean`](lean/2026-12-15-03-Numerous.lean), [`2026-12-15-03-Obstruct.lean`](lean/2026-12-15-03-Obstruct.lean), [`2026-12-15-03-Pack.lean`](lean/2026-12-15-03-Pack.lean), [`2026-12-15-03-Packed.lean`](lean/2026-12-15-03-Packed.lean), [`2026-12-15-03-Product.lean`](lean/2026-12-15-03-Product.lean), [`2026-12-15-03-Profile.lean`](lean/2026-12-15-03-Profile.lean), [`2026-12-15-03-Quartic.lean`](lean/2026-12-15-03-Quartic.lean), [`2026-12-15-03-Reduction.lean`](lean/2026-12-15-03-Reduction.lean), [`2026-12-15-03-ReductionVector.lean`](lean/2026-12-15-03-ReductionVector.lean), [`2026-12-15-03-Remove.lean`](lean/2026-12-15-03-Remove.lean), [`2026-12-15-03-Rest.lean`](lean/2026-12-15-03-Rest.lean), [`2026-12-15-03-Rotor.lean`](lean/2026-12-15-03-Rotor.lean), [`2026-12-15-03-Rough.lean`](lean/2026-12-15-03-Rough.lean), [`2026-12-15-03-Rounding.lean`](lean/2026-12-15-03-Rounding.lean), [`2026-12-15-03-SeedRotate.lean`](lean/2026-12-15-03-SeedRotate.lean), [`2026-12-15-03-ShortSum.lean`](lean/2026-12-15-03-ShortSum.lean), [`2026-12-15-03-Sieve.lean`](lean/2026-12-15-03-Sieve.lean), [`2026-12-15-03-Sift.lean`](lean/2026-12-15-03-Sift.lean), [`2026-12-15-03-SmallR.lean`](lean/2026-12-15-03-SmallR.lean), [`2026-12-15-03-Special.lean`](lean/2026-12-15-03-Special.lean), [`2026-12-15-03-SumG.lean`](lean/2026-12-15-03-SumG.lean), [`2026-12-15-03-Totals.lean`](lean/2026-12-15-03-Totals.lean), [`2026-12-15-03-Weight.lean`](lean/2026-12-15-03-Weight.lean), [`2026-12-15-03-Width.lean`](lean/2026-12-15-03-Width.lean), [`2026-12-15-03-bench.lean`](lean/2026-12-15-03-bench.lean), [`2026-12-15-03-cap.lean`](lean/2026-12-15-03-cap.lean), [`2026-12-15-03-checks.lean`](lean/unverified/2026-12-15-03-checks.lean), [`2026-12-15-03-crt.lean`](lean/2026-12-15-03-crt.lean), [`2026-12-15-03-draft.lean`](lean/unverified/2026-12-15-03-draft.lean), [`2026-12-15-03-expanded.lean`](lean/unverified/2026-12-15-03-expanded.lean), [`2026-12-15-03-Salvage.lean`](lean/2026-12-15-03-Salvage.lean), [`2026-12-15-03-scale.lean`](lean/2026-12-15-03-scale.lean), [`2026-12-15-03-sf.lean`](lean/unverified/2026-12-15-03-sf.lean), [`2026-12-15-03-sfc.lean`](lean/2026-12-15-03-sfc.lean), [`2026-12-15-03-three.lean`](lean/2026-12-15-03-three.lean)

## Lemma index

### [`2026-12-15-03-AP.lean`](lean/2026-12-15-03-AP.lean)

**verified (not standalone, imports `Sieve.lean`).**

- `A282161.shifts9` · line 9 · verified · axioms `propext`

```lean
A282161.shifts9 (r : ℕ) :
  ∃ t D, A282161.Admissible t D ∧ A282161.Root (5 * t ^ 4 + D ^ 2) ∧ (5 * t ^ 4 + D ^ 2) % 9 = 5 * r % 9
```

- `A282161.pair_scale` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_scale {t D : ℕ} (h : A282161.Admissible t D) {c : ℕ} (hc : c ≡ 1 [MOD 90]) :
  A282161.Admissible (t * c) (D * c ^ 2)
```

- `A282161.inert90` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.inert90 {p : ℕ} (hp : A282161.Inert p) : ¬p ∣ 90
```

- `A282161.multiplier` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.multiplier (M r : ℕ) (hM : 0 < M) : ∃ c, c ≡ 1 [MOD 90] ∧ ∀ (p : ℕ), A282161.Inert p → p ∣ M → (p ∣ c ↔ ¬p ∣ r)
```

- `A282161.local_shift` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.local_shift (M r : ℕ) (hM : 0 < M) :
  ∃ t D,
    A282161.Admissible t D ∧
      (5 * t ^ 4 + D ^ 2) % 9 = 5 * r % 9 ∧ ∀ (p : ℕ), A282161.Inert p → p ∣ M → (p ∣ 5 * t ^ 4 + D ^ 2 ↔ ¬p ∣ r)
```

- `A282161.arrange` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.arrange (M r : ℕ) (hM : 0 < M) (hr : A282161.Hard r) :
  ∃ t D n k,
    A282161.Admissible t D ∧
      A282161.Hard n ∧
        n ≡ r [MOD M] ∧
          5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n ∧ 3 * D ^ 2 ≤ k ∧ 0 < k ∧ ∀ (p : ℕ), A282161.Inert p → p ∣ 160 * M → ¬p ∣ k
```

- `A282161.k_symbol` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.k_symbol {n t D k : ℕ} (hn : A282161.Hard n) (hp : A282161.Admissible t D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) : jacobiSym (-5) k = 1
```

- `A282161.arbitrarily_large` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.arbitrarily_large (M r N : ℕ) (hM : 0 < M) (hr : A282161.Hard r) :
  ∃ n > N, n ≡ r [MOD M] ∧ A282161.Hard n ∧ 1 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-API2.lean`](lean/unverified/2026-12-15-03-API2.lean)

**unverified — fails.**

First error

> Unknown identifier `card_eq_five`

No named theorems or lemmas found.

### [`2026-12-15-03-APICard.lean`](lean/unverified/2026-12-15-03-APICard.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.sum_Icc_eq_sub`

No named theorems or lemmas found.

### [`2026-12-15-03-APID.lean`](lean/unverified/2026-12-15-03-APID.lean)

**unverified — fails.**

First error

> Unknown identifier `card_le_mul_card_of_maps_to`

No named theorems or lemmas found.

### [`2026-12-15-03-APID2.lean`](lean/unverified/2026-12-15-03-APID2.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Coprime.mul_dvd_mul_iff_left`

No named theorems or lemmas found.

### [`2026-12-15-03-APIDiv.lean`](lean/unverified/2026-12-15-03-APIDiv.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.sum_divisors_mul`

No named theorems or lemmas found.

### [`2026-12-15-03-APIF.lean`](lean/unverified/2026-12-15-03-APIF.lean)

**unverified — fails.**

First error

> Unknown constant `Set.ncard_le_ncard_of_surjOn`

No named theorems or lemmas found.

### [`2026-12-15-03-APILeast.lean`](lean/unverified/2026-12-15-03-APILeast.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.primeFactorsList_prod`

No named theorems or lemmas found.

### [`2026-12-15-03-APIS.lean`](lean/unverified/2026-12-15-03-APIS.lean)

**unverified — fails.**

First error

> Unknown identifier `sum_Ico_eq_zero_of_le`

No named theorems or lemmas found.

### [`2026-12-15-03-APISieve.lean`](lean/unverified/2026-12-15-03-APISieve.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.pow_dvd_factorial`

No named theorems or lemmas found.

### [`2026-12-15-03-APIroot.lean`](lean/unverified/2026-12-15-03-APIroot.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.Coprime.exists_mul_modEq_one`

No named theorems or lemmas found.

### [`2026-12-15-03-AllAudit.lean`](lean/2026-12-15-03-AllAudit.lean)

**verified (not standalone, imports `Packed.lean`).**

No named theorems or lemmas found.

### [`2026-12-15-03-Api.lean`](lean/unverified/2026-12-15-03-Api.lean)

**unverified (not standalone, imports `Norm.lean`) — fails.**

First error

> Unknown constant `ZMod.sq_eq_one_iff`

No named theorems or lemmas found.

### [`2026-12-15-03-Avoid.lean`](lean/2026-12-15-03-Avoid.lean)

**verified (not standalone, imports `Brun.lean`).**

- `A282161.Brun.height_bound` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.height_bound {z : ℕ} (hz : 2 ≤ z) : ∃ i, z ≤ A282161.Brun.height i ∧ A282161.Brun.height i ≤ z ^ 2
```

- `A282161.Brun.qualify` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.qualify {p : ℕ} (hp : A282161.Inert p) : A282161.Brun.valid p
```

- `A282161.Brun.banned_count` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.banned_count {p m : ℕ} (hp : A282161.Inert p) (hm : A282161.Root m) (n : ℕ) :
  (A282161.Brun.banned m n p).card ≤ 4
```

- `A282161.Brun.avoid` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.avoid {m z : ℕ} (hz : 2 ≤ z) (hm : A282161.Root m) (n : ℕ) :
  ∃ i < z ^ 2048, ∀ p ≤ z, A282161.Inert p → ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

### [`2026-12-15-03-Axis.lean`](lean/2026-12-15-03-Axis.lean)

**verified (not standalone, imports `Base.lean`).**

- `A282161.ternary` · line 6 · verified · axioms `propext`

```lean
A282161.ternary {r s t n : ℕ} (ht : 0 < t) (he : r ^ 2 + s ^ 2 + t ^ 2 = n) : (0, r, s, t) ∈ A282161.reps n
```

- `A282161.unique_rep` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_rep {n : ℕ} (h : OMA.S_oeis_a282161.a n = 1) {v v' : A282161.Quad} (hv : v ∈ A282161.reps n)
  (hv' : v' ∈ A282161.reps n) : v = v'
```

- `A282161.pos_last` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.pos_last {n : ℕ} (hn : 0 < n) (h : ∃ r s t, r ^ 2 + s ^ 2 + t ^ 2 = n) :
  ∃ r s t, 0 < t ∧ r ^ 2 + s ^ 2 + t ^ 2 = n
```

- `A282161.unique_shape` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_shape {n r s t : ℕ} (h : OMA.S_oeis_a282161.a n = 1) (ht : 0 < t) (e : r ^ 2 + s ^ 2 + t ^ 2 = n) :
  ∃ k, (k = 0 ∨ k = 1) ∧ n = (k * t) ^ 2 + (k * t) ^ 2 + t ^ 2
```

- `A282161.unique_coord` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_coord {n j t : ℕ} (h : OMA.S_oeis_a282161.a n = 1) (ht : 0 < t) (e : j ^ 2 + j ^ 2 + t ^ 2 = n)
  {x y z : ℕ} (hs : x ^ 2 + y ^ 2 + z ^ 2 = n) : x = j ∨ x = t
```

- `A282161.odd_factor` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.odd_factor {t : ℕ} (ht : 2 < t) (hd : ¬4 ∣ t) : ∃ p m, Nat.Prime p ∧ Odd p ∧ 0 < m ∧ t = p * m
```

- `A282161.vector` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.vector {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
  ∃ a b c, a ^ 2 + b ^ 2 + c ^ 2 = 2 * ↑p ∧ -↑p < a ^ 2 - ↑p ∧ a ^ 2 - ↑p < ↑p ∧ a ^ 2 - ↑p ≠ 0
```

- `A282161.reflect` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reflect {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) (hk01 : k = 0 ∨ k = 1) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = (k * p) ^ 2 + (k * p) ^ 2 + p ^ 2 ∧ x ≠ k * p ∧ x ≠ p
```

- `A282161.unique_small` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_small {n t k : ℕ} (h : OMA.S_oeis_a282161.a n = 1) (ht : 0 < t) (hd : ¬16 ∣ n) (hk : k = 0 ∨ k = 1)
  (e : n = (k * t) ^ 2 + (k * t) ^ 2 + t ^ 2) : n = 1
```

- `A282161.easy` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.easy {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (h : ¬A282161.Hard n) :
  0 < OMA.S_oeis_a282161.a n ∧ (OMA.S_oeis_a282161.a n = 1 → n = 1)
```

### [`2026-12-15-03-Balance.lean`](lean/2026-12-15-03-Balance.lean)

**verified (not standalone, imports `Lines.lean`).**

- `A282161.Sum.chi_mod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_mod (d : ℕ) : A282161.Sum.chi d = A282161.Sum.weigh (d % 20)
```

- `A282161.Sum.row_sum` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.row_sum {J B : ℕ} (hj : 0 < J) (hjb : J ≤ B) :
  A282161.Sum.shortSum J = ∑ d ∈ Finset.Icc 1 B.sqrt, if A282161.Sum.inRow J d then A282161.Sum.weigh (d % 20) else 0
```

- `A282161.Sum.rearrange` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.rearrange (n M : ℕ) :
  A282161.Sum.balance n M =
    ∑ v ∈ A282161.Sum.lines n M, A282161.Sum.shortSum (A282161.Sum.oddPart (A282161.Sum.remN n v))
```

- `A282161.Sum.lower` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.lower {n : ℕ} (hh : A282161.Hard n) (M : ℕ) : A282161.Sum.balance n M ≤ ↑(OMA.S_oeis_a282161.a n)
```

- `A282161.Sum.reduce_balance` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.reduce_balance (h : ∀ (n : ℕ), A282161.Critical n → 2 ≤ A282161.Sum.balance n A282161.Sum.modulus) (n : ℕ) :
  0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Band.lean`](lean/2026-12-15-03-Band.lean)

**verified (not standalone, imports `Core.lean`).**

- `A282161.Brun.powers` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Brun.powers (p : ℕ) (hp : 0 < p) (k : ℕ) : p ^ k ∣ (p * k).factorial
```

- `A282161.Brun.prime_product` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.prime_product {S : Finset ℕ} {n : ℕ} (h : ∀ p ∈ S, Nat.Prime p) : ∏ p ∈ S, p ^ (n / p) ≤ n ^ n
```

- `A282161.Brun.log_band` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.log_band {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ L < p ∧ p ≤ L ^ 2) :
  ∑ p ∈ S, 1 / ↑p ≤ 4
```

### [`2026-12-15-03-Base.lean`](lean/2026-12-15-03-Base.lean)

**verified.**

- `ThreeSquares.round_ex` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_ex (f a : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a
```

- `ThreeSquares.red` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.red (n : ℕ) (a b c d e f : ℤ) :
  0 < a →
    0 < a * b - f ^ 2 →
      a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
        (a + (a * b - f ^ 2)).toNat ≤ n → ThreeSquares.P a b c d e f
```

- `ThreeSquares.of_sqrt` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1) (h : t ^ 2 + δ = (δ * m - 1) * s) :
  ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `ThreeSquares.sqrt_of_jac` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sqrt_of_jac (δ p : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑δ) p = 1) : ∃ t s, t ^ 2 + ↑δ = ↑p * s
```

- `ThreeSquares.jacE` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) : jacobiSym (-↑δ) p = 1
```

- `ThreeSquares.jacO` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1) (h4 : p % 4 = 1 ∨ δ % 4 = 3 ∧ p % 4 = 3) :
  jacobiSym (-↑δ) p = 1
```

- `ThreeSquares.cop4` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.cop4 (r : ℕ) (h : r % 2 = 1) : r.Coprime 4
```

- `ThreeSquares.caseE` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = ↑m
```

- `ThreeSquares.caseO` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
  (h4 : r % 4 = 1 ∨ c = 3 ∧ r % 4 = 3) : ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = ↑m
```

- `ThreeSquares.three_squares` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.three_squares (m : ℕ) : (¬∃ s t, m = 4 ^ s * (8 * t + 7)) → ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `A282161.finite_reps` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_reps (n : ℕ) : (A282161.reps n).Finite
```

- `A282161.square8` · line 299 · verified · axioms `propext`

```lean
A282161.square8 (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4
```

- `A282161.even_of_eight` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_eight {x y z w : ℕ} (e : 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.even_of_four` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_four {y z w : ℕ} (e : 4 ∣ y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.cancel_sq16` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.cancel_sq16 {b : ℤ} (hb : IsSquare (16 * b)) : IsSquare b
```

- `A282161.scale_mem` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_mem {n : ℕ} {v : A282161.Quad} (hv : v ∈ A282161.reps n) : A282161.scale v ∈ A282161.reps (16 * n)
```

- `A282161.scale_surj` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_surj {n : ℕ} {v : A282161.Quad} (hv : v ∈ A282161.reps (16 * n)) :
  ∃ u ∈ A282161.reps n, A282161.scale u = v
```

- `A282161.count_scale` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_scale (n : ℕ) : OMA.S_oeis_a282161.a (16 * n) = OMA.S_oeis_a282161.a n
```

- `A282161.no_three` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.no_three {r s u n : ℕ} (h : A282161.Hard n) (e : r ^ 2 + s ^ 2 + u ^ 2 = n) : False
```

- `A282161.first_pos` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.first_pos {n x y z w : ℕ} (h : A282161.Hard n) (p : OMA.S_oeis_a282161.P n x y z w) : 0 < x
```

- `A282161.pair_iff` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) : A282161.Pair t d ↔ IsSquare ((12 * ↑t ^ 2) ^ 2 + (5 * d) ^ 2)
```

- `A282161.norm_iff` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d = ↑y - 2 * ↑z) (hu : u = 2 * y + z) :
  A282161.shift t d + (u ^ 2 + 5 * w ^ 2) = 5 * n ↔ (t * t) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n
```

- `A282161.encode_mem` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_mem {n : ℕ} (hn : A282161.Hard n) {v : A282161.Quad} (hv : v ∈ A282161.reps n) :
  A282161.encode v ∈ A282161.codes n
```

- `A282161.encode_inj` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_inj {n : ℕ} {v v' : A282161.Quad} (hv : v ∈ A282161.reps n) (hv' : v' ∈ A282161.reps n)
  (he : A282161.encode v = A282161.encode v') : v = v'
```

- `A282161.encode_surj` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_surj {n : ℕ} {c : A282161.Code} (hc : c ∈ A282161.codes n) : ∃ v ∈ A282161.reps n, A282161.encode v = c
```

- `A282161.count_codes` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_codes {n : ℕ} (hn : A282161.Hard n) : OMA.S_oeis_a282161.a n = (A282161.codes n).ncard
```

- `A282161.Obstruction.inert` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5)
```

- `A282161.Obstruction.inert_dvd` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.inert_dvd {p u w : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (e : p ∣ u ^ 2 + 5 * w ^ 2) :
  p ^ 2 ∣ u ^ 2 + 5 * w ^ 2
```

- `A282161.Obstruction.omit_shift` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.omit_shift {p s k : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (hk : k ≡ s + p [MOD p ^ 2]) (u w : ℕ) :
  s + (u ^ 2 + 5 * w ^ 2) ≠ k
```

- `A282161.Obstruction.avoid` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.avoid (S : Finset ℕ) (r : ℕ) :
  ∃ m a, 0 < m ∧ ∀ (k : ℕ), k ≡ a [MOD m] → k ≡ 5 * r [MOD 160] ∧ ∀ s ∈ S, ∀ (u w : ℕ), s + (u ^ 2 + 5 * w ^ 2) ≠ k
```

- `A282161.Obstruction.large_gap` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.large_gap (B N r : ℕ) :
  ∃ n > N, n ≡ r [MOD 32] ∧ ∀ s ≤ B, ∀ (u w : ℕ), s + (u ^ 2 + 5 * w ^ 2) ≠ 5 * n
```

- `A282161.Obstruction.shift_bound` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.shift_bound {t B : ℕ} {d : ℤ} (h : A282161.Pair t d) (ht : t * t ≤ B) :
  A282161.shift t d ≤ 5 * B ^ 2 + (144 * B ^ 2) ^ 2
```

- `A282161.Obstruction.no_bounded_first` · line 570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.no_bounded_first (B N r : ℕ) (hr : A282161.Hard r) :
  ∃ n > N, n ≡ r [MOD 32] ∧ ∀ (x y z w : ℕ), OMA.S_oeis_a282161.P n x y z w → B < x
```

### [`2026-12-15-03-Beyond.lean`](lean/2026-12-15-03-Beyond.lean)

**verified (not standalone, imports `Choice.lean`).**

- `A282161.Sum.small_sign` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.small_sign {d : ℕ} (hd : d ≠ 0) (hi : ∀ (p : ℕ), A282161.Inert p → ¬p ∣ d) : 0 ≤ A282161.Sum.chi d
```

- `A282161.Sum.cut` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.cut (J z : ℕ) : A282161.Sum.early J z + A282161.Sum.late J z = A282161.Sum.shortSum J
```

- `A282161.Sum.early_unit` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.early_unit {z n M : ℕ} (hz : 1 ≤ z) {v : A282161.Sum.Mark} (hv : v ∈ A282161.Sum.screened n M z) :
  1 ≤ A282161.Sum.early (A282161.Sum.oddPart (A282161.Sum.remN n v)) z
```

- `A282161.Sum.initial_units` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.initial_units {n M z : ℕ} (hz : 1 ≤ z) : ↑(A282161.Sum.screened n M z).card ≤ A282161.Sum.initial n M z
```

- `A282161.Sum.initial_lower` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.initial_lower {n M z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n) :
  ↑(max 2 (z ^ 2020)) ≤ A282161.Sum.initial n M z
```

- `A282161.Sum.signed_bound` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.signed_bound {n : ℕ} (hh : A282161.Hard n) (M z : ℕ) :
  A282161.Sum.initial n M z + A282161.Sum.remainder n M z ≤ ↑(OMA.S_oeis_a282161.a n)
```

- `A282161.Sum.scale_exists` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.scale_exists {n : ℕ} (hn : 0 < n) : ∃ z, 1 ≤ z ∧ z ^ 16500 ≤ n ∧ n < (z + 1) ^ 16500
```

- `A282161.Sum.cancellation` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.cancellation {n z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n)
  (ha : OMA.S_oeis_a282161.a n ≤ 1) (M : ℕ) :
  A282161.Sum.remainder n M z ≤ 1 - A282161.Sum.initial n M z ∧ 1 - A282161.Sum.initial n M z ≤ 1 - ↑(max 2 (z ^ 2020))
```

- `A282161.Sum.reduce_cancellation` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.reduce_cancellation
  (h :
    ∀ (n : ℕ),
      A282161.Critical n →
        ∀ (z : ℕ),
          1 ≤ z →
            z ^ 16500 ≤ n →
              n < (z + 1) ^ 16500 →
                1 - A282161.Sum.initial n A282161.Sum.modulus z < A282161.Sum.remainder n A282161.Sum.modulus z)
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Big.lean`](lean/2026-12-15-03-Big.lean)

**verified (not standalone, imports `Lane.lean`).**

- `A282161.Check.lane7` · line 71 · verified · axioms `propext`

```lean
A282161.Check.lane7 :
  A282161.Check.rows7.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows7).Nodup ∧
      ((A282161.Check.laneCover 7 A282161.Check.rows7).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane15` · line 143 · verified · axioms `propext`

```lean
A282161.Check.lane15 :
  A282161.Check.rows15.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows15).Nodup ∧
      ((A282161.Check.laneCover 15 A282161.Check.rows15).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane23` · line 215 · verified · axioms `propext`

```lean
A282161.Check.lane23 :
  A282161.Check.rows23.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows23).Nodup ∧
      ((A282161.Check.laneCover 23 A282161.Check.rows23).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane28` · line 281 · verified · axioms `propext`

```lean
A282161.Check.lane28 :
  A282161.Check.rows28.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows28).Nodup ∧
      ((A282161.Check.laneCover 28 A282161.Check.rows28).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane31` · line 353 · verified · axioms `propext`

```lean
A282161.Check.lane31 :
  A282161.Check.rows31.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows31).Nodup ∧
      ((A282161.Check.laneCover 31 A282161.Check.rows31).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.big_interval` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.big_interval {n : ℕ} (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) (hn : n < 8388608) :
  1 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-Brun.lean`](lean/2026-12-15-03-Brun.lean)

**verified (not standalone, imports `Layer.lean`).**

- `A282161.Brun.ge_two` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.ge_two (i : ℕ) : 2 ≤ A282161.Brun.height i
```

- `A282161.Brun.small_error` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.small_error (j : ℕ) : (A282161.Brun.err (j + 1) + (1 / 2) ^ (256 * (j + 1))) * 2 ^ 192 ≤ A282161.Brun.err j
```

- `A282161.Brun.lower` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.lower (j : ℕ) : 1 ≤ A282161.Brun.err j * ↑(2 ^ (512 * (j + 2)))
```

- `A282161.Brun.Rule.accurate` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.accurate (f : A282161.Brun.Rule) (i j N : ℕ) (S : Finset ℕ)
  (hS : ∀ p ∈ S, A282161.Brun.valid p ∧ p ≤ A282161.Brun.height i) :
  f.Accurate N (A282161.Brun.height i ^ (512 * (j + 2))) (A282161.Brun.err j) S
```

- `A282161.Brun.Rule.survive` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.survive (f : A282161.Brun.Rule) (i : ℕ) (S : Finset ℕ)
  (hS : ∀ p ∈ S, A282161.Brun.valid p ∧ p ≤ A282161.Brun.height i) :
  ∃ a < A282161.Brun.height i ^ 1024, ∀ p ∈ S, a % p ∉ f.bad p
```

### [`2026-12-15-03-Cert.lean`](lean/2026-12-15-03-Cert.lean)

**verified (not standalone, imports `Mask.lean`).**

- `A282161.Check.checked` · line 63 · verified · axioms `propext`

```lean
A282161.Check.checked : A282161.Check.Verified 14 724 A282161.Check.lines
```

- `A282161.Check.interval` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.interval (n : ℕ) (hn : n < 524288) (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) :
  1 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-Cert12.lean`](lean/2026-12-15-03-Cert12.lean)

**verified (not standalone, imports `Mask.lean`).**

- `A282161.Check.checked` · line 57 · verified · axioms `propext`

```lean
A282161.Check.checked : A282161.Check.Verified 12 362 A282161.Check.lines
```

- `A282161.Check.interval` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.interval (n : ℕ) (hn : n < 131072) (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) :
  1 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-Character.lean`](lean/2026-12-15-03-Character.lean)

**verified (not standalone, imports `Remove.lean`).**

- `A282161.Sum.chi_mul` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
  A282161.Sum.chi (m * n) = A282161.Sum.chi m * A282161.Sum.chi n
```

- `A282161.Sum.chi_one` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_one : A282161.Sum.chi 1 = 1
```

- `A282161.Sum.chi_pow` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_pow {p : ℕ} (hp : Nat.Prime p) (i : ℕ) : A282161.Sum.chi (p ^ i) = A282161.Sum.chi p ^ i
```

- `A282161.Sum.r_mul` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.r_mul {m n : ℕ} (hc : m.Coprime n) : A282161.Sum.R (m * n) = A282161.Sum.R m * A282161.Sum.R n
```

- `A282161.Sum.r_one` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.r_one : A282161.Sum.R 1 = 1
```

- `A282161.Sum.r_prime` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.r_prime {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
  A282161.Sum.R (p ^ e) = ∑ i ∈ Finset.range (e + 1), A282161.Sum.chi p ^ i
```

- `A282161.Sum.prime_step` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.prime_step {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) (e : ℕ) :
  A282161.Sum.R (p ^ (e + 2)) = A282161.Sum.R (p ^ e) + if p = 2 then 0 else 1 + A282161.Sum.chi p
```

### [`2026-12-15-03-Choice.lean`](lean/2026-12-15-03-Choice.lean)

**verified (not standalone, imports `Width.lean`).**

- `A282161.Sum.two_lines` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.two_lines {n : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (M : ℕ) : 2 ≤ (A282161.Sum.screened n M 1).card
```

- `A282161.Sum.size_ok` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.size_ok {z n : ℕ} (hz : 2 ≤ z) (hu : z ^ 16500 ≤ n) : 10 * (540 * z ^ 2048) ^ 4 ≤ n.sqrt
```

- `A282161.Sum.select_band` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.select_band {N n : ℕ} (hN : 0 < N) (hn : 10 * (540 * N) ^ 4 ≤ n.sqrt) :
  ∃ b,
    (b = 1 ∨ b = 3) ∧
      A282161.Root (6 * b ^ 4) ∧
        ∀ i < N,
          A282161.Sum.clearLine n (b * A282161.Brun.scaleI N i) ∧
            10 * (b * A282161.Brun.scaleI N i) ^ 4 + 5 ≤ 10 * n.sqrt
```

- `A282161.Sum.abundant` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.abundant {n z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n) (M : ℕ) :
  max 2 (z ^ 2020) ≤ (A282161.Sum.screened n M z).card
```

### [`2026-12-15-03-Collide.lean`](lean/2026-12-15-03-Collide.lean)

**verified (not standalone, imports `SumG.lean`).**

- `A282161.Box.reconstruct` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.reconstruct {x y x' y' : ℕ} (hd : A282161.Box.diff x y = A282161.Box.diff x' y')
  (he : A282161.Box.orient x y = A282161.Box.orient x' y') : x = x' ∧ y = y'
```

- `A282161.Box.line_eq` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.line_eq (x y : ℕ) : ↑(A282161.Box.diff x y) * A282161.Box.orient x y = ↑x ^ 2 - ↑y ^ 2
```

- `A282161.Box.recover` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.recover {i j : A282161.Box.Two} (hf : A282161.Box.first i = A282161.Box.first j)
  (hs : A282161.Box.second i = A282161.Box.second j) (ha : A282161.Box.A i = A282161.Box.A j)
  (hb : A282161.Box.B i = A282161.Box.B j) (hu : A282161.Box.U i = A282161.Box.U j)
  (hv : A282161.Box.V i = A282161.Box.V j) : i = j
```

- `A282161.Box.equation` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.equation (v : A282161.Box.Two) (h : A282161.Box.W v.1 = A282161.Box.W v.2) :
  ↑(A282161.Box.A v) * A282161.Box.U v + ↑(A282161.Box.B v) * A282161.Box.V v =
    6 * (↑(A282161.Box.second v) ^ 4 - ↑(A282161.Box.first v) ^ 4)
```

- `A282161.Box.allowed` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.allowed (v : A282161.Box.Two) (h : A282161.Box.W v.1 = A282161.Box.W v.2) :
  A282161.Box.roots (A282161.Box.G v) (A282161.Box.second v) (A282161.Box.first v)
```

- `A282161.Box.diag` · line 55 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.diag (v : A282161.Box.Two) (h : A282161.Box.W v.1 = A282161.Box.W v.2) (hg : A282161.Box.G v = 0) :
  v.1 = v.2
```

- `A282161.Box.limits` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.limits {R L : ℕ} (v : A282161.Box.Two) (h₁ : A282161.Box.fits R L v.1) (h₂ : A282161.Box.fits R L v.2) :
  A282161.Box.A v ≤ L ∧
    A282161.Box.B v ≤ L ∧ -↑L ≤ A282161.Box.U v ∧ A282161.Box.U v ≤ ↑L ∧ -↑L ≤ A282161.Box.V v ∧ A282161.Box.V v ≤ ↑L
```

- `A282161.Box.gcd_bound` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.gcd_bound {R L : ℕ} (v : A282161.Box.Two) (h₁ : A282161.Box.fits R L v.1) (h₂ : A282161.Box.fits R L v.2) :
  A282161.Box.G v ≤ L
```

### [`2026-12-15-03-Core.lean`](lean/2026-12-15-03-Core.lean)

**verified (not standalone, imports `Special.lean`).**

- `A282161.critical_iff` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.critical_iff :
  (∀ (n : ℕ), 0 < n → A282161.GoalAt n) ↔ ∀ (n : ℕ), A282161.Critical n → 1 < OMA.S_oeis_a282161.a n
```

- `A282161.positive_iff` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.positive_iff :
  (∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a282161.a n) ↔
    ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → 0 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-CountNorm.lean`](lean/2026-12-15-03-CountNorm.lean)

**verified (not standalone, imports `ReductionVector.lean`).**

- `A282161.Sum.scale_dvd` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.scale_dvd {g h : ℕ} {r s x y : ℤ} (hxy : IsCoprime x y) (hr : ↑g * r = ↑h * x) (hs : ↑g * s = ↑h * y) :
  g ∣ h
```

- `A282161.Sum.tag_unique` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.tag_unique {v v' : A282161.Sum.Mark} {u : ℕ} {w : ℤ} (hg : 0 < v.1) (h : A282161.Sum.Tagged v u w)
  (h' : A282161.Sum.Tagged v' u w) : v = v'
```

- `A282161.Sum.mem_norms` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mem_norms {k : ℕ} {v : ℕ × ℕ} : v ∈ A282161.Sum.norms k ↔ v.1 ^ 2 + 5 * v.2 ^ 2 = k
```

- `A282161.Sum.norm_lower` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.norm_lower {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) : A282161.Sum.R k ≤ 2 * ↑(A282161.Sum.norms k).card
```

### [`2026-12-15-03-Criterion.lean`](lean/2026-12-15-03-Criterion.lean)

**verified (not standalone, imports `Profile.lean`).**

- `A282161.Sum.code_first` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.code_first {n M : ℕ} {v : A282161.Sum.Mark} (hv : A282161.Sum.kept n M v)
  (hb : ¬A282161.Blocked (A282161.Sum.oddRem n v)) : ∃ c ∈ A282161.codes n, c.1 = v.1
```

- `A282161.Sum.seed_code` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.seed_code {m p : ℕ} (hm : m ∈ A282161.seeds) (hp : 0 < p) (hh : A282161.Hard (p ^ 4 * m)) :
  ∃ c ∈ A282161.codes (p ^ 4 * m), p ∣ c.1
```

- `A282161.Sum.extra_blocked` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.extra_blocked {m p M : ℕ} (hm : m ∈ A282161.seeds) (hp : 0 < p) (hh : A282161.Hard (p ^ 4 * m))
  (ha : OMA.S_oeis_a282161.a (p ^ 4 * m) ≤ 1) {v : A282161.Sum.Mark} (hv : A282161.Sum.kept (p ^ 4 * m) M v)
  (ht : ¬p ∣ v.1) : A282161.Blocked (A282161.Sum.oddRem (p ^ 4 * m) v)
```

- `A282161.Sum.two_viable` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.two_viable {n M : ℕ} (hh : A282161.Hard n) (h : A282161.Sum.enough n M) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Sum.reduce_arithmetic` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.reduce_arithmetic
  (hfree : ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M)
  (hseed :
    ∀ m ∈ A282161.seeds,
      A282161.Hard m →
        ∀ (p : ℕ),
          A282161.Inert p →
            8388608 ≤ p ^ 4 * m →
              A282161.Hard (p ^ 4 * m) →
                ∃ M v,
                  A282161.Sum.kept (p ^ 4 * m) M v ∧ ¬p ∣ v.1 ∧ ¬A282161.Blocked (A282161.Sum.oddRem (p ^ 4 * m) v))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Density.lean`](lean/2026-12-15-03-Density.lean)

**verified (not standalone, imports `Grid.lean`).**

- `A282161.Box.grid_fiber` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_fiber {a₀ b T n : ℕ} (ha : a₀ ≤ 4) (hb : b ≤ 7) (hn : A282161.Hard n) :
  (A282161.Box.fiber (A282161.Box.grid a₀ b T) (5 * n)).card ≤ OMA.S_oeis_a282161.a n
```

- `A282161.Box.successful` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.successful {N a₀ b T z : ℕ} (hn : A282161.Hard N) (ha : a₀ ≤ 4) (hb : b ≤ 7)
  (he : (6 + 9 * a₀ ^ 2 + 45 * b ^ 2) % 160 = 5 * N % 160) (hz : z ∈ A282161.Box.many (A282161.Box.grid a₀ b T) T) :
  z = 5 * (z / 5) ∧
    T ^ 4 ≤ z / 5 ∧
      z / 5 < 60000000 * T ^ 4 ∧
        z / 5 ≡ N [MOD 32] ∧ 1 < OMA.S_oeis_a282161.a (z / 5) ∧ T ≤ 600000000 * OMA.S_oeis_a282161.a (z / 5)
```

- `A282161.Box.density` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.density {N : ℕ} (hn : A282161.Hard N) (T : ℕ) (ht : 0 < T) :
  ∃ S,
    T ^ 4 ≤ 4 * 10 ^ 20 * S.card ∧
      ∀ n ∈ S,
        T ^ 4 ≤ n ∧
          n < 60000000 * T ^ 4 ∧ n ≡ N [MOD 32] ∧ 1 < OMA.S_oeis_a282161.a n ∧ T ≤ 600000000 * OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-Direction.lean`](lean/2026-12-15-03-Direction.lean)

**verified (not standalone, imports `Rounding.lean`).**

- `A282161.Box.pack_bound` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.pack_bound {L a b : ℕ} {U : ℤ} (ha : a ≤ b) (hb : b ≤ L) (hu : U ≤ ↑L) : A282161.Box.pack L a b U ≤ 5 * L
```

- `A282161.Box.unpack` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.unpack {L a a' b : ℕ} {U V U' V' : ℤ} (ha : a ≤ b) (ha' : a' ≤ b) (hb : 0 < b) (hc : a.Coprime b)
  (hu : -↑L ≤ U) (hu' : -↑L ≤ U') (he : ↑a * U + ↑b * V = ↑a' * U' + ↑b * V')
  (hp : A282161.Box.pack L a b U = A282161.Box.pack L a' b U') : a = a' ∧ U = U' ∧ V = V'
```

- `A282161.Box.primitive` · line 38 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.primitive {g A B : ℕ} (hg : 0 < g) (he : A.gcd B = g) (hab : A ≤ B) :
  g * (A / g) = A ∧ g * (B / g) = B ∧ 0 < B / g ∧ (A / g).Coprime (B / g)
```

- `A282161.Box.equal_direction` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.equal_direction {L g A B A' B' : ℕ} {U V U' V' : ℤ} (hg : 0 < g) (he : A.gcd B = g) (he' : A'.gcd B' = g)
  (hab : A ≤ B) (hab' : A' ≤ B') (hu : -↑L ≤ U) (hu' : -↑L ≤ U') (heq : ↑A * U + ↑B * V = ↑A' * U' + ↑B' * V')
  (hc : (B / g, A282161.Box.pack L (A / g) (B / g) U) = (B' / g, A282161.Box.pack L (A' / g) (B' / g) U')) :
  A = A' ∧ B = B' ∧ U = U' ∧ V = V'
```

- `A282161.Box.one_side` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.one_side {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g) (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
  (he : ∀ i ∈ S, (A i).gcd (B i) = g ∧ A i ≤ B i ∧ B i ≤ L ∧ -↑L ≤ U i ∧ U i ≤ ↑L ∧ ↑(A i) * U i + ↑(B i) * V i = c)
  (hi : ∀ i ∈ S, ∀ j ∈ S, A i = A j → B i = B j → U i = U j → V i = V j → i = j) : S.card ≤ L / g * (5 * L + 1)
```

- `A282161.Box.both_sides` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.both_sides {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g) (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
  (he :
    ∀ i ∈ S,
      (A i).gcd (B i) = g ∧
        A i ≤ L ∧ B i ≤ L ∧ -↑L ≤ U i ∧ U i ≤ ↑L ∧ -↑L ≤ V i ∧ V i ≤ ↑L ∧ ↑(A i) * U i + ↑(B i) * V i = c)
  (hi : ∀ i ∈ S, ∀ j ∈ S, A i = A j → B i = B j → U i = U j → V i = V j → i = j) : S.card ≤ 2 * (L / g * (5 * L + 1))
```

### [`2026-12-15-03-Energy.lean`](lean/2026-12-15-03-Energy.lean)

**verified (not standalone, imports `Collide.lean`).**

- `A282161.Box.fixed` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.fixed {S : Finset A282161.Box.Two} {R L g x y : ℕ} (hg : 0 < g)
  (hS :
    ∀ v ∈ S,
      A282161.Box.fits R L v.1 ∧
        A282161.Box.fits R L v.2 ∧
          A282161.Box.W v.1 = A282161.Box.W v.2 ∧
            A282161.Box.G v = g ∧ A282161.Box.first v = x ∧ A282161.Box.second v = y) :
  S.card ≤ 2 * (L / g * (5 * L + 1))
```

- `A282161.Box.per_second` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.per_second {S : Finset A282161.Box.Two} {R L g y d : ℕ} (hg : 0 < g) (hd : 0 < d) (hdR : d ≤ R)
  (hgd : 6 * d ^ 10 ≤ g ∨ d = 1)
  (hS :
    ∀ v ∈ S,
      A282161.Box.fits R L v.1 ∧
        A282161.Box.fits R L v.2 ∧
          A282161.Box.W v.1 = A282161.Box.W v.2 ∧ A282161.Box.G v = g ∧ A282161.Box.second v = y) :
  S.card ≤ 2 * (L / g * (5 * L + 1)) * (8 * R / d)
```

- `A282161.Box.per_divisor` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.per_divisor {S : Finset A282161.Box.Two} {R L g d : ℕ} (hg : 0 < g) (hd : 0 < d) (hdR : d ≤ R)
  (hgd : 6 * d ^ 10 ≤ g ∨ d = 1)
  (hS :
    ∀ v ∈ S,
      A282161.Box.fits R L v.1 ∧
        A282161.Box.fits R L v.2 ∧ A282161.Box.W v.1 = A282161.Box.W v.2 ∧ A282161.Box.G v = g) :
  S.card * g * d ≤ 16 * L * (5 * L + 1) * R ^ 2
```

- `A282161.Box.energy` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.energy {S : Finset A282161.Box.Triple} {R L : ℕ} (hr : 0 < R) (hl : L ≤ R ^ 10)
  (hS : ∀ v ∈ S, A282161.Box.fits R L v) :
  (A282161.Box.collisions S).card ≤ S.card + 2053 * (16 * L * (5 * L + 1) * R ^ 2)
```

### [`2026-12-15-03-Exponential.lean`](lean/2026-12-15-03-Exponential.lean)

**verified (not standalone, imports `Product.lean`).**

- `A282161.exp_vanish` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.exp_vanish {ι : Type} (s : Finset ι) (c z : ι → ℂ) (h : ∀ i < s.card, ∑ j ∈ s, c j * z j ^ i = 0) (i : ℕ) :
  ∑ j ∈ s, c j * z j ^ i = 0
```

- `A282161.Few.nonzero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Few.nonzero {f : ℕ → ℂ} {B : ℕ} (h : A282161.Few f B) (h' : ∃ i, f i ≠ 0) : ∃ i < B, f i ≠ 0
```

- `A282161.Few.mul` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Few.mul {f g : ℕ → ℂ} {a b : ℕ} (hf : A282161.Few f a) (hg : A282161.Few g b) :
  A282161.Few (fun i => f i * g i) (a * b)
```

- `A282161.few_eval` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.few_eval (P : Polynomial ℂ) (h : P.natDegree ≤ 4) (z : ℂ) :
  A282161.Few (fun i => Polynomial.eval (z ^ (1 + 90 * i)) P) 5
```

- `A282161.roots_indicator` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.roots_indicator {p : ℕ} (hp : Nat.Prime p) (a : ZMod p) :
  ∃ f, A282161.Few f 5 ∧ ∀ (i : ℕ), f i ≠ 0 ↔ ↑(1 + 90 * i) ^ 4 ≠ a
```

- `A282161.few_indicator` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.few_indicator (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (m n : ℕ) (hm : A282161.Root m) :
  ∃ f, A282161.Few f (5 ^ s.card) ∧ ∀ (i : ℕ), f i ≠ 0 ↔ ∀ p ∈ s, ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.finite_sieve` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (m n : ℕ) (hm : A282161.Root m) :
  ∃ i < 5 ^ s.card, ∀ p ∈ s, ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

### [`2026-12-15-03-Force.lean`](lean/2026-12-15-03-Force.lean)

**verified (not standalone, imports `Exponential.lean`).**

- `A282161.bounded_shifts` · line 6 · verified · axioms `propext`

```lean
A282161.bounded_shifts (r : ℕ) :
  ∃ t D,
    A282161.Admissible t D ∧
      A282161.Root (5 * t ^ 4 + D ^ 2) ∧ (5 * t ^ 4 + D ^ 2) % 9 = 5 * r % 9 ∧ 5 * t ^ 4 + 28 * D ^ 2 < 5 * 8388608
```

- `A282161.test_avoid` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.test_avoid {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (hn : A282161.threshold s.card ≤ n) :
  ∃ t D k, A282161.Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `A282161.new_pair` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.new_pair {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (s : Finset ℕ)
  (hs : ∀ p ∈ s, A282161.Inert p) (hn : A282161.threshold s.card ≤ n) :
  ∃ p r, A282161.Inert p ∧ A282161.Inert r ∧ p ≠ r ∧ p ∉ s ∧ r ∉ s ∧ ∃ t D k, A282161.Test n t D k ∧ p * r ∣ k
```

- `A282161.threshold_mono` · line 77 · verified · axioms `propext`

```lean
A282161.threshold_mono : Monotone A282161.threshold
```

- `A282161.many_obstructions` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.many_obstructions {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (j : ℕ)
  (hn : A282161.threshold (2 * j) ≤ n) : ∃ S, S.card = 2 * j + 2 ∧ ∀ p ∈ S, A282161.Obstructing n p
```

### [`2026-12-15-03-Grid.lean`](lean/2026-12-15-03-Grid.lean)

**verified (not standalone, imports `Heavy.lean`).**

- `A282161.Box.grid_card` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_card (a b T : ℕ) : (A282161.Box.grid a b T).card = T ^ 5
```

- `A282161.Box.grid_mem` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_mem {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ} (h : (t, r, s) ∈ A282161.Box.grid a b T) :
  0 < t ∧
    t ≤ 40 * T ∧
      5120 * T ^ 2 ≤ r ∧ r ≤ 5200 * T ^ 2 ∧ 0 < s ∧ s ≤ 23 * T ^ 2 ∧ t ≡ 1 [MOD 40] ∧ r ≡ a [MOD 80] ∧ s ≡ b [MOD 16]
```

- `A282161.Box.grid_bounds` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_bounds {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ} (h : (t, r, s) ∈ A282161.Box.grid a b T) :
  T ^ 4 ≤ A282161.Box.W (t, r, s) / 5 ∧
    A282161.Box.W (t, r, s) < 300000000 * T ^ 4 ∧ 3 * t ^ 4 ≤ r ^ 2 ∧ 2 * t ^ 2 ≤ 3 * r
```

- `A282161.Box.grid_energy` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_energy {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0 < T) :
  (A282161.Box.collisions (A282161.Box.grid a b T)).card ≤ 10 ^ 20 * T ^ 6
```

- `A282161.Box.grid_many` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_many {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0 < T) :
  T ^ 4 ≤ 4 * 10 ^ 20 * (A282161.Box.many (A282161.Box.grid a b T) T).card
```

### [`2026-12-15-03-Heavy.lean`](lean/2026-12-15-03-Heavy.lean)

**verified (not standalone, imports `Energy.lean`).**

- `A282161.Box.cs` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.cs (S : Finset A282161.Box.Triple) (Z : Finset ℕ) :
  (∑ z ∈ Z, (A282161.Box.fiber S z).card) ^ 2 ≤ Z.card * (A282161.Box.collisions S).card
```

- `A282161.Box.mass` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.mass {T : ℕ} {S : Finset A282161.Box.Triple} (hS : S.card = T ^ 5)
  (hW : (Finset.image A282161.Box.W S).card ≤ 300000000 * T ^ 4) :
  T ^ 5 ≤ 2 * ∑ z ∈ A282161.Box.many S T, (A282161.Box.fiber S z).card
```

- `A282161.Box.many_count` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.many_count {T : ℕ} (ht : 0 < T) {S : Finset A282161.Box.Triple} (hS : S.card = T ^ 5)
  (hW : (Finset.image A282161.Box.W S).card ≤ 300000000 * T ^ 4)
  (hE : (A282161.Box.collisions S).card ≤ 10 ^ 20 * T ^ 6) : T ^ 4 ≤ 4 * 10 ^ 20 * (A282161.Box.many S T).card
```

### [`2026-12-15-03-Jacob.lean`](lean/2026-12-15-03-Jacob.lean)

**verified (not standalone, imports `Large.lean`).**

- `A282161.Brun.Rule.tail_count` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.tail_count (f : A282161.Brun.Rule) {L Z p : ℕ} (hp : Z ≤ p) (hz : 0 < Z) (hl : 0 < L) (r : ℕ)
  (S : Finset ℕ) : (f.sift (Z * L) (1 * p) r S).card ≤ 2 * L
```

- `A282161.Brun.Rule.tail_loss` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.tail_loss (f : A282161.Brun.Rule) {L Z : ℕ} (hz : 0 < Z) (hl : 0 < L) (S A : Finset ℕ)
  (ha : ∀ p ∈ A, Z ≤ p) : (f.sift (Z * L) 1 0 S).card ≤ (f.sift (Z * L) 1 0 (A ∪ S)).card + A.card * (8 * L)
```

- `A282161.Brun.Rule.polynomial` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.polynomial (f : A282161.Brun.Rule) (S : Finset ℕ) (hs : ∀ p ∈ S, A282161.Brun.valid p) :
  ∃ i < A282161.Brun.Rule.cutoff S.card ^ 2048, ∀ p ∈ S, i % p ∉ f.bad p
```

### [`2026-12-15-03-L7.lean`](lean/2026-12-15-03-L7.lean)

**verified (not standalone, imports `Lane.lean`).**

- `A282161.Check.lane7` · line 71 · verified · axioms `propext`

```lean
A282161.Check.lane7 :
  A282161.Check.rows7.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows7).Nodup ∧
      ((A282161.Check.laneCover 7 A282161.Check.rows7).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

### [`2026-12-15-03-Labels.lean`](lean/2026-12-15-03-Labels.lean)

**verified (not standalone, imports `Character.lean`).**

- `A282161.Sum.mem_labels` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mem_labels {k : ℕ} {v : A282161.Sum.Mark} : v ∈ A282161.Sum.labels k ↔ A282161.Sum.Fits k v
```

- `A282161.Sum.mark_divisor` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mark_divisor {k : ℕ} {v : A282161.Sum.Mark} (h : A282161.Sum.Fits k v) : v.1 ∈ k.divisors
```

- `A282161.Sum.join` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.join {m n : ℕ} (hc : m.Coprime n) {x y : A282161.Sum.Mark} (hx : A282161.Sum.Fits m x)
  (hy : A282161.Sum.Fits n y) :
  ∃ v, A282161.Sum.Fits (m * n) v ∧ v.1 = x.1 * y.1 ∧ v.2 % (m / x.1 ^ 2) = x.2 ∧ v.2 % (n / y.1 ^ 2) = y.2
```

- `A282161.Sum.labels_mul` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.labels_mul {m n : ℕ} (hc : m.Coprime n) :
  (A282161.Sum.labels m).card * (A282161.Sum.labels n).card ≤ (A282161.Sum.labels (m * n)).card
```

### [`2026-12-15-03-Lane.lean`](lean/2026-12-15-03-Lane.lean)

**verified (not standalone, imports `Cert.lean`).**

- `A282161.Check.wBits_sound` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.wBits_sound {d w k : ℕ} (h : (A282161.Check.wBits d w).testBit k = true) : ∃ j, 0 < j ∧ j ^ 2 = 32 * k + d
```

- `A282161.Check.cached_eq` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.cached_eq (d k : ℕ) (h : (A282161.Check.cached d).testBit k = true) :
  (A282161.Check.wBits d 2896).testBit k = true
```

- `A282161.Check.unit_sound` · line 42 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.unit_sound {r b k : ℕ} (hr : r < 32) (h : (A282161.Check.unitBits r b).testBit k = true) :
  ∃ j, 0 < j ∧ b + j ^ 2 = 32 * k + r
```

- `A282161.Check.addOne_eq` · line 50 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.addOne_eq (m : ℕ) (a : A282161.Check.Mask) : A282161.Check.addOne m a = A282161.Check.combine (m, 0) a
```

- `A282161.Check.pat_sound` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.pat_sound {r : ℕ} (hr : r < 32) (b u k i : ℕ) :
  have F := fun j => ∃ w, 0 < w ∧ b + 2 * u * j + 5 * j ^ 2 + w ^ 2 = 32 * k + r;
  ((A282161.Check.pat r b u i).1.testBit k = true → ∃ j < i, F j) ∧
    ((A282161.Check.pat r b u i).2.testBit k = true → ∃ j < i, ∃ j' < i, j ≠ j' ∧ F j ∧ F j')
```

- `A282161.Check.findPat_eq` · line 88 · verified · axioms `propext`

```lean
A282161.Check.findPat_eq (r b u : ℕ) (ls : List (ℕ × ℕ)) : A282161.Check.findPat r b u ls = A282161.Check.pat r b u 1176
```

- `A282161.Check.lane_point` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_point {r k : ℕ} {l : A282161.Check.Line} (hl : A282161.Check.ok l = true)
  (hk : A282161.Check.start l / 32 ≤ k) {i : ℕ}
  (h :
    ∃ w,
      0 < w ∧
        A282161.Check.start l % 32 + 2 * A282161.Check.slope l * i + 5 * i ^ 2 + w ^ 2 =
          32 * (k - A282161.Check.start l / 32) + r) :
  ∃ v ∈ A282161.reps (32 * k + r), A282161.Check.key v = A282161.Check.tag l ∧ v.2.2.1 = l.2.2.1 + i
```

- `A282161.Check.lane_sound` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_sound {r : ℕ} (hr : r < 32) {l : A282161.Check.Line} (hl : A282161.Check.ok l = true) :
  A282161.Check.At r (A282161.Check.laneMask r l) fun v => A282161.Check.key v = A282161.Check.tag l
```

- `A282161.Check.lane_cover_sound` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_cover_sound {r : ℕ} (hr : r < 32) {ls : List A282161.Check.Line}
  (ho : ls.all A282161.Check.ok = true) (hd : (List.map A282161.Check.tag ls).Nodup) :
  A282161.Check.At r (A282161.Check.laneCover r ls) fun v => A282161.Check.key v ∈ List.map A282161.Check.tag ls
```

- `A282161.Check.extract_bit` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.extract_bit {x k lo hi : ℕ} (hk : lo ≤ k) (hk' : k < hi)
  (e : (x ||| 1 <<< lo - 1) % 1 <<< hi = 1 <<< hi - 1) : x.testBit k = true
```

- `A282161.Check.lane_interval` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_interval {r : ℕ} {ls : List A282161.Check.Line} (hr : r < 32)
  (cert :
    ls.all A282161.Check.ok = true ∧
      (List.map A282161.Check.tag ls).Nodup ∧
        ((A282161.Check.laneCover r ls).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1)
  {k : ℕ} (hk : 16384 ≤ k) (hk' : k < 262144) : 1 < OMA.S_oeis_a282161.a (32 * k + r)
```

### [`2026-12-15-03-Large.lean`](lean/2026-12-15-03-Large.lean)

**verified (not standalone, imports `Rough.lean`).**

- `A282161.Brun.Rule.prod_lower` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.prod_lower (f : A282161.Brun.Rule) (S : Finset ℕ) (hs : ∀ p ∈ S, A282161.Brun.valid p) :
  1 ≤ ↑(A282161.Brun.Rule.den S.card) * f.W S
```

- `A282161.Brun.Rule.lower_sieve` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.lower_sieve (f : A282161.Brun.Rule) (i : ℕ) {S : Finset ℕ}
  (hS : ∀ p ∈ S, A282161.Brun.valid p ∧ p ≤ A282161.Brun.height i) (N : ℕ) (hn : A282161.Brun.height i ^ 1024 ≤ N) :
  N ≤ 2 * (S.card + 10) ^ 4 * (f.sift N 1 0 S).card
```

### [`2026-12-15-03-Layer.lean`](lean/2026-12-15-03-Layer.lean)

**verified (not standalone, imports `Sift.lean`).**

- `A282161.Brun.Rule.weight_union` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.weight_union (f : A282161.Brun.Rule) {A S : Finset ℕ} (h : Disjoint A S) : f.W (A ∪ S) = f.W A * f.W S
```

- `A282161.Brun.Rule.start_layer` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.start_layer (f : A282161.Brun.Rule) {A S : Finset ℕ} {N M a : ℕ} {ε : ℝ}
  (ha : ∀ p ∈ A, A282161.Brun.valid p) (hs : ∀ p ∈ S, A282161.Brun.valid p) (hd : Disjoint A S) (hε : 0 ≤ ε)
  (h : |f.diff N M a S| ≤ ε * (↑N / ↑M * f.W S)) : |f.diff N M a (A ∪ S)| ≤ (ε + 1) * f.F A * (↑N / ↑M * f.W S)
```

- `A282161.Brun.Rule.layer` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.layer (f : A282161.Brun.Rule) {S : Finset ℕ} {N B Z : ℕ} {ε : ℝ} (hs : ∀ p ∈ S, A282161.Brun.valid p)
  (hz : 0 < Z) (hε : 0 ≤ ε) (h : f.Accurate N B ε S) (k : ℕ) (A : Finset ℕ) (ha : ∀ p ∈ A, A282161.Brun.valid p ∧ p ≤ Z)
  (hd : Disjoint A S) (M a : ℕ) (hm : 0 < M) (hc : A282161.Brun.Rule.primeTo M (A ∪ S)) (hn : M * (B * Z ^ k) ≤ N) :
  |f.diff N M a (A ∪ S)| ≤ (ε + (1 / 2) ^ k) * f.F A * (↑N / ↑M * f.W S)
```

### [`2026-12-15-03-Least.lean`](lean/2026-12-15-03-Least.lean)

**verified (not standalone, imports `Density.lean`).**

- `A282161.fourth_mono` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.fourth_mono (n : ℕ) {p : ℕ} (hp : 0 < p) : OMA.S_oeis_a282161.a n ≤ OMA.S_oeis_a282161.a (p ^ 4 * n)
```

- `A282161.hard_fourth` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.hard_fourth {n p : ℕ} (hh : A282161.Hard (p ^ 4 * n)) : Odd p ∧ A282161.Hard n
```

- `A282161.hard_not_sixteen` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.hard_not_sixteen {n : ℕ} (h : A282161.Hard n) : ¬16 ∣ n
```

- `A282161.reduce_fourth` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reduce_fourth (hfree : ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → 1 < OMA.S_oeis_a282161.a n)
  (hpowers :
    ∀ m ∈ A282161.seeds,
      A282161.Hard m →
        ∀ (p : ℕ),
          Nat.Prime p → Odd p → 8388608 ≤ p ^ 4 * m → A282161.Hard (p ^ 4 * m) → 1 < OMA.S_oeis_a282161.a (p ^ 4 * m))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Lifts.lean`](lean/2026-12-15-03-Lifts.lean)

**verified (not standalone, imports `Labels.lean`).**

- `A282161.Sum.avoid_two` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.avoid_two {p b : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (h5 : p ≠ 5) (h : p ∣ b ^ 2 + 5) : ¬p ∣ 2 * b
```

- `A282161.Sum.lift_one` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.lift_one {p q b : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (h5 : p ≠ 5) (h : q ∣ b ^ 2 + 5) (hd : p ∣ q) :
  ∃ a, q * p ∣ a ^ 2 + 5
```

- `A282161.Sum.roots_two` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.roots_two {p : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (h5 : p ≠ 5) (hc : A282161.Sum.chi p = 1) (e : ℕ) :
  ∃ b c, A282161.Sum.Fits (p ^ (e + 1)) (1, b) ∧ A282161.Sum.Fits (p ^ (e + 1)) (1, c) ∧ b ≠ c
```

- `A282161.Sum.nonnegative` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.nonnegative {p : ℕ} (hp : Nat.Prime p) : 0 ≤ if p = 2 then 0 else 1 + A282161.Sum.chi p
```

- `A282161.Sum.extra` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.extra {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) (e : ℕ) :
  (if p = 2 then 0 else 1 + A282161.Sum.chi p) ≤ ↑{v ∈ A282161.Sum.labels (p ^ (e + 1)) | v.1 = 1}.card
```

### [`2026-12-15-03-Lines.lean`](lean/2026-12-15-03-Lines.lean)

**verified (not standalone, imports `ShortSum.lean`).**

- `A282161.Sum.kept_usable` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.kept_usable {n M : ℕ} {v x : A282161.Sum.Mark} (hv : A282161.Sum.kept n M v)
  (hx : x ∈ A282161.Sum.norms (A282161.Sum.remN n v)) :
  ∃ c ∈ A282161.codes n, c.1 = v.1 ∧ c.2.1.natAbs = v.2 ∧ c.2.2 = x
```

- `A282161.Sum.line_bound` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.line_bound {n M : ℕ} (hh : A282161.Hard n) (S : Finset A282161.Sum.Mark)
  (hS : ∀ v ∈ S, A282161.Sum.kept n M v) :
  ∑ v ∈ S, (A282161.Sum.norms (A282161.Sum.remN n v)).card ≤ OMA.S_oeis_a282161.a n
```

- `A282161.Sum.estimate` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.estimate {n M : ℕ} (hh : A282161.Hard n) (S : Finset A282161.Sum.Mark)
  (hS : ∀ v ∈ S, A282161.Sum.kept n M v) :
  ∑ v ∈ S, A282161.Sum.shortSum (A282161.Sum.oddPart (A282161.Sum.remN n v)) ≤ ↑(OMA.S_oeis_a282161.a n)
```

### [`2026-12-15-03-Mask.lean`](lean/2026-12-15-03-Mask.lean)

**verified (not standalone, imports `AP.lean`).**

- `A282161.Check.combine_sound` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.combine_sound {a b : A282161.Check.Mask} {A B C : A282161.Quad → Prop} (ha : A282161.Check.Sound a A)
  (hb : A282161.Check.Sound b B) (hA : ∀ (v : A282161.Quad), A v → C v) (hB : ∀ (v : A282161.Quad), B v → C v)
  (hd : ∀ (v : A282161.Quad), A v → B v → False) : A282161.Check.Sound (A282161.Check.combine a b) C
```

- `A282161.Check.sqBit` · line 40 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.sqBit {w n : ℕ} (h : (A282161.Check.sqMask w).testBit n = true) : ∃ j, 0 < j ∧ j ^ 2 = n
```

- `A282161.Check.point_sound` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.point_sound {l : A282161.Check.Line} (hl : A282161.Check.ok l = true) (w i : ℕ) :
  A282161.Check.Sound (A282161.Check.onePoint w l i) fun v =>
    A282161.Check.key v = A282161.Check.tag l ∧ v.2.2.1 = l.2.2.1 + i
```

- `A282161.Check.line_sound` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.line_sound {l : A282161.Check.Line} (hl : A282161.Check.ok l = true) (w i : ℕ) :
  A282161.Check.Sound (A282161.Check.lineMask w l i) fun v =>
    A282161.Check.key v = A282161.Check.tag l ∧ v.2.2.1 < l.2.2.1 + i
```

- `A282161.Check.cover_sound` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.cover_sound (w : ℕ) {ls : List A282161.Check.Line} (ho : ls.all A282161.Check.ok = true)
  (hd : (List.map A282161.Check.tag ls).Nodup) :
  A282161.Check.Sound (A282161.Check.cover w ls) fun v => A282161.Check.key v ∈ List.map A282161.Check.tag ls
```

- `A282161.Check.need_bit` · line 117 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.need_bit (b n : ℕ) (hn : n < 32 * 2 ^ b) (hh : A282161.Hard n) : (A282161.Check.need b).testBit n = true
```

- `A282161.Check.exempt_mem` · line 135 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.exempt_mem {ls : List ℕ} {n : ℕ} (h : (A282161.Check.exempt ls).testBit n = true) : n ∈ ls
```

- `A282161.Check.verified_sound` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.verified_sound {b w : ℕ} {ls : List A282161.Check.Line} (hc : A282161.Check.Verified b w ls) (n : ℕ)
  (hn : n < 32 * 2 ^ b) (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) : 1 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-Norm.lean`](lean/2026-12-15-03-Norm.lean)

**verified (not standalone, imports `Rest.lean`).**

- `A282161.binary_reduce` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.binary_reduce (m : ℕ) (a b c x y : ℤ) (ha : 0 < a) (he : a * c - b ^ 2 = 5) (hb : a ≤ ↑m) :
  ∃ r s, r ^ 2 + 5 * s ^ 2 = A282161.Binary a b c x y ∨ r ^ 2 + 5 * s ^ 2 = 2 * A282161.Binary a b c x y
```

- `A282161.residue5` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.residue5 (x : ℤ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4
```

- `A282161.root_norm` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.root_norm {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h : A282161.Root k) : ∃ r s, r ^ 2 + 5 * s ^ 2 = k
```

- `A282161.norm_of_root` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.norm_of_root {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h : A282161.RootUpToSquare k) : ∃ r s, r ^ 2 + 5 * s ^ 2 = k
```

- `A282161.two_norms` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.two_norms {k D : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h8 : k % 8 = 5 ∨ k % 8 = 6) (hb : 3 * D ^ 2 ≤ k)
  (h : ∃ r s, r ^ 2 + 5 * s ^ 2 = k) :
  ∃ u w v z, u ^ 2 + 5 * w ^ 2 = 9 * k ∧ v ^ 2 + 5 * z ^ 2 = 9 * k ∧ 0 < w ∧ 0 < z ∧ 2 * D ≤ u ∧ 2 * D ≤ v ∧ u ≠ v
```

- `A282161.choose_sign` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.choose_sign {n t D u w : ℕ} (ht : 0 < t) (hp : A282161.Pair t ↑D) (hw : 0 < w) (hb : 2 * D ≤ u)
  (he : 5 * t ^ 4 + D ^ 2 + (u ^ 2 + 5 * w ^ 2) = 5 * n) : ∃ d, A282161.Good n t d u w
```

- `A282161.two_of_norm` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.two_of_norm {n t D k : ℕ} (hn : A282161.Hard n) (ht : 0 < t) (hp : A282161.Pair t ↑D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) (hb : 3 * D ^ 2 ≤ k) (h5 : k % 5 = 1 ∨ k % 5 = 4)
  (h8 : k % 8 = 5 ∨ k % 8 = 6) (h : ∃ r s, r ^ 2 + 5 * s ^ 2 = k) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.odd_pow` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.odd_pow {t : ℕ} (ht : Odd t) : t ^ 2 % 8 = 1 ∧ t ^ 4 % 8 = 1
```

- `A282161.sufficient` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.sufficient {n t D k : ℕ} (hn : A282161.Hard n) (ht : Odd t) (hd : Odd D) (h5d : ¬5 ∣ D) (hp : A282161.Pair t ↑D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) (hb : 3 * D ^ 2 ≤ k) (h : A282161.RootUpToSquare k) :
  1 < OMA.S_oeis_a282161.a n
```

### [`2026-12-15-03-Numerous.lean`](lean/2026-12-15-03-Numerous.lean)

**verified (not standalone, imports `Balance.lean`).**

- `A282161.Brun.translated_count` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.translated_count {m p : ℕ} (hp : A282161.Inert p) (hm : A282161.Root m) (n N : ℕ) :
  (A282161.Brun.translated m n N p).card ≤ 4
```

- `A282161.Brun.quantitative` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.quantitative {z B : ℕ} (hz : 2 ≤ z) (hb : B ≤ z) (s : ℕ) (h : z ^ 2048 ≤ 2 * (B + 10) ^ 4 * s) :
  z ^ 2020 ≤ s
```

- `A282161.Brun.many_avoid` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.many_avoid {z m : ℕ} (hz : 2 ≤ z) (hm : A282161.Root m) (n : ℕ) :
  ∃ S,
    z ^ 2020 ≤ S.card ∧
      ∀ i ∈ S, i < z ^ 2048 ∧ ∀ p ≤ z, A282161.Inert p → ¬m * A282161.Brun.scaleI (z ^ 2048) i ^ 4 ≡ 5 * n [MOD p]
```

### [`2026-12-15-03-Obstruct.lean`](lean/2026-12-15-03-Obstruct.lean)

**verified (not standalone, imports `AP.lean`).**

- `A282161.available` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.available (n : ℕ) (hn : 8388608 ≤ n) :
  ∃ t D k, A282161.Admissible t D ∧ 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n ∧ 3 * D ^ 2 ≤ k ∧ 0 < k
```

- `A282161.obstruction` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.obstruction {n t D k : ℕ} (hh : A282161.Hard n) (h1 : OMA.S_oeis_a282161.a n ≤ 1) (hp : A282161.Admissible t D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) (hb : 3 * D ^ 2 ≤ k) (hk : 0 < k) : ∃ p, A282161.Inert p ∧ p ∣ k ∧ p ^ 2 ≤ k
```

### [`2026-12-15-03-Pack.lean`](lean/2026-12-15-03-Pack.lean)

**verified (not standalone, imports `Criterion.lean`).**

- `A282161.Pack.sound` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.sound {m p r : ℕ} (hm : m ∈ A282161.seeds) (hp : A282161.Inert p) (hh : A282161.Hard (p ^ 4 * m))
  (h : A282161.Pack.ok m p r = true) : 1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.Pack.batch_ok` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.batch_ok {m r p N : ℕ} (hb : A282161.Pack.batch m N r = true) (hp : 11 ≤ p) (hu : p < N + 11) :
  ∃ c, A282161.Pack.ok m p c = true
```

### [`2026-12-15-03-Packed.lean`](lean/2026-12-15-03-Packed.lean)

**verified (not standalone, imports `Pack.lean`).**

- `A282161.Pack.cert23` · line 7 · verified · axioms `propext`

```lean
A282161.Pack.cert23 : A282161.Pack.batch 23 1014 A282161.Pack.data23 = true
```

- `A282161.Pack.cert28` · line 11 · verified · axioms `propext`

```lean
A282161.Pack.cert28 : A282161.Pack.batch 28 1014 A282161.Pack.data28 = true
```

- `A282161.Pack.cert79` · line 15 · verified · axioms `propext`

```lean
A282161.Pack.cert79 : A282161.Pack.batch 79 1014 A282161.Pack.data79 = true
```

- `A282161.Pack.cert119` · line 19 · verified · axioms `propext`

```lean
A282161.Pack.cert119 : A282161.Pack.batch 119 1014 A282161.Pack.data119 = true
```

- `A282161.Pack.cert191` · line 23 · verified · axioms `propext`

```lean
A282161.Pack.cert191 : A282161.Pack.batch 191 1014 A282161.Pack.data191 = true
```

- `A282161.Pack.cert223` · line 27 · verified · axioms `propext`

```lean
A282161.Pack.cert223 : A282161.Pack.batch 223 1014 A282161.Pack.data223 = true
```

- `A282161.Pack.cert263` · line 31 · verified · axioms `propext`

```lean
A282161.Pack.cert263 : A282161.Pack.batch 263 1014 A282161.Pack.data263 = true
```

- `A282161.Pack.cert463` · line 35 · verified · axioms `propext`

```lean
A282161.Pack.cert463 : A282161.Pack.batch 463 1014 A282161.Pack.data463 = true
```

- `A282161.Pack.cert703` · line 39 · verified · axioms `propext`

```lean
A282161.Pack.cert703 : A282161.Pack.batch 703 1014 A282161.Pack.data703 = true
```

- `A282161.Pack.cert860` · line 43 · verified · axioms `propext`

```lean
A282161.Pack.cert860 : A282161.Pack.batch 860 1014 A282161.Pack.data860 = true
```

- `A282161.Pack.cert1052` · line 47 · verified · axioms `propext`

```lean
A282161.Pack.cert1052 : A282161.Pack.batch 1052 1014 A282161.Pack.data1052 = true
```

- `A282161.Pack.bounded` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.bounded {m p : ℕ} (hm : m ∈ A282161.seeds) (h₀ : A282161.Hard m) (hp : A282161.Inert p) (hu : p ≤ 1024)
  (hh : A282161.Hard (p ^ 4 * m)) : 1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.Pack.remaining` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.remaining (hfree : ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M)
  (hseed :
    ∀ m ∈ A282161.seeds,
      A282161.Hard m →
        ∀ (p : ℕ), A282161.Inert p → 1024 < p → A282161.Hard (p ^ 4 * m) → 1 < OMA.S_oeis_a282161.a (p ^ 4 * m))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Product.lean`](lean/2026-12-15-03-Product.lean)

**verified (not standalone, imports `Reduction.lean`).**

- `A282161.root_test` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.root_test {K : ℕ} (h5 : K % 5 = 1 ∨ K % 5 = 4) (h8 : K % 8 = 5 ∨ K % 8 = 6) (h : ¬A282161.Blocked K) :
  A282161.RootUpToSquare K
```

- `A282161.not_blocked` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.not_blocked {K : ℕ} (hpos : 0 < K) (h : A282161.NoSmallInert K) : ¬A282161.Blocked K
```

- `A282161.pos_norm` · line 33 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.pos_norm {K u w : ℕ} (h8 : K % 8 = 5 ∨ K % 8 = 6) (h : u ^ 2 + 5 * w ^ 2 = K) : 0 < w
```

- `A282161.wide_norm` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.wide_norm {K D : ℕ} (h5 : K % 5 = 1 ∨ K % 5 = 4) (hroot : A282161.RootUpToSquare K)
  (hwide : 5 * (K / 5).sqrt ^ 2 + 4 * D ^ 2 ≤ K) : ∃ u w, u ^ 2 + 5 * w ^ 2 = K ∧ 2 * D ≤ u
```

- `A282161.even_sum_norm` · line 48 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.even_sum_norm {x y : ℕ} (h : 2 ∣ x ^ 2 + 5 * y ^ 2) : x % 2 = y % 2
```

- `A282161.parity` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.parity {a b x y : ℕ} (hab : a % 2 = b % 2) (hxy : x % 2 = y % 2) :
  2 ∣ a * x + 5 * b * y ∧ 2 ∣ (↑a * ↑y - ↑b * ↑x).natAbs
```

- `A282161.product_norm` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.product_norm {a b e m j D : ℕ} (he : e = 1 ∨ e = 2) (hm : a ^ 2 + 5 * b ^ 2 = e * m)
  (hwide : 4 * D ^ 2 * e ≤ min (a ^ 2) (5 * b ^ 2) * j) (h5 : e * j % 5 = 1 ∨ e * j % 5 = 4)
  (hroot : A282161.RootUpToSquare (e * j)) : ∃ u w, u ^ 2 + 5 * w ^ 2 = m * j ∧ 2 * D ≤ u
```

- `A282161.pass_code` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pass_code {n t D : ℕ} (h : A282161.Pass n t D) : ∃ c ∈ A282161.codes n, (c.1, c.2.1.natAbs) = (t, D)
```

- `A282161.pass_two` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pass_two {n t D t' D' : ℕ} (hh : A282161.Hard n) (h : A282161.Pass n t D) (h' : A282161.Pass n t' D')
  (hne : (t, D) ≠ (t', D')) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.reduce_to_two` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reduce_to_two
  (h : ∀ n ≥ 8388608, A282161.Hard n → ∃ t D t' D', A282161.Pass n t D ∧ A282161.Pass n t' D' ∧ (t, D) ≠ (t', D'))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Profile.lean`](lean/2026-12-15-03-Profile.lean)

**verified (not standalone, imports `SmallR.lean`).**

- `A282161.Sum.bad_blocked` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.bad_blocked {k : ℕ} (hk : 0 < k) (hc : A282161.Sum.chi k = 1) (hb : A282161.Sum.BadExp k) :
  A282161.Blocked k
```

- `A282161.Sum.row_data` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.row_data {n M : ℕ} {v : A282161.Sum.Mark} (h : A282161.Sum.kept n M v) :
  1 < A282161.Sum.oddRem n v ∧
    A282161.Sum.chi (A282161.Sum.oddRem n v) = 1 ∧
      Odd (A282161.Sum.oddRem n v) ∧
        ¬5 ∣ A282161.Sum.oddRem n v ∧
          A282161.Sum.R (A282161.Sum.oddRem n v) = 2 * A282161.Sum.shortSum (A282161.Sum.oddRem n v) ∧
            A282161.Sum.oddRem n v ∣ A282161.Sum.remN n v
```

- `A282161.Sum.unblocked` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.unblocked {n M : ℕ} {v : A282161.Sum.Mark} (h : A282161.Sum.kept n M v)
  (hb : ¬A282161.Blocked (A282161.Sum.oddRem n v)) : 1 ≤ A282161.Sum.shortSum (A282161.Sum.oddRem n v)
```

- `A282161.Sum.viable_bound` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.viable_bound {n : ℕ} (hh : A282161.Hard n) (M z : ℕ) :
  (A282161.Sum.viable n M z).card ≤ OMA.S_oeis_a282161.a n
```

- `A282161.Sum.unique_shape` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.unique_shape {n M : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) {v : A282161.Sum.Mark}
  (h : A282161.Sum.kept n M v) (hb : ¬A282161.Blocked (A282161.Sum.oddRem n v)) :
  A282161.Sum.Single (A282161.Sum.oddRem n v)
```

- `A282161.Sum.profile` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.profile {n z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n)
  (ha : OMA.S_oeis_a282161.a n ≤ 1) (M : ℕ) :
  max 2 (z ^ 2020) ≤ (A282161.Sum.screened n M z).card ∧
    (A282161.Sum.viable n M z).card ≤ 1 ∧
      ∀ v ∈ A282161.Sum.screened n M z,
        v ∈ A282161.Sum.viable n M z ∧ A282161.Sum.Single (A282161.Sum.oddRem n v) ∨
          ∃ g q p r,
            A282161.Sum.oddRem n v = g ^ 2 * q ∧
              Squarefree q ∧ A282161.Inert p ∧ A282161.Inert r ∧ p ≠ r ∧ p * r ∣ q ∧ z < p ∧ z < r
```

### [`2026-12-15-03-Quartic.lean`](lean/2026-12-15-03-Quartic.lean)

**verified (not standalone, imports `Direction.lean`).**

- `A282161.Box.dvd_three` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.dvd_three {g t x y z : ℕ} (hx : A282161.Box.roots g t x) (hy : A282161.Box.roots g t y)
  (hz : A282161.Box.roots g t z) : ↑g ∣ A282161.Box.p3 ↑x ↑y ↑z * A282161.Box.f3 ↑x ↑y ↑z
```

- `A282161.Box.dvd_four` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.dvd_four {g t x y z w : ℕ} (hx : A282161.Box.roots g t x) (hy : A282161.Box.roots g t y)
  (hz : A282161.Box.roots g t z) (hw : A282161.Box.roots g t w) : ↑g ∣ A282161.Box.p4 ↑x ↑y ↑z ↑w * (↑x + ↑y + ↑z + ↑w)
```

- `A282161.Box.dvd_five` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.dvd_five {g t x y z w v : ℕ} (hx : A282161.Box.roots g t x) (hy : A282161.Box.roots g t y)
  (hz : A282161.Box.roots g t z) (hw : A282161.Box.roots g t w) (hv : A282161.Box.roots g t v) :
  ↑g ∣ A282161.Box.p5 ↑x ↑y ↑z ↑w ↑v
```

- `A282161.Box.block_gap` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.block_gap {d x y : ℕ} (hd : 0 < d) (he : x / d = y / d) (hn : x ≠ y) :
  0 < (↑x - ↑y).natAbs ∧ (↑x - ↑y).natAbs < d
```

- `A282161.Box.pick` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.pick {S : Finset ℕ} {n : ℕ} (h : n < S.card) : ∃ x ∈ S, n ≤ (S.erase x).card
```

- `A282161.Box.block_count` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.block_count {g t d q : ℕ} (hd : 0 < d) (hg : 6 * d ^ 10 ≤ g) (S : Finset ℕ)
  (hS : ∀ x ∈ S, A282161.Box.roots g t x ∧ x / d = q) : S.card ≤ 4
```

- `A282161.Box.roots_count` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.roots_count {g t d R : ℕ} (hd : 0 < d) (hdR : d ≤ R) (hg : 6 * d ^ 10 ≤ g ∨ d = 1) (S : Finset ℕ)
  (hS : ∀ x ∈ S, A282161.Box.roots g t x ∧ x < R) : S.card * d ≤ 8 * R
```

### [`2026-12-15-03-Reduction.lean`](lean/2026-12-15-03-Reduction.lean)

**verified (not standalone, imports `Big.lean`, `Obstruct.lean`).**

- `A282161.many_goal` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.many_goal {n : ℕ} (h : 1 < OMA.S_oeis_a282161.a n) : A282161.GoalAt n
```

- `A282161.below` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.below (n : ℕ) (hn : 0 < n) (hu : n < 8388608) : A282161.GoalAt n
```

- `A282161.not_seed` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.not_seed {n : ℕ} (hn : 8388608 ≤ n) : n ∉ A282161.seeds
```

- `A282161.tail_iff` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.tail_iff : (∀ (n : ℕ), 0 < n → A282161.GoalAt n) ↔ ∀ n ≥ 8388608, A282161.Hard n → 1 < OMA.S_oeis_a282161.a n
```

- `A282161.two_bad_primes` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.two_bad_primes {q : ℕ} (hq : Squarefree q) (hj : jacobiSym (-5) q = 1) (hb : ¬A282161.Root q) :
  ∃ p r, A282161.Inert p ∧ A282161.Inert r ∧ p ≠ r ∧ p * r ∣ q
```

- `A282161.must_be_blocked` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.must_be_blocked {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) {t D k : ℕ}
  (ht : A282161.Test n t D k) : A282161.Blocked k
```

- `A282161.reduce_to_blocked` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reduce_to_blocked
  (h :
    ∀ n ≥ 8388608,
      A282161.Hard n → (∀ (t D k : ℕ), A282161.Test n t D k → A282161.Blocked k) → 1 < OMA.S_oeis_a282161.a n)
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-ReductionVector.lean`](lean/2026-12-15-03-ReductionVector.lean)

**verified (not standalone, imports `Totals.lean`).**

- `A282161.Sum.short` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.short (m : ℕ) (a b c : ℤ) (ha : 0 < a) (he : a * c - b ^ 2 = 5) (hb : a ≤ ↑m) :
  ∃ x y, A282161.Binary a b c x y = 1 ∨ A282161.Binary a b c x y = 2
```

- `A282161.Sum.Primitive.eqn` · line 33 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.eqn {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : r ^ 2 + 5 * s ^ 2 = ↑q
```

- `A282161.Sum.Primitive.prim` · line 34 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.prim {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : IsCoprime r s
```

- `A282161.Sum.Primitive.cod` · line 35 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.cod {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : IsCoprime (↑q) s
```

- `A282161.Sum.Primitive.root` · line 36 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.root {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : ↑q ∣ r - ↑b * s
```

- `A282161.Sum.vector` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.vector {q b : ℕ} (hq : 0 < q) (hb : q ∣ b ^ 2 + 5) (h5 : q % 5 = 1 ∨ q % 5 = 4) :
  ∃ r s, 0 ≤ r ∧ A282161.Sum.Primitive q b r s
```

- `A282161.Sum.mark_vector` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mark_vector {k : ℕ} {v : A282161.Sum.Mark} (hv : A282161.Sum.Fits k v) (h5 : k % 5 = 1 ∨ k % 5 = 4) :
  ∃ u w, ↑u ^ 2 + 5 * w ^ 2 = ↑k ∧ A282161.Sum.Tagged v u w
```

### [`2026-12-15-03-Remove.lean`](lean/2026-12-15-03-Remove.lean)

**verified (not standalone, imports `Jacob.lean`).**

- `A282161.Brun.avoid_list` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.avoid_list (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (m n : ℕ) (hm : A282161.Root m) :
  ∃ i < A282161.Brun.Rule.cutoff s.card ^ 2048, ∀ p ∈ s, ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.Brun.avoid_test` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.avoid_test {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p)
  (hn : A282161.Brun.cost (A282161.Brun.Rule.cutoff s.card) ≤ n) : ∃ t D k, A282161.Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `A282161.Brun.increased` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.increased {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (s : Finset ℕ)
  (hs : ∀ p ∈ s, A282161.Inert p) (hn : A282161.Brun.cost (A282161.Brun.Rule.cutoff s.card) ≤ n) :
  ∃ p ∉ s, A282161.Brun.candidates n p
```

- `A282161.Brun.candidate_count` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.candidate_count {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (j : ℕ)
  (hn : A282161.Brun.cost (A282161.Brun.Rule.cutoff j) ≤ n) : ∃ s, s.card = j + 1 ∧ ∀ p ∈ s, A282161.Brun.candidates n p
```

### [`2026-12-15-03-Rest.lean`](lean/2026-12-15-03-Rest.lean)

**verified (not standalone, imports `Axis.lean`).**

- `A282161.seed_pos` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.seed_pos {n : ℕ} (h : n ∈ A282161.seeds) : 0 < OMA.S_oeis_a282161.a n
```

- `A282161.seed_goal` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.seed_goal {n : ℕ} (h : n ∈ A282161.seeds) : A282161.GoalAt n
```

- `A282161.scale_goal` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_goal {n : ℕ} (h : A282161.GoalAt n) : A282161.GoalAt (16 * n)
```

- `A282161.easy_goal` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.easy_goal {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (he : ¬A282161.Hard n) : A282161.GoalAt n
```

- `A282161.finite_codes` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_codes {n : ℕ} (hn : A282161.Hard n) : (A282161.codes n).Finite
```

- `A282161.equivalence` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.equivalence : (∀ (n : ℕ), 0 < n → A282161.GoalAt n) ↔ A282161.Coverage
```

### [`2026-12-15-03-Rotor.lean`](lean/2026-12-15-03-Rotor.lean)

**verified (not standalone, imports `Least.lean`).**

- `A282161.Rotate.norm_prime` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.norm_prime {p : ℕ} (hp : Nat.Prime p) (hi : ¬A282161.Inert p) :
  ∃ r s e, (e = 1 ∨ e = 2) ∧ r ^ 2 + 5 * s ^ 2 = e * p
```

- `A282161.Rotate.rotor` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.rotor {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p) :
  ∃ h k, h ^ 2 + 5 * k ^ 2 = p ^ 2 ∧ 0 < k ∧ ¬p ∣ h
```

- `A282161.Rotate.twice` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.twice {p h k : ℕ} (hp : Nat.Prime p) (ho : Odd p) (he : h ^ 2 + 5 * k ^ 2 = p ^ 2) (hd : ¬p ∣ h) :
  (↑h ^ 2 - 5 * ↑k ^ 2).natAbs ^ 2 + 5 * (2 * h * k) ^ 2 = (p ^ 2) ^ 2 ∧ ¬p ∣ (↑h ^ 2 - 5 * ↑k ^ 2).natAbs
```

- `A282161.Rotate.wide_rotor` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.wide_rotor {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p) :
  ∃ H K q l, H ^ 2 + 5 * K ^ 2 = q ^ 2 ∧ p ∣ q ∧ q * l = p ^ 2 ∧ ¬p ∣ H ∧ q ≤ 2 * H
```

- `A282161.Rotate.wide_bound` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.wide_bound {H K q u w D : ℕ} (he : H ^ 2 + 5 * K ^ 2 = q ^ 2) (hh : q ≤ 2 * H) (hu : 2 * D ≤ u)
  (hw : 16 * D ≤ 4 * u + 15 * w) : 2 * D * q ≤ H * u + 5 * K * w
```

- `A282161.Rotate.rotate` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.rotate {p q H K u w : ℕ} (hp : Nat.Prime p) (hd : p ∣ q) (hh : ¬p ∣ H) (he : H ^ 2 + 5 * K ^ 2 = q ^ 2)
  (hn : ¬p ∣ u ^ 2 + 5 * w ^ 2) :
  ∃ v z, v = H * u + 5 * K * w ∧ v ^ 2 + 5 * z ^ 2 = q ^ 2 * (u ^ 2 + 5 * w ^ 2) ∧ 0 < z ∧ ¬p ∣ v
```

### [`2026-12-15-03-Rough.lean`](lean/2026-12-15-03-Rough.lean)

**verified (not standalone, imports `Avoid.lean`).**

- `A282161.Brun.tight` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.tight {n : ℕ} (hn : 8388608 ≤ n) : ∃ z, 1 ≤ z ∧ n < (z + 1) ^ 8242 ∧ (z = 1 ∨ A282161.Brun.cost z ≤ n)
```

- `A282161.Brun.preliminary` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.preliminary {n z : ℕ} (hz : 2 ≤ z) (hn : A282161.Brun.cost z ≤ n) :
  ∃ t D k, A282161.Test n t D k ∧ ∀ p ≤ z, A282161.Inert p → ¬p ∣ k
```

- `A282161.Brun.rough_test` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.rough_test {n : ℕ} (hn : 8388608 ≤ n) : ∃ t D k, A282161.Test n t D k ∧ A282161.Brun.Rough n k
```

- `A282161.Brun.length_limit` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.length_limit {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hr : A282161.Brun.Rough n k) (l : List ℕ)
  (hi : ∀ p ∈ l, A282161.Inert p) (hd : l.prod ∣ k) : l.length < 8242
```

- `A282161.Brun.rough_obstruction` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.rough_obstruction {n : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) :
  ∃ t D k, A282161.Test n t D k ∧ A282161.Brun.Rough n k ∧ A282161.Brun.FewInert k ∧ A282161.Blocked k
```

- `A282161.Brun.reduce_rough` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.reduce_rough
  (h :
    ∀ (n : ℕ),
      A282161.Critical n →
        (∃ t D k, A282161.Test n t D k ∧ A282161.Brun.Rough n k ∧ A282161.Brun.FewInert k ∧ A282161.Blocked k) →
          1 < OMA.S_oeis_a282161.a n)
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-Rounding.lean`](lean/2026-12-15-03-Rounding.lean)

**verified (not standalone, imports `Force.lean`).**

- `A282161.round_down` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.round_down (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (ha : P a) (N : ℕ) (hb : ∀ (x : ℕ), P x → x ≤ N) :
  ∃ x, x ≡ a [MOD d] ∧ P x ∧ ¬P (x + d)
```

- `A282161.round_up` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.round_up (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (N : ℕ) (hb : ∀ (x : ℕ), N ≤ x → P x) :
  ∃ x, x ≡ a [MOD d] ∧ P x ∧ (x = a ∨ ∃ y, x = y + d ∧ ¬P y)
```

- `A282161.residues` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.residues (N : ℕ) (hn : A282161.Hard N) : ∃ a b, a ≤ 4 ∧ b ≤ 7 ∧ (6 + 9 * a ^ 2 + 45 * b ^ 2) % 160 = 5 * N % 160
```

- `A282161.residue_step` · line 48 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.residue_step {N a b r s t : ℕ} (he : (6 + 9 * a ^ 2 + 45 * b ^ 2) % 160 = 5 * N % 160) (hr : r ≡ a [MOD 80])
  (hs : s ≡ b [MOD 16]) (ht : t ≡ 1 [MOD 40]) : (6 * t ^ 4 + 9 * r ^ 2 + 45 * s ^ 2) % 160 = 5 * N % 160
```

- `A282161.pair_of_one` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_of_one {n t r s : ℕ} (hn : A282161.Hard n) (ht : t ≡ 1 [MOD 40])
  (he : 6 * t ^ 4 + 9 * r ^ 2 + 45 * s ^ 2 = 5 * n) (hb : 3 * t ^ 4 ≤ r ^ 2) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.first_round` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.first_round {N a : ℕ} (hn : 8388608 ≤ N) (ha : a ≤ 4) :
  ∃ r, r ≡ a [MOD 80] ∧ 2000 ≤ r ∧ 9 * r ^ 2 + 6 ≤ 5 * N ∧ 5 * N < 9 * (r + 80) ^ 2 + 6
```

- `A282161.second_round` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.second_round {N r : ℕ} (hr : 2000 ≤ r) (he : 9 * r ^ 2 + 6 ≤ 5 * N) (hh : 5 * N < 9 * (r + 80) ^ 2 + 6) :
  ∃ t,
    t ≡ 1 [MOD 40] ∧
      3 * t ^ 4 ≤ r ^ 2 ∧
        t ^ 4 ≤ 250 * r ∧ 6 * t ^ 4 + 9 * r ^ 2 ≤ 5 * N ∧ 5 * N < 6 * t ^ 4 + 9 * r ^ 2 + 960 * (t + 40) ^ 3
```

- `A282161.round_bound` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.round_bound {B N r t : ℕ} (hB : 4 ≤ B) (hN : N ≤ B ^ 16) (he : 9 * r ^ 2 + 6 ≤ 5 * N) (ht : t ^ 4 ≤ 250 * r) :
  960 * (t + 40) ^ 3 ≤ 491520 * (B ^ 3) ^ 2
```

- `A282161.last_round` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.last_round {N b L U : ℕ} (hb : b ≤ 7) (hU : 64 ≤ U) (h : L ≤ 5 * N) (h' : 5 * N < L + 491520 * U ^ 2) :
  ∃ s, s ≡ b [MOD 16] ∧ 5 * N ≤ L + 45 * s ^ 2 ∧ L + 45 * s ^ 2 ≤ 5 * N + 155000 * U
```

- `A282161.nearby` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.nearby {N B : ℕ} (hN : 8388608 ≤ N) (hh : A282161.Hard N) (hb : 4 ≤ B) (hu : N ≤ B ^ 16) :
  ∃ m, N ≤ m ∧ m ≤ N + 31000 * B ^ 3 ∧ m ≡ N [MOD 32] ∧ 1 < OMA.S_oeis_a282161.a m
```

### [`2026-12-15-03-SeedRotate.lean`](lean/2026-12-15-03-SeedRotate.lean)

**verified (not standalone, imports `Rotor.lean`).**

- `A282161.Rotate.lift_pair` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.lift_pair {t D : ℕ} (hp : A282161.Pair t ↑D) {p : ℕ} (h : 0 < p) : A282161.Pair (p * t) ↑(p ^ 2 * D)
```

- `A282161.Rotate.distinct` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.distinct {n t u w v z : ℕ} (hh : A282161.Hard n) (hu : ∃ d, A282161.Good n t d u w)
  (hv : ∃ d, A282161.Good n t d v z) (hne : u ≠ v) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Rotate.wide_seed` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.wide_seed {m p t D u w : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p)
  (hh : A282161.Hard (p ^ 4 * m)) (ht : 0 < t) (htd : A282161.Pair t ↑D) (hw : 0 < w) (hu : 2 * D ≤ u)
  (hb : 16 * D ≤ 4 * u + 15 * w) (he : 5 * t ^ 4 + D ^ 2 + (u ^ 2 + 5 * w ^ 2) = 5 * m) (hn : ¬p ∣ u ^ 2 + 5 * w ^ 2) :
  1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.Rotate.code191` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.code191 {p u w : ℕ} (hp : 0 < p) (hw : 0 < w) (hu : 9 * p ^ 2 ≤ 2 * u) (hm : ↑u % 5 = 17 * ↑p ^ 2 % 5)
  (he : u ^ 2 + 5 * w ^ 2 = (p ^ 2) ^ 2 * 469) : ∃ d, A282161.Good (p ^ 4 * 191) (3 * p) d u w
```

- `A282161.Rotate.special191` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.special191 {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p)
  (hh : A282161.Hard (p ^ 4 * 191)) (hn : ¬p ∣ 469) : 1 < OMA.S_oeis_a282161.a (p ^ 4 * 191)
```

### [`2026-12-15-03-ShortSum.lean`](lean/2026-12-15-03-ShortSum.lean)

**verified (not standalone, imports `CountNorm.lean`).**

- `A282161.Sum.part` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.part {k : ℕ} (h₅ : k % 5 = 1 ∨ k % 5 = 4) (h₈ : k % 8 = 5 ∨ k % 8 = 6) :
  A282161.Sum.R k = A282161.Sum.R (A282161.Sum.oddPart k) ∧
    A282161.Sum.chi (A282161.Sum.oddPart k) = 1 ∧ (∀ (d : ℕ), d ^ 2 ≠ A282161.Sum.oddPart k) ∧ A282161.Sum.oddPart k ≤ k
```

- `A282161.Sum.complementary` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.complementary {m d : ℕ} (hm : A282161.Sum.chi m = 1) (hd : d ∈ m.divisors) :
  A282161.Sum.chi (m / d) = A282161.Sum.chi d
```

- `A282161.Sum.halve` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.halve {m : ℕ} (hm : A282161.Sum.chi m = 1) (hns : ∀ (d : ℕ), d ^ 2 ≠ m) :
  A282161.Sum.R m = 2 * A282161.Sum.shortSum m
```

### [`2026-12-15-03-Sieve.lean`](lean/2026-12-15-03-Sieve.lean)

**verified (not standalone, imports `Norm.lean`).**

- `A282161.symbol_one` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.symbol_one {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h8 : k % 8 = 5 ∨ k % 8 = 6) : jacobiSym (-5) k = 1
```

- `A282161.prime_root` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.prime_root {p : ℕ} (hp : Nat.Prime p) (h : ¬A282161.Inert p) : ∃ a, p ∣ a ^ 2 + 5
```

- `A282161.squarefree_root` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.squarefree_root (m : ℕ) (hm : Squarefree m) (h : ∀ (p : ℕ), A282161.Inert p → ¬p ∣ m) : ∃ b, m ∣ b ^ 2 + 5
```

- `A282161.root_of_avoid` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.root_of_avoid {k : ℕ} (h : ∀ (p : ℕ), A282161.Inert p → ¬p ∣ k) : A282161.RootUpToSquare k
```

- `A282161.small_inert` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.small_inert {k : ℕ} (hkpos : 0 < k) (hk : jacobiSym (-5) k = 1) {p : ℕ} (hp : A282161.Inert p) (hd : p ∣ k) :
  ∃ q, A282161.Inert q ∧ q ∣ k ∧ q ^ 2 ≤ k
```

- `A282161.inert_large` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.inert_large {p : ℕ} (hp : A282161.Inert p) : 5 < p
```

- `A282161.no_inert_root` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.no_inert_root {m : ℕ} (h : A282161.Root m) {p : ℕ} (hp : A282161.Inert p) : ¬p ∣ m
```

- `A282161.prime_progression` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.prime_progression {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (N : ℕ)
  (h : ∀ (p : ℕ), A282161.Inert p → p ∣ m → ¬p ∣ k) :
  ∃ j > N, ∀ (p : ℕ), A282161.Inert p → p ∣ k + m * j → jacobiSym (-5) (k + m * j) ≠ 1
```

### [`2026-12-15-03-Sift.lean`](lean/2026-12-15-03-Sift.lean)

**verified (not standalone, imports `Weight.lean`).**

- `A282161.Brun.Rule.base` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.base (f : A282161.Brun.Rule) (N M a : ℕ) (hm : 0 < M) : |f.diff N M a ∅| ≤ 1
```

- `A282161.Brun.Rule.sift_add` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.sift_add (f : A282161.Brun.Rule) (N M a : ℕ) (S : Finset ℕ) {p : ℕ} (co : M.Coprime p) :
  (f.sift N M a (insert p S)).card + ∑ r ∈ f.bad p, (f.sift N (M * p) (↑(Nat.chineseRemainder co a r)) S).card =
    (f.sift N M a S).card
```

- `A282161.Brun.Rule.recurrence` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.recurrence (f : A282161.Brun.Rule) (N M a : ℕ) {S : Finset ℕ} {p : ℕ} (co : M.Coprime p)
  (hp : p ∉ S) :
  f.diff N M a (insert p S) = f.diff N M a S - ∑ r ∈ f.bad p, f.diff N (M * p) (↑(Nat.chineseRemainder co a r)) S
```

- `A282161.Brun.Rule.expand` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.expand (f : A282161.Brun.Rule) {N M a p : ℕ} {S : Finset ℕ} {x y : ℝ} (co : M.Coprime p) (hp : p ∉ S)
  (h₁ : |f.diff N M a S| ≤ x) (h₂ : ∀ (r : ℕ), |f.diff N (M * p) r S| ≤ y) :
  |f.diff N M a (insert p S)| ≤ x + ↑(f.bad p).card * y
```

### [`2026-12-15-03-SmallR.lean`](lean/2026-12-15-03-SmallR.lean)

**verified (not standalone, imports `Beyond.lean`).**

- `A282161.Sum.prime_cases` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.prime_cases {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h5 : p ≠ 5) (e : ℕ) : A282161.Sum.Cases (p ^ e)
```

- `A282161.Sum.bad_extend` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.bad_extend {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) (h : A282161.Sum.BadExp m) :
  A282161.Sum.BadExp (m * n)
```

- `A282161.Sum.single_mul` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.single_mul {m n : ℕ} (hm : A282161.Sum.Single m) (hn : IsSquare n) : A282161.Sum.Single (m * n)
```

- `A282161.Sum.classify` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.classify {k : ℕ} (ho : Odd k) (hk : ¬5 ∣ k) : A282161.Sum.Cases k
```

### [`2026-12-15-03-Special.lean`](lean/2026-12-15-03-Special.lean)

**verified (not standalone, imports `SeedRotate.lean`).**

- `A282161.Rotate.explicit_two` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.explicit_two {n x y z w x' y' z' w' : ℕ} (h : OMA.S_oeis_a282161.P n x y z w)
  (h' : OMA.S_oeis_a282161.P n x' y' z' w') (hne : x ≠ x') : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Rotate.seed23_109` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed23_109 : 1 < OMA.S_oeis_a282161.a (109 ^ 4 * 23)
```

- `A282161.Rotate.seed28_67` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed28_67 : 1 < OMA.S_oeis_a282161.a (67 ^ 4 * 28)
```

- `A282161.Rotate.seed79_389` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed79_389 : 1 < OMA.S_oeis_a282161.a (389 ^ 4 * 79)
```

- `A282161.Rotate.seed119_541` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed119_541 : 1 < OMA.S_oeis_a282161.a (541 ^ 4 * 119)
```

- `A282161.Rotate.seed191_67` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed191_67 : 1 < OMA.S_oeis_a282161.a (67 ^ 4 * 191)
```

- `A282161.Rotate.seed223_1109` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed223_1109 : 1 < OMA.S_oeis_a282161.a (1109 ^ 4 * 223)
```

- `A282161.Rotate.seed263_829` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed263_829 : 1 < OMA.S_oeis_a282161.a (829 ^ 4 * 263)
```

- `A282161.Rotate.seed463_2309` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed463_2309 : 1 < OMA.S_oeis_a282161.a (2309 ^ 4 * 463)
```

- `A282161.Rotate.seed703_29` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed703_29 : 1 < OMA.S_oeis_a282161.a (29 ^ 4 * 703)
```

- `A282161.Rotate.seed860_487` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed860_487 : 1 < OMA.S_oeis_a282161.a (487 ^ 4 * 860)
```

- `A282161.Rotate.seed1052_607` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed1052_607 : 1 < OMA.S_oeis_a282161.a (607 ^ 4 * 1052)
```

- `A282161.Rotate.seed703_11` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed703_11 : 1 < OMA.S_oeis_a282161.a (11 ^ 4 * 703)
```

- `A282161.Rotate.split_seed` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.split_seed {m p : ℕ} (hm : m ∈ A282161.seeds) (hh : A282161.Hard m) (hp : Nat.Prime p) (ho : Odd p)
  (hi : ¬A282161.Inert p) (hl : 8388608 ≤ p ^ 4 * m) (h : A282161.Hard (p ^ 4 * m)) :
  1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

### [`2026-12-15-03-SumG.lean`](lean/2026-12-15-03-SumG.lean)

**verified (not standalone, imports `Quartic.lean`).**

- `A282161.Box.one_interval` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.one_interval {F : ℕ → ℕ} {C d a b : ℕ} (ha : 0 < a) (hb : b ≤ 1024 * a)
  (hF : ∀ g ∈ Finset.Ico a b, F g * g * d ≤ C) : (∑ g ∈ Finset.Ico a b, F g) * d ≤ 1024 * C
```

- `A282161.Box.large_divisors` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.large_divisors (F : ℕ → ℕ) (C M : ℕ) (hF : ∀ g < M, ∀ (d : ℕ), 0 < d → 6 * d ^ 10 ≤ g → F g * g * d ≤ C)
  (d : ℕ) (hd : 0 < d) : (∑ g ∈ Finset.Ico (6 * d ^ 10) M, F g) * d ≤ 2048 * C
```

- `A282161.Box.total_divisors` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.total_divisors (F : ℕ → ℕ) (C M : ℕ)
  (hF : ∀ g < M, 0 < g → ∀ (d : ℕ), 0 < d → 6 * d ^ 10 ≤ g ∨ d = 1 → F g * g * d ≤ C) :
  ∑ g ∈ Finset.Ico 1 M, F g ≤ 2053 * C
```

### [`2026-12-15-03-Totals.lean`](lean/2026-12-15-03-Totals.lean)

**verified (not standalone, imports `Lifts.lean`).**

- `A282161.Sum.pstep` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.pstep {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
  (A282161.Sum.labels (p ^ e)).card ≤ {v ∈ A282161.Sum.labels (p ^ (e + 2)) | ¬v.1 = 1}.card
```

- `A282161.Sum.prime_total` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.prime_total {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) (e : ℕ) :
  0 ≤ A282161.Sum.R (p ^ e) ∧ A282161.Sum.R (p ^ e) ≤ ↑(A282161.Sum.labels (p ^ e)).card
```

- `A282161.Sum.label_count` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.label_count {k : ℕ} (hk : ¬5 ∣ k) : 0 ≤ A282161.Sum.R k ∧ A282161.Sum.R k ≤ ↑(A282161.Sum.labels k).card
```

### [`2026-12-15-03-Weight.lean`](lean/2026-12-15-03-Weight.lean)

**verified (not standalone, imports `Band.lean`).**

- `A282161.Brun.Rule.size` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.size (self : A282161.Brun.Rule) (p : ℕ) : (self.bad p).card ≤ 4
```

- `A282161.Brun.Rule.small` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.small (self : A282161.Brun.Rule) (p r : ℕ) : r ∈ self.bad p → r < p
```

- `A282161.Brun.Rule.nonneg` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.nonneg (f : A282161.Brun.Rule) (p : ℕ) : 0 ≤ f.δ p
```

- `A282161.Brun.Rule.half` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.half (f : A282161.Brun.Rule) {p : ℕ} (hp : A282161.Brun.valid p) : f.δ p ≤ 1 / 2
```

- `A282161.Brun.Rule.weight_pos` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.weight_pos (f : A282161.Brun.Rule) {S : Finset ℕ} (h : ∀ p ∈ S, A282161.Brun.valid p) : 0 < f.W S
```

- `A282161.Brun.Rule.weight_le` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.weight_le (f : A282161.Brun.Rule) (S : Finset ℕ) (h : ∀ p ∈ S, A282161.Brun.valid p) : f.W S ≤ 1
```

- `A282161.Brun.Rule.one_le` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.one_le (f : A282161.Brun.Rule) (S : Finset ℕ) : 1 ≤ f.F S
```

- `A282161.Brun.Rule.bound` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.bound (f : A282161.Brun.Rule) {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
  (h : ∀ p ∈ S, A282161.Brun.valid p ∧ L < p ∧ p ≤ L ^ 2) : f.F S ≤ 2 ^ 192 * f.W S
```

### [`2026-12-15-03-Width.lean`](lean/2026-12-15-03-Width.lean)

**verified (not standalone, imports `Numerous.lean`).**

- `A282161.Sum.wide` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.wide {n t : ℕ} (hw : 10 * t ^ 4 + 5 ≤ 10 * n.sqrt) (hc : A282161.Sum.clearLine n t) (w : ℕ)
  (h₁ : 5 * w ^ 2 < 5 * n - 6 * t ^ 4) (h₂ : 5 * n - 6 * t ^ 4 < 5 * w ^ 2 + 4 * (t ^ 2) ^ 2) : False
```

- `A282161.Sum.line_kept` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.line_kept {n t : ℕ} (hh : A282161.Hard n) (ht : Odd t) (h5 : ¬5 ∣ t) (hw : 10 * t ^ 4 + 5 ≤ 10 * n.sqrt)
  (hc : A282161.Sum.clearLine n t) (M : ℕ) :
  A282161.Sum.line t ∈ A282161.Sum.lines n M ∧ A282161.Sum.remN n (A282161.Sum.line t) + 6 * t ^ 4 = 5 * n
```

### [`2026-12-15-03-bench.lean`](lean/2026-12-15-03-bench.lean)

**verified.**

No named theorems or lemmas found.

### [`2026-12-15-03-cap.lean`](lean/2026-12-15-03-cap.lean)

**verified.**

No named theorems or lemmas found.

### [`2026-12-15-03-checks.lean`](lean/unverified/2026-12-15-03-checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ModEq.eq_zero_of_dvd`

No named theorems or lemmas found.

### [`2026-12-15-03-crt.lean`](lean/2026-12-15-03-crt.lean)

**verified.**

- `Obstruction.inert` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Obstruction.inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5)
```

- `Obstruction.inert_dvd` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Obstruction.inert_dvd {p u w : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (e : p ∣ u ^ 2 + 5 * w ^ 2) :
  p ^ 2 ∣ u ^ 2 + 5 * w ^ 2
```

### [`2026-12-15-03-draft.lean`](lean/unverified/2026-12-15-03-draft.lean)

**unverified — fails.**

First error

> unsolved goals
> case hfree
> ⊢ ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M
> 
> case hseed
> ⊢ ∀ m ∈ A282161.seeds,
>     A282161.Hard m → ∀ (p : ℕ), A282161.Inert p → 1024 < p → A282161.Hard (p ^ 4 * m) → 1 < S_oeis_a282161.a (p ^ 4 * m)

- `round_ex` · line 14 · unverified · axioms unavailable

```lean
theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a
```

- `red` · line 21 · unverified · axioms unavailable

```lean
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f
```

- `of_sqrt` · line 85 · unverified · axioms unavailable

```lean
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `sqrt_of_jac` · line 97 · unverified · axioms unavailable

```lean
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s
```

- `jacE` · line 109 · unverified · axioms unavailable

```lean
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1
```

- `jacO` · line 124 · unverified · axioms unavailable

```lean
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1
```

- `cop4` · line 148 · unverified · axioms unavailable

```lean
theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4
```

- `caseE` · line 155 · unverified · axioms unavailable

```lean
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `caseO` · line 182 · unverified · axioms unavailable

```lean
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `three_squares` · line 221 · unverified · axioms unavailable

```lean
theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `finite_reps` · line 256 · unverified · axioms unavailable

```lean
lemma finite_reps (n : ℕ) : (reps n).Finite
```

- `square8` · line 265 · unverified · axioms unavailable

```lean
lemma square8 (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4
```

- `even_of_eight` · line 270 · unverified · axioms unavailable

```lean
lemma even_of_eight {x y z w : ℕ} (e : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `even_of_four` · line 279 · unverified · axioms unavailable

```lean
lemma even_of_four {y z w : ℕ} (e : 4 ∣ y^2+z^2+w^2) :
    2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `cancel_sq16` · line 287 · unverified · axioms unavailable

```lean
lemma cancel_sq16 {b : ℤ} (hb : IsSquare (16*b)) : IsSquare b
```

- `scale_mem` · line 297 · unverified · axioms unavailable

```lean
lemma scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16*n)
```

- `scale_surj` · line 306 · unverified · axioms unavailable

```lean
lemma scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16*n)) :
    ∃ u ∈ reps n, scale u = v
```

- `count_scale` · line 325 · unverified · axioms unavailable

```lean
theorem count_scale (n : ℕ) : a (16*n) = a n
```

- `no_three` · line 334 · unverified · axioms unavailable

```lean
lemma no_three {r s u n : ℕ} (h : Hard n) (e : r^2+s^2+u^2=n) : False
```

- `first_pos` · line 347 · unverified · axioms unavailable

```lean
lemma first_pos {n x y z w : ℕ} (h : Hard n) (p : P n x y z w) : 0 < x
```

- `pair_iff` · line 355 · unverified · axioms unavailable

```lean
lemma pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) :
    Pair t d ↔ IsSquare ((12*(t:ℤ)^2)^2 + (5*d)^2)
```

- `norm_iff` · line 384 · unverified · axioms unavailable

```lean
lemma norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d=(y:ℤ)-2*z) (hu : u=2*y+z) :
    shift t d + (u^2 + 5*w^2) = 5*n ↔ (t*t)^2+y^2+z^2+w^2=n
```

- `encode_mem` · line 392 · unverified · axioms unavailable

```lean
lemma encode_mem {n : ℕ} (hn : Hard n) {v : Quad} (hv : v ∈ reps n) :
    encode v ∈ codes n
```

- `encode_inj` · line 407 · unverified · axioms unavailable

```lean
lemma encode_inj {n : ℕ} {v v' : Quad} (hv : v ∈ reps n) (hv' : v' ∈ reps n)
    (he : encode v = encode v') : v = v'
```

- `encode_surj` · line 420 · unverified · axioms unavailable

```lean
lemma encode_surj {n : ℕ} {c : Code} (hc : c ∈ codes n) :
    ∃ v ∈ reps n, encode v = c
```

- `count_codes` · line 439 · unverified · axioms unavailable

```lean
theorem count_codes {n : ℕ} (hn : Hard n) : a n = (codes n).ncard
```

- `inert` · line 451 · unverified · axioms unavailable

```lean
lemma inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5 : ZMod p)
```

- `inert_dvd` · line 464 · unverified · axioms unavailable

```lean
lemma inert_dvd {p u w : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (e : p ∣ u^2+5*w^2) : p^2 ∣ u^2+5*w^2
```

- `omit_shift` · line 480 · unverified · axioms unavailable

```lean
lemma omit_shift {p s k : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (hk : k ≡ s + p [MOD p^2]) (u w : ℕ) : s + (u^2 + 5*w^2) ≠ k
```

- `avoid` · line 489 · unverified · axioms unavailable

```lean
lemma avoid (S : Finset ℕ) (r : ℕ) :
    ∃ m a : ℕ, 0 < m ∧ ∀ k : ℕ, k ≡ a [MOD m] →
    k ≡ 5*r [MOD 160] ∧ ∀ s ∈ S, ∀ u w : ℕ, s + (u^2+5*w^2) ≠ k
```

- `large_gap` · line 510 · unverified · axioms unavailable

```lean
lemma large_gap (B N r : ℕ) :
    ∃ n > N, n ≡ r [MOD 32] ∧ ∀ s ≤ B, ∀ u w : ℕ, s+(u^2+5*w^2) ≠ 5*n
```

- `shift_bound` · line 521 · unverified · axioms unavailable

```lean
lemma shift_bound {t B : ℕ} {d : ℤ} (h : Pair t d) (ht : t*t ≤ B) :
    shift t d ≤ 5*B^2 + (144*B^2)^2
```

- `no_bounded_first` · line 536 · unverified · axioms unavailable

```lean
theorem no_bounded_first (B N r : ℕ) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD 32] ∧ ∀ x y z w, P n x y z w → B < x
```

- `ternary` · line 556 · unverified · axioms unavailable

```lean
lemma ternary {r s t n : ℕ} (ht : 0 < t) (he : r^2+s^2+t^2=n) :
    (0,r,s,t) ∈ reps n
```

- `unique_rep` · line 561 · unverified · axioms unavailable

```lean
lemma unique_rep {n : ℕ} (h : a n = 1) {v v' : Quad} (hv : v ∈ reps n)
    (hv' : v' ∈ reps n) : v = v'
```

- `pos_last` · line 568 · unverified · axioms unavailable

```lean
lemma pos_last {n : ℕ} (hn : 0 < n) (h : ∃ r s t : ℕ, r^2+s^2+t^2=n) :
    ∃ r s t : ℕ, 0 < t ∧ r^2+s^2+t^2=n
```

- `unique_shape` · line 577 · unverified · axioms unavailable

```lean
lemma unique_shape {n r s t : ℕ} (h : a n = 1) (ht : 0 < t) (e : r^2+s^2+t^2=n) :
    ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ n = (k*t)^2+(k*t)^2+t^2
```

- `unique_coord` · line 589 · unverified · axioms unavailable

```lean
lemma unique_coord {n j t : ℕ} (h : a n = 1) (ht : 0 < t) (e : j^2+j^2+t^2=n)
    {x y z : ℕ} (hs : x^2+y^2+z^2=n) : x = j ∨ x = t
```

- `odd_factor` · line 604 · unverified · axioms unavailable

```lean
lemma odd_factor {t : ℕ} (ht : 2 < t) (hd : ¬ 4 ∣ t) :
    ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 0 < m ∧ t = p*m
```

- `vector` · line 617 · unverified · axioms unavailable

```lean
lemma vector {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ a b c : ℤ, a^2+b^2+c^2=2*p ∧ -(p:ℤ) < a^2-p ∧ a^2-p < p ∧ a^2-p ≠ 0
```

- `reflect` · line 634 · unverified · axioms unavailable

```lean
lemma reflect {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) (hk01 : k=0 ∨ k=1) :
    ∃ x y z : ℕ, x^2+y^2+z^2=(k*p)^2+(k*p)^2+p^2 ∧ x ≠ k*p ∧ x ≠ p
```

- `unique_small` · line 671 · unverified · axioms unavailable

```lean
lemma unique_small {n t k : ℕ} (h : a n = 1) (ht : 0 < t)
    (hd : ¬16 ∣ n) (hk : k=0 ∨ k=1) (e : n=(k*t)^2+(k*t)^2+t^2) : n = 1
```

- `easy` · line 702 · unverified · axioms unavailable

```lean
theorem easy {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (h : ¬Hard n) :
    0 < a n ∧ (a n = 1 → n=1)
```

- `seed_pos` · line 727 · unverified · axioms unavailable

```lean
lemma seed_pos {n : ℕ} (h : n ∈ seeds) : 0 < a n
```

- `seed_goal` · line 744 · unverified · axioms unavailable

```lean
lemma seed_goal {n : ℕ} (h : n ∈ seeds) : GoalAt n
```

- `scale_goal` · line 747 · unverified · axioms unavailable

```lean
lemma scale_goal {n : ℕ} (h : GoalAt n) : GoalAt (16*n)
```

- `easy_goal` · line 755 · unverified · axioms unavailable

```lean
lemma easy_goal {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (he : ¬Hard n) : GoalAt n
```

- `finite_codes` · line 759 · unverified · axioms unavailable

```lean
lemma finite_codes {n : ℕ} (_hn : Hard n) : (codes n).Finite
```

- `equivalence` · line 767 · unverified · axioms unavailable

```lean
theorem equivalence : (∀ n : ℕ, 0 < n → GoalAt n) ↔ Coverage
```

- `binary_reduce` · line 800 · unverified · axioms unavailable

```lean
lemma binary_reduce (m : ℕ) (a b c x y : ℤ) (ha : 0 < a) (he : a*c-b^2=5)
    (hb : a ≤ m) :
    ∃ r s : ℤ, r^2+5*s^2=Binary a b c x y ∨ r^2+5*s^2=2*Binary a b c x y
```

- `residue5` · line 836 · unverified · axioms unavailable

```lean
lemma residue5 (x : ℤ) : x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4
```

- `root_norm` · line 845 · unverified · axioms unavailable

```lean
lemma root_norm {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : Root k) :
    ∃ r s : ℕ, r^2+5*s^2=k
```

- `norm_of_root` · line 857 · unverified · axioms unavailable

```lean
lemma norm_of_root {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : RootUpToSquare k) :
    ∃ r s : ℕ, r^2+5*s^2=k
```

- `two_norms` · line 868 · unverified · axioms unavailable

```lean
lemma two_norms {k D : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (hb : 3*D^2 ≤ k) (h : ∃ r s : ℕ, r^2+5*s^2=k) :
    ∃ u w v z : ℕ, u^2+5*w^2=9*k ∧ v^2+5*z^2=9*k ∧
    0<w ∧ 0<z ∧ 2*D≤u ∧ 2*D≤v ∧ u≠v
```

- `choose_sign` · line 907 · unverified · axioms unavailable

```lean
lemma choose_sign {n t D u w : ℕ} (ht : 0 < t) (hp : Pair t D) (hw : 0 < w)
    (hb : 2*D ≤ u) (he : 5*t^4+D^2+(u^2+5*w^2)=5*n) :
    ∃ d : ℤ, Good n t d u w
```

- `two_of_norm` · line 922 · unverified · axioms unavailable

```lean
lemma two_of_norm {n t D k : ℕ} (hn : Hard n) (ht : 0 < t) (hp : Pair t D)
    (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (h : ∃ r s : ℕ, r^2+5*s^2=k) : 1 < a n
```

- `odd_pow` · line 933 · unverified · axioms unavailable

```lean
lemma odd_pow {t : ℕ} (ht : Odd t) : t^2%8=1 ∧ t^4%8=1
```

- `sufficient` · line 939 · unverified · axioms unavailable

```lean
theorem sufficient {n t D k : ℕ} (hn : Hard n) (ht : Odd t) (hd : Odd D) (h5d : ¬5 ∣ D)
    (hp : Pair t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h : RootUpToSquare k) : 1 < a n
```

- `symbol_one` · line 961 · unverified · axioms unavailable

```lean
lemma symbol_one {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6) :
    J(-5 | k) = 1
```

- `prime_root` · line 973 · unverified · axioms unavailable

```lean
lemma prime_root {p : ℕ} (hp : p.Prime) (h : ¬Inert p) : ∃ a : ℕ, p ∣ a^2+5
```

- `squarefree_root` · line 984 · unverified · axioms unavailable

```lean
lemma squarefree_root (m : ℕ) (hm : Squarefree m)
    (h : ∀ p : ℕ, Inert p → ¬p ∣ m) : ∃ b : ℕ, m ∣ b^2+5
```

- `root_of_avoid` · line 1000 · unverified · axioms unavailable

```lean
lemma root_of_avoid {k : ℕ} (h : ∀ p : ℕ, Inert p → ¬p ∣ k) : RootUpToSquare k
```

- `small_inert` · line 1005 · unverified · axioms unavailable

```lean
lemma small_inert {k : ℕ} (hkpos : 0 < k) (hk : J(-5 | k) = 1) {p : ℕ} (hp : Inert p) (hd : p ∣ k) :
    ∃ q : ℕ, Inert q ∧ q ∣ k ∧ q^2 ≤ k
```

- `inert_large` · line 1018 · unverified · axioms unavailable

```lean
lemma inert_large {p : ℕ} (hp : Inert p) : 5 < p
```

- `no_inert_root` · line 1025 · unverified · axioms unavailable

```lean
lemma no_inert_root {m : ℕ} (h : Root m) {p : ℕ} (hp : Inert p) : ¬p ∣ m
```

- `prime_progression` · line 1034 · unverified · axioms unavailable

```lean
lemma prime_progression {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (N : ℕ)
    (h : ∀ p : ℕ, Inert p → p ∣ m → ¬p ∣ k) :
    ∃ j > N, ∀ p : ℕ, Inert p → p ∣ k + m*j → J(-5 | k+m*j) ≠ 1
```

- `shifts9` · line 1072 · unverified · axioms unavailable

```lean
lemma shifts9 (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9
```

- `pair_scale` · line 1097 · unverified · axioms unavailable

```lean
lemma pair_scale {t D : ℕ} (h : Admissible t D) {c : ℕ} (hc : c ≡ 1 [MOD 90]) :
    Admissible (t*c) (D*c^2)
```

- `inert90` · line 1113 · unverified · axioms unavailable

```lean
lemma inert90 {p : ℕ} (hp : Inert p) : ¬p ∣ 90
```

- `multiplier` · line 1121 · unverified · axioms unavailable

```lean
lemma multiplier (M r : ℕ) (hM : 0 < M) :
    ∃ c : ℕ, c ≡ 1 [MOD 90] ∧ ∀ p : ℕ, Inert p → p ∣ M → (p ∣ c ↔ ¬p ∣ r)
```

- `local_shift` · line 1142 · unverified · axioms unavailable

```lean
lemma local_shift (M r : ℕ) (hM : 0 < M) :
    ∃ t D : ℕ, Admissible t D ∧ (5*t^4+D^2)%9=(5*r)%9 ∧
      ∀ p : ℕ, Inert p → p ∣ M → (p ∣ 5*t^4+D^2 ↔ ¬p ∣ r)
```

- `arrange` · line 1157 · unverified · axioms unavailable

```lean
lemma arrange (M r : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ t D n k : ℕ, Admissible t D ∧ Hard n ∧ n ≡ r [MOD M] ∧
    5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k ∧
    ∀ p : ℕ, Inert p → p ∣ 160*M → ¬p ∣ k
```

- `k_symbol` · line 1193 · unverified · axioms unavailable

```lean
lemma k_symbol {n t D k : ℕ} (hn : Hard n) (hp : Admissible t D)
    (he : 5*t^4+D^2+9*k=5*n) : J(-5 | k) = 1
```

- `arbitrarily_large` · line 1206 · unverified · axioms unavailable

```lean
theorem arbitrarily_large (M r N : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD M] ∧ Hard n ∧ 1 < a n
```

- `combine_sound` · line 1236 · unverified · axioms unavailable

```lean
lemma combine_sound {a b : Mask} {A B C : Quad → Prop}
    (ha : Sound a A) (hb : Sound b B)
    (hA : ∀ v, A v → C v) (hB : ∀ v, B v → C v) (hd : ∀ v, A v → B v → False) :
    Sound (combine a b) C
```

- `sqBit` · line 1260 · unverified · axioms unavailable

```lean
lemma sqBit {w n : ℕ} (h : (sqMask w).testBit n = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=n
```

- `point_sound` · line 1284 · unverified · axioms unavailable

```lean
lemma point_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (onePoint w l i) (fun v => key v = tag l ∧ v.2.2.1 = l.2.2.1+i)
```

- `line_sound` · line 1307 · unverified · axioms unavailable

```lean
lemma line_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (lineMask w l i) (fun v => key v = tag l ∧ v.2.2.1 < l.2.2.1+i)
```

- `cover_sound` · line 1321 · unverified · axioms unavailable

```lean
lemma cover_sound (w : ℕ) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : Sound (cover w ls) (fun v => key v ∈ ls.map tag)
```

- `need_bit` · line 1337 · unverified · axioms unavailable

```lean
lemma need_bit (b n : ℕ) (hn : n < 32*2^b) (hh : Hard n) :
    (need b).testBit n = true
```

- `exempt_mem` · line 1355 · unverified · axioms unavailable

```lean
lemma exempt_mem {ls : List ℕ} {n : ℕ} (h : (exempt ls).testBit n = true) : n ∈ ls
```

- `verified_sound` · line 1371 · unverified · axioms unavailable

```lean
lemma verified_sound {b w : ℕ} {ls : List Line} (hc : Verified b w ls) (n : ℕ)
    (hn : n < 32*2^b) (hh : Hard n) (hs : n ∉ seeds) : 1 < a n
```

- `checked` · line 1444 · unverified · axioms unavailable

```lean
lemma checked : Verified 14 724 lines
```

- `interval` · line 1448 · unverified · axioms unavailable

```lean
theorem interval (n : ℕ) (hn : n < 524288) (hh : Hard n) (hs : n ∉ seeds) :
    1 < OMA.S_oeis_a282161.a n
```

- `wBits_sound` · line 1461 · unverified · axioms unavailable

```lean
lemma wBits_sound {d w k : ℕ} (h : (wBits d w).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=32*k+d
```

- `cached_eq` · line 1485 · unverified · axioms unavailable

```lean
lemma cached_eq (d k : ℕ) (h : (cached d).testBit k = true) : (wBits d 2896).testBit k = true
```

- `unit_sound` · line 1493 · unverified · axioms unavailable

```lean
lemma unit_sound {r b k : ℕ} (hr : r < 32) (h : (unitBits r b).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ b+j^2=32*k+r
```

- `addOne_eq` · line 1501 · unverified · axioms unavailable

```lean
lemma addOne_eq (m : ℕ) (a : Mask) : addOne m a = combine (m,0) a
```

- `pat_sound` · line 1510 · unverified · axioms unavailable

```lean
lemma pat_sound {r : ℕ} (hr : r < 32) (b u k i : ℕ) :
    let F
```

- `findPat_eq` · line 1539 · unverified · axioms unavailable

```lean
lemma findPat_eq (r b u : ℕ) (ls : List (ℕ × ℕ)) : findPat r b u ls = pat r b u 1176
```

- `lane_point` · line 1568 · unverified · axioms unavailable

```lean
lemma lane_point {r k : ℕ} {l : Line} (hl : ok l = true)
    (hk : start l/32 ≤ k) {i : ℕ}
    (h : ∃ w : ℕ, 0 < w ∧ start l%32+2*slope l*i+5*i^2+w^2=32*(k-start l/32)+r) :
    ∃ v ∈ reps (32*k+r), key v = tag l ∧ v.2.2.1 = l.2.2.1+i
```

- `lane_sound` · line 1586 · unverified · axioms unavailable

```lean
lemma lane_sound {r : ℕ} (hr : r < 32) {l : Line} (hl : ok l = true) :
    At r (laneMask r l) (fun v => key v = tag l)
```

- `lane_cover_sound` · line 1603 · unverified · axioms unavailable

```lean
lemma lane_cover_sound {r : ℕ} (hr : r < 32) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : At r (laneCover r ls) (fun v => key v ∈ ls.map tag)
```

- `extract_bit` · line 1628 · unverified · axioms unavailable

```lean
lemma extract_bit {x k lo hi : ℕ} (hk : lo ≤ k) (hk' : k < hi)
    (e : (x ||| ((1 <<< lo)-1)) % (1 <<< hi) = (1 <<< hi)-1) :
    x.testBit k = true
```

- `lane_interval` · line 1635 · unverified · axioms unavailable

```lean
lemma lane_interval {r : ℕ} {ls : List Line} (hr : r < 32)
    (cert : ls.all ok = true ∧ (ls.map tag).Nodup ∧
    ((laneCover r ls).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1)
    {k : ℕ} (hk : 16384 ≤ k) (hk' : k < 262144) : 1 < a (32*k+r)
```

- `lane7` · line 1713 · unverified · axioms unavailable

```lean
lemma lane7 : rows7.all ok = true ∧ (rows7.map tag).Nodup ∧
    ((laneCover 7 rows7).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane15` · line 1785 · unverified · axioms unavailable

```lean
lemma lane15 : rows15.all ok = true ∧ (rows15.map tag).Nodup ∧
    ((laneCover 15 rows15).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane23` · line 1857 · unverified · axioms unavailable

```lean
lemma lane23 : rows23.all ok = true ∧ (rows23.map tag).Nodup ∧
    ((laneCover 23 rows23).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane28` · line 1923 · unverified · axioms unavailable

```lean
lemma lane28 : rows28.all ok = true ∧ (rows28.map tag).Nodup ∧
    ((laneCover 28 rows28).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane31` · line 1995 · unverified · axioms unavailable

```lean
lemma lane31 : rows31.all ok = true ∧ (rows31.map tag).Nodup ∧
    ((laneCover 31 rows31).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `big_interval` · line 2000 · unverified · axioms unavailable

```lean
theorem big_interval {n : ℕ} (hh : Hard n) (hs : n ∉ seeds) (hn : n < 8388608) :
    1 < OMA.S_oeis_a282161.a n
```

- `available` · line 2021 · unverified · axioms unavailable

```lean
lemma available (n : ℕ) (hn : 8388608 ≤ n) :
    ∃ t D k : ℕ, Admissible t D ∧ 5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k
```

- `obstruction` · line 2062 · unverified · axioms unavailable

```lean
lemma obstruction {n t D k : ℕ} (hh : Hard n) (h1 : a n ≤ 1)
    (hp : Admissible t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k) (hk : 0 < k) :
    ∃ p : ℕ, Inert p ∧ p ∣ k ∧ p^2 ≤ k
```

- `many_goal` · line 2075 · unverified · axioms unavailable

```lean
lemma many_goal {n : ℕ} (h : 1 < a n) : GoalAt n
```

- `below` · line 2078 · unverified · axioms unavailable

```lean
theorem below (n : ℕ) (hn : 0 < n) (hu : n < 8388608) : GoalAt n
```

- `not_seed` · line 2090 · unverified · axioms unavailable

```lean
lemma not_seed {n : ℕ} (hn : 8388608 ≤ n) : n ∉ seeds
```

- `tail_iff` · line 2093 · unverified · axioms unavailable

```lean
theorem tail_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n ≥ 8388608, Hard n → 1 < a n)
```

- `two_bad_primes` · line 2110 · unverified · axioms unavailable

```lean
lemma two_bad_primes {q : ℕ} (hq : Squarefree q) (hj : J(-5 | q) = 1)
    (hb : ¬Root q) : ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q
```

- `must_be_blocked` · line 2128 · unverified · axioms unavailable

```lean
lemma must_be_blocked {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {t D k : ℕ} (ht : Test n t D k) : Blocked k
```

- `reduce_to_blocked` · line 2147 · unverified · axioms unavailable

```lean
theorem reduce_to_blocked
    (h : ∀ n ≥ 8388608, Hard n →
      (∀ t D k, Test n t D k → Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `root_test` · line 2164 · unverified · axioms unavailable

```lean
lemma root_test {K : ℕ} (h5 : K%5=1 ∨ K%5=4) (h8 : K%8=5 ∨ K%8=6)
    (h : ¬Blocked K) : RootUpToSquare K
```

- `not_blocked` · line 2180 · unverified · axioms unavailable

```lean
lemma not_blocked {K : ℕ} (hpos : 0 < K) (h : NoSmallInert K) : ¬Blocked K
```

- `pos_norm` · line 2188 · unverified · axioms unavailable

```lean
lemma pos_norm {K u w : ℕ} (h8 : K%8=5 ∨ K%8=6) (h : u^2+5*w^2=K) :
    0 < w
```

- `wide_norm` · line 2195 · unverified · axioms unavailable

```lean
lemma wide_norm {K D : ℕ} (h5 : K%5=1 ∨ K%5=4)
    (hroot : RootUpToSquare K)
    (hwide : 5*(K/5).sqrt^2+4*D^2 ≤ K) :
    ∃ u w : ℕ, u^2+5*w^2=K ∧ 2*D ≤ u
```

- `even_sum_norm` · line 2203 · unverified · axioms unavailable

```lean
lemma even_sum_norm {x y : ℕ} (h : 2 ∣ x^2+5*y^2) : x%2=y%2
```

- `parity` · line 2212 · unverified · axioms unavailable

```lean
lemma parity {a b x y : ℕ} (hab : a%2=b%2) (hxy : x%2=y%2) :
    2 ∣ a*x+5*b*y ∧ 2 ∣ ((a:ℤ)*y-b*x).natAbs
```

- `product_norm` · line 2220 · unverified · axioms unavailable

```lean
lemma product_norm {a b e m j D : ℕ} (he : e=1 ∨ e=2) (hm : a^2+5*b^2=e*m)
    (hwide : 4*D^2*e ≤ min (a^2) (5*b^2)*j)
    (h5 : (e*j)%5=1 ∨ (e*j)%5=4) (hroot : RootUpToSquare (e*j)) :
    ∃ u w : ℕ, u^2+5*w^2=m*j ∧ 2*D ≤ u
```

- `pass_code` · line 2261 · unverified · axioms unavailable

```lean
lemma pass_code {n t D : ℕ} (h : Pass n t D) :
    ∃ c ∈ codes n, (c.1,c.2.1.natAbs)=(t,D)
```

- `pass_two` · line 2275 · unverified · axioms unavailable

```lean
lemma pass_two {n t D t' D' : ℕ} (hh : Hard n) (h : Pass n t D) (h' : Pass n t' D')
    (hne : (t,D) ≠ (t',D')) : 1 < a n
```

- `reduce_to_two` · line 2283 · unverified · axioms unavailable

```lean
theorem reduce_to_two (h : ∀ n ≥ 8388608, Hard n →
    ∃ t D t' D' : ℕ, Pass n t D ∧ Pass n t' D' ∧ (t,D) ≠ (t',D')) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `exp_vanish` · line 2300 · unverified · axioms unavailable

```lean
lemma exp_vanish {ι : Type} (s : Finset ι) (c z : ι → ℂ)
    (h : ∀ i < s.card, ∑ j ∈ s, c j * z j ^ i = 0) :
    ∀ i : ℕ, ∑ j ∈ s, c j * z j ^ i = 0
```

- `Few.nonzero` · line 2333 · unverified · axioms unavailable

```lean
lemma Few.nonzero {f : ℕ → ℂ} {B : ℕ} (h : Few f B) (h' : ∃ i, f i ≠ 0) :
    ∃ i < B, f i ≠ 0
```

- `Few.mul` · line 2341 · unverified · axioms unavailable

```lean
lemma Few.mul {f g : ℕ → ℂ} {a b : ℕ} (hf : Few f a) (hg : Few g b) :
    Few (fun i => f i * g i) (a*b)
```

- `few_eval` · line 2358 · unverified · axioms unavailable

```lean
lemma few_eval (P : ℂ[X]) (h : P.natDegree ≤ 4) (z : ℂ) :
    Few (fun i => P.eval (z^(1+90*i))) 5
```

- `roots_indicator` · line 2369 · unverified · axioms unavailable

```lean
lemma roots_indicator {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    ∃ f : ℕ → ℂ, Few f 5 ∧ ∀ i : ℕ, f i ≠ 0 ↔ ((↑(1+90*i:ℕ) : ZMod p)^4 ≠ a)
```

- `few_indicator` · line 2401 · unverified · axioms unavailable

```lean
lemma few_indicator (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ f : ℕ → ℂ, Few f (5^s.card) ∧
      ∀ i : ℕ, f i ≠ 0 ↔ ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `finite_sieve` · line 2425 · unverified · axioms unavailable

```lean
lemma finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ i < 5^s.card, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `bounded_shifts` · line 2453 · unverified · axioms unavailable

```lean
lemma bounded_shifts (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9 ∧ 5*t^4 + 28*D^2 < 5*8388608
```

- `test_avoid` · line 2480 · unverified · axioms unavailable

```lean
theorem test_avoid {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : threshold s.card ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `new_pair` · line 2511 · unverified · axioms unavailable

```lean
theorem new_pair {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : threshold s.card ≤ n) :
    ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p ∉ s ∧ r ∉ s ∧
      ∃ t D k, Test n t D k ∧ p*r ∣ k
```

- `threshold_mono` · line 2524 · unverified · axioms unavailable

```lean
lemma threshold_mono : Monotone threshold
```

- `many_obstructions` · line 2530 · unverified · axioms unavailable

```lean
theorem many_obstructions {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (j : ℕ) (hn : threshold (2*j) ≤ n) :
    ∃ S : Finset ℕ, S.card=2*j+2 ∧ ∀ p ∈ S, Obstructing n p
```

- `round_down` · line 2562 · unverified · axioms unavailable

```lean
lemma round_down (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (ha : P a)
    (N : ℕ) (hb : ∀ x : ℕ, P x → x ≤ N) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ ¬P (x+d)
```

- `round_up` · line 2579 · unverified · axioms unavailable

```lean
lemma round_up (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop)
    (N : ℕ) (hb : ∀ x : ℕ, N ≤ x → P x) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ (x=a ∨ ∃ y, x=y+d ∧ ¬P y)
```

- `residues` · line 2592 · unverified · axioms unavailable

```lean
lemma residues (N : ℕ) (hn : Hard N) :
    ∃ a b : ℕ, a ≤ 4 ∧ b ≤ 7 ∧ (6+9*a^2+45*b^2) % 160 = (5*N) % 160
```

- `residue_step` · line 2604 · unverified · axioms unavailable

```lean
lemma residue_step {N a b r s t : ℕ} (he : (6+9*a^2+45*b^2) % 160 = (5*N) % 160)
    (hr : r ≡ a [MOD 80]) (hs : s ≡ b [MOD 16]) (ht : t ≡ 1 [MOD 40]) :
    (6*t^4+9*r^2+45*s^2) % 160 = (5*N) % 160
```

- `pair_of_one` · line 2625 · unverified · axioms unavailable

```lean
lemma pair_of_one {n t r s : ℕ} (hn : Hard n) (ht : t ≡ 1 [MOD 40])
    (he : 6*t^4+9*r^2+45*s^2=5*n) (hb : 3*t^4 ≤ r^2) :
    1 < a n
```

- `first_round` · line 2646 · unverified · axioms unavailable

```lean
lemma first_round {N a : ℕ} (hn : 8388608 ≤ N) (ha : a ≤ 4) :
    ∃ r : ℕ, r ≡ a [MOD 80] ∧ 2000 ≤ r ∧ 9*r^2+6 ≤ 5*N ∧
    5*N < 9*(r+80)^2+6
```

- `second_round` · line 2655 · unverified · axioms unavailable

```lean
lemma second_round {N r : ℕ} (hr : 2000 ≤ r) (he : 9*r^2+6 ≤ 5*N)
    (hh : 5*N < 9*(r+80)^2+6) :
    ∃ t : ℕ, t ≡ 1 [MOD 40] ∧ 3*t^4 ≤ r^2 ∧ t^4 ≤ 250*r ∧
    6*t^4+9*r^2 ≤ 5*N ∧ 5*N < 6*t^4+9*r^2+960*(t+40)^3
```

- `round_bound` · line 2668 · unverified · axioms unavailable

```lean
lemma round_bound {B N r t : ℕ} (hB : 4 ≤ B) (hN : N ≤ B^16)
    (he : 9*r^2+6 ≤ 5*N) (ht : t^4 ≤ 250*r) :
    960*(t+40)^3 ≤ 491520*(B^3)^2
```

- `last_round` · line 2684 · unverified · axioms unavailable

```lean
lemma last_round {N b L U : ℕ} (hb : b ≤ 7) (hU : 64 ≤ U)
    (h : L ≤ 5*N) (h' : 5*N < L+491520*U^2) :
    ∃ s : ℕ, s ≡ b [MOD 16] ∧ 5*N ≤ L+45*s^2 ∧ L+45*s^2 ≤ 5*N+155000*U
```

- `nearby` · line 2697 · unverified · axioms unavailable

```lean
theorem nearby {N B : ℕ} (hN : 8388608 ≤ N) (hh : Hard N)
    (hb : 4 ≤ B) (hu : N ≤ B^16) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ N+31000*B^3 ∧ m ≡ N [MOD 32] ∧ 1 < a m
```

- `pack_bound` · line 2720 · unverified · axioms unavailable

```lean
lemma pack_bound {L a b : ℕ} {U : ℤ} (ha : a ≤ b) (hb : b ≤ L)
    (hu : U ≤ L) : pack L a b U ≤ 5*L
```

- `unpack` · line 2728 · unverified · axioms unavailable

```lean
lemma unpack {L a a' b : ℕ} {U V U' V' : ℤ} (ha : a ≤ b) (ha' : a' ≤ b)
    (hb : 0 < b) (hc : Nat.Coprime a b) (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (he : (a:ℤ)*U+b*V=a'*U'+b*V') (hp : pack L a b U=pack L a' b U') :
    a=a' ∧ U=U' ∧ V=V'
```

- `primitive` · line 2750 · unverified · axioms unavailable

```lean
lemma primitive {g A B : ℕ} (hg : 0 < g) (he : A.gcd B = g) (hab : A ≤ B) :
    g*(A/g)=A ∧ g*(B/g)=B ∧ 0<B/g ∧ Nat.Coprime (A/g) (B/g)
```

- `equal_direction` · line 2757 · unverified · axioms unavailable

```lean
lemma equal_direction {L g A B A' B' : ℕ} {U V U' V' : ℤ}
    (hg : 0 < g) (he : A.gcd B = g) (he' : A'.gcd B' = g)
    (hab : A ≤ B) (hab' : A' ≤ B') (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (heq : (A:ℤ)*U+B*V=A'*U'+B'*V')
    (hc : (B/g,pack L (A/g) (B/g) U)=(B'/g,pack L (A'/g) (B'/g) U')) :
    A=A' ∧ B=B' ∧ U=U' ∧ V=V'
```

- `one_side` · line 2777 · unverified · axioms unavailable

```lean
lemma one_side {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ B i ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ L/g*(5*L+1)
```

- `both_sides` · line 2799 · unverified · axioms unavailable

```lean
lemma both_sides {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ L ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ -(L:ℤ) ≤ V i ∧ V i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ 2*(L/g*(5*L+1))
```

- `dvd_three` · line 2831 · unverified · axioms unavailable

```lean
lemma dvd_three {g t x y z : ℕ} (hx : roots g t x) (hy : roots g t y) (hz : roots g t z) :
    (g:ℤ) ∣ p3 x y z * f3 x y z
```

- `dvd_four` · line 2840 · unverified · axioms unavailable

```lean
lemma dvd_four {g t x y z w : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) :
    (g:ℤ) ∣ p4 x y z w * ((x:ℤ)+y+z+w)
```

- `dvd_five` · line 2855 · unverified · axioms unavailable

```lean
lemma dvd_five {g t x y z w v : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) (hv : roots g t v) :
    (g:ℤ) ∣ p5 x y z w v
```

- `block_gap` · line 2872 · unverified · axioms unavailable

```lean
lemma block_gap {d x y : ℕ} (hd : 0<d) (he : x/d=y/d) (hn : x≠y) :
    0<((x:ℤ)-y).natAbs ∧ ((x:ℤ)-y).natAbs<d
```

- `pick` · line 2881 · unverified · axioms unavailable

```lean
lemma pick {S : Finset ℕ} {n : ℕ} (h : n < S.card) :
    ∃ x ∈ S, n ≤ (S.erase x).card
```

- `block_count` · line 2886 · unverified · axioms unavailable

```lean
lemma block_count {g t d q : ℕ} (hd : 0<d) (hg : 6*d^10 ≤ g)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x/d=q) : S.card ≤ 4
```

- `roots_count` · line 2926 · unverified · axioms unavailable

```lean
lemma roots_count {g t d R : ℕ} (hd : 0<d) (hdR : d ≤ R) (hg : 6*d^10 ≤ g ∨ d=1)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x < R) : S.card*d ≤ 8*R
```

- `one_interval` · line 2947 · unverified · axioms unavailable

```lean
lemma one_interval {F : ℕ → ℕ} {C d a b : ℕ} (ha : 0<a) (hb : b ≤ 1024*a)
    (hF : ∀ g ∈ Ico a b, F g*g*d ≤ C) :
    (∑ g ∈ Ico a b, F g)*d ≤ 1024*C
```

- `large_divisors` · line 2963 · unverified · axioms unavailable

```lean
lemma large_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, ∀ d : ℕ, 0<d → 6*d^10 ≤ g → F g*g*d ≤ C)
    (d : ℕ) (hd : 0<d) : (∑ g ∈ Ico (6*d^10) M, F g)*d ≤ 2048*C
```

- `total_divisors` · line 2989 · unverified · axioms unavailable

```lean
lemma total_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, 0<g → ∀ d : ℕ, 0<d → (6*d^10 ≤ g ∨ d=1) → F g*g*d ≤ C) :
    (∑ g ∈ Ico 1 M, F g) ≤ 2053*C
```

- `reconstruct` · line 3019 · unverified · axioms unavailable

```lean
lemma reconstruct {x y x' y' : ℕ} (hd : diff x y = diff x' y')
    (he : orient x y = orient x' y') : x=x' ∧ y=y'
```

- `line_eq` · line 3025 · unverified · axioms unavailable

```lean
lemma line_eq (x y : ℕ) : (diff x y:ℤ)*orient x y=(x:ℤ)^2-y^2
```

- `recover` · line 3041 · unverified · axioms unavailable

```lean
lemma recover {i j : Two} (hf : first i=first j) (hs : second i=second j)
    (ha : A i=A j) (hb : B i=B j) (hu : U i=U j) (hv : V i=V j) : i=j
```

- `equation` · line 3049 · unverified · axioms unavailable

```lean
lemma equation (v : Two) (h : W v.1=W v.2) :
    (A v:ℤ)*U v+(B v:ℤ)*V v=6*((second v:ℤ)^4-(first v:ℤ)^4)
```

- `allowed` · line 3058 · unverified · axioms unavailable

```lean
lemma allowed (v : Two) (h : W v.1=W v.2) : roots (G v) (second v) (first v)
```

- `diag` · line 3064 · unverified · axioms unavailable

```lean
lemma diag (v : Two) (h : W v.1=W v.2) (hg : G v=0) : v.1=v.2
```

- `limits` · line 3080 · unverified · axioms unavailable

```lean
lemma limits {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    A v ≤ L ∧ B v ≤ L ∧ -(L:ℤ) ≤ U v ∧ U v ≤ L ∧ -(L:ℤ) ≤ V v ∧ V v ≤ L
```

- `gcd_bound` · line 3086 · unverified · axioms unavailable

```lean
lemma gcd_bound {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    G v ≤ L
```

- `fixed` · line 3098 · unverified · axioms unavailable

```lean
lemma fixed {S : Finset Two} {R L g x y : ℕ} (hg : 0<g)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      first v=x ∧ second v=y) : S.card ≤ 2*(L/g*(5*L+1))
```

- `per_second` · line 3111 · unverified · axioms unavailable

```lean
lemma per_second {S : Finset Two} {R L g y d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      second v=y) :
    S.card ≤ 2*(L/g*(5*L+1))*(8*R/d)
```

- `per_divisor` · line 3132 · unverified · axioms unavailable

```lean
lemma per_divisor {S : Finset Two} {R L g d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g) :
    S.card*g*d ≤ 16*L*(5*L+1)*R^2
```

- `energy` · line 3158 · unverified · axioms unavailable

```lean
lemma energy {S : Finset Triple} {R L : ℕ} (hr : 0<R) (hl : L ≤ R^10)
    (hS : ∀ v ∈ S, fits R L v) :
    (collisions S).card ≤ S.card+2053*(16*L*(5*L+1)*R^2)
```

- `cs` · line 3201 · unverified · axioms unavailable

```lean
lemma cs (S : Finset Triple) (Z : Finset ℕ) :
    (∑ z ∈ Z, (fiber S z).card)^2 ≤ Z.card*(collisions S).card
```

- `mass` · line 3225 · unverified · axioms unavailable

```lean
lemma mass {T : ℕ} {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4) :
    T^5 ≤ 2*∑ z ∈ many S T, (fiber S z).card
```

- `many_count` · line 3244 · unverified · axioms unavailable

```lean
lemma many_count {T : ℕ} (ht : 0<T) {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4)
    (hE : (collisions S).card ≤ 10^20*T^6) :
    T^4 ≤ 4*10^20*(many S T).card
```

- `grid_card` · line 3267 · unverified · axioms unavailable

```lean
lemma grid_card (a b T : ℕ) : (grid a b T).card=T^5
```

- `grid_mem` · line 3275 · unverified · axioms unavailable

```lean
lemma grid_mem {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    0<t ∧ t ≤ 40*T ∧ 5120*T^2 ≤ r ∧ r ≤ 5200*T^2 ∧ 0<s ∧ s ≤ 23*T^2 ∧
    t ≡ 1 [MOD 40] ∧ r ≡ a [MOD 80] ∧ s ≡ b [MOD 16]
```

- `grid_bounds` · line 3285 · unverified · axioms unavailable

```lean
lemma grid_bounds {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    T^4 ≤ W (t,r,s)/5 ∧ W (t,r,s) < 300000000*T^4 ∧
    3*t^4 ≤ r^2 ∧ 2*t^2 ≤ 3*r
```

- `grid_energy` · line 3305 · unverified · axioms unavailable

```lean
lemma grid_energy {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    (collisions (grid a b T)).card ≤ 10^20*T^6
```

- `grid_many` · line 3324 · unverified · axioms unavailable

```lean
lemma grid_many {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    T^4 ≤ 4*10^20*(many (grid a b T) T).card
```

- `grid_fiber` · line 3337 · unverified · axioms unavailable

```lean
lemma grid_fiber {a₀ b T n : ℕ} (ha : a₀ ≤ 4) (hb : b ≤ 7) (hn : Hard n) :
    (fiber (grid a₀ b T) (5*n)).card ≤ a n
```

- `successful` · line 3356 · unverified · axioms unavailable

```lean
lemma successful {N a₀ b T z : ℕ} (hn : Hard N) (ha : a₀ ≤ 4) (hb : b ≤ 7)
    (he : (6+9*a₀^2+45*b^2)%160=(5*N)%160) (hz : z ∈ many (grid a₀ b T) T) :
    z=5*(z/5) ∧ T^4 ≤ z/5 ∧ z/5 < 60000000*T^4 ∧ z/5 ≡ N [MOD 32] ∧
    1 < a (z/5) ∧ T ≤ 600000000*a (z/5)
```

- `density` · line 3373 · unverified · axioms unavailable

```lean
theorem density {N : ℕ} (hn : Hard N) (T : ℕ) (ht : 0<T) :
    ∃ S : Finset ℕ, T^4 ≤ 4*10^20*S.card ∧ ∀ n ∈ S,
    T^4 ≤ n ∧ n < 60000000*T^4 ∧ n ≡ N [MOD 32] ∧ 1 < a n ∧ T ≤ 600000000*a n
```

- `fourth_mono` · line 3396 · unverified · axioms unavailable

```lean
theorem fourth_mono (n : ℕ) {p : ℕ} (hp : 0<p) : a n ≤ a (p^4*n)
```

- `hard_fourth` · line 3412 · unverified · axioms unavailable

```lean
lemma hard_fourth {n p : ℕ} (hh : Hard (p^4*n)) : Odd p ∧ Hard n
```

- `hard_not_sixteen` · line 3434 · unverified · axioms unavailable

```lean
lemma hard_not_sixteen {n : ℕ} (h : Hard n) : ¬16 ∣ n
```

- `reduce_fourth` · line 3438 · unverified · axioms unavailable

```lean
theorem reduce_fourth
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → 1 < a n)
    (hpowers : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, p.Prime → Odd p →
      8388608 ≤ p^4*m → Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `norm_prime` · line 3468 · unverified · axioms unavailable

```lean
lemma norm_prime {p : ℕ} (hp : p.Prime) (hi : ¬Inert p) :
    ∃ r s e : ℕ, (e=1 ∨ e=2) ∧ r^2+5*s^2=e*p
```

- `rotor` · line 3484 · unverified · axioms unavailable

```lean
lemma rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ h k : ℕ, h^2+5*k^2=p^2 ∧ 0<k ∧ ¬p ∣ h
```

- `twice` · line 3525 · unverified · axioms unavailable

```lean
lemma twice {p h k : ℕ} (hp : p.Prime) (ho : Odd p) (he : h^2+5*k^2=p^2)
    (hd : ¬p ∣ h) :
    (↑((h:ℤ)^2-5*k^2).natAbs:ℕ)^2+5*(2*h*k)^2=(p^2)^2 ∧
    ¬p ∣ ((h:ℤ)^2-5*k^2).natAbs
```

- `wide_rotor` · line 3547 · unverified · axioms unavailable

```lean
lemma wide_rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ H K q l : ℕ, H^2+5*K^2=q^2 ∧ p ∣ q ∧ q*l=p^2 ∧ ¬p ∣ H ∧ q ≤ 2*H
```

- `wide_bound` · line 3558 · unverified · axioms unavailable

```lean
lemma wide_bound {H K q u w D : ℕ} (he : H^2+5*K^2=q^2) (hh : q ≤ 2*H)
    (hu : 2*D ≤ u) (hw : 16*D ≤ 4*u+15*w) : 2*D*q ≤ H*u+5*K*w
```

- `rotate` · line 3570 · unverified · axioms unavailable

```lean
lemma rotate {p q H K u w : ℕ} (hp : p.Prime) (hd : p ∣ q)
    (hh : ¬p ∣ H) (he : H^2+5*K^2=q^2) (hn : ¬p ∣ u^2+5*w^2) :
    ∃ v z : ℕ, v=H*u+5*K*w ∧ v^2+5*z^2=q^2*(u^2+5*w^2) ∧ 0<z ∧ ¬p ∣ v
```

- `lift_pair` · line 3602 · unverified · axioms unavailable

```lean
lemma lift_pair {t D : ℕ} (hp : Pair t D) {p : ℕ} (h : 0<p) :
    Pair (p*t) (↑(p^2*D:ℕ))
```

- `distinct` · line 3609 · unverified · axioms unavailable

```lean
lemma distinct {n t u w v z : ℕ} (hh : Hard n) (hu : ∃ d, Good n t d u w)
    (hv : ∃ d, Good n t d v z) (hne : u≠v) : 1 < a n
```

- `wide_seed` · line 3617 · unverified · axioms unavailable

```lean
lemma wide_seed {m p t D u w : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5)
    (hi : ¬Inert p) (hh : Hard (p^4*m))
    (ht : 0<t) (htd : Pair t D) (hw : 0<w) (hu : 2*D ≤ u)
    (hb : 16*D ≤ 4*u+15*w) (he : 5*t^4+D^2+(u^2+5*w^2)=5*m)
    (hn : ¬p ∣ u^2+5*w^2) : 1 < a (p^4*m)
```

- `code191` · line 3644 · unverified · axioms unavailable

```lean
lemma code191 {p u w : ℕ} (hp : 0<p) (hw : 0<w)
    (hu : 9*p^2 ≤ 2*u) (hm : (u:ℤ)%5=(17*(p:ℤ)^2)%5)
    (he : u^2+5*w^2=(p^2)^2*469) :
    ∃ d : ℤ, Good (p^4*191) (3*p) d u w
```

- `special191` · line 3657 · unverified · axioms unavailable

```lean
lemma special191 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p)
    (hh : Hard (p^4*191)) (hn : ¬p ∣ 469) : 1 < a (p^4*191)
```

- `explicit_two` · line 3690 · unverified · axioms unavailable

```lean
lemma explicit_two {n x y z w x' y' z' w' : ℕ}
    (h : P n x y z w) (h' : P n x' y' z' w') (hne : x ≠ x') : 1 < a n
```

- `seed23_109` · line 3695 · unverified · axioms unavailable

```lean
lemma seed23_109 : 1 < a (109^4*23)
```

- `seed28_67` · line 3702 · unverified · axioms unavailable

```lean
lemma seed28_67 : 1 < a (67^4*28)
```

- `seed79_389` · line 3709 · unverified · axioms unavailable

```lean
lemma seed79_389 : 1 < a (389^4*79)
```

- `seed119_541` · line 3716 · unverified · axioms unavailable

```lean
lemma seed119_541 : 1 < a (541^4*119)
```

- `seed191_67` · line 3723 · unverified · axioms unavailable

```lean
lemma seed191_67 : 1 < a (67^4*191)
```

- `seed223_1109` · line 3730 · unverified · axioms unavailable

```lean
lemma seed223_1109 : 1 < a (1109^4*223)
```

- `seed263_829` · line 3737 · unverified · axioms unavailable

```lean
lemma seed263_829 : 1 < a (829^4*263)
```

- `seed463_2309` · line 3744 · unverified · axioms unavailable

```lean
lemma seed463_2309 : 1 < a (2309^4*463)
```

- `seed703_29` · line 3751 · unverified · axioms unavailable

```lean
lemma seed703_29 : 1 < a (29^4*703)
```

- `seed860_487` · line 3758 · unverified · axioms unavailable

```lean
lemma seed860_487 : 1 < a (487^4*860)
```

- `seed1052_607` · line 3765 · unverified · axioms unavailable

```lean
lemma seed1052_607 : 1 < a (607^4*1052)
```

- `seed703_11` · line 3772 · unverified · axioms unavailable

```lean
lemma seed703_11 : 1 < a (11^4*703)
```

- `split_seed` · line 3779 · unverified · axioms unavailable

```lean
theorem split_seed {m p : ℕ} (hm : m ∈ seeds) (hh : Hard m)
    (hp : p.Prime) (ho : Odd p) (hi : ¬Inert p) (hl : 8388608 ≤ p^4*m)
    (h : Hard (p^4*m)) : 1 < a (p^4*m)
```

- `critical_iff` · line 3905 · unverified · axioms unavailable

```lean
theorem critical_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n : ℕ, Critical n → 1 < a n)
```

- `positive_iff` · line 3917 · unverified · axioms unavailable

```lean
theorem positive_iff :
    (∀ n : ℕ, 0 < n → 0 < a n) ↔
    (∀ n ≥ 8388608, Hard n → FourthFree n → 0 < a n)
```

- `powers` · line 3949 · unverified · axioms unavailable

```lean
lemma powers (p : ℕ) (hp : 0<p) (k : ℕ) : p^k ∣ (p*k).factorial
```

- `prime_product` · line 3960 · unverified · axioms unavailable

```lean
lemma prime_product {S : Finset ℕ} {n : ℕ} (h : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p^(n/p)) ≤ n^n
```

- `log_band` · line 3979 · unverified · axioms unavailable

```lean
lemma log_band {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ L<p ∧ p ≤ L^2) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ 4
```

- `nonneg` · line 4032 · unverified · axioms unavailable

```lean
lemma nonneg (p : ℕ) : 0 ≤ f.δ p
```

- `half` · line 4034 · unverified · axioms unavailable

```lean
lemma half {p : ℕ} (hp : valid p) : f.δ p ≤ 1/2
```

- `weight_pos` · line 4040 · unverified · axioms unavailable

```lean
lemma weight_pos {S : Finset ℕ} (h : ∀ p ∈ S, valid p) : 0 < f.W S
```

- `weight_le` · line 4043 · unverified · axioms unavailable

```lean
lemma weight_le (S : Finset ℕ) (h : ∀ p ∈ S, valid p) : f.W S ≤ 1
```

- `one_le` · line 4048 · unverified · axioms unavailable

```lean
lemma one_le (S : Finset ℕ) : 1 ≤ f.F S
```

- `bound` · line 4051 · unverified · axioms unavailable

```lean
lemma bound {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
    (h : ∀ p ∈ S, valid p ∧ L<p ∧ p ≤ L^2) :
    f.F S ≤ 2^192*f.W S
```

- `base` · line 4094 · unverified · axioms unavailable

```lean
lemma base (N M a : ℕ) (hm : 0 < M) : |f.diff N M a ∅| ≤ 1
```

- `sift_add` · line 4129 · unverified · axioms unavailable

```lean
lemma sift_add (N M a : ℕ) (S : Finset ℕ) {p : ℕ} (co : M.Coprime p) :
    (f.sift N M a (insert p S)).card +
      ∑ r ∈ f.bad p, (f.sift N (M*p) (Nat.chineseRemainder co a r).val S).card =
        (f.sift N M a S).card
```

- `recurrence` · line 4158 · unverified · axioms unavailable

```lean
lemma recurrence (N M a : ℕ) {S : Finset ℕ} {p : ℕ} (co : M.Coprime p) (hp : p∉S) :
    f.diff N M a (insert p S) =
    f.diff N M a S - ∑ r ∈ f.bad p, f.diff N (M*p) (Nat.chineseRemainder co a r).val S
```

- `expand` · line 4166 · unverified · axioms unavailable

```lean
lemma expand {N M a p : ℕ} {S : Finset ℕ} {x y : ℝ} (co : M.Coprime p) (hp : p∉S)
    (h₁ : |f.diff N M a S| ≤ x)
    (h₂ : ∀ r : ℕ, |f.diff N (M*p) r S| ≤ y) :
    |f.diff N M a (insert p S)| ≤ x+(f.bad p).card*y
```

- `weight_union` · line 4183 · unverified · axioms unavailable

```lean
lemma weight_union {A S : Finset ℕ} (h : Disjoint A S) :
    f.W (A ∪ S) = f.W A * f.W S
```

- `start_layer` · line 4186 · unverified · axioms unavailable

```lean
lemma start_layer {A S : Finset ℕ} {N M a : ℕ} {ε : ℝ}
    (ha : ∀ p ∈ A, valid p) (hs : ∀ p ∈ S, valid p) (hd : Disjoint A S)
    (hε : 0 ≤ ε) (h : |f.diff N M a S| ≤ ε*((N:ℝ)/M*f.W S)) :
    |f.diff N M a (A ∪ S)| ≤ (ε+1)*f.F A*((N:ℝ)/M*f.W S)
```

- `layer` · line 4218 · unverified · axioms unavailable

```lean
lemma layer {S : Finset ℕ} {N B Z : ℕ} {ε : ℝ} (hs : ∀ p ∈ S, valid p) (hz : 0<Z)
    (hε : 0 ≤ ε) (h : f.Accurate N B ε S) (k : ℕ)
    (A : Finset ℕ) (ha : ∀ p ∈ A, valid p ∧ p ≤ Z) (hd : Disjoint A S)
    (M a : ℕ) (hm : 0<M) (hc : primeTo M (A ∪ S)) (hn : M*(B*Z^k) ≤ N) :
    |f.diff N M a (A ∪ S)| ≤ (ε+(1/2:ℝ)^k)*f.F A*((N:ℝ)/M*f.W S)
```

- `ge_two` · line 4278 · unverified · axioms unavailable

```lean
lemma ge_two (i : ℕ) : 2 ≤ height i
```

- `small_error` · line 4285 · unverified · axioms unavailable

```lean
lemma small_error (j : ℕ) : (err (j+1)+(1/2:ℝ)^(256*(j+1)))*2^192 ≤ err j
```

- `lower` · line 4292 · unverified · axioms unavailable

```lean
lemma lower (j : ℕ) : 1 ≤ err j * (↑(2^(512*(j+2)):ℕ):ℝ)
```

- `accurate` · line 4302 · unverified · axioms unavailable

```lean
theorem accurate (i j N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    f.Accurate N (height i ^ (512*(j+2))) (err j) S
```

- `survive` · line 4355 · unverified · axioms unavailable

```lean
theorem survive (i : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    ∃ a < height i ^ 1024, ∀ p ∈ S, a%p ∉ f.bad p
```

- `height_bound` · line 4373 · unverified · axioms unavailable

```lean
lemma height_bound {z : ℕ} (hz : 2≤z) : ∃ i, z ≤ height i ∧ height i ≤ z^2
```

- `qualify` · line 4388 · unverified · axioms unavailable

```lean
lemma qualify {p : ℕ} (hp : Inert p) : valid p
```

- `banned_count` · line 4398 · unverified · axioms unavailable

```lean
lemma banned_count {p m : ℕ} (hp : Inert p) (hm : Root m) (n : ℕ) :
    (banned m n p).card ≤ 4
```

- `avoid` · line 4423 · unverified · axioms unavailable

```lean
lemma avoid {m z : ℕ} (hz : 2≤z) (hm : Root m) (n : ℕ) :
    ∃ i < z^2048, ∀ p ≤ z, Inert p → ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `tight` · line 4461 · unverified · axioms unavailable

```lean
lemma tight {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ z : ℕ, 1 ≤ z ∧ n < (z+1)^8242 ∧ (z=1 ∨ cost z ≤ n)
```

- `preliminary` · line 4480 · unverified · axioms unavailable

```lean
theorem preliminary {n z : ℕ} (hz : 2 ≤ z) (hn : cost z ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ≤ z, Inert p → ¬p ∣ k
```

- `rough_test` · line 4512 · unverified · axioms unavailable

```lean
theorem rough_test {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ t D k, Test n t D k ∧ Rough n k
```

- `length_limit` · line 4524 · unverified · axioms unavailable

```lean
lemma length_limit {n k : ℕ} (hk : 0 < k) (hkn : k≤n) (hr : Rough n k)
    (l : List ℕ) (hi : ∀ p ∈ l, Inert p) (hd : l.prod ∣ k) : l.length < 8242
```

- `rough_obstruction` · line 4543 · unverified · axioms unavailable

```lean
theorem rough_obstruction {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (ha : a n ≤ 1) :
    ∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k
```

- `reduce_rough` · line 4549 · unverified · axioms unavailable

```lean
theorem reduce_rough (h : ∀ n : ℕ, Critical n →
    (∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `prod_lower` · line 4564 · unverified · axioms unavailable

```lean
lemma prod_lower (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    1 ≤ den S.card*f.W S
```

- `lower_sieve` · line 4603 · unverified · axioms unavailable

```lean
lemma lower_sieve (i : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, valid p ∧ p ≤ height i)
    (N : ℕ) (hn : height i^1024 ≤ N) :
    N ≤ 2*(S.card+10)^4*(f.sift N 1 0 S).card
```

- `tail_count` · line 4627 · unverified · axioms unavailable

```lean
lemma tail_count {L Z p : ℕ} (hp : Z ≤ p) (hz : 0<Z) (hl : 0<L)
    (r : ℕ) (S : Finset ℕ) :
    (f.sift (Z*L) (1*p) r S).card ≤ 2*L
```

- `tail_loss` · line 4645 · unverified · axioms unavailable

```lean
lemma tail_loss {L Z : ℕ} (hz : 0<Z) (hl : 0<L) (S A : Finset ℕ) (ha : ∀ p ∈ A, Z ≤ p) :
    (f.sift (Z*L) 1 0 S).card ≤ (f.sift (Z*L) 1 0 (A ∪ S)).card+A.card*(8*L)
```

- `polynomial` · line 4664 · unverified · axioms unavailable

```lean
theorem polynomial (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    ∃ i < (cutoff S.card)^2048, ∀ p ∈ S, i%p ∉ f.bad p
```

- `avoid_list` · line 4706 · unverified · axioms unavailable

```lean
lemma avoid_list (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (m n : ℕ) (hm : Root m) :
    ∃ i < (Rule.cutoff s.card)^2048, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `avoid_test` · line 4730 · unverified · axioms unavailable

```lean
theorem avoid_test {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `increased` · line 4763 · unverified · axioms unavailable

```lean
lemma increased {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ p ∉ s, candidates n p
```

- `candidate_count` · line 4771 · unverified · axioms unavailable

```lean
theorem candidate_count {n : ℕ} (hh : Hard n) (ha : a n ≤ 1) (j : ℕ)
    (hn : cost (Rule.cutoff j) ≤ n) : ∃ s : Finset ℕ, s.card = j+1 ∧ ∀ p ∈ s, candidates n p
```

- `chi_mul` · line 4800 · unverified · axioms unavailable

```lean
lemma chi_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    chi (m*n) = chi m*chi n
```

- `chi_one` · line 4805 · unverified · axioms unavailable

```lean
@[simp] lemma chi_one : chi 1=1
```

- `chi_pow` · line 4807 · unverified · axioms unavailable

```lean
lemma chi_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : chi (p^i)=chi p^i
```

- `r_mul` · line 4812 · unverified · axioms unavailable

```lean
lemma r_mul {m n : ℕ} (hc : m.Coprime n) : R (m*n)=R m*R n
```

- `r_one` · line 4822 · unverified · axioms unavailable

```lean
@[simp] lemma r_one : R 1 = 1
```

- `r_prime` · line 4824 · unverified · axioms unavailable

```lean
lemma r_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    R (p^e)=∑ i ∈ range (e+1), (chi p)^i
```

- `prime_step` · line 4829 · unverified · axioms unavailable

```lean
lemma prime_step {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) :
    R (p^(e+2))=R (p^e)+(if p=2 then 0 else 1+chi p)
```

- `mem_labels` · line 4858 · unverified · axioms unavailable

```lean
lemma mem_labels {k : ℕ} {v : Mark} : v ∈ labels k ↔ Fits k v
```

- `mark_divisor` · line 4866 · unverified · axioms unavailable

```lean
lemma mark_divisor {k : ℕ} {v : Mark} (h : Fits k v) : v.1 ∈ k.divisors
```

- `join` · line 4871 · unverified · axioms unavailable

```lean
lemma join {m n : ℕ} (hc : m.Coprime n) {x y : Mark} (hx : Fits m x) (hy : Fits n y) :
    ∃ v : Mark, Fits (m*n) v ∧ v.1=x.1*y.1 ∧ v.2%(m/x.1^2)=x.2 ∧ v.2%(n/y.1^2)=y.2
```

- `labels_mul` · line 4891 · unverified · axioms unavailable

```lean
lemma labels_mul {m n : ℕ} (hc : m.Coprime n) :
    (labels m).card*(labels n).card ≤ (labels (m*n)).card
```

- `avoid_two` · line 4922 · unverified · axioms unavailable

```lean
lemma avoid_two {p b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : p ∣ b^2+5) : ¬p ∣ 2*b
```

- `lift_one` · line 4930 · unverified · axioms unavailable

```lean
lemma lift_one {p q b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : q ∣ b^2+5) (hd : p ∣ q) : ∃ a : ℕ, q*p ∣ a^2+5
```

- `roots_two` · line 4945 · unverified · axioms unavailable

```lean
lemma roots_two {p : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (hc : chi p=1) (e : ℕ) :
    ∃ b c : ℕ, Fits (p^(e+1)) (1,b) ∧ Fits (p^(e+1)) (1,c) ∧ b ≠ c
```

- `nonnegative` · line 4976 · unverified · axioms unavailable

```lean
lemma nonnegative {p : ℕ} (hp : p.Prime) :
    0 ≤ (if p=2 then 0 else 1+chi p)
```

- `extra` · line 4984 · unverified · axioms unavailable

```lean
lemma extra {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    (if p=2 then 0 else 1+chi p) ≤
      (((labels (p^(e+1))).filter (fun v => v.1=1)).card:ℤ)
```

- `pstep` · line 5013 · unverified · axioms unavailable

```lean
lemma pstep {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (labels (p^e)).card ≤ ((labels (p^(e+2))).filter (fun v => ¬v.1=1)).card
```

- `prime_total` · line 5025 · unverified · axioms unavailable

```lean
lemma prime_total {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    0 ≤ R (p^e) ∧ R (p^e) ≤ (labels (p^e)).card
```

- `label_count` · line 5058 · unverified · axioms unavailable

```lean
theorem label_count {k : ℕ} (hk : ¬5 ∣ k) :
    0 ≤ R k ∧ R k ≤ (labels k).card
```

- `short` · line 5079 · unverified · axioms unavailable

```lean
lemma short (m : ℕ) (a b c : ℤ) (ha : 0<a) (he : a*c-b^2=5) (hb : a ≤ m) :
    ∃ x y : ℤ, Binary a b c x y=1 ∨ Binary a b c x y=2
```

- `vector` · line 5113 · unverified · axioms unavailable

```lean
lemma vector {q b : ℕ} (hq : 0<q) (hb : q ∣ b^2+5) (h5 : q%5=1 ∨ q%5=4) :
    ∃ r s : ℤ, 0 ≤ r ∧ Primitive q b r s
```

- `mark_vector` · line 5143 · unverified · axioms unavailable

```lean
lemma mark_vector {k : ℕ} {v : Mark} (hv : Fits k v) (h5 : k%5=1 ∨ k%5=4) :
    ∃ u : ℕ, ∃ w : ℤ, (u:ℤ)^2+5*w^2=k ∧ Tagged v u w
```

- `scale_dvd` · line 5163 · unverified · axioms unavailable

```lean
lemma scale_dvd {g h : ℕ} {r s x y : ℤ} (hxy : IsCoprime x y)
    (hr : (g:ℤ)*r=h*x) (hs : (g:ℤ)*s=h*y) : g ∣ h
```

- `tag_unique` · line 5169 · unverified · axioms unavailable

```lean
lemma tag_unique {v v' : Mark} {u : ℕ} {w : ℤ}
    (hg : 0 < v.1) (h : Tagged v u w) (h' : Tagged v' u w) : v=v'
```

- `mem_norms` · line 5191 · unverified · axioms unavailable

```lean
lemma mem_norms {k : ℕ} {v : ℕ × ℕ} : v ∈ norms k ↔ v.1^2+5*v.2^2=k
```

- `norm_lower` · line 5196 · unverified · axioms unavailable

```lean
lemma norm_lower {k : ℕ} (h5 : k%5=1 ∨ k%5=4) :
    R k ≤ 2*(norms k).card
```

- `part` · line 5230 · unverified · axioms unavailable

```lean
lemma part {k : ℕ} (h₅ : k%5=1 ∨ k%5=4) (h₈ : k%8=5 ∨ k%8=6) :
    R k=R (oddPart k) ∧ chi (oddPart k)=1 ∧
    (∀ d : ℕ, d^2≠oddPart k) ∧ oddPart k ≤ k
```

- `complementary` · line 5252 · unverified · axioms unavailable

```lean
lemma complementary {m d : ℕ} (hm : chi m=1) (hd : d ∈ m.divisors) :
    chi (m/d)=chi d
```

- `halve` · line 5267 · unverified · axioms unavailable

```lean
lemma halve {m : ℕ} (hm : chi m=1) (hns : ∀ d : ℕ, d^2≠m) :
    R m=2*shortSum m
```

- `kept_usable` · line 5302 · unverified · axioms unavailable

```lean
lemma kept_usable {n M : ℕ} {v x : Mark} (hv : kept n M v)
    (hx : x ∈ norms (remN n v)) :
    ∃ c ∈ codes n, c.1=v.1 ∧ c.2.1.natAbs=v.2 ∧ c.2.2=x
```

- `line_bound` · line 5323 · unverified · axioms unavailable

```lean
lemma line_bound {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, (norms (remN n v)).card) ≤ a n
```

- `estimate` · line 5337 · unverified · axioms unavailable

```lean
lemma estimate {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, shortSum (oddPart (remN n v))) ≤ (a n:ℤ)
```

- `chi_mod` · line 5357 · unverified · axioms unavailable

```lean
lemma chi_mod (d : ℕ) : chi d=weigh (d%20)
```

- `row_sum` · line 5374 · unverified · axioms unavailable

```lean
lemma row_sum {J B : ℕ} (hj : 0<J) (hjb : J≤B) :
    shortSum J = ∑ d ∈ Icc 1 B.sqrt, if inRow J d then weigh (d%20) else 0
```

- `rearrange` · line 5396 · unverified · axioms unavailable

```lean
theorem rearrange (n M : ℕ) :
    balance n M = ∑ v ∈ lines n M, shortSum (oddPart (remN n v))
```

- `lower` · line 5414 · unverified · axioms unavailable

```lean
theorem lower {n : ℕ} (hh : Hard n) (M : ℕ) : balance n M ≤ (a n:ℤ)
```

- `reduce_balance` · line 5421 · unverified · axioms unavailable

```lean
theorem reduce_balance (h : ∀ n : ℕ, Critical n → 2 ≤ balance n modulus) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `translated_count` · line 5435 · unverified · axioms unavailable

```lean
lemma translated_count {m p : ℕ} (hp : Inert p) (hm : Root m) (n N : ℕ) :
    (translated m n N p).card ≤ 4
```

- `quantitative` · line 5444 · unverified · axioms unavailable

```lean
lemma quantitative {z B : ℕ} (hz : 2 ≤ z) (hb : B ≤ z)
    (s : ℕ) (h : z^2048 ≤ 2*(B+10)^4*s) : z^2020 ≤ s
```

- `many_avoid` · line 5459 · unverified · axioms unavailable

```lean
lemma many_avoid {z m : ℕ} (hz : 2 ≤ z) (hm : Root m) (n : ℕ) :
    ∃ S : Finset ℕ, z^2020 ≤ S.card ∧ ∀ i ∈ S, i < z^2048 ∧
      ∀ p ≤ z, Inert p → ¬(m*(scaleI (z^2048) i)^4 ≡ 5*n [MOD p])
```

- `wide` · line 5508 · unverified · axioms unavailable

```lean
lemma wide {n t : ℕ} (hw : 10*t^4+5 ≤ 10*n.sqrt)
    (hc : clearLine n t) (w : ℕ)
    (h₁ : 5*w^2 < 5*n-6*t^4) (h₂ : 5*n-6*t^4 < 5*w^2+4*(t^2)^2) : False
```

- `line_kept` · line 5525 · unverified · axioms unavailable

```lean
lemma line_kept {n t : ℕ} (hh : Hard n) (ht : Odd t) (h5 : ¬5 ∣ t)
    (hw : 10*t^4+5 ≤ 10*n.sqrt) (hc : clearLine n t) (M : ℕ) :
    line t ∈ lines n M ∧ remN n (line t) + 6*t^4 = 5*n
```

- `two_lines` · line 5566 · unverified · axioms unavailable

```lean
lemma two_lines {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (M : ℕ) :
    2 ≤ (screened n M 1).card
```

- `size_ok` · line 5586 · unverified · axioms unavailable

```lean
lemma size_ok {z n : ℕ} (hz : 2≤z) (hu : z^16500 ≤ n) :
    10*(540*z^2048)^4 ≤ n.sqrt
```

- `select_band` · line 5596 · unverified · axioms unavailable

```lean
lemma select_band {N n : ℕ} (hN : 0<N) (hn : 10*(540*N)^4 ≤ n.sqrt) :
    ∃ b : ℕ, (b=1 ∨ b=3) ∧ Root (6*b^4) ∧
      ∀ i < N, clearLine n (b*scaleI N i) ∧ 10*(b*scaleI N i)^4+5 ≤ 10*n.sqrt
```

- `abundant` · line 5618 · unverified · axioms unavailable

```lean
theorem abundant {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card
```

- `small_sign` · line 5657 · unverified · axioms unavailable

```lean
lemma small_sign {d : ℕ} (hd : d ≠ 0) (hi : ∀ p : ℕ, Inert p → ¬p ∣ d) : 0 ≤ chi d
```

- `cut` · line 5678 · unverified · axioms unavailable

```lean
lemma cut (J z : ℕ) : early J z+late J z=shortSum J
```

- `early_unit` · line 5682 · unverified · axioms unavailable

```lean
lemma early_unit {z n M : ℕ} (hz : 1≤z) {v : Mark} (hv : v ∈ screened n M z) :
    1 ≤ early (oddPart (remN n v)) z
```

- `initial_units` · line 5714 · unverified · axioms unavailable

```lean
lemma initial_units {n M z : ℕ} (hz : 1≤z) : ((screened n M z).card:ℤ) ≤ initial n M z
```

- `initial_lower` · line 5718 · unverified · axioms unavailable

```lean
lemma initial_lower {n M z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (hz : 1≤z)
    (hu : z^16500 ≤ n) : (↑(max 2 (z^2020)):ℤ) ≤ initial n M z
```

- `signed_bound` · line 5722 · unverified · axioms unavailable

```lean
lemma signed_bound {n : ℕ} (hh : Hard n) (M z : ℕ) :
    initial n M z + remainder n M z ≤ (a n:ℤ)
```

- `scale_exists` · line 5729 · unverified · axioms unavailable

```lean
lemma scale_exists {n : ℕ} (hn : 0<n) :
    ∃ z : ℕ, 1≤z ∧ z^16500 ≤ n ∧ n < (z+1)^16500
```

- `cancellation` · line 5736 · unverified · axioms unavailable

```lean
theorem cancellation {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    remainder n M z ≤ 1-initial n M z ∧ 1-initial n M z ≤ 1-↑(max 2 (z^2020))
```

- `reduce_cancellation` · line 5742 · unverified · axioms unavailable

```lean
theorem reduce_cancellation
    (h : ∀ n : ℕ, Critical n → ∀ z : ℕ, 1≤z → z^16500 ≤ n → n < (z+1)^16500 →
      1-initial n modulus z < remainder n modulus z) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `prime_cases` · line 5761 · unverified · axioms unavailable

```lean
lemma prime_cases {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h5 : p≠5) (e : ℕ) :
    Cases (p^e)
```

- `bad_extend` · line 5796 · unverified · axioms unavailable

```lean
lemma bad_extend {m n : ℕ} (hm : m≠0) (hn : n≠0) (hc : m.Coprime n)
    (h : BadExp m) : BadExp (m*n)
```

- `single_mul` · line 5807 · unverified · axioms unavailable

```lean
lemma single_mul {m n : ℕ} (hm : Single m) (hn : IsSquare n) : Single (m*n)
```

- `classify` · line 5812 · unverified · axioms unavailable

```lean
lemma classify {k : ℕ} (ho : Odd k) (hk : ¬5 ∣ k) : Cases k
```

- `bad_blocked` · line 5860 · unverified · axioms unavailable

```lean
lemma bad_blocked {k : ℕ} (hk : 0<k) (hc : chi k=1) (hb : BadExp k) : Blocked k
```

- `row_data` · line 5879 · unverified · axioms unavailable

```lean
lemma row_data {n M : ℕ} {v : Mark} (h : kept n M v) :
    1<oddRem n v ∧ chi (oddRem n v)=1 ∧ Odd (oddRem n v) ∧ ¬5 ∣ oddRem n v ∧
    R (oddRem n v)=2*shortSum (oddRem n v) ∧ oddRem n v ∣ remN n v
```

- `unblocked` · line 5893 · unverified · axioms unavailable

```lean
lemma unblocked {n M : ℕ} {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    1 ≤ shortSum (oddRem n v)
```

- `viable_bound` · line 5905 · unverified · axioms unavailable

```lean
lemma viable_bound {n : ℕ} (hh : Hard n) (M z : ℕ) : (viable n M z).card ≤ a n
```

- `unique_shape` · line 5915 · unverified · axioms unavailable

```lean
lemma unique_shape {n M : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) : Single (oddRem n v)
```

- `profile` · line 5924 · unverified · axioms unavailable

```lean
theorem profile {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card ∧ (viable n M z).card ≤ 1 ∧
    ∀ v ∈ screened n M z, (v ∈ viable n M z ∧ Single (oddRem n v)) ∨
      ∃ g q p r, oddRem n v=g^2*q ∧ Squarefree q ∧
        Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q ∧ z<p ∧ z<r
```

- `code_first` · line 5949 · unverified · axioms unavailable

```lean
lemma code_first {n M : ℕ} {v : Mark} (hv : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    ∃ c ∈ codes n, c.1=v.1
```

- `seed_code` · line 5962 · unverified · axioms unavailable

```lean
lemma seed_code {m p : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m)) :
    ∃ c ∈ codes (p^4*m), p ∣ c.1
```

- `extra_blocked` · line 5974 · unverified · axioms unavailable

```lean
theorem extra_blocked {m p M : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m))
    (ha : a (p^4*m) ≤ 1) {v : Mark} (hv : kept (p^4*m) M v) (ht : ¬p ∣ v.1) :
    Blocked (oddRem (p^4*m) v)
```

- `two_viable` · line 5989 · unverified · axioms unavailable

```lean
lemma two_viable {n M : ℕ} (hh : Hard n) (h : enough n M) : 1 < a n
```

- `reduce_arithmetic` · line 6005 · unverified · axioms unavailable

```lean
theorem reduce_arithmetic
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 8388608 ≤ p^4*m →
      Hard (p^4*m) → ∃ M v, kept (p^4*m) M v ∧ ¬p ∣ v.1 ∧ ¬Blocked (oddRem (p^4*m) v)) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `sound` · line 6041 · unverified · axioms unavailable

```lean
lemma sound {m p r : ℕ} (hm : m ∈ seeds) (hp : Inert p) (hh : Hard (p^4*m))
    (h : ok m p r=true) : 1 < a (p^4*m)
```

- `batch_ok` · line 6065 · unverified · axioms unavailable

```lean
lemma batch_ok {m r p N : ℕ} (hb : batch m N r=true)
    (hp : 11 ≤ p) (hu : p < N+11) : ∃ c, ok m p c=true
```

- `cert23` · line 6081 · unverified · axioms unavailable

```lean
lemma cert23 : batch 23 1014 data23=true
```

- `cert28` · line 6085 · unverified · axioms unavailable

```lean
lemma cert28 : batch 28 1014 data28=true
```

- `cert79` · line 6089 · unverified · axioms unavailable

```lean
lemma cert79 : batch 79 1014 data79=true
```

- `cert119` · line 6093 · unverified · axioms unavailable

```lean
lemma cert119 : batch 119 1014 data119=true
```

- `cert191` · line 6097 · unverified · axioms unavailable

```lean
lemma cert191 : batch 191 1014 data191=true
```

- `cert223` · line 6101 · unverified · axioms unavailable

```lean
lemma cert223 : batch 223 1014 data223=true
```

- `cert263` · line 6105 · unverified · axioms unavailable

```lean
lemma cert263 : batch 263 1014 data263=true
```

- `cert463` · line 6109 · unverified · axioms unavailable

```lean
lemma cert463 : batch 463 1014 data463=true
```

- `cert703` · line 6113 · unverified · axioms unavailable

```lean
lemma cert703 : batch 703 1014 data703=true
```

- `cert860` · line 6117 · unverified · axioms unavailable

```lean
lemma cert860 : batch 860 1014 data860=true
```

- `cert1052` · line 6121 · unverified · axioms unavailable

```lean
lemma cert1052 : batch 1052 1014 data1052=true
```

- `bounded` · line 6122 · unverified · axioms unavailable

```lean
theorem bounded {m p : ℕ} (hm : m ∈ seeds) (h₀ : Hard m) (hp : Inert p)
    (hu : p≤1024) (hh : Hard (p^4*m)) : 1 < a (p^4*m)
```

- `remaining` · line 6143 · unverified · axioms unavailable

```lean
theorem remaining
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, Sum.enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 1024 < p →
      Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `OMA.solution` · line 6157 · unverified · axioms unavailable

```lean
theorem OMA.solution : type_of% @OMA.S_oeis_a282161.main
```

### [`2026-12-15-03-expanded.lean`](lean/unverified/2026-12-15-03-expanded.lean)

**unverified — fails.**

First error

> unsolved goals
> case hfree
> ⊢ ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M
> 
> case hseed
> ⊢ ∀ m ∈ A282161.seeds,
>     A282161.Hard m → ∀ (p : ℕ), A282161.Inert p → 1024 < p → A282161.Hard (p ^ 4 * m) → 1 < S_oeis_a282161.a (p ^ 4 * m)

- `round_ex` · line 14 · unverified · axioms unavailable

```lean
theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a
```

- `red` · line 21 · unverified · axioms unavailable

```lean
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f
```

- `of_sqrt` · line 85 · unverified · axioms unavailable

```lean
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `sqrt_of_jac` · line 97 · unverified · axioms unavailable

```lean
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s
```

- `jacE` · line 109 · unverified · axioms unavailable

```lean
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1
```

- `jacO` · line 124 · unverified · axioms unavailable

```lean
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1
```

- `cop4` · line 148 · unverified · axioms unavailable

```lean
theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4
```

- `caseE` · line 155 · unverified · axioms unavailable

```lean
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `caseO` · line 182 · unverified · axioms unavailable

```lean
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `three_squares` · line 221 · unverified · axioms unavailable

```lean
theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `finite_reps` · line 256 · unverified · axioms unavailable

```lean
lemma finite_reps (n : ℕ) : (reps n).Finite
```

- `square8` · line 265 · unverified · axioms unavailable

```lean
lemma square8 (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4
```

- `even_of_eight` · line 270 · unverified · axioms unavailable

```lean
lemma even_of_eight {x y z w : ℕ} (e : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `even_of_four` · line 279 · unverified · axioms unavailable

```lean
lemma even_of_four {y z w : ℕ} (e : 4 ∣ y^2+z^2+w^2) :
    2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `cancel_sq16` · line 287 · unverified · axioms unavailable

```lean
lemma cancel_sq16 {b : ℤ} (hb : IsSquare (16*b)) : IsSquare b
```

- `scale_mem` · line 297 · unverified · axioms unavailable

```lean
lemma scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16*n)
```

- `scale_surj` · line 306 · unverified · axioms unavailable

```lean
lemma scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16*n)) :
    ∃ u ∈ reps n, scale u = v
```

- `count_scale` · line 325 · unverified · axioms unavailable

```lean
theorem count_scale (n : ℕ) : a (16*n) = a n
```

- `no_three` · line 334 · unverified · axioms unavailable

```lean
lemma no_three {r s u n : ℕ} (h : Hard n) (e : r^2+s^2+u^2=n) : False
```

- `first_pos` · line 347 · unverified · axioms unavailable

```lean
lemma first_pos {n x y z w : ℕ} (h : Hard n) (p : P n x y z w) : 0 < x
```

- `pair_iff` · line 355 · unverified · axioms unavailable

```lean
lemma pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) :
    Pair t d ↔ IsSquare ((12*(t:ℤ)^2)^2 + (5*d)^2)
```

- `norm_iff` · line 384 · unverified · axioms unavailable

```lean
lemma norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d=(y:ℤ)-2*z) (hu : u=2*y+z) :
    shift t d + (u^2 + 5*w^2) = 5*n ↔ (t*t)^2+y^2+z^2+w^2=n
```

- `encode_mem` · line 392 · unverified · axioms unavailable

```lean
lemma encode_mem {n : ℕ} (hn : Hard n) {v : Quad} (hv : v ∈ reps n) :
    encode v ∈ codes n
```

- `encode_inj` · line 407 · unverified · axioms unavailable

```lean
lemma encode_inj {n : ℕ} {v v' : Quad} (hv : v ∈ reps n) (hv' : v' ∈ reps n)
    (he : encode v = encode v') : v = v'
```

- `encode_surj` · line 420 · unverified · axioms unavailable

```lean
lemma encode_surj {n : ℕ} {c : Code} (hc : c ∈ codes n) :
    ∃ v ∈ reps n, encode v = c
```

- `count_codes` · line 439 · unverified · axioms unavailable

```lean
theorem count_codes {n : ℕ} (hn : Hard n) : a n = (codes n).ncard
```

- `inert` · line 451 · unverified · axioms unavailable

```lean
lemma inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5 : ZMod p)
```

- `inert_dvd` · line 464 · unverified · axioms unavailable

```lean
lemma inert_dvd {p u w : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (e : p ∣ u^2+5*w^2) : p^2 ∣ u^2+5*w^2
```

- `omit_shift` · line 480 · unverified · axioms unavailable

```lean
lemma omit_shift {p s k : ℕ} (hp : p.Prime) (h : p % 20 = 11)
    (hk : k ≡ s + p [MOD p^2]) (u w : ℕ) : s + (u^2 + 5*w^2) ≠ k
```

- `avoid` · line 489 · unverified · axioms unavailable

```lean
lemma avoid (S : Finset ℕ) (r : ℕ) :
    ∃ m a : ℕ, 0 < m ∧ ∀ k : ℕ, k ≡ a [MOD m] →
    k ≡ 5*r [MOD 160] ∧ ∀ s ∈ S, ∀ u w : ℕ, s + (u^2+5*w^2) ≠ k
```

- `large_gap` · line 510 · unverified · axioms unavailable

```lean
lemma large_gap (B N r : ℕ) :
    ∃ n > N, n ≡ r [MOD 32] ∧ ∀ s ≤ B, ∀ u w : ℕ, s+(u^2+5*w^2) ≠ 5*n
```

- `shift_bound` · line 521 · unverified · axioms unavailable

```lean
lemma shift_bound {t B : ℕ} {d : ℤ} (h : Pair t d) (ht : t*t ≤ B) :
    shift t d ≤ 5*B^2 + (144*B^2)^2
```

- `no_bounded_first` · line 536 · unverified · axioms unavailable

```lean
theorem no_bounded_first (B N r : ℕ) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD 32] ∧ ∀ x y z w, P n x y z w → B < x
```

- `ternary` · line 556 · unverified · axioms unavailable

```lean
lemma ternary {r s t n : ℕ} (ht : 0 < t) (he : r^2+s^2+t^2=n) :
    (0,r,s,t) ∈ reps n
```

- `unique_rep` · line 561 · unverified · axioms unavailable

```lean
lemma unique_rep {n : ℕ} (h : a n = 1) {v v' : Quad} (hv : v ∈ reps n)
    (hv' : v' ∈ reps n) : v = v'
```

- `pos_last` · line 568 · unverified · axioms unavailable

```lean
lemma pos_last {n : ℕ} (hn : 0 < n) (h : ∃ r s t : ℕ, r^2+s^2+t^2=n) :
    ∃ r s t : ℕ, 0 < t ∧ r^2+s^2+t^2=n
```

- `unique_shape` · line 577 · unverified · axioms unavailable

```lean
lemma unique_shape {n r s t : ℕ} (h : a n = 1) (ht : 0 < t) (e : r^2+s^2+t^2=n) :
    ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ n = (k*t)^2+(k*t)^2+t^2
```

- `unique_coord` · line 589 · unverified · axioms unavailable

```lean
lemma unique_coord {n j t : ℕ} (h : a n = 1) (ht : 0 < t) (e : j^2+j^2+t^2=n)
    {x y z : ℕ} (hs : x^2+y^2+z^2=n) : x = j ∨ x = t
```

- `odd_factor` · line 604 · unverified · axioms unavailable

```lean
lemma odd_factor {t : ℕ} (ht : 2 < t) (hd : ¬ 4 ∣ t) :
    ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 0 < m ∧ t = p*m
```

- `vector` · line 617 · unverified · axioms unavailable

```lean
lemma vector {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ a b c : ℤ, a^2+b^2+c^2=2*p ∧ -(p:ℤ) < a^2-p ∧ a^2-p < p ∧ a^2-p ≠ 0
```

- `reflect` · line 634 · unverified · axioms unavailable

```lean
lemma reflect {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) (hk01 : k=0 ∨ k=1) :
    ∃ x y z : ℕ, x^2+y^2+z^2=(k*p)^2+(k*p)^2+p^2 ∧ x ≠ k*p ∧ x ≠ p
```

- `unique_small` · line 671 · unverified · axioms unavailable

```lean
lemma unique_small {n t k : ℕ} (h : a n = 1) (ht : 0 < t)
    (hd : ¬16 ∣ n) (hk : k=0 ∨ k=1) (e : n=(k*t)^2+(k*t)^2+t^2) : n = 1
```

- `easy` · line 702 · unverified · axioms unavailable

```lean
theorem easy {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (h : ¬Hard n) :
    0 < a n ∧ (a n = 1 → n=1)
```

- `seed_pos` · line 727 · unverified · axioms unavailable

```lean
lemma seed_pos {n : ℕ} (h : n ∈ seeds) : 0 < a n
```

- `seed_goal` · line 744 · unverified · axioms unavailable

```lean
lemma seed_goal {n : ℕ} (h : n ∈ seeds) : GoalAt n
```

- `scale_goal` · line 747 · unverified · axioms unavailable

```lean
lemma scale_goal {n : ℕ} (h : GoalAt n) : GoalAt (16*n)
```

- `easy_goal` · line 755 · unverified · axioms unavailable

```lean
lemma easy_goal {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (he : ¬Hard n) : GoalAt n
```

- `finite_codes` · line 759 · unverified · axioms unavailable

```lean
lemma finite_codes {n : ℕ} (_hn : Hard n) : (codes n).Finite
```

- `equivalence` · line 767 · unverified · axioms unavailable

```lean
theorem equivalence : (∀ n : ℕ, 0 < n → GoalAt n) ↔ Coverage
```

- `binary_reduce` · line 800 · unverified · axioms unavailable

```lean
lemma binary_reduce (m : ℕ) (a b c x y : ℤ) (ha : 0 < a) (he : a*c-b^2=5)
    (hb : a ≤ m) :
    ∃ r s : ℤ, r^2+5*s^2=Binary a b c x y ∨ r^2+5*s^2=2*Binary a b c x y
```

- `residue5` · line 836 · unverified · axioms unavailable

```lean
lemma residue5 (x : ℤ) : x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4
```

- `root_norm` · line 845 · unverified · axioms unavailable

```lean
lemma root_norm {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : Root k) :
    ∃ r s : ℕ, r^2+5*s^2=k
```

- `norm_of_root` · line 857 · unverified · axioms unavailable

```lean
lemma norm_of_root {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h : RootUpToSquare k) :
    ∃ r s : ℕ, r^2+5*s^2=k
```

- `two_norms` · line 868 · unverified · axioms unavailable

```lean
lemma two_norms {k D : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (hb : 3*D^2 ≤ k) (h : ∃ r s : ℕ, r^2+5*s^2=k) :
    ∃ u w v z : ℕ, u^2+5*w^2=9*k ∧ v^2+5*z^2=9*k ∧
    0<w ∧ 0<z ∧ 2*D≤u ∧ 2*D≤v ∧ u≠v
```

- `choose_sign` · line 907 · unverified · axioms unavailable

```lean
lemma choose_sign {n t D u w : ℕ} (ht : 0 < t) (hp : Pair t D) (hw : 0 < w)
    (hb : 2*D ≤ u) (he : 5*t^4+D^2+(u^2+5*w^2)=5*n) :
    ∃ d : ℤ, Good n t d u w
```

- `two_of_norm` · line 922 · unverified · axioms unavailable

```lean
lemma two_of_norm {n t D k : ℕ} (hn : Hard n) (ht : 0 < t) (hp : Pair t D)
    (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6)
    (h : ∃ r s : ℕ, r^2+5*s^2=k) : 1 < a n
```

- `odd_pow` · line 933 · unverified · axioms unavailable

```lean
lemma odd_pow {t : ℕ} (ht : Odd t) : t^2%8=1 ∧ t^4%8=1
```

- `sufficient` · line 939 · unverified · axioms unavailable

```lean
theorem sufficient {n t D k : ℕ} (hn : Hard n) (ht : Odd t) (hd : Odd D) (h5d : ¬5 ∣ D)
    (hp : Pair t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k)
    (h : RootUpToSquare k) : 1 < a n
```

- `symbol_one` · line 961 · unverified · axioms unavailable

```lean
lemma symbol_one {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6) :
    J(-5 | k) = 1
```

- `prime_root` · line 973 · unverified · axioms unavailable

```lean
lemma prime_root {p : ℕ} (hp : p.Prime) (h : ¬Inert p) : ∃ a : ℕ, p ∣ a^2+5
```

- `squarefree_root` · line 984 · unverified · axioms unavailable

```lean
lemma squarefree_root (m : ℕ) (hm : Squarefree m)
    (h : ∀ p : ℕ, Inert p → ¬p ∣ m) : ∃ b : ℕ, m ∣ b^2+5
```

- `root_of_avoid` · line 1000 · unverified · axioms unavailable

```lean
lemma root_of_avoid {k : ℕ} (h : ∀ p : ℕ, Inert p → ¬p ∣ k) : RootUpToSquare k
```

- `small_inert` · line 1005 · unverified · axioms unavailable

```lean
lemma small_inert {k : ℕ} (hkpos : 0 < k) (hk : J(-5 | k) = 1) {p : ℕ} (hp : Inert p) (hd : p ∣ k) :
    ∃ q : ℕ, Inert q ∧ q ∣ k ∧ q^2 ≤ k
```

- `inert_large` · line 1018 · unverified · axioms unavailable

```lean
lemma inert_large {p : ℕ} (hp : Inert p) : 5 < p
```

- `no_inert_root` · line 1025 · unverified · axioms unavailable

```lean
lemma no_inert_root {m : ℕ} (h : Root m) {p : ℕ} (hp : Inert p) : ¬p ∣ m
```

- `prime_progression` · line 1034 · unverified · axioms unavailable

```lean
lemma prime_progression {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (N : ℕ)
    (h : ∀ p : ℕ, Inert p → p ∣ m → ¬p ∣ k) :
    ∃ j > N, ∀ p : ℕ, Inert p → p ∣ k + m*j → J(-5 | k+m*j) ≠ 1
```

- `shifts9` · line 1072 · unverified · axioms unavailable

```lean
lemma shifts9 (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9
```

- `pair_scale` · line 1097 · unverified · axioms unavailable

```lean
lemma pair_scale {t D : ℕ} (h : Admissible t D) {c : ℕ} (hc : c ≡ 1 [MOD 90]) :
    Admissible (t*c) (D*c^2)
```

- `inert90` · line 1113 · unverified · axioms unavailable

```lean
lemma inert90 {p : ℕ} (hp : Inert p) : ¬p ∣ 90
```

- `multiplier` · line 1121 · unverified · axioms unavailable

```lean
lemma multiplier (M r : ℕ) (hM : 0 < M) :
    ∃ c : ℕ, c ≡ 1 [MOD 90] ∧ ∀ p : ℕ, Inert p → p ∣ M → (p ∣ c ↔ ¬p ∣ r)
```

- `local_shift` · line 1142 · unverified · axioms unavailable

```lean
lemma local_shift (M r : ℕ) (hM : 0 < M) :
    ∃ t D : ℕ, Admissible t D ∧ (5*t^4+D^2)%9=(5*r)%9 ∧
      ∀ p : ℕ, Inert p → p ∣ M → (p ∣ 5*t^4+D^2 ↔ ¬p ∣ r)
```

- `arrange` · line 1157 · unverified · axioms unavailable

```lean
lemma arrange (M r : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ t D n k : ℕ, Admissible t D ∧ Hard n ∧ n ≡ r [MOD M] ∧
    5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k ∧
    ∀ p : ℕ, Inert p → p ∣ 160*M → ¬p ∣ k
```

- `k_symbol` · line 1193 · unverified · axioms unavailable

```lean
lemma k_symbol {n t D k : ℕ} (hn : Hard n) (hp : Admissible t D)
    (he : 5*t^4+D^2+9*k=5*n) : J(-5 | k) = 1
```

- `arbitrarily_large` · line 1206 · unverified · axioms unavailable

```lean
theorem arbitrarily_large (M r N : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD M] ∧ Hard n ∧ 1 < a n
```

- `combine_sound` · line 1236 · unverified · axioms unavailable

```lean
lemma combine_sound {a b : Mask} {A B C : Quad → Prop}
    (ha : Sound a A) (hb : Sound b B)
    (hA : ∀ v, A v → C v) (hB : ∀ v, B v → C v) (hd : ∀ v, A v → B v → False) :
    Sound (combine a b) C
```

- `sqBit` · line 1260 · unverified · axioms unavailable

```lean
lemma sqBit {w n : ℕ} (h : (sqMask w).testBit n = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=n
```

- `point_sound` · line 1284 · unverified · axioms unavailable

```lean
lemma point_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (onePoint w l i) (fun v => key v = tag l ∧ v.2.2.1 = l.2.2.1+i)
```

- `line_sound` · line 1307 · unverified · axioms unavailable

```lean
lemma line_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (lineMask w l i) (fun v => key v = tag l ∧ v.2.2.1 < l.2.2.1+i)
```

- `cover_sound` · line 1321 · unverified · axioms unavailable

```lean
lemma cover_sound (w : ℕ) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : Sound (cover w ls) (fun v => key v ∈ ls.map tag)
```

- `need_bit` · line 1337 · unverified · axioms unavailable

```lean
lemma need_bit (b n : ℕ) (hn : n < 32*2^b) (hh : Hard n) :
    (need b).testBit n = true
```

- `exempt_mem` · line 1355 · unverified · axioms unavailable

```lean
lemma exempt_mem {ls : List ℕ} {n : ℕ} (h : (exempt ls).testBit n = true) : n ∈ ls
```

- `verified_sound` · line 1371 · unverified · axioms unavailable

```lean
lemma verified_sound {b w : ℕ} {ls : List Line} (hc : Verified b w ls) (n : ℕ)
    (hn : n < 32*2^b) (hh : Hard n) (hs : n ∉ seeds) : 1 < a n
```

- `checked` · line 1444 · unverified · axioms unavailable

```lean
lemma checked : Verified 14 724 lines
```

- `interval` · line 1448 · unverified · axioms unavailable

```lean
theorem interval (n : ℕ) (hn : n < 524288) (hh : Hard n) (hs : n ∉ seeds) :
    1 < OMA.S_oeis_a282161.a n
```

- `wBits_sound` · line 1461 · unverified · axioms unavailable

```lean
lemma wBits_sound {d w k : ℕ} (h : (wBits d w).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=32*k+d
```

- `cached_eq` · line 1485 · unverified · axioms unavailable

```lean
lemma cached_eq (d k : ℕ) (h : (cached d).testBit k = true) : (wBits d 2896).testBit k = true
```

- `unit_sound` · line 1493 · unverified · axioms unavailable

```lean
lemma unit_sound {r b k : ℕ} (hr : r < 32) (h : (unitBits r b).testBit k = true) :
    ∃ j : ℕ, 0 < j ∧ b+j^2=32*k+r
```

- `addOne_eq` · line 1501 · unverified · axioms unavailable

```lean
lemma addOne_eq (m : ℕ) (a : Mask) : addOne m a = combine (m,0) a
```

- `pat_sound` · line 1510 · unverified · axioms unavailable

```lean
lemma pat_sound {r : ℕ} (hr : r < 32) (b u k i : ℕ) :
    let F
```

- `findPat_eq` · line 1539 · unverified · axioms unavailable

```lean
lemma findPat_eq (r b u : ℕ) (ls : List (ℕ × ℕ)) : findPat r b u ls = pat r b u 1176
```

- `lane_point` · line 1568 · unverified · axioms unavailable

```lean
lemma lane_point {r k : ℕ} {l : Line} (hl : ok l = true)
    (hk : start l/32 ≤ k) {i : ℕ}
    (h : ∃ w : ℕ, 0 < w ∧ start l%32+2*slope l*i+5*i^2+w^2=32*(k-start l/32)+r) :
    ∃ v ∈ reps (32*k+r), key v = tag l ∧ v.2.2.1 = l.2.2.1+i
```

- `lane_sound` · line 1586 · unverified · axioms unavailable

```lean
lemma lane_sound {r : ℕ} (hr : r < 32) {l : Line} (hl : ok l = true) :
    At r (laneMask r l) (fun v => key v = tag l)
```

- `lane_cover_sound` · line 1603 · unverified · axioms unavailable

```lean
lemma lane_cover_sound {r : ℕ} (hr : r < 32) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : At r (laneCover r ls) (fun v => key v ∈ ls.map tag)
```

- `extract_bit` · line 1628 · unverified · axioms unavailable

```lean
lemma extract_bit {x k lo hi : ℕ} (hk : lo ≤ k) (hk' : k < hi)
    (e : (x ||| ((1 <<< lo)-1)) % (1 <<< hi) = (1 <<< hi)-1) :
    x.testBit k = true
```

- `lane_interval` · line 1635 · unverified · axioms unavailable

```lean
lemma lane_interval {r : ℕ} {ls : List Line} (hr : r < 32)
    (cert : ls.all ok = true ∧ (ls.map tag).Nodup ∧
    ((laneCover r ls).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1)
    {k : ℕ} (hk : 16384 ≤ k) (hk' : k < 262144) : 1 < a (32*k+r)
```

- `lane7` · line 1713 · unverified · axioms unavailable

```lean
lemma lane7 : rows7.all ok = true ∧ (rows7.map tag).Nodup ∧
    ((laneCover 7 rows7).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane15` · line 1785 · unverified · axioms unavailable

```lean
lemma lane15 : rows15.all ok = true ∧ (rows15.map tag).Nodup ∧
    ((laneCover 15 rows15).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane23` · line 1857 · unverified · axioms unavailable

```lean
lemma lane23 : rows23.all ok = true ∧ (rows23.map tag).Nodup ∧
    ((laneCover 23 rows23).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane28` · line 1923 · unverified · axioms unavailable

```lean
lemma lane28 : rows28.all ok = true ∧ (rows28.map tag).Nodup ∧
    ((laneCover 28 rows28).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `lane31` · line 1995 · unverified · axioms unavailable

```lean
lemma lane31 : rows31.all ok = true ∧ (rows31.map tag).Nodup ∧
    ((laneCover 31 rows31).2 ||| ((1 <<< 16384)-1)) % (1 <<< 262144) = (1 <<< 262144)-1
```

- `big_interval` · line 2000 · unverified · axioms unavailable

```lean
theorem big_interval {n : ℕ} (hh : Hard n) (hs : n ∉ seeds) (hn : n < 8388608) :
    1 < OMA.S_oeis_a282161.a n
```

- `available` · line 2021 · unverified · axioms unavailable

```lean
lemma available (n : ℕ) (hn : 8388608 ≤ n) :
    ∃ t D k : ℕ, Admissible t D ∧ 5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k
```

- `obstruction` · line 2062 · unverified · axioms unavailable

```lean
lemma obstruction {n t D k : ℕ} (hh : Hard n) (h1 : a n ≤ 1)
    (hp : Admissible t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k) (hk : 0 < k) :
    ∃ p : ℕ, Inert p ∧ p ∣ k ∧ p^2 ≤ k
```

- `many_goal` · line 2075 · unverified · axioms unavailable

```lean
lemma many_goal {n : ℕ} (h : 1 < a n) : GoalAt n
```

- `below` · line 2078 · unverified · axioms unavailable

```lean
theorem below (n : ℕ) (hn : 0 < n) (hu : n < 8388608) : GoalAt n
```

- `not_seed` · line 2090 · unverified · axioms unavailable

```lean
lemma not_seed {n : ℕ} (hn : 8388608 ≤ n) : n ∉ seeds
```

- `tail_iff` · line 2093 · unverified · axioms unavailable

```lean
theorem tail_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n ≥ 8388608, Hard n → 1 < a n)
```

- `two_bad_primes` · line 2110 · unverified · axioms unavailable

```lean
lemma two_bad_primes {q : ℕ} (hq : Squarefree q) (hj : J(-5 | q) = 1)
    (hb : ¬Root q) : ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q
```

- `must_be_blocked` · line 2128 · unverified · axioms unavailable

```lean
lemma must_be_blocked {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {t D k : ℕ} (ht : Test n t D k) : Blocked k
```

- `reduce_to_blocked` · line 2147 · unverified · axioms unavailable

```lean
theorem reduce_to_blocked
    (h : ∀ n ≥ 8388608, Hard n →
      (∀ t D k, Test n t D k → Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `root_test` · line 2164 · unverified · axioms unavailable

```lean
lemma root_test {K : ℕ} (h5 : K%5=1 ∨ K%5=4) (h8 : K%8=5 ∨ K%8=6)
    (h : ¬Blocked K) : RootUpToSquare K
```

- `not_blocked` · line 2180 · unverified · axioms unavailable

```lean
lemma not_blocked {K : ℕ} (hpos : 0 < K) (h : NoSmallInert K) : ¬Blocked K
```

- `pos_norm` · line 2188 · unverified · axioms unavailable

```lean
lemma pos_norm {K u w : ℕ} (h8 : K%8=5 ∨ K%8=6) (h : u^2+5*w^2=K) :
    0 < w
```

- `wide_norm` · line 2195 · unverified · axioms unavailable

```lean
lemma wide_norm {K D : ℕ} (h5 : K%5=1 ∨ K%5=4)
    (hroot : RootUpToSquare K)
    (hwide : 5*(K/5).sqrt^2+4*D^2 ≤ K) :
    ∃ u w : ℕ, u^2+5*w^2=K ∧ 2*D ≤ u
```

- `even_sum_norm` · line 2203 · unverified · axioms unavailable

```lean
lemma even_sum_norm {x y : ℕ} (h : 2 ∣ x^2+5*y^2) : x%2=y%2
```

- `parity` · line 2212 · unverified · axioms unavailable

```lean
lemma parity {a b x y : ℕ} (hab : a%2=b%2) (hxy : x%2=y%2) :
    2 ∣ a*x+5*b*y ∧ 2 ∣ ((a:ℤ)*y-b*x).natAbs
```

- `product_norm` · line 2220 · unverified · axioms unavailable

```lean
lemma product_norm {a b e m j D : ℕ} (he : e=1 ∨ e=2) (hm : a^2+5*b^2=e*m)
    (hwide : 4*D^2*e ≤ min (a^2) (5*b^2)*j)
    (h5 : (e*j)%5=1 ∨ (e*j)%5=4) (hroot : RootUpToSquare (e*j)) :
    ∃ u w : ℕ, u^2+5*w^2=m*j ∧ 2*D ≤ u
```

- `pass_code` · line 2261 · unverified · axioms unavailable

```lean
lemma pass_code {n t D : ℕ} (h : Pass n t D) :
    ∃ c ∈ codes n, (c.1,c.2.1.natAbs)=(t,D)
```

- `pass_two` · line 2275 · unverified · axioms unavailable

```lean
lemma pass_two {n t D t' D' : ℕ} (hh : Hard n) (h : Pass n t D) (h' : Pass n t' D')
    (hne : (t,D) ≠ (t',D')) : 1 < a n
```

- `reduce_to_two` · line 2283 · unverified · axioms unavailable

```lean
theorem reduce_to_two (h : ∀ n ≥ 8388608, Hard n →
    ∃ t D t' D' : ℕ, Pass n t D ∧ Pass n t' D' ∧ (t,D) ≠ (t',D')) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `exp_vanish` · line 2300 · unverified · axioms unavailable

```lean
lemma exp_vanish {ι : Type} (s : Finset ι) (c z : ι → ℂ)
    (h : ∀ i < s.card, ∑ j ∈ s, c j * z j ^ i = 0) :
    ∀ i : ℕ, ∑ j ∈ s, c j * z j ^ i = 0
```

- `Few.nonzero` · line 2333 · unverified · axioms unavailable

```lean
lemma Few.nonzero {f : ℕ → ℂ} {B : ℕ} (h : Few f B) (h' : ∃ i, f i ≠ 0) :
    ∃ i < B, f i ≠ 0
```

- `Few.mul` · line 2341 · unverified · axioms unavailable

```lean
lemma Few.mul {f g : ℕ → ℂ} {a b : ℕ} (hf : Few f a) (hg : Few g b) :
    Few (fun i => f i * g i) (a*b)
```

- `few_eval` · line 2358 · unverified · axioms unavailable

```lean
lemma few_eval (P : ℂ[X]) (h : P.natDegree ≤ 4) (z : ℂ) :
    Few (fun i => P.eval (z^(1+90*i))) 5
```

- `roots_indicator` · line 2369 · unverified · axioms unavailable

```lean
lemma roots_indicator {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    ∃ f : ℕ → ℂ, Few f 5 ∧ ∀ i : ℕ, f i ≠ 0 ↔ ((↑(1+90*i:ℕ) : ZMod p)^4 ≠ a)
```

- `few_indicator` · line 2401 · unverified · axioms unavailable

```lean
lemma few_indicator (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ f : ℕ → ℂ, Few f (5^s.card) ∧
      ∀ i : ℕ, f i ≠ 0 ↔ ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `finite_sieve` · line 2425 · unverified · axioms unavailable

```lean
lemma finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ i < 5^s.card, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `bounded_shifts` · line 2453 · unverified · axioms unavailable

```lean
lemma bounded_shifts (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9 ∧ 5*t^4 + 28*D^2 < 5*8388608
```

- `test_avoid` · line 2480 · unverified · axioms unavailable

```lean
theorem test_avoid {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : threshold s.card ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `new_pair` · line 2511 · unverified · axioms unavailable

```lean
theorem new_pair {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : threshold s.card ≤ n) :
    ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p ∉ s ∧ r ∉ s ∧
      ∃ t D k, Test n t D k ∧ p*r ∣ k
```

- `threshold_mono` · line 2524 · unverified · axioms unavailable

```lean
lemma threshold_mono : Monotone threshold
```

- `many_obstructions` · line 2530 · unverified · axioms unavailable

```lean
theorem many_obstructions {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (j : ℕ) (hn : threshold (2*j) ≤ n) :
    ∃ S : Finset ℕ, S.card=2*j+2 ∧ ∀ p ∈ S, Obstructing n p
```

- `round_down` · line 2562 · unverified · axioms unavailable

```lean
lemma round_down (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (ha : P a)
    (N : ℕ) (hb : ∀ x : ℕ, P x → x ≤ N) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ ¬P (x+d)
```

- `round_up` · line 2579 · unverified · axioms unavailable

```lean
lemma round_up (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop)
    (N : ℕ) (hb : ∀ x : ℕ, N ≤ x → P x) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ (x=a ∨ ∃ y, x=y+d ∧ ¬P y)
```

- `residues` · line 2592 · unverified · axioms unavailable

```lean
lemma residues (N : ℕ) (hn : Hard N) :
    ∃ a b : ℕ, a ≤ 4 ∧ b ≤ 7 ∧ (6+9*a^2+45*b^2) % 160 = (5*N) % 160
```

- `residue_step` · line 2604 · unverified · axioms unavailable

```lean
lemma residue_step {N a b r s t : ℕ} (he : (6+9*a^2+45*b^2) % 160 = (5*N) % 160)
    (hr : r ≡ a [MOD 80]) (hs : s ≡ b [MOD 16]) (ht : t ≡ 1 [MOD 40]) :
    (6*t^4+9*r^2+45*s^2) % 160 = (5*N) % 160
```

- `pair_of_one` · line 2625 · unverified · axioms unavailable

```lean
lemma pair_of_one {n t r s : ℕ} (hn : Hard n) (ht : t ≡ 1 [MOD 40])
    (he : 6*t^4+9*r^2+45*s^2=5*n) (hb : 3*t^4 ≤ r^2) :
    1 < a n
```

- `first_round` · line 2646 · unverified · axioms unavailable

```lean
lemma first_round {N a : ℕ} (hn : 8388608 ≤ N) (ha : a ≤ 4) :
    ∃ r : ℕ, r ≡ a [MOD 80] ∧ 2000 ≤ r ∧ 9*r^2+6 ≤ 5*N ∧
    5*N < 9*(r+80)^2+6
```

- `second_round` · line 2655 · unverified · axioms unavailable

```lean
lemma second_round {N r : ℕ} (hr : 2000 ≤ r) (he : 9*r^2+6 ≤ 5*N)
    (hh : 5*N < 9*(r+80)^2+6) :
    ∃ t : ℕ, t ≡ 1 [MOD 40] ∧ 3*t^4 ≤ r^2 ∧ t^4 ≤ 250*r ∧
    6*t^4+9*r^2 ≤ 5*N ∧ 5*N < 6*t^4+9*r^2+960*(t+40)^3
```

- `round_bound` · line 2668 · unverified · axioms unavailable

```lean
lemma round_bound {B N r t : ℕ} (hB : 4 ≤ B) (hN : N ≤ B^16)
    (he : 9*r^2+6 ≤ 5*N) (ht : t^4 ≤ 250*r) :
    960*(t+40)^3 ≤ 491520*(B^3)^2
```

- `last_round` · line 2684 · unverified · axioms unavailable

```lean
lemma last_round {N b L U : ℕ} (hb : b ≤ 7) (hU : 64 ≤ U)
    (h : L ≤ 5*N) (h' : 5*N < L+491520*U^2) :
    ∃ s : ℕ, s ≡ b [MOD 16] ∧ 5*N ≤ L+45*s^2 ∧ L+45*s^2 ≤ 5*N+155000*U
```

- `nearby` · line 2697 · unverified · axioms unavailable

```lean
theorem nearby {N B : ℕ} (hN : 8388608 ≤ N) (hh : Hard N)
    (hb : 4 ≤ B) (hu : N ≤ B^16) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ N+31000*B^3 ∧ m ≡ N [MOD 32] ∧ 1 < a m
```

- `pack_bound` · line 2720 · unverified · axioms unavailable

```lean
lemma pack_bound {L a b : ℕ} {U : ℤ} (ha : a ≤ b) (hb : b ≤ L)
    (hu : U ≤ L) : pack L a b U ≤ 5*L
```

- `unpack` · line 2728 · unverified · axioms unavailable

```lean
lemma unpack {L a a' b : ℕ} {U V U' V' : ℤ} (ha : a ≤ b) (ha' : a' ≤ b)
    (hb : 0 < b) (hc : Nat.Coprime a b) (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (he : (a:ℤ)*U+b*V=a'*U'+b*V') (hp : pack L a b U=pack L a' b U') :
    a=a' ∧ U=U' ∧ V=V'
```

- `primitive` · line 2750 · unverified · axioms unavailable

```lean
lemma primitive {g A B : ℕ} (hg : 0 < g) (he : A.gcd B = g) (hab : A ≤ B) :
    g*(A/g)=A ∧ g*(B/g)=B ∧ 0<B/g ∧ Nat.Coprime (A/g) (B/g)
```

- `equal_direction` · line 2757 · unverified · axioms unavailable

```lean
lemma equal_direction {L g A B A' B' : ℕ} {U V U' V' : ℤ}
    (hg : 0 < g) (he : A.gcd B = g) (he' : A'.gcd B' = g)
    (hab : A ≤ B) (hab' : A' ≤ B') (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (heq : (A:ℤ)*U+B*V=A'*U'+B'*V')
    (hc : (B/g,pack L (A/g) (B/g) U)=(B'/g,pack L (A'/g) (B'/g) U')) :
    A=A' ∧ B=B' ∧ U=U' ∧ V=V'
```

- `one_side` · line 2777 · unverified · axioms unavailable

```lean
lemma one_side {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ B i ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ L/g*(5*L+1)
```

- `both_sides` · line 2799 · unverified · axioms unavailable

```lean
lemma both_sides {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ L ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ -(L:ℤ) ≤ V i ∧ V i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ 2*(L/g*(5*L+1))
```

- `dvd_three` · line 2831 · unverified · axioms unavailable

```lean
lemma dvd_three {g t x y z : ℕ} (hx : roots g t x) (hy : roots g t y) (hz : roots g t z) :
    (g:ℤ) ∣ p3 x y z * f3 x y z
```

- `dvd_four` · line 2840 · unverified · axioms unavailable

```lean
lemma dvd_four {g t x y z w : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) :
    (g:ℤ) ∣ p4 x y z w * ((x:ℤ)+y+z+w)
```

- `dvd_five` · line 2855 · unverified · axioms unavailable

```lean
lemma dvd_five {g t x y z w v : ℕ} (hx : roots g t x) (hy : roots g t y)
    (hz : roots g t z) (hw : roots g t w) (hv : roots g t v) :
    (g:ℤ) ∣ p5 x y z w v
```

- `block_gap` · line 2872 · unverified · axioms unavailable

```lean
lemma block_gap {d x y : ℕ} (hd : 0<d) (he : x/d=y/d) (hn : x≠y) :
    0<((x:ℤ)-y).natAbs ∧ ((x:ℤ)-y).natAbs<d
```

- `pick` · line 2881 · unverified · axioms unavailable

```lean
lemma pick {S : Finset ℕ} {n : ℕ} (h : n < S.card) :
    ∃ x ∈ S, n ≤ (S.erase x).card
```

- `block_count` · line 2886 · unverified · axioms unavailable

```lean
lemma block_count {g t d q : ℕ} (hd : 0<d) (hg : 6*d^10 ≤ g)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x/d=q) : S.card ≤ 4
```

- `roots_count` · line 2926 · unverified · axioms unavailable

```lean
lemma roots_count {g t d R : ℕ} (hd : 0<d) (hdR : d ≤ R) (hg : 6*d^10 ≤ g ∨ d=1)
    (S : Finset ℕ) (hS : ∀ x ∈ S, roots g t x ∧ x < R) : S.card*d ≤ 8*R
```

- `one_interval` · line 2947 · unverified · axioms unavailable

```lean
lemma one_interval {F : ℕ → ℕ} {C d a b : ℕ} (ha : 0<a) (hb : b ≤ 1024*a)
    (hF : ∀ g ∈ Ico a b, F g*g*d ≤ C) :
    (∑ g ∈ Ico a b, F g)*d ≤ 1024*C
```

- `large_divisors` · line 2963 · unverified · axioms unavailable

```lean
lemma large_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, ∀ d : ℕ, 0<d → 6*d^10 ≤ g → F g*g*d ≤ C)
    (d : ℕ) (hd : 0<d) : (∑ g ∈ Ico (6*d^10) M, F g)*d ≤ 2048*C
```

- `total_divisors` · line 2989 · unverified · axioms unavailable

```lean
lemma total_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, 0<g → ∀ d : ℕ, 0<d → (6*d^10 ≤ g ∨ d=1) → F g*g*d ≤ C) :
    (∑ g ∈ Ico 1 M, F g) ≤ 2053*C
```

- `reconstruct` · line 3019 · unverified · axioms unavailable

```lean
lemma reconstruct {x y x' y' : ℕ} (hd : diff x y = diff x' y')
    (he : orient x y = orient x' y') : x=x' ∧ y=y'
```

- `line_eq` · line 3025 · unverified · axioms unavailable

```lean
lemma line_eq (x y : ℕ) : (diff x y:ℤ)*orient x y=(x:ℤ)^2-y^2
```

- `recover` · line 3041 · unverified · axioms unavailable

```lean
lemma recover {i j : Two} (hf : first i=first j) (hs : second i=second j)
    (ha : A i=A j) (hb : B i=B j) (hu : U i=U j) (hv : V i=V j) : i=j
```

- `equation` · line 3049 · unverified · axioms unavailable

```lean
lemma equation (v : Two) (h : W v.1=W v.2) :
    (A v:ℤ)*U v+(B v:ℤ)*V v=6*((second v:ℤ)^4-(first v:ℤ)^4)
```

- `allowed` · line 3058 · unverified · axioms unavailable

```lean
lemma allowed (v : Two) (h : W v.1=W v.2) : roots (G v) (second v) (first v)
```

- `diag` · line 3064 · unverified · axioms unavailable

```lean
lemma diag (v : Two) (h : W v.1=W v.2) (hg : G v=0) : v.1=v.2
```

- `limits` · line 3080 · unverified · axioms unavailable

```lean
lemma limits {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    A v ≤ L ∧ B v ≤ L ∧ -(L:ℤ) ≤ U v ∧ U v ≤ L ∧ -(L:ℤ) ≤ V v ∧ V v ≤ L
```

- `gcd_bound` · line 3086 · unverified · axioms unavailable

```lean
lemma gcd_bound {R L : ℕ} (v : Two) (h₁ : fits R L v.1) (h₂ : fits R L v.2) :
    G v ≤ L
```

- `fixed` · line 3098 · unverified · axioms unavailable

```lean
lemma fixed {S : Finset Two} {R L g x y : ℕ} (hg : 0<g)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      first v=x ∧ second v=y) : S.card ≤ 2*(L/g*(5*L+1))
```

- `per_second` · line 3111 · unverified · axioms unavailable

```lean
lemma per_second {S : Finset Two} {R L g y d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g ∧
      second v=y) :
    S.card ≤ 2*(L/g*(5*L+1))*(8*R/d)
```

- `per_divisor` · line 3132 · unverified · axioms unavailable

```lean
lemma per_divisor {S : Finset Two} {R L g d : ℕ} (hg : 0<g)
    (hd : 0<d) (hdR : d ≤ R) (hgd : 6*d^10 ≤ g ∨ d=1)
    (hS : ∀ v ∈ S, fits R L v.1 ∧ fits R L v.2 ∧ W v.1 = W v.2 ∧ G v=g) :
    S.card*g*d ≤ 16*L*(5*L+1)*R^2
```

- `energy` · line 3158 · unverified · axioms unavailable

```lean
lemma energy {S : Finset Triple} {R L : ℕ} (hr : 0<R) (hl : L ≤ R^10)
    (hS : ∀ v ∈ S, fits R L v) :
    (collisions S).card ≤ S.card+2053*(16*L*(5*L+1)*R^2)
```

- `cs` · line 3201 · unverified · axioms unavailable

```lean
lemma cs (S : Finset Triple) (Z : Finset ℕ) :
    (∑ z ∈ Z, (fiber S z).card)^2 ≤ Z.card*(collisions S).card
```

- `mass` · line 3225 · unverified · axioms unavailable

```lean
lemma mass {T : ℕ} {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4) :
    T^5 ≤ 2*∑ z ∈ many S T, (fiber S z).card
```

- `many_count` · line 3244 · unverified · axioms unavailable

```lean
lemma many_count {T : ℕ} (ht : 0<T) {S : Finset Triple} (hS : S.card = T^5)
    (hW : (S.image W).card ≤ 300000000*T^4)
    (hE : (collisions S).card ≤ 10^20*T^6) :
    T^4 ≤ 4*10^20*(many S T).card
```

- `grid_card` · line 3267 · unverified · axioms unavailable

```lean
lemma grid_card (a b T : ℕ) : (grid a b T).card=T^5
```

- `grid_mem` · line 3275 · unverified · axioms unavailable

```lean
lemma grid_mem {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    0<t ∧ t ≤ 40*T ∧ 5120*T^2 ≤ r ∧ r ≤ 5200*T^2 ∧ 0<s ∧ s ≤ 23*T^2 ∧
    t ≡ 1 [MOD 40] ∧ r ≡ a [MOD 80] ∧ s ≡ b [MOD 16]
```

- `grid_bounds` · line 3285 · unverified · axioms unavailable

```lean
lemma grid_bounds {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    T^4 ≤ W (t,r,s)/5 ∧ W (t,r,s) < 300000000*T^4 ∧
    3*t^4 ≤ r^2 ∧ 2*t^2 ≤ 3*r
```

- `grid_energy` · line 3305 · unverified · axioms unavailable

```lean
lemma grid_energy {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    (collisions (grid a b T)).card ≤ 10^20*T^6
```

- `grid_many` · line 3324 · unverified · axioms unavailable

```lean
lemma grid_many {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    T^4 ≤ 4*10^20*(many (grid a b T) T).card
```

- `grid_fiber` · line 3337 · unverified · axioms unavailable

```lean
lemma grid_fiber {a₀ b T n : ℕ} (ha : a₀ ≤ 4) (hb : b ≤ 7) (hn : Hard n) :
    (fiber (grid a₀ b T) (5*n)).card ≤ a n
```

- `successful` · line 3356 · unverified · axioms unavailable

```lean
lemma successful {N a₀ b T z : ℕ} (hn : Hard N) (ha : a₀ ≤ 4) (hb : b ≤ 7)
    (he : (6+9*a₀^2+45*b^2)%160=(5*N)%160) (hz : z ∈ many (grid a₀ b T) T) :
    z=5*(z/5) ∧ T^4 ≤ z/5 ∧ z/5 < 60000000*T^4 ∧ z/5 ≡ N [MOD 32] ∧
    1 < a (z/5) ∧ T ≤ 600000000*a (z/5)
```

- `density` · line 3373 · unverified · axioms unavailable

```lean
theorem density {N : ℕ} (hn : Hard N) (T : ℕ) (ht : 0<T) :
    ∃ S : Finset ℕ, T^4 ≤ 4*10^20*S.card ∧ ∀ n ∈ S,
    T^4 ≤ n ∧ n < 60000000*T^4 ∧ n ≡ N [MOD 32] ∧ 1 < a n ∧ T ≤ 600000000*a n
```

- `fourth_mono` · line 3396 · unverified · axioms unavailable

```lean
theorem fourth_mono (n : ℕ) {p : ℕ} (hp : 0<p) : a n ≤ a (p^4*n)
```

- `hard_fourth` · line 3412 · unverified · axioms unavailable

```lean
lemma hard_fourth {n p : ℕ} (hh : Hard (p^4*n)) : Odd p ∧ Hard n
```

- `hard_not_sixteen` · line 3434 · unverified · axioms unavailable

```lean
lemma hard_not_sixteen {n : ℕ} (h : Hard n) : ¬16 ∣ n
```

- `reduce_fourth` · line 3438 · unverified · axioms unavailable

```lean
theorem reduce_fourth
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → 1 < a n)
    (hpowers : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, p.Prime → Odd p →
      8388608 ≤ p^4*m → Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `norm_prime` · line 3468 · unverified · axioms unavailable

```lean
lemma norm_prime {p : ℕ} (hp : p.Prime) (hi : ¬Inert p) :
    ∃ r s e : ℕ, (e=1 ∨ e=2) ∧ r^2+5*s^2=e*p
```

- `rotor` · line 3484 · unverified · axioms unavailable

```lean
lemma rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ h k : ℕ, h^2+5*k^2=p^2 ∧ 0<k ∧ ¬p ∣ h
```

- `twice` · line 3525 · unverified · axioms unavailable

```lean
lemma twice {p h k : ℕ} (hp : p.Prime) (ho : Odd p) (he : h^2+5*k^2=p^2)
    (hd : ¬p ∣ h) :
    (↑((h:ℤ)^2-5*k^2).natAbs:ℕ)^2+5*(2*h*k)^2=(p^2)^2 ∧
    ¬p ∣ ((h:ℤ)^2-5*k^2).natAbs
```

- `wide_rotor` · line 3547 · unverified · axioms unavailable

```lean
lemma wide_rotor {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p) :
    ∃ H K q l : ℕ, H^2+5*K^2=q^2 ∧ p ∣ q ∧ q*l=p^2 ∧ ¬p ∣ H ∧ q ≤ 2*H
```

- `wide_bound` · line 3558 · unverified · axioms unavailable

```lean
lemma wide_bound {H K q u w D : ℕ} (he : H^2+5*K^2=q^2) (hh : q ≤ 2*H)
    (hu : 2*D ≤ u) (hw : 16*D ≤ 4*u+15*w) : 2*D*q ≤ H*u+5*K*w
```

- `rotate` · line 3570 · unverified · axioms unavailable

```lean
lemma rotate {p q H K u w : ℕ} (hp : p.Prime) (hd : p ∣ q)
    (hh : ¬p ∣ H) (he : H^2+5*K^2=q^2) (hn : ¬p ∣ u^2+5*w^2) :
    ∃ v z : ℕ, v=H*u+5*K*w ∧ v^2+5*z^2=q^2*(u^2+5*w^2) ∧ 0<z ∧ ¬p ∣ v
```

- `lift_pair` · line 3602 · unverified · axioms unavailable

```lean
lemma lift_pair {t D : ℕ} (hp : Pair t D) {p : ℕ} (h : 0<p) :
    Pair (p*t) (↑(p^2*D:ℕ))
```

- `distinct` · line 3609 · unverified · axioms unavailable

```lean
lemma distinct {n t u w v z : ℕ} (hh : Hard n) (hu : ∃ d, Good n t d u w)
    (hv : ∃ d, Good n t d v z) (hne : u≠v) : 1 < a n
```

- `wide_seed` · line 3617 · unverified · axioms unavailable

```lean
lemma wide_seed {m p t D u w : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5)
    (hi : ¬Inert p) (hh : Hard (p^4*m))
    (ht : 0<t) (htd : Pair t D) (hw : 0<w) (hu : 2*D ≤ u)
    (hb : 16*D ≤ 4*u+15*w) (he : 5*t^4+D^2+(u^2+5*w^2)=5*m)
    (hn : ¬p ∣ u^2+5*w^2) : 1 < a (p^4*m)
```

- `code191` · line 3644 · unverified · axioms unavailable

```lean
lemma code191 {p u w : ℕ} (hp : 0<p) (hw : 0<w)
    (hu : 9*p^2 ≤ 2*u) (hm : (u:ℤ)%5=(17*(p:ℤ)^2)%5)
    (he : u^2+5*w^2=(p^2)^2*469) :
    ∃ d : ℤ, Good (p^4*191) (3*p) d u w
```

- `special191` · line 3657 · unverified · axioms unavailable

```lean
lemma special191 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h5 : p≠5) (hi : ¬Inert p)
    (hh : Hard (p^4*191)) (hn : ¬p ∣ 469) : 1 < a (p^4*191)
```

- `explicit_two` · line 3690 · unverified · axioms unavailable

```lean
lemma explicit_two {n x y z w x' y' z' w' : ℕ}
    (h : P n x y z w) (h' : P n x' y' z' w') (hne : x ≠ x') : 1 < a n
```

- `seed23_109` · line 3695 · unverified · axioms unavailable

```lean
lemma seed23_109 : 1 < a (109^4*23)
```

- `seed28_67` · line 3702 · unverified · axioms unavailable

```lean
lemma seed28_67 : 1 < a (67^4*28)
```

- `seed79_389` · line 3709 · unverified · axioms unavailable

```lean
lemma seed79_389 : 1 < a (389^4*79)
```

- `seed119_541` · line 3716 · unverified · axioms unavailable

```lean
lemma seed119_541 : 1 < a (541^4*119)
```

- `seed191_67` · line 3723 · unverified · axioms unavailable

```lean
lemma seed191_67 : 1 < a (67^4*191)
```

- `seed223_1109` · line 3730 · unverified · axioms unavailable

```lean
lemma seed223_1109 : 1 < a (1109^4*223)
```

- `seed263_829` · line 3737 · unverified · axioms unavailable

```lean
lemma seed263_829 : 1 < a (829^4*263)
```

- `seed463_2309` · line 3744 · unverified · axioms unavailable

```lean
lemma seed463_2309 : 1 < a (2309^4*463)
```

- `seed703_29` · line 3751 · unverified · axioms unavailable

```lean
lemma seed703_29 : 1 < a (29^4*703)
```

- `seed860_487` · line 3758 · unverified · axioms unavailable

```lean
lemma seed860_487 : 1 < a (487^4*860)
```

- `seed1052_607` · line 3765 · unverified · axioms unavailable

```lean
lemma seed1052_607 : 1 < a (607^4*1052)
```

- `seed703_11` · line 3772 · unverified · axioms unavailable

```lean
lemma seed703_11 : 1 < a (11^4*703)
```

- `split_seed` · line 3779 · unverified · axioms unavailable

```lean
theorem split_seed {m p : ℕ} (hm : m ∈ seeds) (hh : Hard m)
    (hp : p.Prime) (ho : Odd p) (hi : ¬Inert p) (hl : 8388608 ≤ p^4*m)
    (h : Hard (p^4*m)) : 1 < a (p^4*m)
```

- `critical_iff` · line 3905 · unverified · axioms unavailable

```lean
theorem critical_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n : ℕ, Critical n → 1 < a n)
```

- `positive_iff` · line 3917 · unverified · axioms unavailable

```lean
theorem positive_iff :
    (∀ n : ℕ, 0 < n → 0 < a n) ↔
    (∀ n ≥ 8388608, Hard n → FourthFree n → 0 < a n)
```

- `powers` · line 3949 · unverified · axioms unavailable

```lean
lemma powers (p : ℕ) (hp : 0<p) (k : ℕ) : p^k ∣ (p*k).factorial
```

- `prime_product` · line 3960 · unverified · axioms unavailable

```lean
lemma prime_product {S : Finset ℕ} {n : ℕ} (h : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p^(n/p)) ≤ n^n
```

- `log_band` · line 3979 · unverified · axioms unavailable

```lean
lemma log_band {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ L<p ∧ p ≤ L^2) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ 4
```

- `nonneg` · line 4032 · unverified · axioms unavailable

```lean
lemma nonneg (p : ℕ) : 0 ≤ f.δ p
```

- `half` · line 4034 · unverified · axioms unavailable

```lean
lemma half {p : ℕ} (hp : valid p) : f.δ p ≤ 1/2
```

- `weight_pos` · line 4040 · unverified · axioms unavailable

```lean
lemma weight_pos {S : Finset ℕ} (h : ∀ p ∈ S, valid p) : 0 < f.W S
```

- `weight_le` · line 4043 · unverified · axioms unavailable

```lean
lemma weight_le (S : Finset ℕ) (h : ∀ p ∈ S, valid p) : f.W S ≤ 1
```

- `one_le` · line 4048 · unverified · axioms unavailable

```lean
lemma one_le (S : Finset ℕ) : 1 ≤ f.F S
```

- `bound` · line 4051 · unverified · axioms unavailable

```lean
lemma bound {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
    (h : ∀ p ∈ S, valid p ∧ L<p ∧ p ≤ L^2) :
    f.F S ≤ 2^192*f.W S
```

- `base` · line 4094 · unverified · axioms unavailable

```lean
lemma base (N M a : ℕ) (hm : 0 < M) : |f.diff N M a ∅| ≤ 1
```

- `sift_add` · line 4129 · unverified · axioms unavailable

```lean
lemma sift_add (N M a : ℕ) (S : Finset ℕ) {p : ℕ} (co : M.Coprime p) :
    (f.sift N M a (insert p S)).card +
      ∑ r ∈ f.bad p, (f.sift N (M*p) (Nat.chineseRemainder co a r).val S).card =
        (f.sift N M a S).card
```

- `recurrence` · line 4158 · unverified · axioms unavailable

```lean
lemma recurrence (N M a : ℕ) {S : Finset ℕ} {p : ℕ} (co : M.Coprime p) (hp : p∉S) :
    f.diff N M a (insert p S) =
    f.diff N M a S - ∑ r ∈ f.bad p, f.diff N (M*p) (Nat.chineseRemainder co a r).val S
```

- `expand` · line 4166 · unverified · axioms unavailable

```lean
lemma expand {N M a p : ℕ} {S : Finset ℕ} {x y : ℝ} (co : M.Coprime p) (hp : p∉S)
    (h₁ : |f.diff N M a S| ≤ x)
    (h₂ : ∀ r : ℕ, |f.diff N (M*p) r S| ≤ y) :
    |f.diff N M a (insert p S)| ≤ x+(f.bad p).card*y
```

- `weight_union` · line 4183 · unverified · axioms unavailable

```lean
lemma weight_union {A S : Finset ℕ} (h : Disjoint A S) :
    f.W (A ∪ S) = f.W A * f.W S
```

- `start_layer` · line 4186 · unverified · axioms unavailable

```lean
lemma start_layer {A S : Finset ℕ} {N M a : ℕ} {ε : ℝ}
    (ha : ∀ p ∈ A, valid p) (hs : ∀ p ∈ S, valid p) (hd : Disjoint A S)
    (hε : 0 ≤ ε) (h : |f.diff N M a S| ≤ ε*((N:ℝ)/M*f.W S)) :
    |f.diff N M a (A ∪ S)| ≤ (ε+1)*f.F A*((N:ℝ)/M*f.W S)
```

- `layer` · line 4218 · unverified · axioms unavailable

```lean
lemma layer {S : Finset ℕ} {N B Z : ℕ} {ε : ℝ} (hs : ∀ p ∈ S, valid p) (hz : 0<Z)
    (hε : 0 ≤ ε) (h : f.Accurate N B ε S) (k : ℕ)
    (A : Finset ℕ) (ha : ∀ p ∈ A, valid p ∧ p ≤ Z) (hd : Disjoint A S)
    (M a : ℕ) (hm : 0<M) (hc : primeTo M (A ∪ S)) (hn : M*(B*Z^k) ≤ N) :
    |f.diff N M a (A ∪ S)| ≤ (ε+(1/2:ℝ)^k)*f.F A*((N:ℝ)/M*f.W S)
```

- `ge_two` · line 4278 · unverified · axioms unavailable

```lean
lemma ge_two (i : ℕ) : 2 ≤ height i
```

- `small_error` · line 4285 · unverified · axioms unavailable

```lean
lemma small_error (j : ℕ) : (err (j+1)+(1/2:ℝ)^(256*(j+1)))*2^192 ≤ err j
```

- `lower` · line 4292 · unverified · axioms unavailable

```lean
lemma lower (j : ℕ) : 1 ≤ err j * (↑(2^(512*(j+2)):ℕ):ℝ)
```

- `accurate` · line 4302 · unverified · axioms unavailable

```lean
theorem accurate (i j N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    f.Accurate N (height i ^ (512*(j+2))) (err j) S
```

- `survive` · line 4355 · unverified · axioms unavailable

```lean
theorem survive (i : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    ∃ a < height i ^ 1024, ∀ p ∈ S, a%p ∉ f.bad p
```

- `height_bound` · line 4373 · unverified · axioms unavailable

```lean
lemma height_bound {z : ℕ} (hz : 2≤z) : ∃ i, z ≤ height i ∧ height i ≤ z^2
```

- `qualify` · line 4388 · unverified · axioms unavailable

```lean
lemma qualify {p : ℕ} (hp : Inert p) : valid p
```

- `banned_count` · line 4398 · unverified · axioms unavailable

```lean
lemma banned_count {p m : ℕ} (hp : Inert p) (hm : Root m) (n : ℕ) :
    (banned m n p).card ≤ 4
```

- `avoid` · line 4423 · unverified · axioms unavailable

```lean
lemma avoid {m z : ℕ} (hz : 2≤z) (hm : Root m) (n : ℕ) :
    ∃ i < z^2048, ∀ p ≤ z, Inert p → ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `tight` · line 4461 · unverified · axioms unavailable

```lean
lemma tight {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ z : ℕ, 1 ≤ z ∧ n < (z+1)^8242 ∧ (z=1 ∨ cost z ≤ n)
```

- `preliminary` · line 4480 · unverified · axioms unavailable

```lean
theorem preliminary {n z : ℕ} (hz : 2 ≤ z) (hn : cost z ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ≤ z, Inert p → ¬p ∣ k
```

- `rough_test` · line 4512 · unverified · axioms unavailable

```lean
theorem rough_test {n : ℕ} (hn : 8388608 ≤ n) :
    ∃ t D k, Test n t D k ∧ Rough n k
```

- `length_limit` · line 4524 · unverified · axioms unavailable

```lean
lemma length_limit {n k : ℕ} (hk : 0 < k) (hkn : k≤n) (hr : Rough n k)
    (l : List ℕ) (hi : ∀ p ∈ l, Inert p) (hd : l.prod ∣ k) : l.length < 8242
```

- `rough_obstruction` · line 4543 · unverified · axioms unavailable

```lean
theorem rough_obstruction {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (ha : a n ≤ 1) :
    ∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k
```

- `reduce_rough` · line 4549 · unverified · axioms unavailable

```lean
theorem reduce_rough (h : ∀ n : ℕ, Critical n →
    (∃ t D k, Test n t D k ∧ Rough n k ∧ FewInert k ∧ Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `prod_lower` · line 4564 · unverified · axioms unavailable

```lean
lemma prod_lower (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    1 ≤ den S.card*f.W S
```

- `lower_sieve` · line 4603 · unverified · axioms unavailable

```lean
lemma lower_sieve (i : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, valid p ∧ p ≤ height i)
    (N : ℕ) (hn : height i^1024 ≤ N) :
    N ≤ 2*(S.card+10)^4*(f.sift N 1 0 S).card
```

- `tail_count` · line 4627 · unverified · axioms unavailable

```lean
lemma tail_count {L Z p : ℕ} (hp : Z ≤ p) (hz : 0<Z) (hl : 0<L)
    (r : ℕ) (S : Finset ℕ) :
    (f.sift (Z*L) (1*p) r S).card ≤ 2*L
```

- `tail_loss` · line 4645 · unverified · axioms unavailable

```lean
lemma tail_loss {L Z : ℕ} (hz : 0<Z) (hl : 0<L) (S A : Finset ℕ) (ha : ∀ p ∈ A, Z ≤ p) :
    (f.sift (Z*L) 1 0 S).card ≤ (f.sift (Z*L) 1 0 (A ∪ S)).card+A.card*(8*L)
```

- `polynomial` · line 4664 · unverified · axioms unavailable

```lean
theorem polynomial (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    ∃ i < (cutoff S.card)^2048, ∀ p ∈ S, i%p ∉ f.bad p
```

- `avoid_list` · line 4706 · unverified · axioms unavailable

```lean
lemma avoid_list (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (m n : ℕ) (hm : Root m) :
    ∃ i < (Rule.cutoff s.card)^2048, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p])
```

- `avoid_test` · line 4730 · unverified · axioms unavailable

```lean
theorem avoid_test {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ t D k, Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `increased` · line 4763 · unverified · axioms unavailable

```lean
lemma increased {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p) (hn : cost (Rule.cutoff s.card) ≤ n) :
    ∃ p ∉ s, candidates n p
```

- `candidate_count` · line 4771 · unverified · axioms unavailable

```lean
theorem candidate_count {n : ℕ} (hh : Hard n) (ha : a n ≤ 1) (j : ℕ)
    (hn : cost (Rule.cutoff j) ≤ n) : ∃ s : Finset ℕ, s.card = j+1 ∧ ∀ p ∈ s, candidates n p
```

- `chi_mul` · line 4800 · unverified · axioms unavailable

```lean
lemma chi_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    chi (m*n) = chi m*chi n
```

- `chi_one` · line 4805 · unverified · axioms unavailable

```lean
@[simp] lemma chi_one : chi 1=1
```

- `chi_pow` · line 4807 · unverified · axioms unavailable

```lean
lemma chi_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : chi (p^i)=chi p^i
```

- `r_mul` · line 4812 · unverified · axioms unavailable

```lean
lemma r_mul {m n : ℕ} (hc : m.Coprime n) : R (m*n)=R m*R n
```

- `r_one` · line 4822 · unverified · axioms unavailable

```lean
@[simp] lemma r_one : R 1 = 1
```

- `r_prime` · line 4824 · unverified · axioms unavailable

```lean
lemma r_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    R (p^e)=∑ i ∈ range (e+1), (chi p)^i
```

- `prime_step` · line 4829 · unverified · axioms unavailable

```lean
lemma prime_step {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) :
    R (p^(e+2))=R (p^e)+(if p=2 then 0 else 1+chi p)
```

- `mem_labels` · line 4858 · unverified · axioms unavailable

```lean
lemma mem_labels {k : ℕ} {v : Mark} : v ∈ labels k ↔ Fits k v
```

- `mark_divisor` · line 4866 · unverified · axioms unavailable

```lean
lemma mark_divisor {k : ℕ} {v : Mark} (h : Fits k v) : v.1 ∈ k.divisors
```

- `join` · line 4871 · unverified · axioms unavailable

```lean
lemma join {m n : ℕ} (hc : m.Coprime n) {x y : Mark} (hx : Fits m x) (hy : Fits n y) :
    ∃ v : Mark, Fits (m*n) v ∧ v.1=x.1*y.1 ∧ v.2%(m/x.1^2)=x.2 ∧ v.2%(n/y.1^2)=y.2
```

- `labels_mul` · line 4891 · unverified · axioms unavailable

```lean
lemma labels_mul {m n : ℕ} (hc : m.Coprime n) :
    (labels m).card*(labels n).card ≤ (labels (m*n)).card
```

- `avoid_two` · line 4922 · unverified · axioms unavailable

```lean
lemma avoid_two {p b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : p ∣ b^2+5) : ¬p ∣ 2*b
```

- `lift_one` · line 4930 · unverified · axioms unavailable

```lean
lemma lift_one {p q b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : q ∣ b^2+5) (hd : p ∣ q) : ∃ a : ℕ, q*p ∣ a^2+5
```

- `roots_two` · line 4945 · unverified · axioms unavailable

```lean
lemma roots_two {p : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (hc : chi p=1) (e : ℕ) :
    ∃ b c : ℕ, Fits (p^(e+1)) (1,b) ∧ Fits (p^(e+1)) (1,c) ∧ b ≠ c
```

- `nonnegative` · line 4976 · unverified · axioms unavailable

```lean
lemma nonnegative {p : ℕ} (hp : p.Prime) :
    0 ≤ (if p=2 then 0 else 1+chi p)
```

- `extra` · line 4984 · unverified · axioms unavailable

```lean
lemma extra {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    (if p=2 then 0 else 1+chi p) ≤
      (((labels (p^(e+1))).filter (fun v => v.1=1)).card:ℤ)
```

- `pstep` · line 5013 · unverified · axioms unavailable

```lean
lemma pstep {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (labels (p^e)).card ≤ ((labels (p^(e+2))).filter (fun v => ¬v.1=1)).card
```

- `prime_total` · line 5025 · unverified · axioms unavailable

```lean
lemma prime_total {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    0 ≤ R (p^e) ∧ R (p^e) ≤ (labels (p^e)).card
```

- `label_count` · line 5058 · unverified · axioms unavailable

```lean
theorem label_count {k : ℕ} (hk : ¬5 ∣ k) :
    0 ≤ R k ∧ R k ≤ (labels k).card
```

- `short` · line 5079 · unverified · axioms unavailable

```lean
lemma short (m : ℕ) (a b c : ℤ) (ha : 0<a) (he : a*c-b^2=5) (hb : a ≤ m) :
    ∃ x y : ℤ, Binary a b c x y=1 ∨ Binary a b c x y=2
```

- `vector` · line 5113 · unverified · axioms unavailable

```lean
lemma vector {q b : ℕ} (hq : 0<q) (hb : q ∣ b^2+5) (h5 : q%5=1 ∨ q%5=4) :
    ∃ r s : ℤ, 0 ≤ r ∧ Primitive q b r s
```

- `mark_vector` · line 5143 · unverified · axioms unavailable

```lean
lemma mark_vector {k : ℕ} {v : Mark} (hv : Fits k v) (h5 : k%5=1 ∨ k%5=4) :
    ∃ u : ℕ, ∃ w : ℤ, (u:ℤ)^2+5*w^2=k ∧ Tagged v u w
```

- `scale_dvd` · line 5163 · unverified · axioms unavailable

```lean
lemma scale_dvd {g h : ℕ} {r s x y : ℤ} (hxy : IsCoprime x y)
    (hr : (g:ℤ)*r=h*x) (hs : (g:ℤ)*s=h*y) : g ∣ h
```

- `tag_unique` · line 5169 · unverified · axioms unavailable

```lean
lemma tag_unique {v v' : Mark} {u : ℕ} {w : ℤ}
    (hg : 0 < v.1) (h : Tagged v u w) (h' : Tagged v' u w) : v=v'
```

- `mem_norms` · line 5191 · unverified · axioms unavailable

```lean
lemma mem_norms {k : ℕ} {v : ℕ × ℕ} : v ∈ norms k ↔ v.1^2+5*v.2^2=k
```

- `norm_lower` · line 5196 · unverified · axioms unavailable

```lean
lemma norm_lower {k : ℕ} (h5 : k%5=1 ∨ k%5=4) :
    R k ≤ 2*(norms k).card
```

- `part` · line 5230 · unverified · axioms unavailable

```lean
lemma part {k : ℕ} (h₅ : k%5=1 ∨ k%5=4) (h₈ : k%8=5 ∨ k%8=6) :
    R k=R (oddPart k) ∧ chi (oddPart k)=1 ∧
    (∀ d : ℕ, d^2≠oddPart k) ∧ oddPart k ≤ k
```

- `complementary` · line 5252 · unverified · axioms unavailable

```lean
lemma complementary {m d : ℕ} (hm : chi m=1) (hd : d ∈ m.divisors) :
    chi (m/d)=chi d
```

- `halve` · line 5267 · unverified · axioms unavailable

```lean
lemma halve {m : ℕ} (hm : chi m=1) (hns : ∀ d : ℕ, d^2≠m) :
    R m=2*shortSum m
```

- `kept_usable` · line 5302 · unverified · axioms unavailable

```lean
lemma kept_usable {n M : ℕ} {v x : Mark} (hv : kept n M v)
    (hx : x ∈ norms (remN n v)) :
    ∃ c ∈ codes n, c.1=v.1 ∧ c.2.1.natAbs=v.2 ∧ c.2.2=x
```

- `line_bound` · line 5323 · unverified · axioms unavailable

```lean
lemma line_bound {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, (norms (remN n v)).card) ≤ a n
```

- `estimate` · line 5337 · unverified · axioms unavailable

```lean
lemma estimate {n M : ℕ} (hh : Hard n) (S : Finset Mark) (hS : ∀ v ∈ S, kept n M v) :
    (∑ v ∈ S, shortSum (oddPart (remN n v))) ≤ (a n:ℤ)
```

- `chi_mod` · line 5357 · unverified · axioms unavailable

```lean
lemma chi_mod (d : ℕ) : chi d=weigh (d%20)
```

- `row_sum` · line 5374 · unverified · axioms unavailable

```lean
lemma row_sum {J B : ℕ} (hj : 0<J) (hjb : J≤B) :
    shortSum J = ∑ d ∈ Icc 1 B.sqrt, if inRow J d then weigh (d%20) else 0
```

- `rearrange` · line 5396 · unverified · axioms unavailable

```lean
theorem rearrange (n M : ℕ) :
    balance n M = ∑ v ∈ lines n M, shortSum (oddPart (remN n v))
```

- `lower` · line 5414 · unverified · axioms unavailable

```lean
theorem lower {n : ℕ} (hh : Hard n) (M : ℕ) : balance n M ≤ (a n:ℤ)
```

- `reduce_balance` · line 5421 · unverified · axioms unavailable

```lean
theorem reduce_balance (h : ∀ n : ℕ, Critical n → 2 ≤ balance n modulus) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `translated_count` · line 5435 · unverified · axioms unavailable

```lean
lemma translated_count {m p : ℕ} (hp : Inert p) (hm : Root m) (n N : ℕ) :
    (translated m n N p).card ≤ 4
```

- `quantitative` · line 5444 · unverified · axioms unavailable

```lean
lemma quantitative {z B : ℕ} (hz : 2 ≤ z) (hb : B ≤ z)
    (s : ℕ) (h : z^2048 ≤ 2*(B+10)^4*s) : z^2020 ≤ s
```

- `many_avoid` · line 5459 · unverified · axioms unavailable

```lean
lemma many_avoid {z m : ℕ} (hz : 2 ≤ z) (hm : Root m) (n : ℕ) :
    ∃ S : Finset ℕ, z^2020 ≤ S.card ∧ ∀ i ∈ S, i < z^2048 ∧
      ∀ p ≤ z, Inert p → ¬(m*(scaleI (z^2048) i)^4 ≡ 5*n [MOD p])
```

- `wide` · line 5508 · unverified · axioms unavailable

```lean
lemma wide {n t : ℕ} (hw : 10*t^4+5 ≤ 10*n.sqrt)
    (hc : clearLine n t) (w : ℕ)
    (h₁ : 5*w^2 < 5*n-6*t^4) (h₂ : 5*n-6*t^4 < 5*w^2+4*(t^2)^2) : False
```

- `line_kept` · line 5525 · unverified · axioms unavailable

```lean
lemma line_kept {n t : ℕ} (hh : Hard n) (ht : Odd t) (h5 : ¬5 ∣ t)
    (hw : 10*t^4+5 ≤ 10*n.sqrt) (hc : clearLine n t) (M : ℕ) :
    line t ∈ lines n M ∧ remN n (line t) + 6*t^4 = 5*n
```

- `two_lines` · line 5566 · unverified · axioms unavailable

```lean
lemma two_lines {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (M : ℕ) :
    2 ≤ (screened n M 1).card
```

- `size_ok` · line 5586 · unverified · axioms unavailable

```lean
lemma size_ok {z n : ℕ} (hz : 2≤z) (hu : z^16500 ≤ n) :
    10*(540*z^2048)^4 ≤ n.sqrt
```

- `select_band` · line 5596 · unverified · axioms unavailable

```lean
lemma select_band {N n : ℕ} (hN : 0<N) (hn : 10*(540*N)^4 ≤ n.sqrt) :
    ∃ b : ℕ, (b=1 ∨ b=3) ∧ Root (6*b^4) ∧
      ∀ i < N, clearLine n (b*scaleI N i) ∧ 10*(b*scaleI N i)^4+5 ≤ 10*n.sqrt
```

- `abundant` · line 5618 · unverified · axioms unavailable

```lean
theorem abundant {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card
```

- `small_sign` · line 5657 · unverified · axioms unavailable

```lean
lemma small_sign {d : ℕ} (hd : d ≠ 0) (hi : ∀ p : ℕ, Inert p → ¬p ∣ d) : 0 ≤ chi d
```

- `cut` · line 5678 · unverified · axioms unavailable

```lean
lemma cut (J z : ℕ) : early J z+late J z=shortSum J
```

- `early_unit` · line 5682 · unverified · axioms unavailable

```lean
lemma early_unit {z n M : ℕ} (hz : 1≤z) {v : Mark} (hv : v ∈ screened n M z) :
    1 ≤ early (oddPart (remN n v)) z
```

- `initial_units` · line 5714 · unverified · axioms unavailable

```lean
lemma initial_units {n M z : ℕ} (hz : 1≤z) : ((screened n M z).card:ℤ) ≤ initial n M z
```

- `initial_lower` · line 5718 · unverified · axioms unavailable

```lean
lemma initial_lower {n M z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (hz : 1≤z)
    (hu : z^16500 ≤ n) : (↑(max 2 (z^2020)):ℤ) ≤ initial n M z
```

- `signed_bound` · line 5722 · unverified · axioms unavailable

```lean
lemma signed_bound {n : ℕ} (hh : Hard n) (M z : ℕ) :
    initial n M z + remainder n M z ≤ (a n:ℤ)
```

- `scale_exists` · line 5729 · unverified · axioms unavailable

```lean
lemma scale_exists {n : ℕ} (hn : 0<n) :
    ∃ z : ℕ, 1≤z ∧ z^16500 ≤ n ∧ n < (z+1)^16500
```

- `cancellation` · line 5736 · unverified · axioms unavailable

```lean
theorem cancellation {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    remainder n M z ≤ 1-initial n M z ∧ 1-initial n M z ≤ 1-↑(max 2 (z^2020))
```

- `reduce_cancellation` · line 5742 · unverified · axioms unavailable

```lean
theorem reduce_cancellation
    (h : ∀ n : ℕ, Critical n → ∀ z : ℕ, 1≤z → z^16500 ≤ n → n < (z+1)^16500 →
      1-initial n modulus z < remainder n modulus z) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `prime_cases` · line 5761 · unverified · axioms unavailable

```lean
lemma prime_cases {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h5 : p≠5) (e : ℕ) :
    Cases (p^e)
```

- `bad_extend` · line 5796 · unverified · axioms unavailable

```lean
lemma bad_extend {m n : ℕ} (hm : m≠0) (hn : n≠0) (hc : m.Coprime n)
    (h : BadExp m) : BadExp (m*n)
```

- `single_mul` · line 5807 · unverified · axioms unavailable

```lean
lemma single_mul {m n : ℕ} (hm : Single m) (hn : IsSquare n) : Single (m*n)
```

- `classify` · line 5812 · unverified · axioms unavailable

```lean
lemma classify {k : ℕ} (ho : Odd k) (hk : ¬5 ∣ k) : Cases k
```

- `bad_blocked` · line 5860 · unverified · axioms unavailable

```lean
lemma bad_blocked {k : ℕ} (hk : 0<k) (hc : chi k=1) (hb : BadExp k) : Blocked k
```

- `row_data` · line 5879 · unverified · axioms unavailable

```lean
lemma row_data {n M : ℕ} {v : Mark} (h : kept n M v) :
    1<oddRem n v ∧ chi (oddRem n v)=1 ∧ Odd (oddRem n v) ∧ ¬5 ∣ oddRem n v ∧
    R (oddRem n v)=2*shortSum (oddRem n v) ∧ oddRem n v ∣ remN n v
```

- `unblocked` · line 5893 · unverified · axioms unavailable

```lean
lemma unblocked {n M : ℕ} {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    1 ≤ shortSum (oddRem n v)
```

- `viable_bound` · line 5905 · unverified · axioms unavailable

```lean
lemma viable_bound {n : ℕ} (hh : Hard n) (M z : ℕ) : (viable n M z).card ≤ a n
```

- `unique_shape` · line 5915 · unverified · axioms unavailable

```lean
lemma unique_shape {n M : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {v : Mark} (h : kept n M v) (hb : ¬Blocked (oddRem n v)) : Single (oddRem n v)
```

- `profile` · line 5924 · unverified · axioms unavailable

```lean
theorem profile {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (ha : a n ≤ 1) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card ∧ (viable n M z).card ≤ 1 ∧
    ∀ v ∈ screened n M z, (v ∈ viable n M z ∧ Single (oddRem n v)) ∨
      ∃ g q p r, oddRem n v=g^2*q ∧ Squarefree q ∧
        Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q ∧ z<p ∧ z<r
```

- `code_first` · line 5949 · unverified · axioms unavailable

```lean
lemma code_first {n M : ℕ} {v : Mark} (hv : kept n M v) (hb : ¬Blocked (oddRem n v)) :
    ∃ c ∈ codes n, c.1=v.1
```

- `seed_code` · line 5962 · unverified · axioms unavailable

```lean
lemma seed_code {m p : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m)) :
    ∃ c ∈ codes (p^4*m), p ∣ c.1
```

- `extra_blocked` · line 5974 · unverified · axioms unavailable

```lean
theorem extra_blocked {m p M : ℕ} (hm : m ∈ seeds) (hp : 0<p) (hh : Hard (p^4*m))
    (ha : a (p^4*m) ≤ 1) {v : Mark} (hv : kept (p^4*m) M v) (ht : ¬p ∣ v.1) :
    Blocked (oddRem (p^4*m) v)
```

- `two_viable` · line 5989 · unverified · axioms unavailable

```lean
lemma two_viable {n M : ℕ} (hh : Hard n) (h : enough n M) : 1 < a n
```

- `reduce_arithmetic` · line 6005 · unverified · axioms unavailable

```lean
theorem reduce_arithmetic
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 8388608 ≤ p^4*m →
      Hard (p^4*m) → ∃ M v, kept (p^4*m) M v ∧ ¬p ∣ v.1 ∧ ¬Blocked (oddRem (p^4*m) v)) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `sound` · line 6035 · unverified · axioms unavailable

```lean
lemma sound {m p r : ℕ} (hm : m ∈ seeds) (hp : Inert p) (hh : Hard (p^4*m))
    (h : ok m p r=true) : 1 < a (p^4*m)
```

- `batch_ok` · line 6059 · unverified · axioms unavailable

```lean
lemma batch_ok {m r p N : ℕ} (hb : batch m N r=true)
    (hp : 11 ≤ p) (hu : p < N+11) : ∃ c, ok m p c=true
```

- `cert23` · line 6075 · unverified · axioms unavailable

```lean
lemma cert23 : batch 23 1014 data23=true
```

- `cert28` · line 6079 · unverified · axioms unavailable

```lean
lemma cert28 : batch 28 1014 data28=true
```

- `cert79` · line 6083 · unverified · axioms unavailable

```lean
lemma cert79 : batch 79 1014 data79=true
```

- `cert119` · line 6087 · unverified · axioms unavailable

```lean
lemma cert119 : batch 119 1014 data119=true
```

- `cert191` · line 6091 · unverified · axioms unavailable

```lean
lemma cert191 : batch 191 1014 data191=true
```

- `cert223` · line 6095 · unverified · axioms unavailable

```lean
lemma cert223 : batch 223 1014 data223=true
```

- `cert263` · line 6099 · unverified · axioms unavailable

```lean
lemma cert263 : batch 263 1014 data263=true
```

- `cert463` · line 6103 · unverified · axioms unavailable

```lean
lemma cert463 : batch 463 1014 data463=true
```

- `cert703` · line 6107 · unverified · axioms unavailable

```lean
lemma cert703 : batch 703 1014 data703=true
```

- `cert860` · line 6111 · unverified · axioms unavailable

```lean
lemma cert860 : batch 860 1014 data860=true
```

- `cert1052` · line 6115 · unverified · axioms unavailable

```lean
lemma cert1052 : batch 1052 1014 data1052=true
```

- `bounded` · line 6116 · unverified · axioms unavailable

```lean
theorem bounded {m p : ℕ} (hm : m ∈ seeds) (h₀ : Hard m) (hp : Inert p)
    (hu : p≤1024) (hh : Hard (p^4*m)) : 1 < a (p^4*m)
```

- `remaining` · line 6137 · unverified · axioms unavailable

```lean
theorem remaining
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → ∃ M, Sum.enough n M)
    (hseed : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, Inert p → 1024 < p →
      Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n
```

- `OMA.solution` · line 6151 · unverified · axioms unavailable

```lean
theorem OMA.solution : type_of% @OMA.S_oeis_a282161.main
```

### [`2026-12-15-03-Salvage.lean`](lean/2026-12-15-03-Salvage.lean)

**verified.**

- `ThreeSquares.round_ex` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_ex (f a : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a
```

- `ThreeSquares.red` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.red (n : ℕ) (a b c d e f : ℤ) :
  0 < a →
    0 < a * b - f ^ 2 →
      a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
        (a + (a * b - f ^ 2)).toNat ≤ n → ThreeSquares.P a b c d e f
```

- `ThreeSquares.of_sqrt` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1) (h : t ^ 2 + δ = (δ * m - 1) * s) :
  ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `ThreeSquares.sqrt_of_jac` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sqrt_of_jac (δ p : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑δ) p = 1) : ∃ t s, t ^ 2 + ↑δ = ↑p * s
```

- `ThreeSquares.jacE` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) : jacobiSym (-↑δ) p = 1
```

- `ThreeSquares.jacO` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1) (h4 : p % 4 = 1 ∨ δ % 4 = 3 ∧ p % 4 = 3) :
  jacobiSym (-↑δ) p = 1
```

- `ThreeSquares.cop4` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.cop4 (r : ℕ) (h : r % 2 = 1) : r.Coprime 4
```

- `ThreeSquares.caseE` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = ↑m
```

- `ThreeSquares.caseO` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
  (h4 : r % 4 = 1 ∨ c = 3 ∧ r % 4 = 3) : ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = ↑m
```

- `ThreeSquares.three_squares` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.three_squares (m : ℕ) : (¬∃ s t, m = 4 ^ s * (8 * t + 7)) → ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `A282161.finite_reps` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_reps (n : ℕ) : (A282161.reps n).Finite
```

- `A282161.square8` · line 300 · verified · axioms `propext`

```lean
A282161.square8 (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4
```

- `A282161.even_of_eight` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_eight {x y z w : ℕ} (e : 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.even_of_four` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_four {y z w : ℕ} (e : 4 ∣ y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.cancel_sq16` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.cancel_sq16 {b : ℤ} (hb : IsSquare (16 * b)) : IsSquare b
```

- `A282161.scale_mem` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_mem {n : ℕ} {v : A282161.Quad} (hv : v ∈ A282161.reps n) : A282161.scale v ∈ A282161.reps (16 * n)
```

- `A282161.scale_surj` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_surj {n : ℕ} {v : A282161.Quad} (hv : v ∈ A282161.reps (16 * n)) :
  ∃ u ∈ A282161.reps n, A282161.scale u = v
```

- `A282161.count_scale` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_scale (n : ℕ) : OMA.S_oeis_a282161.a (16 * n) = OMA.S_oeis_a282161.a n
```

- `A282161.no_three` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.no_three {r s u n : ℕ} (h : A282161.Hard n) (e : r ^ 2 + s ^ 2 + u ^ 2 = n) : False
```

- `A282161.first_pos` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.first_pos {n x y z w : ℕ} (h : A282161.Hard n) (p : OMA.S_oeis_a282161.P n x y z w) : 0 < x
```

- `A282161.pair_iff` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) : A282161.Pair t d ↔ IsSquare ((12 * ↑t ^ 2) ^ 2 + (5 * d) ^ 2)
```

- `A282161.norm_iff` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d = ↑y - 2 * ↑z) (hu : u = 2 * y + z) :
  A282161.shift t d + (u ^ 2 + 5 * w ^ 2) = 5 * n ↔ (t * t) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n
```

- `A282161.encode_mem` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_mem {n : ℕ} (hn : A282161.Hard n) {v : A282161.Quad} (hv : v ∈ A282161.reps n) :
  A282161.encode v ∈ A282161.codes n
```

- `A282161.encode_inj` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_inj {n : ℕ} {v v' : A282161.Quad} (hv : v ∈ A282161.reps n) (hv' : v' ∈ A282161.reps n)
  (he : A282161.encode v = A282161.encode v') : v = v'
```

- `A282161.encode_surj` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_surj {n : ℕ} {c : A282161.Code} (hc : c ∈ A282161.codes n) : ∃ v ∈ A282161.reps n, A282161.encode v = c
```

- `A282161.count_codes` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_codes {n : ℕ} (hn : A282161.Hard n) : OMA.S_oeis_a282161.a n = (A282161.codes n).ncard
```

- `A282161.Obstruction.inert` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5)
```

- `A282161.Obstruction.inert_dvd` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.inert_dvd {p u w : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (e : p ∣ u ^ 2 + 5 * w ^ 2) :
  p ^ 2 ∣ u ^ 2 + 5 * w ^ 2
```

- `A282161.Obstruction.omit_shift` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.omit_shift {p s k : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (hk : k ≡ s + p [MOD p ^ 2]) (u w : ℕ) :
  s + (u ^ 2 + 5 * w ^ 2) ≠ k
```

- `A282161.Obstruction.avoid` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.avoid (S : Finset ℕ) (r : ℕ) :
  ∃ m a, 0 < m ∧ ∀ (k : ℕ), k ≡ a [MOD m] → k ≡ 5 * r [MOD 160] ∧ ∀ s ∈ S, ∀ (u w : ℕ), s + (u ^ 2 + 5 * w ^ 2) ≠ k
```

- `A282161.Obstruction.large_gap` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.large_gap (B N r : ℕ) :
  ∃ n > N, n ≡ r [MOD 32] ∧ ∀ s ≤ B, ∀ (u w : ℕ), s + (u ^ 2 + 5 * w ^ 2) ≠ 5 * n
```

- `A282161.Obstruction.shift_bound` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.shift_bound {t B : ℕ} {d : ℤ} (h : A282161.Pair t d) (ht : t * t ≤ B) :
  A282161.shift t d ≤ 5 * B ^ 2 + (144 * B ^ 2) ^ 2
```

- `A282161.Obstruction.no_bounded_first` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.no_bounded_first (B N r : ℕ) (hr : A282161.Hard r) :
  ∃ n > N, n ≡ r [MOD 32] ∧ ∀ (x y z w : ℕ), OMA.S_oeis_a282161.P n x y z w → B < x
```

- `A282161.ternary` · line 591 · verified · axioms `propext`

```lean
A282161.ternary {r s t n : ℕ} (ht : 0 < t) (he : r ^ 2 + s ^ 2 + t ^ 2 = n) : (0, r, s, t) ∈ A282161.reps n
```

- `A282161.unique_rep` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_rep {n : ℕ} (h : OMA.S_oeis_a282161.a n = 1) {v v' : A282161.Quad} (hv : v ∈ A282161.reps n)
  (hv' : v' ∈ A282161.reps n) : v = v'
```

- `A282161.pos_last` · line 603 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.pos_last {n : ℕ} (hn : 0 < n) (h : ∃ r s t, r ^ 2 + s ^ 2 + t ^ 2 = n) :
  ∃ r s t, 0 < t ∧ r ^ 2 + s ^ 2 + t ^ 2 = n
```

- `A282161.unique_shape` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_shape {n r s t : ℕ} (h : OMA.S_oeis_a282161.a n = 1) (ht : 0 < t) (e : r ^ 2 + s ^ 2 + t ^ 2 = n) :
  ∃ k, (k = 0 ∨ k = 1) ∧ n = (k * t) ^ 2 + (k * t) ^ 2 + t ^ 2
```

- `A282161.unique_coord` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_coord {n j t : ℕ} (h : OMA.S_oeis_a282161.a n = 1) (ht : 0 < t) (e : j ^ 2 + j ^ 2 + t ^ 2 = n)
  {x y z : ℕ} (hs : x ^ 2 + y ^ 2 + z ^ 2 = n) : x = j ∨ x = t
```

- `A282161.odd_factor` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.odd_factor {t : ℕ} (ht : 2 < t) (hd : ¬4 ∣ t) : ∃ p m, Nat.Prime p ∧ Odd p ∧ 0 < m ∧ t = p * m
```

- `A282161.vector` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.vector {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
  ∃ a b c, a ^ 2 + b ^ 2 + c ^ 2 = 2 * ↑p ∧ -↑p < a ^ 2 - ↑p ∧ a ^ 2 - ↑p < ↑p ∧ a ^ 2 - ↑p ≠ 0
```

- `A282161.reflect` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reflect {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) (hk01 : k = 0 ∨ k = 1) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = (k * p) ^ 2 + (k * p) ^ 2 + p ^ 2 ∧ x ≠ k * p ∧ x ≠ p
```

- `A282161.unique_small` · line 706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.unique_small {n t k : ℕ} (h : OMA.S_oeis_a282161.a n = 1) (ht : 0 < t) (hd : ¬16 ∣ n) (hk : k = 0 ∨ k = 1)
  (e : n = (k * t) ^ 2 + (k * t) ^ 2 + t ^ 2) : n = 1
```

- `A282161.easy` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.easy {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (h : ¬A282161.Hard n) :
  0 < OMA.S_oeis_a282161.a n ∧ (OMA.S_oeis_a282161.a n = 1 → n = 1)
```

- `A282161.seed_pos` · line 762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.seed_pos {n : ℕ} (h : n ∈ A282161.seeds) : 0 < OMA.S_oeis_a282161.a n
```

- `A282161.seed_goal` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.seed_goal {n : ℕ} (h : n ∈ A282161.seeds) : A282161.GoalAt n
```

- `A282161.scale_goal` · line 782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_goal {n : ℕ} (h : A282161.GoalAt n) : A282161.GoalAt (16 * n)
```

- `A282161.easy_goal` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.easy_goal {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (he : ¬A282161.Hard n) : A282161.GoalAt n
```

- `A282161.finite_codes` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_codes {n : ℕ} (_hn : A282161.Hard n) : (A282161.codes n).Finite
```

- `A282161.equivalence` · line 802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.equivalence : (∀ (n : ℕ), 0 < n → A282161.GoalAt n) ↔ A282161.Coverage
```

- `A282161.binary_reduce` · line 835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.binary_reduce (m : ℕ) (a b c x y : ℤ) (ha : 0 < a) (he : a * c - b ^ 2 = 5) (hb : a ≤ ↑m) :
  ∃ r s, r ^ 2 + 5 * s ^ 2 = A282161.Binary a b c x y ∨ r ^ 2 + 5 * s ^ 2 = 2 * A282161.Binary a b c x y
```

- `A282161.residue5` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.residue5 (x : ℤ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4
```

- `A282161.root_norm` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.root_norm {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h : A282161.Root k) : ∃ r s, r ^ 2 + 5 * s ^ 2 = k
```

- `A282161.norm_of_root` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.norm_of_root {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h : A282161.RootUpToSquare k) : ∃ r s, r ^ 2 + 5 * s ^ 2 = k
```

- `A282161.two_norms` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.two_norms {k D : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h8 : k % 8 = 5 ∨ k % 8 = 6) (hb : 3 * D ^ 2 ≤ k)
  (h : ∃ r s, r ^ 2 + 5 * s ^ 2 = k) :
  ∃ u w v z, u ^ 2 + 5 * w ^ 2 = 9 * k ∧ v ^ 2 + 5 * z ^ 2 = 9 * k ∧ 0 < w ∧ 0 < z ∧ 2 * D ≤ u ∧ 2 * D ≤ v ∧ u ≠ v
```

- `A282161.choose_sign` · line 942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.choose_sign {n t D u w : ℕ} (ht : 0 < t) (hp : A282161.Pair t ↑D) (hw : 0 < w) (hb : 2 * D ≤ u)
  (he : 5 * t ^ 4 + D ^ 2 + (u ^ 2 + 5 * w ^ 2) = 5 * n) : ∃ d, A282161.Good n t d u w
```

- `A282161.two_of_norm` · line 957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.two_of_norm {n t D k : ℕ} (hn : A282161.Hard n) (ht : 0 < t) (hp : A282161.Pair t ↑D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) (hb : 3 * D ^ 2 ≤ k) (h5 : k % 5 = 1 ∨ k % 5 = 4)
  (h8 : k % 8 = 5 ∨ k % 8 = 6) (h : ∃ r s, r ^ 2 + 5 * s ^ 2 = k) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.odd_pow` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.odd_pow {t : ℕ} (ht : Odd t) : t ^ 2 % 8 = 1 ∧ t ^ 4 % 8 = 1
```

- `A282161.sufficient` · line 974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.sufficient {n t D k : ℕ} (hn : A282161.Hard n) (ht : Odd t) (hd : Odd D) (h5d : ¬5 ∣ D) (hp : A282161.Pair t ↑D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) (hb : 3 * D ^ 2 ≤ k) (h : A282161.RootUpToSquare k) :
  1 < OMA.S_oeis_a282161.a n
```

- `A282161.symbol_one` · line 996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.symbol_one {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) (h8 : k % 8 = 5 ∨ k % 8 = 6) : jacobiSym (-5) k = 1
```

- `A282161.prime_root` · line 1008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.prime_root {p : ℕ} (hp : Nat.Prime p) (h : ¬A282161.Inert p) : ∃ a, p ∣ a ^ 2 + 5
```

- `A282161.squarefree_root` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.squarefree_root (m : ℕ) (hm : Squarefree m) (h : ∀ (p : ℕ), A282161.Inert p → ¬p ∣ m) : ∃ b, m ∣ b ^ 2 + 5
```

- `A282161.root_of_avoid` · line 1035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.root_of_avoid {k : ℕ} (h : ∀ (p : ℕ), A282161.Inert p → ¬p ∣ k) : A282161.RootUpToSquare k
```

- `A282161.small_inert` · line 1040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.small_inert {k : ℕ} (hkpos : 0 < k) (hk : jacobiSym (-5) k = 1) {p : ℕ} (hp : A282161.Inert p) (hd : p ∣ k) :
  ∃ q, A282161.Inert q ∧ q ∣ k ∧ q ^ 2 ≤ k
```

- `A282161.inert_large` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.inert_large {p : ℕ} (hp : A282161.Inert p) : 5 < p
```

- `A282161.no_inert_root` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.no_inert_root {m : ℕ} (h : A282161.Root m) {p : ℕ} (hp : A282161.Inert p) : ¬p ∣ m
```

- `A282161.prime_progression` · line 1069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.prime_progression {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (N : ℕ)
  (h : ∀ (p : ℕ), A282161.Inert p → p ∣ m → ¬p ∣ k) :
  ∃ j > N, ∀ (p : ℕ), A282161.Inert p → p ∣ k + m * j → jacobiSym (-5) (k + m * j) ≠ 1
```

- `A282161.shifts9` · line 1107 · verified · axioms `propext`

```lean
A282161.shifts9 (r : ℕ) :
  ∃ t D, A282161.Admissible t D ∧ A282161.Root (5 * t ^ 4 + D ^ 2) ∧ (5 * t ^ 4 + D ^ 2) % 9 = 5 * r % 9
```

- `A282161.pair_scale` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_scale {t D : ℕ} (h : A282161.Admissible t D) {c : ℕ} (hc : c ≡ 1 [MOD 90]) :
  A282161.Admissible (t * c) (D * c ^ 2)
```

- `A282161.inert90` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.inert90 {p : ℕ} (hp : A282161.Inert p) : ¬p ∣ 90
```

- `A282161.multiplier` · line 1156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.multiplier (M r : ℕ) (hM : 0 < M) : ∃ c, c ≡ 1 [MOD 90] ∧ ∀ (p : ℕ), A282161.Inert p → p ∣ M → (p ∣ c ↔ ¬p ∣ r)
```

- `A282161.local_shift` · line 1177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.local_shift (M r : ℕ) (hM : 0 < M) :
  ∃ t D,
    A282161.Admissible t D ∧
      (5 * t ^ 4 + D ^ 2) % 9 = 5 * r % 9 ∧ ∀ (p : ℕ), A282161.Inert p → p ∣ M → (p ∣ 5 * t ^ 4 + D ^ 2 ↔ ¬p ∣ r)
```

- `A282161.arrange` · line 1192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.arrange (M r : ℕ) (hM : 0 < M) (hr : A282161.Hard r) :
  ∃ t D n k,
    A282161.Admissible t D ∧
      A282161.Hard n ∧
        n ≡ r [MOD M] ∧
          5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n ∧ 3 * D ^ 2 ≤ k ∧ 0 < k ∧ ∀ (p : ℕ), A282161.Inert p → p ∣ 160 * M → ¬p ∣ k
```

- `A282161.k_symbol` · line 1228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.k_symbol {n t D k : ℕ} (hn : A282161.Hard n) (hp : A282161.Admissible t D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) : jacobiSym (-5) k = 1
```

- `A282161.arbitrarily_large` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.arbitrarily_large (M r N : ℕ) (hM : 0 < M) (hr : A282161.Hard r) :
  ∃ n > N, n ≡ r [MOD M] ∧ A282161.Hard n ∧ 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Check.combine_sound` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.combine_sound {a b : A282161.Check.Mask} {A B C : A282161.Quad → Prop} (ha : A282161.Check.Sound a A)
  (hb : A282161.Check.Sound b B) (hA : ∀ (v : A282161.Quad), A v → C v) (hB : ∀ (v : A282161.Quad), B v → C v)
  (hd : ∀ (v : A282161.Quad), A v → B v → False) : A282161.Check.Sound (A282161.Check.combine a b) C
```

- `A282161.Check.sqBit` · line 1295 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.sqBit {w n : ℕ} (h : (A282161.Check.sqMask w).testBit n = true) : ∃ j, 0 < j ∧ j ^ 2 = n
```

- `A282161.Check.point_sound` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.point_sound {l : A282161.Check.Line} (hl : A282161.Check.ok l = true) (w i : ℕ) :
  A282161.Check.Sound (A282161.Check.onePoint w l i) fun v =>
    A282161.Check.key v = A282161.Check.tag l ∧ v.2.2.1 = l.2.2.1 + i
```

- `A282161.Check.line_sound` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.line_sound {l : A282161.Check.Line} (hl : A282161.Check.ok l = true) (w i : ℕ) :
  A282161.Check.Sound (A282161.Check.lineMask w l i) fun v =>
    A282161.Check.key v = A282161.Check.tag l ∧ v.2.2.1 < l.2.2.1 + i
```

- `A282161.Check.cover_sound` · line 1356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.cover_sound (w : ℕ) {ls : List A282161.Check.Line} (ho : ls.all A282161.Check.ok = true)
  (hd : (List.map A282161.Check.tag ls).Nodup) :
  A282161.Check.Sound (A282161.Check.cover w ls) fun v => A282161.Check.key v ∈ List.map A282161.Check.tag ls
```

- `A282161.Check.need_bit` · line 1372 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.need_bit (b n : ℕ) (hn : n < 32 * 2 ^ b) (hh : A282161.Hard n) : (A282161.Check.need b).testBit n = true
```

- `A282161.Check.exempt_mem` · line 1390 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.exempt_mem {ls : List ℕ} {n : ℕ} (h : (A282161.Check.exempt ls).testBit n = true) : n ∈ ls
```

- `A282161.Check.verified_sound` · line 1406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.verified_sound {b w : ℕ} {ls : List A282161.Check.Line} (hc : A282161.Check.Verified b w ls) (n : ℕ)
  (hn : n < 32 * 2 ^ b) (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Check.checked` · line 1479 · verified · axioms `propext`

```lean
A282161.Check.checked : A282161.Check.Verified 14 724 A282161.Check.lines
```

- `A282161.Check.interval` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.interval (n : ℕ) (hn : n < 524288) (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) :
  1 < OMA.S_oeis_a282161.a n
```

- `A282161.Check.wBits_sound` · line 1496 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.wBits_sound {d w k : ℕ} (h : (A282161.Check.wBits d w).testBit k = true) : ∃ j, 0 < j ∧ j ^ 2 = 32 * k + d
```

- `A282161.Check.cached_eq` · line 1520 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.cached_eq (d k : ℕ) (h : (A282161.Check.cached d).testBit k = true) :
  (A282161.Check.wBits d 2896).testBit k = true
```

- `A282161.Check.unit_sound` · line 1528 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.unit_sound {r b k : ℕ} (hr : r < 32) (h : (A282161.Check.unitBits r b).testBit k = true) :
  ∃ j, 0 < j ∧ b + j ^ 2 = 32 * k + r
```

- `A282161.Check.addOne_eq` · line 1536 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Check.addOne_eq (m : ℕ) (a : A282161.Check.Mask) : A282161.Check.addOne m a = A282161.Check.combine (m, 0) a
```

- `A282161.Check.pat_sound` · line 1545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.pat_sound {r : ℕ} (hr : r < 32) (b u k i : ℕ) :
  have F := fun j => ∃ w, 0 < w ∧ b + 2 * u * j + 5 * j ^ 2 + w ^ 2 = 32 * k + r;
  ((A282161.Check.pat r b u i).1.testBit k = true → ∃ j < i, F j) ∧
    ((A282161.Check.pat r b u i).2.testBit k = true → ∃ j < i, ∃ j' < i, j ≠ j' ∧ F j ∧ F j')
```

- `A282161.Check.findPat_eq` · line 1574 · verified · axioms `propext`

```lean
A282161.Check.findPat_eq (r b u : ℕ) (ls : List (ℕ × ℕ)) : A282161.Check.findPat r b u ls = A282161.Check.pat r b u 1176
```

- `A282161.Check.lane_point` · line 1603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_point {r k : ℕ} {l : A282161.Check.Line} (hl : A282161.Check.ok l = true)
  (hk : A282161.Check.start l / 32 ≤ k) {i : ℕ}
  (h :
    ∃ w,
      0 < w ∧
        A282161.Check.start l % 32 + 2 * A282161.Check.slope l * i + 5 * i ^ 2 + w ^ 2 =
          32 * (k - A282161.Check.start l / 32) + r) :
  ∃ v ∈ A282161.reps (32 * k + r), A282161.Check.key v = A282161.Check.tag l ∧ v.2.2.1 = l.2.2.1 + i
```

- `A282161.Check.lane_sound` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_sound {r : ℕ} (hr : r < 32) {l : A282161.Check.Line} (hl : A282161.Check.ok l = true) :
  A282161.Check.At r (A282161.Check.laneMask r l) fun v => A282161.Check.key v = A282161.Check.tag l
```

- `A282161.Check.lane_cover_sound` · line 1638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_cover_sound {r : ℕ} (hr : r < 32) {ls : List A282161.Check.Line}
  (ho : ls.all A282161.Check.ok = true) (hd : (List.map A282161.Check.tag ls).Nodup) :
  A282161.Check.At r (A282161.Check.laneCover r ls) fun v => A282161.Check.key v ∈ List.map A282161.Check.tag ls
```

- `A282161.Check.extract_bit` · line 1663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.extract_bit {x k lo hi : ℕ} (hk : lo ≤ k) (hk' : k < hi)
  (e : (x ||| 1 <<< lo - 1) % 1 <<< hi = 1 <<< hi - 1) : x.testBit k = true
```

- `A282161.Check.lane_interval` · line 1670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.lane_interval {r : ℕ} {ls : List A282161.Check.Line} (hr : r < 32)
  (cert :
    ls.all A282161.Check.ok = true ∧
      (List.map A282161.Check.tag ls).Nodup ∧
        ((A282161.Check.laneCover r ls).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1)
  {k : ℕ} (hk : 16384 ≤ k) (hk' : k < 262144) : 1 < OMA.S_oeis_a282161.a (32 * k + r)
```

- `A282161.Check.lane7` · line 1748 · verified · axioms `propext`

```lean
A282161.Check.lane7 :
  A282161.Check.rows7.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows7).Nodup ∧
      ((A282161.Check.laneCover 7 A282161.Check.rows7).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane15` · line 1820 · verified · axioms `propext`

```lean
A282161.Check.lane15 :
  A282161.Check.rows15.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows15).Nodup ∧
      ((A282161.Check.laneCover 15 A282161.Check.rows15).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane23` · line 1892 · verified · axioms `propext`

```lean
A282161.Check.lane23 :
  A282161.Check.rows23.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows23).Nodup ∧
      ((A282161.Check.laneCover 23 A282161.Check.rows23).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane28` · line 1958 · verified · axioms `propext`

```lean
A282161.Check.lane28 :
  A282161.Check.rows28.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows28).Nodup ∧
      ((A282161.Check.laneCover 28 A282161.Check.rows28).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.lane31` · line 2030 · verified · axioms `propext`

```lean
A282161.Check.lane31 :
  A282161.Check.rows31.all A282161.Check.ok = true ∧
    (List.map A282161.Check.tag A282161.Check.rows31).Nodup ∧
      ((A282161.Check.laneCover 31 A282161.Check.rows31).2 ||| 1 <<< 16384 - 1) % 1 <<< 262144 = 1 <<< 262144 - 1
```

- `A282161.Check.big_interval` · line 2035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Check.big_interval {n : ℕ} (hh : A282161.Hard n) (hs : n ∉ A282161.seeds) (hn : n < 8388608) :
  1 < OMA.S_oeis_a282161.a n
```

- `A282161.available` · line 2056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.available (n : ℕ) (hn : 8388608 ≤ n) :
  ∃ t D k, A282161.Admissible t D ∧ 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n ∧ 3 * D ^ 2 ≤ k ∧ 0 < k
```

- `A282161.obstruction` · line 2097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.obstruction {n t D k : ℕ} (hh : A282161.Hard n) (h1 : OMA.S_oeis_a282161.a n ≤ 1) (hp : A282161.Admissible t D)
  (he : 5 * t ^ 4 + D ^ 2 + 9 * k = 5 * n) (hb : 3 * D ^ 2 ≤ k) (hk : 0 < k) : ∃ p, A282161.Inert p ∧ p ∣ k ∧ p ^ 2 ≤ k
```

- `A282161.many_goal` · line 2110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.many_goal {n : ℕ} (h : 1 < OMA.S_oeis_a282161.a n) : A282161.GoalAt n
```

- `A282161.below` · line 2113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.below (n : ℕ) (hn : 0 < n) (hu : n < 8388608) : A282161.GoalAt n
```

- `A282161.not_seed` · line 2125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.not_seed {n : ℕ} (hn : 8388608 ≤ n) : n ∉ A282161.seeds
```

- `A282161.tail_iff` · line 2128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.tail_iff : (∀ (n : ℕ), 0 < n → A282161.GoalAt n) ↔ ∀ n ≥ 8388608, A282161.Hard n → 1 < OMA.S_oeis_a282161.a n
```

- `A282161.two_bad_primes` · line 2145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.two_bad_primes {q : ℕ} (hq : Squarefree q) (hj : jacobiSym (-5) q = 1) (hb : ¬A282161.Root q) :
  ∃ p r, A282161.Inert p ∧ A282161.Inert r ∧ p ≠ r ∧ p * r ∣ q
```

- `A282161.must_be_blocked` · line 2163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.must_be_blocked {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) {t D k : ℕ}
  (ht : A282161.Test n t D k) : A282161.Blocked k
```

- `A282161.reduce_to_blocked` · line 2182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reduce_to_blocked
  (h :
    ∀ n ≥ 8388608,
      A282161.Hard n → (∀ (t D k : ℕ), A282161.Test n t D k → A282161.Blocked k) → 1 < OMA.S_oeis_a282161.a n)
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

- `A282161.root_test` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.root_test {K : ℕ} (h5 : K % 5 = 1 ∨ K % 5 = 4) (h8 : K % 8 = 5 ∨ K % 8 = 6) (h : ¬A282161.Blocked K) :
  A282161.RootUpToSquare K
```

- `A282161.not_blocked` · line 2215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.not_blocked {K : ℕ} (hpos : 0 < K) (h : A282161.NoSmallInert K) : ¬A282161.Blocked K
```

- `A282161.pos_norm` · line 2223 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.pos_norm {K u w : ℕ} (h8 : K % 8 = 5 ∨ K % 8 = 6) (h : u ^ 2 + 5 * w ^ 2 = K) : 0 < w
```

- `A282161.wide_norm` · line 2230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.wide_norm {K D : ℕ} (h5 : K % 5 = 1 ∨ K % 5 = 4) (hroot : A282161.RootUpToSquare K)
  (hwide : 5 * (K / 5).sqrt ^ 2 + 4 * D ^ 2 ≤ K) : ∃ u w, u ^ 2 + 5 * w ^ 2 = K ∧ 2 * D ≤ u
```

- `A282161.even_sum_norm` · line 2238 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.even_sum_norm {x y : ℕ} (h : 2 ∣ x ^ 2 + 5 * y ^ 2) : x % 2 = y % 2
```

- `A282161.parity` · line 2247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.parity {a b x y : ℕ} (hab : a % 2 = b % 2) (hxy : x % 2 = y % 2) :
  2 ∣ a * x + 5 * b * y ∧ 2 ∣ (↑a * ↑y - ↑b * ↑x).natAbs
```

- `A282161.product_norm` · line 2255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.product_norm {a b e m j D : ℕ} (he : e = 1 ∨ e = 2) (hm : a ^ 2 + 5 * b ^ 2 = e * m)
  (hwide : 4 * D ^ 2 * e ≤ min (a ^ 2) (5 * b ^ 2) * j) (h5 : e * j % 5 = 1 ∨ e * j % 5 = 4)
  (hroot : A282161.RootUpToSquare (e * j)) : ∃ u w, u ^ 2 + 5 * w ^ 2 = m * j ∧ 2 * D ≤ u
```

- `A282161.pass_code` · line 2296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pass_code {n t D : ℕ} (h : A282161.Pass n t D) : ∃ c ∈ A282161.codes n, (c.1, c.2.1.natAbs) = (t, D)
```

- `A282161.pass_two` · line 2310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pass_two {n t D t' D' : ℕ} (hh : A282161.Hard n) (h : A282161.Pass n t D) (h' : A282161.Pass n t' D')
  (hne : (t, D) ≠ (t', D')) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.reduce_to_two` · line 2318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reduce_to_two
  (h : ∀ n ≥ 8388608, A282161.Hard n → ∃ t D t' D', A282161.Pass n t D ∧ A282161.Pass n t' D' ∧ (t, D) ≠ (t', D'))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

- `A282161.exp_vanish` · line 2335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.exp_vanish {ι : Type} (s : Finset ι) (c z : ι → ℂ) (h : ∀ i < s.card, ∑ j ∈ s, c j * z j ^ i = 0) (i : ℕ) :
  ∑ j ∈ s, c j * z j ^ i = 0
```

- `A282161.Few.nonzero` · line 2368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Few.nonzero {f : ℕ → ℂ} {B : ℕ} (h : A282161.Few f B) (h' : ∃ i, f i ≠ 0) : ∃ i < B, f i ≠ 0
```

- `A282161.Few.mul` · line 2376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Few.mul {f g : ℕ → ℂ} {a b : ℕ} (hf : A282161.Few f a) (hg : A282161.Few g b) :
  A282161.Few (fun i => f i * g i) (a * b)
```

- `A282161.few_eval` · line 2393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.few_eval (P : Polynomial ℂ) (h : P.natDegree ≤ 4) (z : ℂ) :
  A282161.Few (fun i => Polynomial.eval (z ^ (1 + 90 * i)) P) 5
```

- `A282161.roots_indicator` · line 2404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.roots_indicator {p : ℕ} (hp : Nat.Prime p) (a : ZMod p) :
  ∃ f, A282161.Few f 5 ∧ ∀ (i : ℕ), f i ≠ 0 ↔ ↑(1 + 90 * i) ^ 4 ≠ a
```

- `A282161.few_indicator` · line 2436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.few_indicator (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (m n : ℕ) (hm : A282161.Root m) :
  ∃ f, A282161.Few f (5 ^ s.card) ∧ ∀ (i : ℕ), f i ≠ 0 ↔ ∀ p ∈ s, ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.finite_sieve` · line 2460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (m n : ℕ) (hm : A282161.Root m) :
  ∃ i < 5 ^ s.card, ∀ p ∈ s, ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.bounded_shifts` · line 2488 · verified · axioms `propext`

```lean
A282161.bounded_shifts (r : ℕ) :
  ∃ t D,
    A282161.Admissible t D ∧
      A282161.Root (5 * t ^ 4 + D ^ 2) ∧ (5 * t ^ 4 + D ^ 2) % 9 = 5 * r % 9 ∧ 5 * t ^ 4 + 28 * D ^ 2 < 5 * 8388608
```

- `A282161.test_avoid` · line 2515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.test_avoid {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (hn : A282161.threshold s.card ≤ n) :
  ∃ t D k, A282161.Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `A282161.new_pair` · line 2546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.new_pair {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (s : Finset ℕ)
  (hs : ∀ p ∈ s, A282161.Inert p) (hn : A282161.threshold s.card ≤ n) :
  ∃ p r, A282161.Inert p ∧ A282161.Inert r ∧ p ≠ r ∧ p ∉ s ∧ r ∉ s ∧ ∃ t D k, A282161.Test n t D k ∧ p * r ∣ k
```

- `A282161.threshold_mono` · line 2559 · verified · axioms `propext`

```lean
A282161.threshold_mono : Monotone A282161.threshold
```

- `A282161.many_obstructions` · line 2565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.many_obstructions {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (j : ℕ)
  (hn : A282161.threshold (2 * j) ≤ n) : ∃ S, S.card = 2 * j + 2 ∧ ∀ p ∈ S, A282161.Obstructing n p
```

- `A282161.round_down` · line 2597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.round_down (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (ha : P a) (N : ℕ) (hb : ∀ (x : ℕ), P x → x ≤ N) :
  ∃ x, x ≡ a [MOD d] ∧ P x ∧ ¬P (x + d)
```

- `A282161.round_up` · line 2614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.round_up (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (N : ℕ) (hb : ∀ (x : ℕ), N ≤ x → P x) :
  ∃ x, x ≡ a [MOD d] ∧ P x ∧ (x = a ∨ ∃ y, x = y + d ∧ ¬P y)
```

- `A282161.residues` · line 2627 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.residues (N : ℕ) (hn : A282161.Hard N) : ∃ a b, a ≤ 4 ∧ b ≤ 7 ∧ (6 + 9 * a ^ 2 + 45 * b ^ 2) % 160 = 5 * N % 160
```

- `A282161.residue_step` · line 2639 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.residue_step {N a b r s t : ℕ} (he : (6 + 9 * a ^ 2 + 45 * b ^ 2) % 160 = 5 * N % 160) (hr : r ≡ a [MOD 80])
  (hs : s ≡ b [MOD 16]) (ht : t ≡ 1 [MOD 40]) : (6 * t ^ 4 + 9 * r ^ 2 + 45 * s ^ 2) % 160 = 5 * N % 160
```

- `A282161.pair_of_one` · line 2660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_of_one {n t r s : ℕ} (hn : A282161.Hard n) (ht : t ≡ 1 [MOD 40])
  (he : 6 * t ^ 4 + 9 * r ^ 2 + 45 * s ^ 2 = 5 * n) (hb : 3 * t ^ 4 ≤ r ^ 2) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.first_round` · line 2681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.first_round {N a : ℕ} (hn : 8388608 ≤ N) (ha : a ≤ 4) :
  ∃ r, r ≡ a [MOD 80] ∧ 2000 ≤ r ∧ 9 * r ^ 2 + 6 ≤ 5 * N ∧ 5 * N < 9 * (r + 80) ^ 2 + 6
```

- `A282161.second_round` · line 2690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.second_round {N r : ℕ} (hr : 2000 ≤ r) (he : 9 * r ^ 2 + 6 ≤ 5 * N) (hh : 5 * N < 9 * (r + 80) ^ 2 + 6) :
  ∃ t,
    t ≡ 1 [MOD 40] ∧
      3 * t ^ 4 ≤ r ^ 2 ∧
        t ^ 4 ≤ 250 * r ∧ 6 * t ^ 4 + 9 * r ^ 2 ≤ 5 * N ∧ 5 * N < 6 * t ^ 4 + 9 * r ^ 2 + 960 * (t + 40) ^ 3
```

- `A282161.round_bound` · line 2703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.round_bound {B N r t : ℕ} (hB : 4 ≤ B) (hN : N ≤ B ^ 16) (he : 9 * r ^ 2 + 6 ≤ 5 * N) (ht : t ^ 4 ≤ 250 * r) :
  960 * (t + 40) ^ 3 ≤ 491520 * (B ^ 3) ^ 2
```

- `A282161.last_round` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.last_round {N b L U : ℕ} (hb : b ≤ 7) (hU : 64 ≤ U) (h : L ≤ 5 * N) (h' : 5 * N < L + 491520 * U ^ 2) :
  ∃ s, s ≡ b [MOD 16] ∧ 5 * N ≤ L + 45 * s ^ 2 ∧ L + 45 * s ^ 2 ≤ 5 * N + 155000 * U
```

- `A282161.nearby` · line 2732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.nearby {N B : ℕ} (hN : 8388608 ≤ N) (hh : A282161.Hard N) (hb : 4 ≤ B) (hu : N ≤ B ^ 16) :
  ∃ m, N ≤ m ∧ m ≤ N + 31000 * B ^ 3 ∧ m ≡ N [MOD 32] ∧ 1 < OMA.S_oeis_a282161.a m
```

- `A282161.Box.pack_bound` · line 2755 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.pack_bound {L a b : ℕ} {U : ℤ} (ha : a ≤ b) (hb : b ≤ L) (hu : U ≤ ↑L) : A282161.Box.pack L a b U ≤ 5 * L
```

- `A282161.Box.unpack` · line 2763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.unpack {L a a' b : ℕ} {U V U' V' : ℤ} (ha : a ≤ b) (ha' : a' ≤ b) (hb : 0 < b) (hc : a.Coprime b)
  (hu : -↑L ≤ U) (hu' : -↑L ≤ U') (he : ↑a * U + ↑b * V = ↑a' * U' + ↑b * V')
  (hp : A282161.Box.pack L a b U = A282161.Box.pack L a' b U') : a = a' ∧ U = U' ∧ V = V'
```

- `A282161.Box.primitive` · line 2785 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.primitive {g A B : ℕ} (hg : 0 < g) (he : A.gcd B = g) (hab : A ≤ B) :
  g * (A / g) = A ∧ g * (B / g) = B ∧ 0 < B / g ∧ (A / g).Coprime (B / g)
```

- `A282161.Box.equal_direction` · line 2792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.equal_direction {L g A B A' B' : ℕ} {U V U' V' : ℤ} (hg : 0 < g) (he : A.gcd B = g) (he' : A'.gcd B' = g)
  (hab : A ≤ B) (hab' : A' ≤ B') (hu : -↑L ≤ U) (hu' : -↑L ≤ U') (heq : ↑A * U + ↑B * V = ↑A' * U' + ↑B' * V')
  (hc : (B / g, A282161.Box.pack L (A / g) (B / g) U) = (B' / g, A282161.Box.pack L (A' / g) (B' / g) U')) :
  A = A' ∧ B = B' ∧ U = U' ∧ V = V'
```

- `A282161.Box.one_side` · line 2812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.one_side {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g) (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
  (he : ∀ i ∈ S, (A i).gcd (B i) = g ∧ A i ≤ B i ∧ B i ≤ L ∧ -↑L ≤ U i ∧ U i ≤ ↑L ∧ ↑(A i) * U i + ↑(B i) * V i = c)
  (hi : ∀ i ∈ S, ∀ j ∈ S, A i = A j → B i = B j → U i = U j → V i = V j → i = j) : S.card ≤ L / g * (5 * L + 1)
```

- `A282161.Box.both_sides` · line 2834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.both_sides {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g) (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
  (he :
    ∀ i ∈ S,
      (A i).gcd (B i) = g ∧
        A i ≤ L ∧ B i ≤ L ∧ -↑L ≤ U i ∧ U i ≤ ↑L ∧ -↑L ≤ V i ∧ V i ≤ ↑L ∧ ↑(A i) * U i + ↑(B i) * V i = c)
  (hi : ∀ i ∈ S, ∀ j ∈ S, A i = A j → B i = B j → U i = U j → V i = V j → i = j) : S.card ≤ 2 * (L / g * (5 * L + 1))
```

- `A282161.Box.dvd_three` · line 2866 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.dvd_three {g t x y z : ℕ} (hx : A282161.Box.roots g t x) (hy : A282161.Box.roots g t y)
  (hz : A282161.Box.roots g t z) : ↑g ∣ A282161.Box.p3 ↑x ↑y ↑z * A282161.Box.f3 ↑x ↑y ↑z
```

- `A282161.Box.dvd_four` · line 2875 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.dvd_four {g t x y z w : ℕ} (hx : A282161.Box.roots g t x) (hy : A282161.Box.roots g t y)
  (hz : A282161.Box.roots g t z) (hw : A282161.Box.roots g t w) : ↑g ∣ A282161.Box.p4 ↑x ↑y ↑z ↑w * (↑x + ↑y + ↑z + ↑w)
```

- `A282161.Box.dvd_five` · line 2890 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.dvd_five {g t x y z w v : ℕ} (hx : A282161.Box.roots g t x) (hy : A282161.Box.roots g t y)
  (hz : A282161.Box.roots g t z) (hw : A282161.Box.roots g t w) (hv : A282161.Box.roots g t v) :
  ↑g ∣ A282161.Box.p5 ↑x ↑y ↑z ↑w ↑v
```

- `A282161.Box.block_gap` · line 2907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.block_gap {d x y : ℕ} (hd : 0 < d) (he : x / d = y / d) (hn : x ≠ y) :
  0 < (↑x - ↑y).natAbs ∧ (↑x - ↑y).natAbs < d
```

- `A282161.Box.pick` · line 2916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.pick {S : Finset ℕ} {n : ℕ} (h : n < S.card) : ∃ x ∈ S, n ≤ (S.erase x).card
```

- `A282161.Box.block_count` · line 2921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.block_count {g t d q : ℕ} (hd : 0 < d) (hg : 6 * d ^ 10 ≤ g) (S : Finset ℕ)
  (hS : ∀ x ∈ S, A282161.Box.roots g t x ∧ x / d = q) : S.card ≤ 4
```

- `A282161.Box.roots_count` · line 2961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.roots_count {g t d R : ℕ} (hd : 0 < d) (hdR : d ≤ R) (hg : 6 * d ^ 10 ≤ g ∨ d = 1) (S : Finset ℕ)
  (hS : ∀ x ∈ S, A282161.Box.roots g t x ∧ x < R) : S.card * d ≤ 8 * R
```

- `A282161.Box.one_interval` · line 2982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.one_interval {F : ℕ → ℕ} {C d a b : ℕ} (ha : 0 < a) (hb : b ≤ 1024 * a)
  (hF : ∀ g ∈ Finset.Ico a b, F g * g * d ≤ C) : (∑ g ∈ Finset.Ico a b, F g) * d ≤ 1024 * C
```

- `A282161.Box.large_divisors` · line 2998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.large_divisors (F : ℕ → ℕ) (C M : ℕ) (hF : ∀ g < M, ∀ (d : ℕ), 0 < d → 6 * d ^ 10 ≤ g → F g * g * d ≤ C)
  (d : ℕ) (hd : 0 < d) : (∑ g ∈ Finset.Ico (6 * d ^ 10) M, F g) * d ≤ 2048 * C
```

- `A282161.Box.total_divisors` · line 3024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.total_divisors (F : ℕ → ℕ) (C M : ℕ)
  (hF : ∀ g < M, 0 < g → ∀ (d : ℕ), 0 < d → 6 * d ^ 10 ≤ g ∨ d = 1 → F g * g * d ≤ C) :
  ∑ g ∈ Finset.Ico 1 M, F g ≤ 2053 * C
```

- `A282161.Box.reconstruct` · line 3054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.reconstruct {x y x' y' : ℕ} (hd : A282161.Box.diff x y = A282161.Box.diff x' y')
  (he : A282161.Box.orient x y = A282161.Box.orient x' y') : x = x' ∧ y = y'
```

- `A282161.Box.line_eq` · line 3060 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.line_eq (x y : ℕ) : ↑(A282161.Box.diff x y) * A282161.Box.orient x y = ↑x ^ 2 - ↑y ^ 2
```

- `A282161.Box.recover` · line 3076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.recover {i j : A282161.Box.Two} (hf : A282161.Box.first i = A282161.Box.first j)
  (hs : A282161.Box.second i = A282161.Box.second j) (ha : A282161.Box.A i = A282161.Box.A j)
  (hb : A282161.Box.B i = A282161.Box.B j) (hu : A282161.Box.U i = A282161.Box.U j)
  (hv : A282161.Box.V i = A282161.Box.V j) : i = j
```

- `A282161.Box.equation` · line 3084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.equation (v : A282161.Box.Two) (h : A282161.Box.W v.1 = A282161.Box.W v.2) :
  ↑(A282161.Box.A v) * A282161.Box.U v + ↑(A282161.Box.B v) * A282161.Box.V v =
    6 * (↑(A282161.Box.second v) ^ 4 - ↑(A282161.Box.first v) ^ 4)
```

- `A282161.Box.allowed` · line 3093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.allowed (v : A282161.Box.Two) (h : A282161.Box.W v.1 = A282161.Box.W v.2) :
  A282161.Box.roots (A282161.Box.G v) (A282161.Box.second v) (A282161.Box.first v)
```

- `A282161.Box.diag` · line 3099 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Box.diag (v : A282161.Box.Two) (h : A282161.Box.W v.1 = A282161.Box.W v.2) (hg : A282161.Box.G v = 0) :
  v.1 = v.2
```

- `A282161.Box.limits` · line 3115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.limits {R L : ℕ} (v : A282161.Box.Two) (h₁ : A282161.Box.fits R L v.1) (h₂ : A282161.Box.fits R L v.2) :
  A282161.Box.A v ≤ L ∧
    A282161.Box.B v ≤ L ∧ -↑L ≤ A282161.Box.U v ∧ A282161.Box.U v ≤ ↑L ∧ -↑L ≤ A282161.Box.V v ∧ A282161.Box.V v ≤ ↑L
```

- `A282161.Box.gcd_bound` · line 3121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.gcd_bound {R L : ℕ} (v : A282161.Box.Two) (h₁ : A282161.Box.fits R L v.1) (h₂ : A282161.Box.fits R L v.2) :
  A282161.Box.G v ≤ L
```

- `A282161.Box.fixed` · line 3133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.fixed {S : Finset A282161.Box.Two} {R L g x y : ℕ} (hg : 0 < g)
  (hS :
    ∀ v ∈ S,
      A282161.Box.fits R L v.1 ∧
        A282161.Box.fits R L v.2 ∧
          A282161.Box.W v.1 = A282161.Box.W v.2 ∧
            A282161.Box.G v = g ∧ A282161.Box.first v = x ∧ A282161.Box.second v = y) :
  S.card ≤ 2 * (L / g * (5 * L + 1))
```

- `A282161.Box.per_second` · line 3146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.per_second {S : Finset A282161.Box.Two} {R L g y d : ℕ} (hg : 0 < g) (hd : 0 < d) (hdR : d ≤ R)
  (hgd : 6 * d ^ 10 ≤ g ∨ d = 1)
  (hS :
    ∀ v ∈ S,
      A282161.Box.fits R L v.1 ∧
        A282161.Box.fits R L v.2 ∧
          A282161.Box.W v.1 = A282161.Box.W v.2 ∧ A282161.Box.G v = g ∧ A282161.Box.second v = y) :
  S.card ≤ 2 * (L / g * (5 * L + 1)) * (8 * R / d)
```

- `A282161.Box.per_divisor` · line 3167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.per_divisor {S : Finset A282161.Box.Two} {R L g d : ℕ} (hg : 0 < g) (hd : 0 < d) (hdR : d ≤ R)
  (hgd : 6 * d ^ 10 ≤ g ∨ d = 1)
  (hS :
    ∀ v ∈ S,
      A282161.Box.fits R L v.1 ∧
        A282161.Box.fits R L v.2 ∧ A282161.Box.W v.1 = A282161.Box.W v.2 ∧ A282161.Box.G v = g) :
  S.card * g * d ≤ 16 * L * (5 * L + 1) * R ^ 2
```

- `A282161.Box.energy` · line 3193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.energy {S : Finset A282161.Box.Triple} {R L : ℕ} (hr : 0 < R) (hl : L ≤ R ^ 10)
  (hS : ∀ v ∈ S, A282161.Box.fits R L v) :
  (A282161.Box.collisions S).card ≤ S.card + 2053 * (16 * L * (5 * L + 1) * R ^ 2)
```

- `A282161.Box.cs` · line 3236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.cs (S : Finset A282161.Box.Triple) (Z : Finset ℕ) :
  (∑ z ∈ Z, (A282161.Box.fiber S z).card) ^ 2 ≤ Z.card * (A282161.Box.collisions S).card
```

- `A282161.Box.mass` · line 3260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.mass {T : ℕ} {S : Finset A282161.Box.Triple} (hS : S.card = T ^ 5)
  (hW : (Finset.image A282161.Box.W S).card ≤ 300000000 * T ^ 4) :
  T ^ 5 ≤ 2 * ∑ z ∈ A282161.Box.many S T, (A282161.Box.fiber S z).card
```

- `A282161.Box.many_count` · line 3279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.many_count {T : ℕ} (ht : 0 < T) {S : Finset A282161.Box.Triple} (hS : S.card = T ^ 5)
  (hW : (Finset.image A282161.Box.W S).card ≤ 300000000 * T ^ 4)
  (hE : (A282161.Box.collisions S).card ≤ 10 ^ 20 * T ^ 6) : T ^ 4 ≤ 4 * 10 ^ 20 * (A282161.Box.many S T).card
```

- `A282161.Box.grid_card` · line 3302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_card (a b T : ℕ) : (A282161.Box.grid a b T).card = T ^ 5
```

- `A282161.Box.grid_mem` · line 3310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_mem {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ} (h : (t, r, s) ∈ A282161.Box.grid a b T) :
  0 < t ∧
    t ≤ 40 * T ∧
      5120 * T ^ 2 ≤ r ∧ r ≤ 5200 * T ^ 2 ∧ 0 < s ∧ s ≤ 23 * T ^ 2 ∧ t ≡ 1 [MOD 40] ∧ r ≡ a [MOD 80] ∧ s ≡ b [MOD 16]
```

- `A282161.Box.grid_bounds` · line 3320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_bounds {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ} (h : (t, r, s) ∈ A282161.Box.grid a b T) :
  T ^ 4 ≤ A282161.Box.W (t, r, s) / 5 ∧
    A282161.Box.W (t, r, s) < 300000000 * T ^ 4 ∧ 3 * t ^ 4 ≤ r ^ 2 ∧ 2 * t ^ 2 ≤ 3 * r
```

- `A282161.Box.grid_energy` · line 3340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_energy {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0 < T) :
  (A282161.Box.collisions (A282161.Box.grid a b T)).card ≤ 10 ^ 20 * T ^ 6
```

- `A282161.Box.grid_many` · line 3359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_many {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0 < T) :
  T ^ 4 ≤ 4 * 10 ^ 20 * (A282161.Box.many (A282161.Box.grid a b T) T).card
```

- `A282161.Box.grid_fiber` · line 3372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.grid_fiber {a₀ b T n : ℕ} (ha : a₀ ≤ 4) (hb : b ≤ 7) (hn : A282161.Hard n) :
  (A282161.Box.fiber (A282161.Box.grid a₀ b T) (5 * n)).card ≤ OMA.S_oeis_a282161.a n
```

- `A282161.Box.successful` · line 3391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.successful {N a₀ b T z : ℕ} (hn : A282161.Hard N) (ha : a₀ ≤ 4) (hb : b ≤ 7)
  (he : (6 + 9 * a₀ ^ 2 + 45 * b ^ 2) % 160 = 5 * N % 160) (hz : z ∈ A282161.Box.many (A282161.Box.grid a₀ b T) T) :
  z = 5 * (z / 5) ∧
    T ^ 4 ≤ z / 5 ∧
      z / 5 < 60000000 * T ^ 4 ∧
        z / 5 ≡ N [MOD 32] ∧ 1 < OMA.S_oeis_a282161.a (z / 5) ∧ T ≤ 600000000 * OMA.S_oeis_a282161.a (z / 5)
```

- `A282161.Box.density` · line 3408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Box.density {N : ℕ} (hn : A282161.Hard N) (T : ℕ) (ht : 0 < T) :
  ∃ S,
    T ^ 4 ≤ 4 * 10 ^ 20 * S.card ∧
      ∀ n ∈ S,
        T ^ 4 ≤ n ∧
          n < 60000000 * T ^ 4 ∧ n ≡ N [MOD 32] ∧ 1 < OMA.S_oeis_a282161.a n ∧ T ≤ 600000000 * OMA.S_oeis_a282161.a n
```

- `A282161.fourth_mono` · line 3431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.fourth_mono (n : ℕ) {p : ℕ} (hp : 0 < p) : OMA.S_oeis_a282161.a n ≤ OMA.S_oeis_a282161.a (p ^ 4 * n)
```

- `A282161.hard_fourth` · line 3447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.hard_fourth {n p : ℕ} (hh : A282161.Hard (p ^ 4 * n)) : Odd p ∧ A282161.Hard n
```

- `A282161.hard_not_sixteen` · line 3469 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.hard_not_sixteen {n : ℕ} (h : A282161.Hard n) : ¬16 ∣ n
```

- `A282161.reduce_fourth` · line 3473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.reduce_fourth (hfree : ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → 1 < OMA.S_oeis_a282161.a n)
  (hpowers :
    ∀ m ∈ A282161.seeds,
      A282161.Hard m →
        ∀ (p : ℕ),
          Nat.Prime p → Odd p → 8388608 ≤ p ^ 4 * m → A282161.Hard (p ^ 4 * m) → 1 < OMA.S_oeis_a282161.a (p ^ 4 * m))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

- `A282161.Rotate.norm_prime` · line 3503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.norm_prime {p : ℕ} (hp : Nat.Prime p) (hi : ¬A282161.Inert p) :
  ∃ r s e, (e = 1 ∨ e = 2) ∧ r ^ 2 + 5 * s ^ 2 = e * p
```

- `A282161.Rotate.rotor` · line 3519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.rotor {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p) :
  ∃ h k, h ^ 2 + 5 * k ^ 2 = p ^ 2 ∧ 0 < k ∧ ¬p ∣ h
```

- `A282161.Rotate.twice` · line 3560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.twice {p h k : ℕ} (hp : Nat.Prime p) (ho : Odd p) (he : h ^ 2 + 5 * k ^ 2 = p ^ 2) (hd : ¬p ∣ h) :
  (↑h ^ 2 - 5 * ↑k ^ 2).natAbs ^ 2 + 5 * (2 * h * k) ^ 2 = (p ^ 2) ^ 2 ∧ ¬p ∣ (↑h ^ 2 - 5 * ↑k ^ 2).natAbs
```

- `A282161.Rotate.wide_rotor` · line 3582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.wide_rotor {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p) :
  ∃ H K q l, H ^ 2 + 5 * K ^ 2 = q ^ 2 ∧ p ∣ q ∧ q * l = p ^ 2 ∧ ¬p ∣ H ∧ q ≤ 2 * H
```

- `A282161.Rotate.wide_bound` · line 3593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.wide_bound {H K q u w D : ℕ} (he : H ^ 2 + 5 * K ^ 2 = q ^ 2) (hh : q ≤ 2 * H) (hu : 2 * D ≤ u)
  (hw : 16 * D ≤ 4 * u + 15 * w) : 2 * D * q ≤ H * u + 5 * K * w
```

- `A282161.Rotate.rotate` · line 3605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.rotate {p q H K u w : ℕ} (hp : Nat.Prime p) (hd : p ∣ q) (hh : ¬p ∣ H) (he : H ^ 2 + 5 * K ^ 2 = q ^ 2)
  (hn : ¬p ∣ u ^ 2 + 5 * w ^ 2) :
  ∃ v z, v = H * u + 5 * K * w ∧ v ^ 2 + 5 * z ^ 2 = q ^ 2 * (u ^ 2 + 5 * w ^ 2) ∧ 0 < z ∧ ¬p ∣ v
```

- `A282161.Rotate.lift_pair` · line 3637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.lift_pair {t D : ℕ} (hp : A282161.Pair t ↑D) {p : ℕ} (h : 0 < p) : A282161.Pair (p * t) ↑(p ^ 2 * D)
```

- `A282161.Rotate.distinct` · line 3644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.distinct {n t u w v z : ℕ} (hh : A282161.Hard n) (hu : ∃ d, A282161.Good n t d u w)
  (hv : ∃ d, A282161.Good n t d v z) (hne : u ≠ v) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Rotate.wide_seed` · line 3652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.wide_seed {m p t D u w : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p)
  (hh : A282161.Hard (p ^ 4 * m)) (ht : 0 < t) (htd : A282161.Pair t ↑D) (hw : 0 < w) (hu : 2 * D ≤ u)
  (hb : 16 * D ≤ 4 * u + 15 * w) (he : 5 * t ^ 4 + D ^ 2 + (u ^ 2 + 5 * w ^ 2) = 5 * m) (hn : ¬p ∣ u ^ 2 + 5 * w ^ 2) :
  1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.Rotate.code191` · line 3679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.code191 {p u w : ℕ} (hp : 0 < p) (hw : 0 < w) (hu : 9 * p ^ 2 ≤ 2 * u) (hm : ↑u % 5 = 17 * ↑p ^ 2 % 5)
  (he : u ^ 2 + 5 * w ^ 2 = (p ^ 2) ^ 2 * 469) : ∃ d, A282161.Good (p ^ 4 * 191) (3 * p) d u w
```

- `A282161.Rotate.special191` · line 3692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.special191 {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (h5 : p ≠ 5) (hi : ¬A282161.Inert p)
  (hh : A282161.Hard (p ^ 4 * 191)) (hn : ¬p ∣ 469) : 1 < OMA.S_oeis_a282161.a (p ^ 4 * 191)
```

- `A282161.Rotate.explicit_two` · line 3725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.explicit_two {n x y z w x' y' z' w' : ℕ} (h : OMA.S_oeis_a282161.P n x y z w)
  (h' : OMA.S_oeis_a282161.P n x' y' z' w') (hne : x ≠ x') : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Rotate.seed23_109` · line 3730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed23_109 : 1 < OMA.S_oeis_a282161.a (109 ^ 4 * 23)
```

- `A282161.Rotate.seed28_67` · line 3737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed28_67 : 1 < OMA.S_oeis_a282161.a (67 ^ 4 * 28)
```

- `A282161.Rotate.seed79_389` · line 3744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed79_389 : 1 < OMA.S_oeis_a282161.a (389 ^ 4 * 79)
```

- `A282161.Rotate.seed119_541` · line 3751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed119_541 : 1 < OMA.S_oeis_a282161.a (541 ^ 4 * 119)
```

- `A282161.Rotate.seed191_67` · line 3758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed191_67 : 1 < OMA.S_oeis_a282161.a (67 ^ 4 * 191)
```

- `A282161.Rotate.seed223_1109` · line 3765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed223_1109 : 1 < OMA.S_oeis_a282161.a (1109 ^ 4 * 223)
```

- `A282161.Rotate.seed263_829` · line 3772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed263_829 : 1 < OMA.S_oeis_a282161.a (829 ^ 4 * 263)
```

- `A282161.Rotate.seed463_2309` · line 3779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed463_2309 : 1 < OMA.S_oeis_a282161.a (2309 ^ 4 * 463)
```

- `A282161.Rotate.seed703_29` · line 3786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed703_29 : 1 < OMA.S_oeis_a282161.a (29 ^ 4 * 703)
```

- `A282161.Rotate.seed860_487` · line 3793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed860_487 : 1 < OMA.S_oeis_a282161.a (487 ^ 4 * 860)
```

- `A282161.Rotate.seed1052_607` · line 3800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed1052_607 : 1 < OMA.S_oeis_a282161.a (607 ^ 4 * 1052)
```

- `A282161.Rotate.seed703_11` · line 3807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.seed703_11 : 1 < OMA.S_oeis_a282161.a (11 ^ 4 * 703)
```

- `A282161.Rotate.split_seed` · line 3814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Rotate.split_seed {m p : ℕ} (hm : m ∈ A282161.seeds) (hh : A282161.Hard m) (hp : Nat.Prime p) (ho : Odd p)
  (hi : ¬A282161.Inert p) (hl : 8388608 ≤ p ^ 4 * m) (h : A282161.Hard (p ^ 4 * m)) :
  1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.critical_iff` · line 3940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.critical_iff :
  (∀ (n : ℕ), 0 < n → A282161.GoalAt n) ↔ ∀ (n : ℕ), A282161.Critical n → 1 < OMA.S_oeis_a282161.a n
```

- `A282161.positive_iff` · line 3952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.positive_iff :
  (∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a282161.a n) ↔
    ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → 0 < OMA.S_oeis_a282161.a n
```

- `A282161.Brun.powers` · line 3984 · verified · axioms `Quot.sound`, `propext`

```lean
A282161.Brun.powers (p : ℕ) (hp : 0 < p) (k : ℕ) : p ^ k ∣ (p * k).factorial
```

- `A282161.Brun.prime_product` · line 3995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.prime_product {S : Finset ℕ} {n : ℕ} (h : ∀ p ∈ S, Nat.Prime p) : ∏ p ∈ S, p ^ (n / p) ≤ n ^ n
```

- `A282161.Brun.log_band` · line 4014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.log_band {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ L < p ∧ p ≤ L ^ 2) :
  ∑ p ∈ S, 1 / ↑p ≤ 4
```

- `A282161.Brun.Rule.size` · line 4055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.size (self : A282161.Brun.Rule) (p : ℕ) : (self.bad p).card ≤ 4
```

- `A282161.Brun.Rule.small` · line 4056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.small (self : A282161.Brun.Rule) (p r : ℕ) : r ∈ self.bad p → r < p
```

- `A282161.Brun.Rule.nonneg` · line 4067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.nonneg (f : A282161.Brun.Rule) (p : ℕ) : 0 ≤ f.δ p
```

- `A282161.Brun.Rule.half` · line 4069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.half (f : A282161.Brun.Rule) {p : ℕ} (hp : A282161.Brun.valid p) : f.δ p ≤ 1 / 2
```

- `A282161.Brun.Rule.weight_pos` · line 4075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.weight_pos (f : A282161.Brun.Rule) {S : Finset ℕ} (h : ∀ p ∈ S, A282161.Brun.valid p) : 0 < f.W S
```

- `A282161.Brun.Rule.weight_le` · line 4078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.weight_le (f : A282161.Brun.Rule) (S : Finset ℕ) (h : ∀ p ∈ S, A282161.Brun.valid p) : f.W S ≤ 1
```

- `A282161.Brun.Rule.one_le` · line 4083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.one_le (f : A282161.Brun.Rule) (S : Finset ℕ) : 1 ≤ f.F S
```

- `A282161.Brun.Rule.bound` · line 4086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.bound (f : A282161.Brun.Rule) {L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
  (h : ∀ p ∈ S, A282161.Brun.valid p ∧ L < p ∧ p ≤ L ^ 2) : f.F S ≤ 2 ^ 192 * f.W S
```

- `A282161.Brun.Rule.base` · line 4129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.base (f : A282161.Brun.Rule) (N M a : ℕ) (hm : 0 < M) : |f.diff N M a ∅| ≤ 1
```

- `A282161.Brun.Rule.sift_add` · line 4164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.sift_add (f : A282161.Brun.Rule) (N M a : ℕ) (S : Finset ℕ) {p : ℕ} (co : M.Coprime p) :
  (f.sift N M a (insert p S)).card + ∑ r ∈ f.bad p, (f.sift N (M * p) (↑(Nat.chineseRemainder co a r)) S).card =
    (f.sift N M a S).card
```

- `A282161.Brun.Rule.recurrence` · line 4193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.recurrence (f : A282161.Brun.Rule) (N M a : ℕ) {S : Finset ℕ} {p : ℕ} (co : M.Coprime p)
  (hp : p ∉ S) :
  f.diff N M a (insert p S) = f.diff N M a S - ∑ r ∈ f.bad p, f.diff N (M * p) (↑(Nat.chineseRemainder co a r)) S
```

- `A282161.Brun.Rule.expand` · line 4201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.expand (f : A282161.Brun.Rule) {N M a p : ℕ} {S : Finset ℕ} {x y : ℝ} (co : M.Coprime p) (hp : p ∉ S)
  (h₁ : |f.diff N M a S| ≤ x) (h₂ : ∀ (r : ℕ), |f.diff N (M * p) r S| ≤ y) :
  |f.diff N M a (insert p S)| ≤ x + ↑(f.bad p).card * y
```

- `A282161.Brun.Rule.weight_union` · line 4218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.weight_union (f : A282161.Brun.Rule) {A S : Finset ℕ} (h : Disjoint A S) : f.W (A ∪ S) = f.W A * f.W S
```

- `A282161.Brun.Rule.start_layer` · line 4221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.start_layer (f : A282161.Brun.Rule) {A S : Finset ℕ} {N M a : ℕ} {ε : ℝ}
  (ha : ∀ p ∈ A, A282161.Brun.valid p) (hs : ∀ p ∈ S, A282161.Brun.valid p) (hd : Disjoint A S) (hε : 0 ≤ ε)
  (h : |f.diff N M a S| ≤ ε * (↑N / ↑M * f.W S)) : |f.diff N M a (A ∪ S)| ≤ (ε + 1) * f.F A * (↑N / ↑M * f.W S)
```

- `A282161.Brun.Rule.layer` · line 4253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.layer (f : A282161.Brun.Rule) {S : Finset ℕ} {N B Z : ℕ} {ε : ℝ} (hs : ∀ p ∈ S, A282161.Brun.valid p)
  (hz : 0 < Z) (hε : 0 ≤ ε) (h : f.Accurate N B ε S) (k : ℕ) (A : Finset ℕ) (ha : ∀ p ∈ A, A282161.Brun.valid p ∧ p ≤ Z)
  (hd : Disjoint A S) (M a : ℕ) (hm : 0 < M) (hc : A282161.Brun.Rule.primeTo M (A ∪ S)) (hn : M * (B * Z ^ k) ≤ N) :
  |f.diff N M a (A ∪ S)| ≤ (ε + (1 / 2) ^ k) * f.F A * (↑N / ↑M * f.W S)
```

- `A282161.Brun.ge_two` · line 4313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.ge_two (i : ℕ) : 2 ≤ A282161.Brun.height i
```

- `A282161.Brun.small_error` · line 4320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.small_error (j : ℕ) : (A282161.Brun.err (j + 1) + (1 / 2) ^ (256 * (j + 1))) * 2 ^ 192 ≤ A282161.Brun.err j
```

- `A282161.Brun.lower` · line 4327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.lower (j : ℕ) : 1 ≤ A282161.Brun.err j * ↑(2 ^ (512 * (j + 2)))
```

- `A282161.Brun.Rule.accurate` · line 4337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.accurate (f : A282161.Brun.Rule) (i j N : ℕ) (S : Finset ℕ)
  (hS : ∀ p ∈ S, A282161.Brun.valid p ∧ p ≤ A282161.Brun.height i) :
  f.Accurate N (A282161.Brun.height i ^ (512 * (j + 2))) (A282161.Brun.err j) S
```

- `A282161.Brun.Rule.survive` · line 4390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.survive (f : A282161.Brun.Rule) (i : ℕ) (S : Finset ℕ)
  (hS : ∀ p ∈ S, A282161.Brun.valid p ∧ p ≤ A282161.Brun.height i) :
  ∃ a < A282161.Brun.height i ^ 1024, ∀ p ∈ S, a % p ∉ f.bad p
```

- `A282161.Brun.height_bound` · line 4408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.height_bound {z : ℕ} (hz : 2 ≤ z) : ∃ i, z ≤ A282161.Brun.height i ∧ A282161.Brun.height i ≤ z ^ 2
```

- `A282161.Brun.qualify` · line 4423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.qualify {p : ℕ} (hp : A282161.Inert p) : A282161.Brun.valid p
```

- `A282161.Brun.banned_count` · line 4433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.banned_count {p m : ℕ} (hp : A282161.Inert p) (hm : A282161.Root m) (n : ℕ) :
  (A282161.Brun.banned m n p).card ≤ 4
```

- `A282161.Brun.avoid` · line 4458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.avoid {m z : ℕ} (hz : 2 ≤ z) (hm : A282161.Root m) (n : ℕ) :
  ∃ i < z ^ 2048, ∀ p ≤ z, A282161.Inert p → ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.Brun.tight` · line 4496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.tight {n : ℕ} (hn : 8388608 ≤ n) : ∃ z, 1 ≤ z ∧ n < (z + 1) ^ 8242 ∧ (z = 1 ∨ A282161.Brun.cost z ≤ n)
```

- `A282161.Brun.preliminary` · line 4515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.preliminary {n z : ℕ} (hz : 2 ≤ z) (hn : A282161.Brun.cost z ≤ n) :
  ∃ t D k, A282161.Test n t D k ∧ ∀ p ≤ z, A282161.Inert p → ¬p ∣ k
```

- `A282161.Brun.rough_test` · line 4547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.rough_test {n : ℕ} (hn : 8388608 ≤ n) : ∃ t D k, A282161.Test n t D k ∧ A282161.Brun.Rough n k
```

- `A282161.Brun.length_limit` · line 4559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.length_limit {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hr : A282161.Brun.Rough n k) (l : List ℕ)
  (hi : ∀ p ∈ l, A282161.Inert p) (hd : l.prod ∣ k) : l.length < 8242
```

- `A282161.Brun.rough_obstruction` · line 4578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.rough_obstruction {n : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) :
  ∃ t D k, A282161.Test n t D k ∧ A282161.Brun.Rough n k ∧ A282161.Brun.FewInert k ∧ A282161.Blocked k
```

- `A282161.Brun.reduce_rough` · line 4584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.reduce_rough
  (h :
    ∀ (n : ℕ),
      A282161.Critical n →
        (∃ t D k, A282161.Test n t D k ∧ A282161.Brun.Rough n k ∧ A282161.Brun.FewInert k ∧ A282161.Blocked k) →
          1 < OMA.S_oeis_a282161.a n)
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

- `A282161.Brun.Rule.prod_lower` · line 4599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.prod_lower (f : A282161.Brun.Rule) (S : Finset ℕ) (hs : ∀ p ∈ S, A282161.Brun.valid p) :
  1 ≤ ↑(A282161.Brun.Rule.den S.card) * f.W S
```

- `A282161.Brun.Rule.lower_sieve` · line 4638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.lower_sieve (f : A282161.Brun.Rule) (i : ℕ) {S : Finset ℕ}
  (hS : ∀ p ∈ S, A282161.Brun.valid p ∧ p ≤ A282161.Brun.height i) (N : ℕ) (hn : A282161.Brun.height i ^ 1024 ≤ N) :
  N ≤ 2 * (S.card + 10) ^ 4 * (f.sift N 1 0 S).card
```

- `A282161.Brun.Rule.tail_count` · line 4662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.tail_count (f : A282161.Brun.Rule) {L Z p : ℕ} (hp : Z ≤ p) (hz : 0 < Z) (hl : 0 < L) (r : ℕ)
  (S : Finset ℕ) : (f.sift (Z * L) (1 * p) r S).card ≤ 2 * L
```

- `A282161.Brun.Rule.tail_loss` · line 4680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.tail_loss (f : A282161.Brun.Rule) {L Z : ℕ} (hz : 0 < Z) (hl : 0 < L) (S A : Finset ℕ)
  (ha : ∀ p ∈ A, Z ≤ p) : (f.sift (Z * L) 1 0 S).card ≤ (f.sift (Z * L) 1 0 (A ∪ S)).card + A.card * (8 * L)
```

- `A282161.Brun.Rule.polynomial` · line 4699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.Rule.polynomial (f : A282161.Brun.Rule) (S : Finset ℕ) (hs : ∀ p ∈ S, A282161.Brun.valid p) :
  ∃ i < A282161.Brun.Rule.cutoff S.card ^ 2048, ∀ p ∈ S, i % p ∉ f.bad p
```

- `A282161.Brun.avoid_list` · line 4741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.avoid_list (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p) (m n : ℕ) (hm : A282161.Root m) :
  ∃ i < A282161.Brun.Rule.cutoff s.card ^ 2048, ∀ p ∈ s, ¬m * (1 + 90 * i) ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.Brun.avoid_test` · line 4765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.avoid_test {n : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, A282161.Inert p)
  (hn : A282161.Brun.cost (A282161.Brun.Rule.cutoff s.card) ≤ n) : ∃ t D k, A282161.Test n t D k ∧ ∀ p ∈ s, ¬p ∣ k
```

- `A282161.Brun.increased` · line 4798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.increased {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (s : Finset ℕ)
  (hs : ∀ p ∈ s, A282161.Inert p) (hn : A282161.Brun.cost (A282161.Brun.Rule.cutoff s.card) ≤ n) :
  ∃ p ∉ s, A282161.Brun.candidates n p
```

- `A282161.Brun.candidate_count` · line 4806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.candidate_count {n : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) (j : ℕ)
  (hn : A282161.Brun.cost (A282161.Brun.Rule.cutoff j) ≤ n) : ∃ s, s.card = j + 1 ∧ ∀ p ∈ s, A282161.Brun.candidates n p
```

- `A282161.Sum.chi_mul` · line 4835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
  A282161.Sum.chi (m * n) = A282161.Sum.chi m * A282161.Sum.chi n
```

- `A282161.Sum.chi_one` · line 4840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_one : A282161.Sum.chi 1 = 1
```

- `A282161.Sum.chi_pow` · line 4842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_pow {p : ℕ} (hp : Nat.Prime p) (i : ℕ) : A282161.Sum.chi (p ^ i) = A282161.Sum.chi p ^ i
```

- `A282161.Sum.r_mul` · line 4847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.r_mul {m n : ℕ} (hc : m.Coprime n) : A282161.Sum.R (m * n) = A282161.Sum.R m * A282161.Sum.R n
```

- `A282161.Sum.r_one` · line 4857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.r_one : A282161.Sum.R 1 = 1
```

- `A282161.Sum.r_prime` · line 4859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.r_prime {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
  A282161.Sum.R (p ^ e) = ∑ i ∈ Finset.range (e + 1), A282161.Sum.chi p ^ i
```

- `A282161.Sum.prime_step` · line 4864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.prime_step {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) (e : ℕ) :
  A282161.Sum.R (p ^ (e + 2)) = A282161.Sum.R (p ^ e) + if p = 2 then 0 else 1 + A282161.Sum.chi p
```

- `A282161.Sum.mem_labels` · line 4893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mem_labels {k : ℕ} {v : A282161.Sum.Mark} : v ∈ A282161.Sum.labels k ↔ A282161.Sum.Fits k v
```

- `A282161.Sum.mark_divisor` · line 4901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mark_divisor {k : ℕ} {v : A282161.Sum.Mark} (h : A282161.Sum.Fits k v) : v.1 ∈ k.divisors
```

- `A282161.Sum.join` · line 4906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.join {m n : ℕ} (hc : m.Coprime n) {x y : A282161.Sum.Mark} (hx : A282161.Sum.Fits m x)
  (hy : A282161.Sum.Fits n y) :
  ∃ v, A282161.Sum.Fits (m * n) v ∧ v.1 = x.1 * y.1 ∧ v.2 % (m / x.1 ^ 2) = x.2 ∧ v.2 % (n / y.1 ^ 2) = y.2
```

- `A282161.Sum.labels_mul` · line 4926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.labels_mul {m n : ℕ} (hc : m.Coprime n) :
  (A282161.Sum.labels m).card * (A282161.Sum.labels n).card ≤ (A282161.Sum.labels (m * n)).card
```

- `A282161.Sum.avoid_two` · line 4957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.avoid_two {p b : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (h5 : p ≠ 5) (h : p ∣ b ^ 2 + 5) : ¬p ∣ 2 * b
```

- `A282161.Sum.lift_one` · line 4965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.lift_one {p q b : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (h5 : p ≠ 5) (h : q ∣ b ^ 2 + 5) (hd : p ∣ q) :
  ∃ a, q * p ∣ a ^ 2 + 5
```

- `A282161.Sum.roots_two` · line 4980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.roots_two {p : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) (h5 : p ≠ 5) (hc : A282161.Sum.chi p = 1) (e : ℕ) :
  ∃ b c, A282161.Sum.Fits (p ^ (e + 1)) (1, b) ∧ A282161.Sum.Fits (p ^ (e + 1)) (1, c) ∧ b ≠ c
```

- `A282161.Sum.nonnegative` · line 5011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.nonnegative {p : ℕ} (hp : Nat.Prime p) : 0 ≤ if p = 2 then 0 else 1 + A282161.Sum.chi p
```

- `A282161.Sum.extra` · line 5019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.extra {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) (e : ℕ) :
  (if p = 2 then 0 else 1 + A282161.Sum.chi p) ≤ ↑{v ∈ A282161.Sum.labels (p ^ (e + 1)) | v.1 = 1}.card
```

- `A282161.Sum.pstep` · line 5048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.pstep {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
  (A282161.Sum.labels (p ^ e)).card ≤ {v ∈ A282161.Sum.labels (p ^ (e + 2)) | ¬v.1 = 1}.card
```

- `A282161.Sum.prime_total` · line 5060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.prime_total {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) (e : ℕ) :
  0 ≤ A282161.Sum.R (p ^ e) ∧ A282161.Sum.R (p ^ e) ≤ ↑(A282161.Sum.labels (p ^ e)).card
```

- `A282161.Sum.label_count` · line 5093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.label_count {k : ℕ} (hk : ¬5 ∣ k) : 0 ≤ A282161.Sum.R k ∧ A282161.Sum.R k ≤ ↑(A282161.Sum.labels k).card
```

- `A282161.Sum.short` · line 5114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.short (m : ℕ) (a b c : ℤ) (ha : 0 < a) (he : a * c - b ^ 2 = 5) (hb : a ≤ ↑m) :
  ∃ x y, A282161.Binary a b c x y = 1 ∨ A282161.Binary a b c x y = 2
```

- `A282161.Sum.Primitive.eqn` · line 5143 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.eqn {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : r ^ 2 + 5 * s ^ 2 = ↑q
```

- `A282161.Sum.Primitive.prim` · line 5144 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.prim {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : IsCoprime r s
```

- `A282161.Sum.Primitive.cod` · line 5145 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.cod {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : IsCoprime (↑q) s
```

- `A282161.Sum.Primitive.root` · line 5146 · verified · axioms `propext`

```lean
A282161.Sum.Primitive.root {q b : ℕ} {r s : ℤ} (self : A282161.Sum.Primitive q b r s) : ↑q ∣ r - ↑b * s
```

- `A282161.Sum.vector` · line 5148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.vector {q b : ℕ} (hq : 0 < q) (hb : q ∣ b ^ 2 + 5) (h5 : q % 5 = 1 ∨ q % 5 = 4) :
  ∃ r s, 0 ≤ r ∧ A282161.Sum.Primitive q b r s
```

- `A282161.Sum.mark_vector` · line 5178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mark_vector {k : ℕ} {v : A282161.Sum.Mark} (hv : A282161.Sum.Fits k v) (h5 : k % 5 = 1 ∨ k % 5 = 4) :
  ∃ u w, ↑u ^ 2 + 5 * w ^ 2 = ↑k ∧ A282161.Sum.Tagged v u w
```

- `A282161.Sum.scale_dvd` · line 5198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.scale_dvd {g h : ℕ} {r s x y : ℤ} (hxy : IsCoprime x y) (hr : ↑g * r = ↑h * x) (hs : ↑g * s = ↑h * y) :
  g ∣ h
```

- `A282161.Sum.tag_unique` · line 5204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.tag_unique {v v' : A282161.Sum.Mark} {u : ℕ} {w : ℤ} (hg : 0 < v.1) (h : A282161.Sum.Tagged v u w)
  (h' : A282161.Sum.Tagged v' u w) : v = v'
```

- `A282161.Sum.mem_norms` · line 5226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.mem_norms {k : ℕ} {v : ℕ × ℕ} : v ∈ A282161.Sum.norms k ↔ v.1 ^ 2 + 5 * v.2 ^ 2 = k
```

- `A282161.Sum.norm_lower` · line 5231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.norm_lower {k : ℕ} (h5 : k % 5 = 1 ∨ k % 5 = 4) : A282161.Sum.R k ≤ 2 * ↑(A282161.Sum.norms k).card
```

- `A282161.Sum.part` · line 5265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.part {k : ℕ} (h₅ : k % 5 = 1 ∨ k % 5 = 4) (h₈ : k % 8 = 5 ∨ k % 8 = 6) :
  A282161.Sum.R k = A282161.Sum.R (A282161.Sum.oddPart k) ∧
    A282161.Sum.chi (A282161.Sum.oddPart k) = 1 ∧ (∀ (d : ℕ), d ^ 2 ≠ A282161.Sum.oddPart k) ∧ A282161.Sum.oddPart k ≤ k
```

- `A282161.Sum.complementary` · line 5287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.complementary {m d : ℕ} (hm : A282161.Sum.chi m = 1) (hd : d ∈ m.divisors) :
  A282161.Sum.chi (m / d) = A282161.Sum.chi d
```

- `A282161.Sum.halve` · line 5302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.halve {m : ℕ} (hm : A282161.Sum.chi m = 1) (hns : ∀ (d : ℕ), d ^ 2 ≠ m) :
  A282161.Sum.R m = 2 * A282161.Sum.shortSum m
```

- `A282161.Sum.kept_usable` · line 5337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.kept_usable {n M : ℕ} {v x : A282161.Sum.Mark} (hv : A282161.Sum.kept n M v)
  (hx : x ∈ A282161.Sum.norms (A282161.Sum.remN n v)) :
  ∃ c ∈ A282161.codes n, c.1 = v.1 ∧ c.2.1.natAbs = v.2 ∧ c.2.2 = x
```

- `A282161.Sum.line_bound` · line 5358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.line_bound {n M : ℕ} (hh : A282161.Hard n) (S : Finset A282161.Sum.Mark)
  (hS : ∀ v ∈ S, A282161.Sum.kept n M v) :
  ∑ v ∈ S, (A282161.Sum.norms (A282161.Sum.remN n v)).card ≤ OMA.S_oeis_a282161.a n
```

- `A282161.Sum.estimate` · line 5372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.estimate {n M : ℕ} (hh : A282161.Hard n) (S : Finset A282161.Sum.Mark)
  (hS : ∀ v ∈ S, A282161.Sum.kept n M v) :
  ∑ v ∈ S, A282161.Sum.shortSum (A282161.Sum.oddPart (A282161.Sum.remN n v)) ≤ ↑(OMA.S_oeis_a282161.a n)
```

- `A282161.Sum.chi_mod` · line 5392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.chi_mod (d : ℕ) : A282161.Sum.chi d = A282161.Sum.weigh (d % 20)
```

- `A282161.Sum.row_sum` · line 5409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.row_sum {J B : ℕ} (hj : 0 < J) (hjb : J ≤ B) :
  A282161.Sum.shortSum J = ∑ d ∈ Finset.Icc 1 B.sqrt, if A282161.Sum.inRow J d then A282161.Sum.weigh (d % 20) else 0
```

- `A282161.Sum.rearrange` · line 5431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.rearrange (n M : ℕ) :
  A282161.Sum.balance n M =
    ∑ v ∈ A282161.Sum.lines n M, A282161.Sum.shortSum (A282161.Sum.oddPart (A282161.Sum.remN n v))
```

- `A282161.Sum.lower` · line 5449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.lower {n : ℕ} (hh : A282161.Hard n) (M : ℕ) : A282161.Sum.balance n M ≤ ↑(OMA.S_oeis_a282161.a n)
```

- `A282161.Sum.reduce_balance` · line 5456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.reduce_balance (h : ∀ (n : ℕ), A282161.Critical n → 2 ≤ A282161.Sum.balance n A282161.Sum.modulus) (n : ℕ) :
  0 < n → A282161.GoalAt n
```

- `A282161.Brun.translated_count` · line 5470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.translated_count {m p : ℕ} (hp : A282161.Inert p) (hm : A282161.Root m) (n N : ℕ) :
  (A282161.Brun.translated m n N p).card ≤ 4
```

- `A282161.Brun.quantitative` · line 5479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.quantitative {z B : ℕ} (hz : 2 ≤ z) (hb : B ≤ z) (s : ℕ) (h : z ^ 2048 ≤ 2 * (B + 10) ^ 4 * s) :
  z ^ 2020 ≤ s
```

- `A282161.Brun.many_avoid` · line 5494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Brun.many_avoid {z m : ℕ} (hz : 2 ≤ z) (hm : A282161.Root m) (n : ℕ) :
  ∃ S,
    z ^ 2020 ≤ S.card ∧
      ∀ i ∈ S, i < z ^ 2048 ∧ ∀ p ≤ z, A282161.Inert p → ¬m * A282161.Brun.scaleI (z ^ 2048) i ^ 4 ≡ 5 * n [MOD p]
```

- `A282161.Sum.wide` · line 5543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.wide {n t : ℕ} (hw : 10 * t ^ 4 + 5 ≤ 10 * n.sqrt) (hc : A282161.Sum.clearLine n t) (w : ℕ)
  (h₁ : 5 * w ^ 2 < 5 * n - 6 * t ^ 4) (h₂ : 5 * n - 6 * t ^ 4 < 5 * w ^ 2 + 4 * (t ^ 2) ^ 2) : False
```

- `A282161.Sum.line_kept` · line 5560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.line_kept {n t : ℕ} (hh : A282161.Hard n) (ht : Odd t) (h5 : ¬5 ∣ t) (hw : 10 * t ^ 4 + 5 ≤ 10 * n.sqrt)
  (hc : A282161.Sum.clearLine n t) (M : ℕ) :
  A282161.Sum.line t ∈ A282161.Sum.lines n M ∧ A282161.Sum.remN n (A282161.Sum.line t) + 6 * t ^ 4 = 5 * n
```

- `A282161.Sum.two_lines` · line 5601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.two_lines {n : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (M : ℕ) : 2 ≤ (A282161.Sum.screened n M 1).card
```

- `A282161.Sum.size_ok` · line 5621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.size_ok {z n : ℕ} (hz : 2 ≤ z) (hu : z ^ 16500 ≤ n) : 10 * (540 * z ^ 2048) ^ 4 ≤ n.sqrt
```

- `A282161.Sum.select_band` · line 5631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.select_band {N n : ℕ} (hN : 0 < N) (hn : 10 * (540 * N) ^ 4 ≤ n.sqrt) :
  ∃ b,
    (b = 1 ∨ b = 3) ∧
      A282161.Root (6 * b ^ 4) ∧
        ∀ i < N,
          A282161.Sum.clearLine n (b * A282161.Brun.scaleI N i) ∧
            10 * (b * A282161.Brun.scaleI N i) ^ 4 + 5 ≤ 10 * n.sqrt
```

- `A282161.Sum.abundant` · line 5653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.abundant {n z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n) (M : ℕ) :
  max 2 (z ^ 2020) ≤ (A282161.Sum.screened n M z).card
```

- `A282161.Sum.small_sign` · line 5692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.small_sign {d : ℕ} (hd : d ≠ 0) (hi : ∀ (p : ℕ), A282161.Inert p → ¬p ∣ d) : 0 ≤ A282161.Sum.chi d
```

- `A282161.Sum.cut` · line 5713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.cut (J z : ℕ) : A282161.Sum.early J z + A282161.Sum.late J z = A282161.Sum.shortSum J
```

- `A282161.Sum.early_unit` · line 5717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.early_unit {z n M : ℕ} (hz : 1 ≤ z) {v : A282161.Sum.Mark} (hv : v ∈ A282161.Sum.screened n M z) :
  1 ≤ A282161.Sum.early (A282161.Sum.oddPart (A282161.Sum.remN n v)) z
```

- `A282161.Sum.initial_units` · line 5749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.initial_units {n M z : ℕ} (hz : 1 ≤ z) : ↑(A282161.Sum.screened n M z).card ≤ A282161.Sum.initial n M z
```

- `A282161.Sum.initial_lower` · line 5753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.initial_lower {n M z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n) :
  ↑(max 2 (z ^ 2020)) ≤ A282161.Sum.initial n M z
```

- `A282161.Sum.signed_bound` · line 5757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.signed_bound {n : ℕ} (hh : A282161.Hard n) (M z : ℕ) :
  A282161.Sum.initial n M z + A282161.Sum.remainder n M z ≤ ↑(OMA.S_oeis_a282161.a n)
```

- `A282161.Sum.scale_exists` · line 5764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.scale_exists {n : ℕ} (hn : 0 < n) : ∃ z, 1 ≤ z ∧ z ^ 16500 ≤ n ∧ n < (z + 1) ^ 16500
```

- `A282161.Sum.cancellation` · line 5771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.cancellation {n z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n)
  (ha : OMA.S_oeis_a282161.a n ≤ 1) (M : ℕ) :
  A282161.Sum.remainder n M z ≤ 1 - A282161.Sum.initial n M z ∧ 1 - A282161.Sum.initial n M z ≤ 1 - ↑(max 2 (z ^ 2020))
```

- `A282161.Sum.reduce_cancellation` · line 5777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.reduce_cancellation
  (h :
    ∀ (n : ℕ),
      A282161.Critical n →
        ∀ (z : ℕ),
          1 ≤ z →
            z ^ 16500 ≤ n →
              n < (z + 1) ^ 16500 →
                1 - A282161.Sum.initial n A282161.Sum.modulus z < A282161.Sum.remainder n A282161.Sum.modulus z)
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

- `A282161.Sum.prime_cases` · line 5796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.prime_cases {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h5 : p ≠ 5) (e : ℕ) : A282161.Sum.Cases (p ^ e)
```

- `A282161.Sum.bad_extend` · line 5831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.bad_extend {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) (h : A282161.Sum.BadExp m) :
  A282161.Sum.BadExp (m * n)
```

- `A282161.Sum.single_mul` · line 5842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.single_mul {m n : ℕ} (hm : A282161.Sum.Single m) (hn : IsSquare n) : A282161.Sum.Single (m * n)
```

- `A282161.Sum.classify` · line 5847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.classify {k : ℕ} (ho : Odd k) (hk : ¬5 ∣ k) : A282161.Sum.Cases k
```

- `A282161.Sum.bad_blocked` · line 5895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.bad_blocked {k : ℕ} (hk : 0 < k) (hc : A282161.Sum.chi k = 1) (hb : A282161.Sum.BadExp k) :
  A282161.Blocked k
```

- `A282161.Sum.row_data` · line 5914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.row_data {n M : ℕ} {v : A282161.Sum.Mark} (h : A282161.Sum.kept n M v) :
  1 < A282161.Sum.oddRem n v ∧
    A282161.Sum.chi (A282161.Sum.oddRem n v) = 1 ∧
      Odd (A282161.Sum.oddRem n v) ∧
        ¬5 ∣ A282161.Sum.oddRem n v ∧
          A282161.Sum.R (A282161.Sum.oddRem n v) = 2 * A282161.Sum.shortSum (A282161.Sum.oddRem n v) ∧
            A282161.Sum.oddRem n v ∣ A282161.Sum.remN n v
```

- `A282161.Sum.unblocked` · line 5928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.unblocked {n M : ℕ} {v : A282161.Sum.Mark} (h : A282161.Sum.kept n M v)
  (hb : ¬A282161.Blocked (A282161.Sum.oddRem n v)) : 1 ≤ A282161.Sum.shortSum (A282161.Sum.oddRem n v)
```

- `A282161.Sum.viable_bound` · line 5940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.viable_bound {n : ℕ} (hh : A282161.Hard n) (M z : ℕ) :
  (A282161.Sum.viable n M z).card ≤ OMA.S_oeis_a282161.a n
```

- `A282161.Sum.unique_shape` · line 5950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.unique_shape {n M : ℕ} (hh : A282161.Hard n) (ha : OMA.S_oeis_a282161.a n ≤ 1) {v : A282161.Sum.Mark}
  (h : A282161.Sum.kept n M v) (hb : ¬A282161.Blocked (A282161.Sum.oddRem n v)) :
  A282161.Sum.Single (A282161.Sum.oddRem n v)
```

- `A282161.Sum.profile` · line 5959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.profile {n z : ℕ} (hn : 8388608 ≤ n) (hh : A282161.Hard n) (hz : 1 ≤ z) (hu : z ^ 16500 ≤ n)
  (ha : OMA.S_oeis_a282161.a n ≤ 1) (M : ℕ) :
  max 2 (z ^ 2020) ≤ (A282161.Sum.screened n M z).card ∧
    (A282161.Sum.viable n M z).card ≤ 1 ∧
      ∀ v ∈ A282161.Sum.screened n M z,
        v ∈ A282161.Sum.viable n M z ∧ A282161.Sum.Single (A282161.Sum.oddRem n v) ∨
          ∃ g q p r,
            A282161.Sum.oddRem n v = g ^ 2 * q ∧
              Squarefree q ∧ A282161.Inert p ∧ A282161.Inert r ∧ p ≠ r ∧ p * r ∣ q ∧ z < p ∧ z < r
```

- `A282161.Sum.code_first` · line 5984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.code_first {n M : ℕ} {v : A282161.Sum.Mark} (hv : A282161.Sum.kept n M v)
  (hb : ¬A282161.Blocked (A282161.Sum.oddRem n v)) : ∃ c ∈ A282161.codes n, c.1 = v.1
```

- `A282161.Sum.seed_code` · line 5997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.seed_code {m p : ℕ} (hm : m ∈ A282161.seeds) (hp : 0 < p) (hh : A282161.Hard (p ^ 4 * m)) :
  ∃ c ∈ A282161.codes (p ^ 4 * m), p ∣ c.1
```

- `A282161.Sum.extra_blocked` · line 6009 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.extra_blocked {m p M : ℕ} (hm : m ∈ A282161.seeds) (hp : 0 < p) (hh : A282161.Hard (p ^ 4 * m))
  (ha : OMA.S_oeis_a282161.a (p ^ 4 * m) ≤ 1) {v : A282161.Sum.Mark} (hv : A282161.Sum.kept (p ^ 4 * m) M v)
  (ht : ¬p ∣ v.1) : A282161.Blocked (A282161.Sum.oddRem (p ^ 4 * m) v)
```

- `A282161.Sum.two_viable` · line 6024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.two_viable {n M : ℕ} (hh : A282161.Hard n) (h : A282161.Sum.enough n M) : 1 < OMA.S_oeis_a282161.a n
```

- `A282161.Sum.reduce_arithmetic` · line 6040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Sum.reduce_arithmetic
  (hfree : ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M)
  (hseed :
    ∀ m ∈ A282161.seeds,
      A282161.Hard m →
        ∀ (p : ℕ),
          A282161.Inert p →
            8388608 ≤ p ^ 4 * m →
              A282161.Hard (p ^ 4 * m) →
                ∃ M v,
                  A282161.Sum.kept (p ^ 4 * m) M v ∧ ¬p ∣ v.1 ∧ ¬A282161.Blocked (A282161.Sum.oddRem (p ^ 4 * m) v))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

- `A282161.Pack.sound` · line 6070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.sound {m p r : ℕ} (hm : m ∈ A282161.seeds) (hp : A282161.Inert p) (hh : A282161.Hard (p ^ 4 * m))
  (h : A282161.Pack.ok m p r = true) : 1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.Pack.batch_ok` · line 6094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.batch_ok {m r p N : ℕ} (hb : A282161.Pack.batch m N r = true) (hp : 11 ≤ p) (hu : p < N + 11) :
  ∃ c, A282161.Pack.ok m p c = true
```

- `A282161.Pack.cert23` · line 6110 · verified · axioms `propext`

```lean
A282161.Pack.cert23 : A282161.Pack.batch 23 1014 A282161.Pack.data23 = true
```

- `A282161.Pack.cert28` · line 6114 · verified · axioms `propext`

```lean
A282161.Pack.cert28 : A282161.Pack.batch 28 1014 A282161.Pack.data28 = true
```

- `A282161.Pack.cert79` · line 6118 · verified · axioms `propext`

```lean
A282161.Pack.cert79 : A282161.Pack.batch 79 1014 A282161.Pack.data79 = true
```

- `A282161.Pack.cert119` · line 6122 · verified · axioms `propext`

```lean
A282161.Pack.cert119 : A282161.Pack.batch 119 1014 A282161.Pack.data119 = true
```

- `A282161.Pack.cert191` · line 6126 · verified · axioms `propext`

```lean
A282161.Pack.cert191 : A282161.Pack.batch 191 1014 A282161.Pack.data191 = true
```

- `A282161.Pack.cert223` · line 6130 · verified · axioms `propext`

```lean
A282161.Pack.cert223 : A282161.Pack.batch 223 1014 A282161.Pack.data223 = true
```

- `A282161.Pack.cert263` · line 6134 · verified · axioms `propext`

```lean
A282161.Pack.cert263 : A282161.Pack.batch 263 1014 A282161.Pack.data263 = true
```

- `A282161.Pack.cert463` · line 6138 · verified · axioms `propext`

```lean
A282161.Pack.cert463 : A282161.Pack.batch 463 1014 A282161.Pack.data463 = true
```

- `A282161.Pack.cert703` · line 6142 · verified · axioms `propext`

```lean
A282161.Pack.cert703 : A282161.Pack.batch 703 1014 A282161.Pack.data703 = true
```

- `A282161.Pack.cert860` · line 6146 · verified · axioms `propext`

```lean
A282161.Pack.cert860 : A282161.Pack.batch 860 1014 A282161.Pack.data860 = true
```

- `A282161.Pack.cert1052` · line 6150 · verified · axioms `propext`

```lean
A282161.Pack.cert1052 : A282161.Pack.batch 1052 1014 A282161.Pack.data1052 = true
```

- `A282161.Pack.bounded` · line 6151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.bounded {m p : ℕ} (hm : m ∈ A282161.seeds) (h₀ : A282161.Hard m) (hp : A282161.Inert p) (hu : p ≤ 1024)
  (hh : A282161.Hard (p ^ 4 * m)) : 1 < OMA.S_oeis_a282161.a (p ^ 4 * m)
```

- `A282161.Pack.remaining` · line 6172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Pack.remaining (hfree : ∀ n ≥ 8388608, A282161.Hard n → A282161.FourthFree n → ∃ M, A282161.Sum.enough n M)
  (hseed :
    ∀ m ∈ A282161.seeds,
      A282161.Hard m →
        ∀ (p : ℕ), A282161.Inert p → 1024 < p → A282161.Hard (p ^ 4 * m) → 1 < OMA.S_oeis_a282161.a (p ^ 4 * m))
  (n : ℕ) : 0 < n → A282161.GoalAt n
```

### [`2026-12-15-03-scale.lean`](lean/2026-12-15-03-scale.lean)

**verified.**

- `A282161.finite_reps` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_reps (n : ℕ) : (reps n).Finite
```

- `A282161.square8` · line 52 · verified · axioms `propext`

```lean
A282161.square8 (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4
```

- `A282161.even_of_eight` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_eight {x y z w : ℕ} (e : 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.even_of_four` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_four {y z w : ℕ} (e : 4 ∣ y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.cancel_sq16` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.cancel_sq16 {b : ℤ} (hb : IsSquare (16 * b)) : IsSquare b
```

- `A282161.scale_mem` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16 * n)
```

- `A282161.scale_surj` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16 * n)) : ∃ u ∈ reps n, scale u = v
```

- `A282161.count_scale` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_scale (n : ℕ) : a (16 * n) = a n
```

### [`2026-12-15-03-sf.lean`](lean/unverified/2026-12-15-03-sf.lean)

**unverified — fails.**

First error

> Application type mismatch: The argument
>   rfl
> has type
>   ?m.164 = ?m.164
> but is expected to have type
>   True
> in the application
>   And.intro rfl

- `finite_reps` · line 43 · unverified · axioms unavailable

```lean
lemma finite_reps (n : ℕ) : (reps n).Finite
```

- `square8` · line 52 · unverified · axioms unavailable

```lean
lemma square8 (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4
```

- `even_of_eight` · line 57 · unverified · axioms unavailable

```lean
lemma even_of_eight {x y z w : ℕ} (e : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `even_of_four` · line 66 · unverified · axioms unavailable

```lean
lemma even_of_four {y z w : ℕ} (e : 4 ∣ y^2+z^2+w^2) :
    2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `cancel_sq16` · line 74 · unverified · axioms unavailable

```lean
lemma cancel_sq16 {b : ℤ} (hb : IsSquare (16*b)) : IsSquare b
```

- `scale_mem` · line 84 · unverified · axioms unavailable

```lean
lemma scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16*n)
```

- `scale_surj` · line 93 · unverified · axioms unavailable

```lean
lemma scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16*n)) :
    ∃ u ∈ reps n, scale u = v
```

- `count_scale` · line 112 · unverified · axioms unavailable

```lean
theorem count_scale (n : ℕ) : a (16*n) = a n
```

- `no_three` · line 121 · unverified · axioms unavailable

```lean
lemma no_three {r s u n : ℕ} (h : Hard n) (e : r^2+s^2+u^2=n) : False
```

- `first_pos` · line 134 · unverified · axioms unavailable

```lean
lemma first_pos {n x y z w : ℕ} (h : Hard n) (p : P n x y z w) : 0 < x
```

- `pair_iff` · line 142 · unverified · axioms unavailable

```lean
lemma pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) :
    Pair t d ↔ IsSquare ((12*(t:ℤ)^2)^2 + (5*d)^2)
```

- `norm_iff` · line 171 · unverified · axioms unavailable

```lean
lemma norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d=(y:ℤ)-2*z) (hu : u=2*y+z) :
    shift t d + (u^2 + 5*w^2) = 5*n ↔ (t*t)^2+y^2+z^2+w^2=n
```

- `encode_mem` · line 179 · unverified · axioms unavailable

```lean
lemma encode_mem {n : ℕ} (hn : Hard n) {v : Quad} (hv : v ∈ reps n) :
    encode v ∈ codes n
```

- `encode_inj` · line 194 · unverified · axioms unavailable

```lean
lemma encode_inj {n : ℕ} {v v' : Quad} (hv : v ∈ reps n) (hv' : v' ∈ reps n)
    (he : encode v = encode v') : v = v'
```

- `encode_surj` · line 207 · unverified · axioms unavailable

```lean
lemma encode_surj {n : ℕ} {c : Code} (hc : c ∈ codes n) :
    ∃ v ∈ reps n, encode v = c
```

- `count_codes` · line 226 · unverified · axioms unavailable

```lean
theorem count_codes {n : ℕ} (hn : Hard n) : a n = (codes n).ncard
```

### [`2026-12-15-03-sfc.lean`](lean/2026-12-15-03-sfc.lean)

**verified.**

- `A282161.finite_reps` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.finite_reps (n : ℕ) : (reps n).Finite
```

- `A282161.square8` · line 52 · verified · axioms `propext`

```lean
A282161.square8 (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4
```

- `A282161.even_of_eight` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_eight {x y z w : ℕ} (e : 8 ∣ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.even_of_four` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.even_of_four {y z w : ℕ} (e : 4 ∣ y ^ 2 + z ^ 2 + w ^ 2) : 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w
```

- `A282161.cancel_sq16` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.cancel_sq16 {b : ℤ} (hb : IsSquare (16 * b)) : IsSquare b
```

- `A282161.scale_mem` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_mem {n : ℕ} {v : Quad} (hv : v ∈ reps n) : scale v ∈ reps (16 * n)
```

- `A282161.scale_surj` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.scale_surj {n : ℕ} {v : Quad} (hv : v ∈ reps (16 * n)) : ∃ u ∈ reps n, scale u = v
```

- `A282161.count_scale` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_scale (n : ℕ) : a (16 * n) = a n
```

- `A282161.no_three` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.no_three {r s u n : ℕ} (h : Hard n) (e : r ^ 2 + s ^ 2 + u ^ 2 = n) : False
```

- `A282161.first_pos` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.first_pos {n x y z w : ℕ} (h : Hard n) (p : P n x y z w) : 0 < x
```

- `A282161.pair_iff` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.pair_iff {t : ℕ} (ht : 0 < t) (d : ℤ) : Pair t d ↔ IsSquare ((12 * ↑t ^ 2) ^ 2 + (5 * d) ^ 2)
```

- `A282161.norm_iff` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.norm_iff {n t y z w u : ℕ} {d : ℤ} (hd : d = ↑y - 2 * ↑z) (hu : u = 2 * y + z) :
  shift t d + (u ^ 2 + 5 * w ^ 2) = 5 * n ↔ (t * t) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n
```

- `A282161.encode_mem` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_mem {n : ℕ} (hn : Hard n) {v : Quad} (hv : v ∈ reps n) : encode v ∈ codes n
```

- `A282161.encode_inj` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_inj {n : ℕ} {v v' : Quad} (hv : v ∈ reps n) (hv' : v' ∈ reps n) (he : encode v = encode v') : v = v'
```

- `A282161.encode_surj` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.encode_surj {n : ℕ} {c : Code} (hc : c ∈ codes n) : ∃ v ∈ reps n, encode v = c
```

- `A282161.count_codes` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.count_codes {n : ℕ} (hn : Hard n) : a n = (codes n).ncard
```

- `A282161.Obstruction.inert` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.inert {p : ℕ} (h : p % 20 = 11) : ¬IsSquare (-5)
```

- `A282161.Obstruction.inert_dvd` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.inert_dvd {p u w : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (e : p ∣ u ^ 2 + 5 * w ^ 2) :
  p ^ 2 ∣ u ^ 2 + 5 * w ^ 2
```

- `A282161.Obstruction.omit_shift` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.omit_shift {p s k : ℕ} (hp : Nat.Prime p) (h : p % 20 = 11) (hk : k ≡ s + p [MOD p ^ 2]) (u w : ℕ) :
  s + (u ^ 2 + 5 * w ^ 2) ≠ k
```

- `A282161.Obstruction.avoid` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.avoid (S : Finset ℕ) (r : ℕ) :
  ∃ m a, 0 < m ∧ ∀ (k : ℕ), k ≡ a [MOD m] → k ≡ 5 * r [MOD 160] ∧ ∀ s ∈ S, ∀ (u w : ℕ), s + (u ^ 2 + 5 * w ^ 2) ≠ k
```

- `A282161.Obstruction.large_gap` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.large_gap (B N r : ℕ) :
  ∃ n > N, n ≡ r [MOD 32] ∧ ∀ s ≤ B, ∀ (u w : ℕ), s + (u ^ 2 + 5 * w ^ 2) ≠ 5 * n
```

- `A282161.Obstruction.shift_bound` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.shift_bound {t B : ℕ} {d : ℤ} (h : Pair t d) (ht : t * t ≤ B) :
  shift t d ≤ 5 * B ^ 2 + (144 * B ^ 2) ^ 2
```

- `A282161.Obstruction.no_bounded_first` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282161.Obstruction.no_bounded_first (B N r : ℕ) (hr : Hard r) :
  ∃ n > N, n ≡ r [MOD 32] ∧ ∀ (x y z w : ℕ), P n x y z w → B < x
```

### [`2026-12-15-03-three.lean`](lean/2026-12-15-03-three.lean)

**verified.**

- `ThreeSquares.round_ex` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_ex (f a : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a
```

- `ThreeSquares.red` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.red (n : ℕ) (a b c d e f : ℤ) :
  0 < a →
    0 < a * b - f ^ 2 →
      a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
        (a + (a * b - f ^ 2)).toNat ≤ n → ThreeSquares.P a b c d e f
```

- `ThreeSquares.of_sqrt` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1) (h : t ^ 2 + δ = (δ * m - 1) * s) :
  ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = m
```

- `ThreeSquares.sqrt_of_jac` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sqrt_of_jac (δ p : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑δ) p = 1) : ∃ t s, t ^ 2 + ↑δ = ↑p * s
```

- `ThreeSquares.jacE` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) : jacobiSym (-↑δ) p = 1
```

- `ThreeSquares.jacO` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1) (h4 : p % 4 = 1 ∨ δ % 4 = 3 ∧ p % 4 = 3) :
  jacobiSym (-↑δ) p = 1
```

- `ThreeSquares.cop4` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.cop4 (r : ℕ) (h : r % 2 = 1) : r.Coprime 4
```

- `ThreeSquares.caseE` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = ↑m
```

- `ThreeSquares.caseO` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
  (h4 : r % 4 = 1 ∨ c = 3 ∧ r % 4 = 3) : ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = ↑m
```

- `ThreeSquares.three_squares` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.three_squares (m : ℕ) : (¬∃ s t, m = 4 ^ s * (8 * t + 7)) → ∃ u v w, u ^ 2 + v ^ 2 + w ^ 2 = m
```

## Beaten and unfiled work

- [`oeis-a282161.lean`](unfiled/oeis-a282161.lean) · unfiled · Proof attempt for oeis-a282161 · `type_of% @OMA.S_oeis_a282161.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
- [`e69de29bb2d1-oeis-a282161.lean`](unfiled/e69de29bb2d1-oeis-a282161.lean) · unfiled · Empty proof file for oeis-a282161 · **rejected · empty file** · axioms unavailable · Unknown (no submission recorded)
