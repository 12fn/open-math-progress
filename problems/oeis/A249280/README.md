# oeis-a249280

A249280: Repeatedly apply 'Reverse and add' to n. a(n) gives the number of steps needed to reach a sum containing each digit from 0 to 9 at

[Left to Solve](https://lefttosolve.com/p/oeis-a249280) · [OEIS A249280](https://oeis.org/A249280)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:17:36Z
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

- Date in UTC · 2026-12-09T06:45:46Z
- Time spent · 146 min
- Outcome · released (gap)

**Approach.** Analyze decimal carry columns and mirrored digit sums; reduce to seeds omitting 2 or 3 and to multiples of eleven; prove lower and upper width growth; simulate leading and trailing blocks; test finite survivor languages, periodic families, backward predecessors, and finite digit widths; prove the complete powers-of-ten family by separated decimal copies.

**Where it broke.** No horizon c is proved to work for every positive seed. ReverseAddBoundary.uniform_of_boundary_tests requires some r,T,S with every canonical r-digit boundary state failing avoids r T and every positive seed below 10^r hitting by S. Neither a global boundary certificate nor another general hitting argument is established. For r=10 the boundary condition is false for every T: an eight-state avoiding cycle exists. Its failure to extend one column inward for five steps shows why this abstract cycle does not refute the original theorem. Finite-width enumerations and the powers-of-ten family do not cover arbitrary positive decimal words.

**Salvage.** `ReverseAddInvestigation.ofDigits_eq_zero_iff`, `ReverseAddInvestigation.reverse_positive`, `ReverseAddInvestigation.revAdd_gt`, `ReverseAddInvestigation.iterate_lower_bound`, `ReverseAddInvestigation.orbit_strictMono`, `ReverseAddInvestigation.target_iff_uniform`, `ReverseAddCarry.carry_le_one`, `ReverseAddCarry.digit_lt_ten`, `ReverseAddCarry.column_equation`, `ReverseAddCarry.carry_cases`, `ReverseAddCarry.mirrored_columns`, `ReverseAddCarry.equal_carry_of_non_nine`, `ReverseAddCarry.zero_digit_cases`, `ReverseAddPairs.mirrorValue_outer`, `ReverseAddPairs.pair_choice`, `ReverseAddPairs.exists_missing_word`, `ReverseAddPairs.exists_missing_seed`, `ReverseAddPairs.iterate_eq_of_first_eq`, `ReverseAddPairs.uniform_iff_missing_two_or_three`, `ReverseAddGrowth.reverse_word_mod`, `ReverseAddGrowth.reverse_word_lower`, `ReverseAddGrowth.length_eq_of_bounds`, `ReverseAddGrowth.endpoint_doubles`, `ReverseAddGrowth.iterates_mono`, `ReverseAddGrowth.growth_within_five`, `ReverseAddGrowth.growth_blocks`, `ReverseAddEleven.mirrorValue_outer`, `ReverseAddEleven.mirror_even`, `ReverseAddEleven.step_length_le`, `ReverseAddEleven.even_length_within_five`, `ReverseAddEleven.multiple_eleven_within_six`, `ReverseAddEleven.uniform_iff_multiples_of_eleven`, `ReverseAddEleven.six_steps_sharp`, `ReverseAddEleven.five_steps_sharp`, `ReverseAddCarryEval.normalize_value`, `ReverseAddCarryEval.normalize_digits`, `ReverseAddCarryEval.normalize_mirrored_value`, `ReverseAddCertificates.first_hit_71_1909530004030`, `ReverseAddCertificates.first_hit_68_19194993409160`, `ReverseAddCertificates.first_hit_75_10205893945`, `ReverseAddCertificates.first_hit_67_191889680400170`, `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140`, `ReverseAddBoundary.padded_of_word`, `ReverseAddBoundary.low_word`, `ReverseAddBoundary.high_word`, `ReverseAddBoundary.reverse_low_high`, `ReverseAddBoundary.boundary_step`, `ReverseAddBoundary.boundary_digits_hit`, `ReverseAddBoundary.boundary_simulation`, `ReverseAddBoundary.hits_implies_pandigital`, `ReverseAddBoundary.avoidance_projects`, `ReverseAddBoundary.hitting_of_boundary_test`, `ReverseAddBoundary.ends_bounds`, `ReverseAddBoundary.uniform_of_boundary_tests`, `ReverseAddCertificates.uniform_bound_ge_76`, `ReverseAddBoundary.cycle_certificate`, `ReverseAddBoundary.cycle_avoids`, `ReverseAddBoundary.no_boundary_test_ten`, `ReverseAddEleven.word_eleven_iff`, `ReverseAddEleven.reverse_preserves_eleven`, `ReverseAddEleven.step_preserves_eleven`, `ReverseAddEleven.iterate_preserves_eleven`, `ReverseAddEleven.all_after_six_divisible_eleven`, `ReverseAddWidth.credit_le`, `ReverseAddWidth.potential_check`, `ReverseAddWidth.fixedReverse_one`, `ReverseAddWidth.step_potential`, `ReverseAddWidth.iterate_potential`, `ReverseAddWidth.width_upper_bound`, `ReverseAddWidth.width_lower_bound`, `ReverseAddCopies.digits_copy`, `ReverseAddCopies.rev_copy`, `ReverseAddCopies.revAdd_copy`, `ReverseAddCopies.iterate_mono`, `ReverseAddCopies.iterate_copy`, `ReverseAddCopies.pandigital_copy`, `ReverseAddCopies.power_step`, `ReverseAddCopies.one_at_thirty_eight`, `ReverseAddCopies.large_power_hit`, `ReverseAddCopies.small_power_certificate`, `ReverseAddCopies.powers_of_ten_hit_before_54`, `ReverseAddCertificates.first_hit_65_1514996950730000`, `ReverseAddCertificates.first_hit_53_10`, `ReverseAddBoundary.cycle_cannot_extend_one_column`

**Closeness (self-estimate).** Structural reductions and an infinite-family result are complete, but no global c and no family with unbounded hitting times are proved. Every possible strict uniform bound must be at least 76.

**Recorded Lean result.** No elaboration error remains in salvage.lean. OMA.solution still lacks a proof of ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n). The first conjunct would follow from this uniform bound.

**Dead-end summary.**

DEAD END: No uniform pandigital hitting bound is established.

Write f(n)=n+R(n), where R reverses decimal digits, and let P(n) mean that all ten digits occur. The missing statement is ∃c ∀n≥1 ∃k<c P(f^k(n)). No actual counterexample or unbounded-delay family is proved.

The checked salvage gives:

- Strictly increasing positive orbits and an exact reduction to seeds omitting digit 2 or digit 3.
- For decimal width L, L(n)+⌊k/5⌋ ≤ L(f^k(n)) ≤ L(n)+⌊(k+3)/2⌋.
- Divisibility by eleven for every iterate with index at least six, and an equivalence between existence of a uniform bound for all seeds and for positive multiples of eleven.
- An exact two-carry simulation of leading and trailing r-digit blocks, and a sufficient finite-test theorem for a global bound.
- An eight-state avoiding cycle for r=10, proving that the sufficient boundary test fails for every horizon at this width. The cycle cannot be extended to eleven-digit blocks even for five steps; its carries are not an actual counterexample.
- A complete infinite-family theorem: every 10^s reaches P before step 54. For s≥17, the 39th iterate is pandigital. Separated decimal copies commute with f while their blocks remain disjoint, reducing this to the checked 38th iterate of 1.
- Exact first-hit certificates, including 75 at 10205893945; hence any strict uniform bound c satisfies c≥76.

The exhaustive mirrored-sum computations at widths 13,14,15,16 have maxima 71,68,67,65. The sixteen-digit computation covers 16,089,691,302 signatures. These are external finite computations; the corresponding maximizing seeds have separate kernel-checked certificates. Periodic-interior searches and searches for repeating growing-word families found no unbounded-delay construction. Backward searches into the 75-step trajectory exclude longer prefixes merging at several specified iterates, without covering all trajectories.

The decisive gap is global coverage. Neither arbitrary digit width nor all admissible boundary states have been reduced to a checked finite hitting certificate. The structural growth and divisibility facts do not imply digit coverage. The powers-of-ten proof applies only to that separated-copy family. The abstract cycle demonstrates that a boundary overapproximation can survive forever without representing a decimal orbit.

An attempted rule excluding three consecutive width increases was rejected by 99,198,1089,10890 and removed. The valid width bound instead uses the checked endpoint potential. No conclusion depends on the rejected rule.

The proof file salvage.lean is self-contained. Reused separated-copy and trajectory-certificate lemmas carry their source links. The theorem statement and binders of the original target are unchanged.

All 84 public salvage lemmas compile, and their axiom sets are contained in {propext, Classical.choice, Quot.sound}. No proof of the original uniform bound is claimed.

Unformalized lead: A final external single-digit search uses the closed image graph of three-digit leading and trailing blocks. It gives candidate universal occurrence bounds 26,4,26,17,18 for digits 0,1,3,4,5, respectively; the two-digit and one-digit seeds were separately checked. The corresponding image graphs have 5640,3784,5876,5876,5876 states and are acyclic. Digits 2,6,7,8,9 retain abstract avoiding cycles at this boundary width. These bounds are not Lean theorems here, and separate digit occurrences do not imply simultaneous pandigitality.

**Logged details.**

- 2026-12-09T06:45:46Z · released · 146m

**Lean files.** [`2026-12-09-02-Basic.lean`](lean/2026-12-09-02-Basic.lean), [`2026-12-09-02-BitBoundary.lean`](lean/unverified/2026-12-09-02-BitBoundary.lean), [`2026-12-09-02-Boundary.lean`](lean/2026-12-09-02-Boundary.lean), [`2026-12-09-02-Carry.lean`](lean/2026-12-09-02-Carry.lean), [`2026-12-09-02-CarryEval.lean`](lean/2026-12-09-02-CarryEval.lean), [`2026-12-09-02-Certificates.lean`](lean/2026-12-09-02-Certificates.lean), [`2026-12-09-02-Check.lean`](lean/unverified/2026-12-09-02-Check.lean), [`2026-12-09-02-Copies.lean`](lean/2026-12-09-02-Copies.lean), [`2026-12-09-02-Cycle.lean`](lean/2026-12-09-02-Cycle.lean), [`2026-12-09-02-CycleExtension.lean`](lean/2026-12-09-02-CycleExtension.lean), [`2026-12-09-02-Eleven.lean`](lean/2026-12-09-02-Eleven.lean), [`2026-12-09-02-ElevenProbe.lean`](lean/2026-12-09-02-ElevenProbe.lean), [`2026-12-09-02-FinalSalvage.lean`](lean/2026-12-09-02-FinalSalvage.lean), [`2026-12-09-02-Growth.lean`](lean/2026-12-09-02-Growth.lean), [`2026-12-09-02-LowerBound.lean`](lean/2026-12-09-02-LowerBound.lean), [`2026-12-09-02-PairReduction.lean`](lean/2026-12-09-02-PairReduction.lean), [`2026-12-09-02-PersistentEleven.lean`](lean/2026-12-09-02-PersistentEleven.lean), [`2026-12-09-02-Structural.lean`](lean/2026-12-09-02-Structural.lean), [`2026-12-09-02-Width.lean`](lean/unverified/2026-12-09-02-Width.lean), [`2026-12-09-02-WidthFull.lean`](lean/2026-12-09-02-WidthFull.lean), [`2026-12-09-02-WidthLower.lean`](lean/2026-12-09-02-WidthLower.lean), [`2026-12-09-02-Salvage.lean`](lean/2026-12-09-02-Salvage.lean)

## Lemma index

### [`2026-12-09-02-Basic.lean`](lean/2026-12-09-02-Basic.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

### [`2026-12-09-02-BitBoundary.lean`](lean/unverified/2026-12-09-02-BitBoundary.lean)

**unverified — fails.**

First error

> `simp` failed: maximum number of steps exceeded

- `power_boundary` · line 33 · unverified · axioms unavailable

```lean
theorem power_boundary (cs : Fin 39 → Bool) :
    survives (List.ofFn cs) (List.replicate 15 0, 1::List.replicate 14 0) = false
```

### [`2026-12-09-02-Boundary.lean`](lean/2026-12-09-02-Boundary.lean)

**verified.**

- `ReverseAddGrowth.reverse_word_mod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 123 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddBoundary.padded_of_word` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

### [`2026-12-09-02-Carry.lean`](lean/2026-12-09-02-Carry.lean)

**verified.**

- `ReverseAddCarry.carry_le_one` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 16 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 20 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

### [`2026-12-09-02-CarryEval.lean`](lean/2026-12-09-02-CarryEval.lean)

**verified.**

- `ReverseAddCarryEval.normalize_value` · line 8 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 17 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

### [`2026-12-09-02-Certificates.lean`](lean/2026-12-09-02-Certificates.lean)

**verified.**

- `ReverseAddCertificates.verify_delay` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

### [`2026-12-09-02-Check.lean`](lean/unverified/2026-12-09-02-Check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.add_div_eq_of_add_mod_ge`

No named theorems or lemmas found.

### [`2026-12-09-02-Copies.lean`](lean/2026-12-09-02-Copies.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

- `ReverseAddWidth.credit_le` · line 873 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddWidth.credit_le (e : ℕ) : ReverseAddWidth.credit e ≤ 3
```

- `ReverseAddWidth.potential_check` · line 876 · verified · axioms none

```lean
ReverseAddWidth.potential_check (e : Fin 19) (c : Fin 2) :
  0 < ↑e →
    (2 * if ↑e + ↑c < 10 then 0 else 1) +
        ReverseAddWidth.credit (↑e % 10 + if ↑e + ↑c < 10 then ↑e + ↑c else (↑e + ↑c) / 10) ≤
      1 + ReverseAddWidth.credit ↑e
```

- `ReverseAddWidth.fixedReverse_one` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.fixedReverse_one (a : ℕ) (ha : a < 10) : ReverseAddBoundary.fixedReverse 1 a = a
```

- `ReverseAddWidth.step_potential` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.step_potential (n : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + 1
```

- `ReverseAddWidth.iterate_potential` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.iterate_potential (n k : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd^[k] n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd^[k] n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + k
```

- `ReverseAddWidth.width_upper_bound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_upper_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length + (k + 3) / 2
```

- `ReverseAddWidth.width_lower_bound` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_lower_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 n).length + k / 5 ≤ (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddCopies.digits_copy` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.digits_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.digits 10 (n + 10 ^ s * n) = Nat.digits 10 n ++ List.replicate (s - (Nat.digits 10 n).length) 0 ++ Nat.digits 10 n
```

- `ReverseAddCopies.rev_copy` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.rev_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.ofDigits 10 (Nat.digits 10 (n + 10 ^ s * n)).reverse =
    Nat.ofDigits 10 (Nat.digits 10 n).reverse + 10 ^ s * Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddCopies.revAdd_copy` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.revAdd_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  revAdd (n + 10 ^ s * n) = revAdd n + 10 ^ s * revAdd n
```

- `ReverseAddCopies.iterate_mono` · line 998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_mono (n i j : ℕ) (h : i ≤ j) : revAdd^[i] n ≤ revAdd^[j] n
```

- `ReverseAddCopies.iterate_copy` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_copy (n s t k : ℕ) (hn : 0 < n) (hk : k ≤ t) (hs : (Nat.digits 10 (revAdd^[t] n)).length ≤ s) :
  revAdd^[k] (n + 10 ^ s * n) = revAdd^[k] n + 10 ^ s * revAdd^[k] n
```

- `ReverseAddCopies.pandigital_copy` · line 1016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.pandigital_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) (h : IsPandigital n) :
  IsPandigital (n + 10 ^ s * n)
```

- `ReverseAddCopies.power_step` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.power_step (s : ℕ) : revAdd (10 ^ s) = 1 + 10 ^ s
```

- `ReverseAddCopies.one_at_thirty_eight` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.one_at_thirty_eight : IsPandigital (revAdd^[38] 1) ∧ (Nat.digits 10 (revAdd^[38] 1)).length ≤ 17
```

- `ReverseAddCopies.large_power_hit` · line 1037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.large_power_hit (s : ℕ) (hs : 17 ≤ s) : IsPandigital (revAdd^[39] (10 ^ s))
```

- `ReverseAddCopies.small_power_certificate` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.small_power_certificate (s : Fin 17) :
  ReverseAddCopies.smallPowerHit s < 54 ∧ IsPandigital (revAdd^[ReverseAddCopies.smallPowerHit s] (10 ^ ↑s))
```

- `ReverseAddCopies.powers_of_ten_hit_before_54` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.powers_of_ten_hit_before_54 (s : ℕ) : ∃ k < 54, IsPandigital (revAdd^[k] (10 ^ s))
```

### [`2026-12-09-02-Cycle.lean`](lean/2026-12-09-02-Cycle.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

### [`2026-12-09-02-CycleExtension.lean`](lean/2026-12-09-02-CycleExtension.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

- `ReverseAddWidth.credit_le` · line 873 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddWidth.credit_le (e : ℕ) : ReverseAddWidth.credit e ≤ 3
```

- `ReverseAddWidth.potential_check` · line 876 · verified · axioms none

```lean
ReverseAddWidth.potential_check (e : Fin 19) (c : Fin 2) :
  0 < ↑e →
    (2 * if ↑e + ↑c < 10 then 0 else 1) +
        ReverseAddWidth.credit (↑e % 10 + if ↑e + ↑c < 10 then ↑e + ↑c else (↑e + ↑c) / 10) ≤
      1 + ReverseAddWidth.credit ↑e
```

- `ReverseAddWidth.fixedReverse_one` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.fixedReverse_one (a : ℕ) (ha : a < 10) : ReverseAddBoundary.fixedReverse 1 a = a
```

- `ReverseAddWidth.step_potential` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.step_potential (n : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + 1
```

- `ReverseAddWidth.iterate_potential` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.iterate_potential (n k : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd^[k] n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd^[k] n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + k
```

- `ReverseAddWidth.width_upper_bound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_upper_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length + (k + 3) / 2
```

- `ReverseAddWidth.width_lower_bound` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_lower_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 n).length + k / 5 ≤ (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddCopies.digits_copy` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.digits_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.digits 10 (n + 10 ^ s * n) = Nat.digits 10 n ++ List.replicate (s - (Nat.digits 10 n).length) 0 ++ Nat.digits 10 n
```

- `ReverseAddCopies.rev_copy` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.rev_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.ofDigits 10 (Nat.digits 10 (n + 10 ^ s * n)).reverse =
    Nat.ofDigits 10 (Nat.digits 10 n).reverse + 10 ^ s * Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddCopies.revAdd_copy` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.revAdd_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  revAdd (n + 10 ^ s * n) = revAdd n + 10 ^ s * revAdd n
```

- `ReverseAddCopies.iterate_mono` · line 998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_mono (n i j : ℕ) (h : i ≤ j) : revAdd^[i] n ≤ revAdd^[j] n
```

- `ReverseAddCopies.iterate_copy` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_copy (n s t k : ℕ) (hn : 0 < n) (hk : k ≤ t) (hs : (Nat.digits 10 (revAdd^[t] n)).length ≤ s) :
  revAdd^[k] (n + 10 ^ s * n) = revAdd^[k] n + 10 ^ s * revAdd^[k] n
```

- `ReverseAddCopies.pandigital_copy` · line 1016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.pandigital_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) (h : IsPandigital n) :
  IsPandigital (n + 10 ^ s * n)
```

- `ReverseAddCopies.power_step` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.power_step (s : ℕ) : revAdd (10 ^ s) = 1 + 10 ^ s
```

- `ReverseAddCopies.one_at_thirty_eight` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.one_at_thirty_eight : IsPandigital (revAdd^[38] 1) ∧ (Nat.digits 10 (revAdd^[38] 1)).length ≤ 17
```

- `ReverseAddCopies.large_power_hit` · line 1037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.large_power_hit (s : ℕ) (hs : 17 ≤ s) : IsPandigital (revAdd^[39] (10 ^ s))
```

- `ReverseAddCopies.small_power_certificate` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.small_power_certificate (s : Fin 17) :
  ReverseAddCopies.smallPowerHit s < 54 ∧ IsPandigital (revAdd^[ReverseAddCopies.smallPowerHit s] (10 ^ ↑s))
```

- `ReverseAddCopies.powers_of_ten_hit_before_54` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.powers_of_ten_hit_before_54 (s : ℕ) : ∃ k < 54, IsPandigital (revAdd^[k] (10 ^ s))
```

- `ReverseAddCertificates.first_hit_65_1514996950730000` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_65_1514996950730000 :
  (∀ k < 65, ¬IsPandigital (revAdd^[k] 1514996950730000)) ∧ IsPandigital (revAdd^[65] 1514996950730000)
```

- `ReverseAddCertificates.first_hit_53_10` · line 1065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_53_10 : (∀ k < 53, ¬IsPandigital (revAdd^[k] 10)) ∧ IsPandigital (revAdd^[53] 10)
```

- `ReverseAddBoundary.cycle_cannot_extend_one_column` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_cannot_extend_one_column (a b : Fin 10) :
  ReverseAddBoundary.followsCycle 5 0 (ReverseAddBoundary.extendedCycleState 0 ↑a ↑b) = false
```

### [`2026-12-09-02-Eleven.lean`](lean/2026-12-09-02-Eleven.lean)

**verified.**

- `ReverseAddEleven.mirrorValue_outer` · line 5 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

### [`2026-12-09-02-ElevenProbe.lean`](lean/2026-12-09-02-ElevenProbe.lean)

**verified.**

No named theorems or lemmas found.

### [`2026-12-09-02-FinalSalvage.lean`](lean/2026-12-09-02-FinalSalvage.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

- `ReverseAddWidth.credit_le` · line 873 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddWidth.credit_le (e : ℕ) : ReverseAddWidth.credit e ≤ 3
```

- `ReverseAddWidth.potential_check` · line 876 · verified · axioms none

```lean
ReverseAddWidth.potential_check (e : Fin 19) (c : Fin 2) :
  0 < ↑e →
    (2 * if ↑e + ↑c < 10 then 0 else 1) +
        ReverseAddWidth.credit (↑e % 10 + if ↑e + ↑c < 10 then ↑e + ↑c else (↑e + ↑c) / 10) ≤
      1 + ReverseAddWidth.credit ↑e
```

- `ReverseAddWidth.fixedReverse_one` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.fixedReverse_one (a : ℕ) (ha : a < 10) : ReverseAddBoundary.fixedReverse 1 a = a
```

- `ReverseAddWidth.step_potential` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.step_potential (n : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + 1
```

- `ReverseAddWidth.iterate_potential` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.iterate_potential (n k : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd^[k] n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd^[k] n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + k
```

- `ReverseAddWidth.width_upper_bound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_upper_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length + (k + 3) / 2
```

- `ReverseAddWidth.width_lower_bound` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_lower_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 n).length + k / 5 ≤ (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddCopies.digits_copy` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.digits_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.digits 10 (n + 10 ^ s * n) = Nat.digits 10 n ++ List.replicate (s - (Nat.digits 10 n).length) 0 ++ Nat.digits 10 n
```

- `ReverseAddCopies.rev_copy` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.rev_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.ofDigits 10 (Nat.digits 10 (n + 10 ^ s * n)).reverse =
    Nat.ofDigits 10 (Nat.digits 10 n).reverse + 10 ^ s * Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddCopies.revAdd_copy` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.revAdd_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  revAdd (n + 10 ^ s * n) = revAdd n + 10 ^ s * revAdd n
```

- `ReverseAddCopies.iterate_mono` · line 998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_mono (n i j : ℕ) (h : i ≤ j) : revAdd^[i] n ≤ revAdd^[j] n
```

- `ReverseAddCopies.iterate_copy` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_copy (n s t k : ℕ) (hn : 0 < n) (hk : k ≤ t) (hs : (Nat.digits 10 (revAdd^[t] n)).length ≤ s) :
  revAdd^[k] (n + 10 ^ s * n) = revAdd^[k] n + 10 ^ s * revAdd^[k] n
```

- `ReverseAddCopies.pandigital_copy` · line 1016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.pandigital_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) (h : IsPandigital n) :
  IsPandigital (n + 10 ^ s * n)
```

- `ReverseAddCopies.power_step` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.power_step (s : ℕ) : revAdd (10 ^ s) = 1 + 10 ^ s
```

- `ReverseAddCopies.one_at_thirty_eight` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.one_at_thirty_eight : IsPandigital (revAdd^[38] 1) ∧ (Nat.digits 10 (revAdd^[38] 1)).length ≤ 17
```

- `ReverseAddCopies.large_power_hit` · line 1037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.large_power_hit (s : ℕ) (hs : 17 ≤ s) : IsPandigital (revAdd^[39] (10 ^ s))
```

- `ReverseAddCopies.small_power_certificate` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.small_power_certificate (s : Fin 17) :
  ReverseAddCopies.smallPowerHit s < 54 ∧ IsPandigital (revAdd^[ReverseAddCopies.smallPowerHit s] (10 ^ ↑s))
```

- `ReverseAddCopies.powers_of_ten_hit_before_54` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.powers_of_ten_hit_before_54 (s : ℕ) : ∃ k < 54, IsPandigital (revAdd^[k] (10 ^ s))
```

- `ReverseAddCertificates.first_hit_65_1514996950730000` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_65_1514996950730000 :
  (∀ k < 65, ¬IsPandigital (revAdd^[k] 1514996950730000)) ∧ IsPandigital (revAdd^[65] 1514996950730000)
```

- `ReverseAddCertificates.first_hit_53_10` · line 1065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_53_10 : (∀ k < 53, ¬IsPandigital (revAdd^[k] 10)) ∧ IsPandigital (revAdd^[53] 10)
```

### [`2026-12-09-02-Growth.lean`](lean/2026-12-09-02-Growth.lean)

**verified.**

- `ReverseAddGrowth.reverse_word_mod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

### [`2026-12-09-02-LowerBound.lean`](lean/2026-12-09-02-LowerBound.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

### [`2026-12-09-02-PairReduction.lean`](lean/2026-12-09-02-PairReduction.lean)

**verified.**

- `ReverseAddPairs.mirrorValue_outer` · line 12 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 18 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 27 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

### [`2026-12-09-02-PersistentEleven.lean`](lean/2026-12-09-02-PersistentEleven.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

### [`2026-12-09-02-Structural.lean`](lean/2026-12-09-02-Structural.lean)

**verified.**

- `ReverseAddGrowth.reverse_word_mod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 123 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

### [`2026-12-09-02-Width.lean`](lean/unverified/2026-12-09-02-Width.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   s ≥ 0
>   r ≥ 0
>   q ≥ 0
>   p ≥ 0
>   o ≥ 0
>   o - 2*p - q ≥ -1
>   m ≥ 0
>   l ≥ 0
>   0 ≤ l - m ≤ 9
>   0 ≤ k ≤ 1
>   2*k + r - s ≥ 2
>   j ≥ 0
>   j - k ≥ 1
>   j ≥ 0
>   i ≥ 1
>   -1 ≤ 10*g - h + l - m ≤ 0
>   1 ≤ 10*g + l - m ≤ 18
>   10*f + l - m ≥ 0
>   e ≥ 0
>   -9 ≤ e - 10*g - l + m ≤ 0
>   10*d - e + 10*g + l - m ≥ 1
>   1 ≤ b ≤ 9
>   0 ≤ a ≤ 9
> where
>  a := ↑(ends 1 n).1
>  b := ↑(ends 1 n).2
>  d := ↑n / 10
>  e := ↑n / ↑(10 ^ (width n - 1))
>  f := ↑(revAdd n) / 10
>  g := ↑(endpoint n) / 10
>  h := ↑(revAdd n) / ↑(10 ^ (width n - 1))
>  i := ↑10 ^ (width n - 1)
>  j := ↑(width (revAdd n))
>  k := ↑(if endpoint n + c < 10 then 0 else 1)
>  l := ↑(endpoint (revAdd n))
>  m := ↑(if endpoint n + c < 10 then endpoint n + c else (endpoint n + c) / 10)
>  o := ↑(credit ↑⟨endpoint n, ⋯⟩)
>  p := ↑(if ↑⟨endpoint n, ⋯⟩ + ↑⟨c, ⋯⟩ < 10 then 0 else 1)
>  q := ↑(credit
>  

- `ofDigits_eq_zero_iff` · line 11 · unverified · axioms unavailable

```lean
lemma ofDigits_eq_zero_iff (L : List ℕ) :
    Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `reverse_positive` · line 20 · unverified · axioms unavailable

```lean
lemma reverse_positive (n : ℕ) (hn : 0 < n) :
    0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `revAdd_gt` · line 30 · unverified · axioms unavailable

```lean
lemma revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `iterate_lower_bound` · line 35 · unverified · axioms unavailable

```lean
lemma iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `orbit_strictMono` · line 44 · unverified · axioms unavailable

```lean
lemma orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono (fun k => revAdd^[k] n)
```

- `target_iff_uniform` · line 52 · unverified · axioms unavailable

```lean
lemma target_iff_uniform :
    ((∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, IsPandigital (revAdd^[k] n)) ∧
      (∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n))) ↔
      ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `carry_le_one` · line 72 · unverified · axioms unavailable

```lean
lemma carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : nextCarry s c ≤ 1
```

- `digit_lt_ten` · line 76 · unverified · axioms unavailable

```lean
lemma digit_lt_ten (s c : ℕ) : outputDigit s c < 10
```

- `column_equation` · line 80 · unverified · axioms unavailable

```lean
lemma column_equation (s c : ℕ) :
    outputDigit s c + 10 * nextCarry s c = s + c
```

- `carry_cases` · line 84 · unverified · axioms unavailable

```lean
lemma carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
    nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `mirrored_columns` · line 89 · unverified · axioms unavailable

```lean
lemma mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
    outputDigit s c = outputDigit s d ∨
    outputDigit s c + 1 = outputDigit s d ∨
    outputDigit s d + 1 = outputDigit s c ∨
    (outputDigit s c = 0 ∧ outputDigit s d = 9) ∨
    (outputDigit s c = 9 ∧ outputDigit s d = 0)
```

- `equal_carry_of_non_nine` · line 98 · unverified · axioms unavailable

```lean
lemma equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18)
    (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) : nextCarry s c = nextCarry s d
```

- `zero_digit_cases` · line 103 · unverified · axioms unavailable

```lean
lemma zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
    outputDigit s c = 0 ↔ (s = 0 ∧ c = 0) ∨ (s = 9 ∧ c = 1) ∨ (s = 10 ∧ c = 0)
```

- `mirrorValue_outer` · line 114 · unverified · axioms unavailable

```lean
lemma mirrorValue_outer (a b : ℕ) (L : List ℕ) :
    mirrorValue (a :: (L ++ [b])) = a + b + 10 * mirrorValue L + 10^(L.length+1) * (a+b)
```

- `pair_choice` · line 120 · unverified · axioms unavailable

```lean
lemma pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
    ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a+b=s ∧ (0<s → 0<b)
```

- `exists_missing_word` · line 129 · unverified · axioms unavailable

```lean
lemma exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    ∃ d W, (d = 2 ∨ d = 3) ∧ W.length = L.length ∧
      (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧ mirrorValue W = mirrorValue L ∧
      (∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0)
```

- `exists_missing_seed` · line 161 · unverified · axioms unavailable

```lean
lemma exists_missing_seed (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
      revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `iterate_eq_of_first_eq` · line 187 · unverified · axioms unavailable

```lean
lemma iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n)
    {k : ℕ} (hk : 0 < k) : revAdd^[k] m = revAdd^[k] n
```

- `uniform_iff_missing_two_or_three` · line 192 · unverified · axioms unavailable

```lean
lemma uniform_iff_missing_two_or_three (c : ℕ) :
    (∀ n : ℕ, 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    (∀ n : ℕ, 0 < n → (2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n) →
      ∃ k < c, IsPandigital (revAdd^[k] n))
```

- `reverse_word_mod` · line 216 · unverified · axioms unavailable

```lean
lemma reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10^(L.length-1)
```

- `reverse_word_lower` · line 231 · unverified · axioms unavailable

```lean
lemma reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    (Nat.ofDigits 10 L % 10) * 10^(L.length-1) ≤ Nat.ofDigits 10 L.reverse
```

- `length_eq_of_bounds` · line 243 · unverified · axioms unavailable

```lean
lemma length_eq_of_bounds (K n : ℕ) (lo : 10^K ≤ n) (hi : n < 10^(K+1)) :
    (Nat.digits 10 n).length = K+1
```

- `endpoint_doubles` · line 251 · unverified · axioms unavailable

```lean
lemma endpoint_doubles (K n : ℕ) (lo : 10^K ≤ n) (hi : revAdd n < 10^(K+1)) :
    2 * endpointSum K n ≤ endpointSum K (revAdd n)
```

- `iterates_mono` · line 276 · unverified · axioms unavailable

```lean
lemma iterates_mono (n : ℕ) : Monotone (fun k => revAdd^[k] n)
```

- `growth_within_five` · line 282 · unverified · axioms unavailable

```lean
lemma growth_within_five (K n : ℕ) (lo : 10^K ≤ n) :
    10^(K+1) ≤ revAdd^[5] n
```

- `growth_blocks` · line 316 · unverified · axioms unavailable

```lean
lemma growth_blocks (K n t : ℕ) (lo : 10^K ≤ n) :
    10^(K+t) ≤ revAdd^[5*t] n
```

- `mirrorValue_outer` · line 330 · unverified · axioms unavailable

```lean
lemma mirrorValue_outer (a b : ℕ) (L : List ℕ) :
    mirrorValue (a :: (L ++ [b])) = (a+b)*(1+10^(L.length+1)) + 10*mirrorValue L
```

- `mirror_even` · line 335 · unverified · axioms unavailable

```lean
lemma mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ mirrorValue L
```

- `step_length_le` · line 359 · unverified · axioms unavailable

```lean
lemma step_length_le (n : ℕ) :
    (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `even_length_within_five` · line 370 · unverified · axioms unavailable

```lean
lemma even_length_within_five (n : ℕ) (hn : 0 < n) :
    ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `multiple_eleven_within_six` · line 411 · unverified · axioms unavailable

```lean
lemma multiple_eleven_within_six (n : ℕ) (hn : 0 < n) :
    ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `uniform_iff_multiples_of_eleven` · line 424 · unverified · axioms unavailable

```lean
lemma uniform_iff_multiples_of_eleven :
    (∃ c : ℕ, ∀ n : ℕ, 0<n → ∃ k<c, IsPandigital (revAdd^[k] n)) ↔
    (∃ c : ℕ, ∀ n : ℕ, 0<n → 11∣n → ∃ k<c, IsPandigital (revAdd^[k] n))
```

- `six_steps_sharp` · line 444 · unverified · axioms unavailable

```lean
lemma six_steps_sharp :
    (∀ k < 6, ¬ 11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `five_steps_sharp` · line 449 · unverified · axioms unavailable

```lean
lemma five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `normalize_value` · line 460 · unverified · axioms unavailable

```lean
lemma normalize_value (L : List ℕ) (c : ℕ) :
    Nat.ofDigits 10 (normalize L c) = Nat.ofDigits 10 L + c
```

- `normalize_digits` · line 469 · unverified · axioms unavailable

```lean
lemma normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) :
    ∀ a ∈ normalize L c, a < 10
```

- `normalize_mirrored_value` · line 487 · unverified · axioms unavailable

```lean
lemma normalize_mirrored_value (L : List ℕ) :
    Nat.ofDigits 10 (normalize (L.zipWith (·+·) L.reverse) 0) =
      Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `verify_delay` · line 499 · unverified · axioms unavailable

```lean
private theorem verify_delay (wanted : List ℕ) (d k n : ℕ) :
    let places : ℕ → ℕ → List ℕ
```

- `first_hit_71_1909530004030` · line 544 · unverified · axioms unavailable

```lean
theorem first_hit_71_1909530004030 :
    (∀ k : ℕ, k < 71 → ¬ IsPandigital (revAdd^[k] 1909530004030)) ∧
      IsPandigital (revAdd^[71] 1909530004030)
```

- `first_hit_68_19194993409160` · line 550 · unverified · axioms unavailable

```lean
theorem first_hit_68_19194993409160 :
    (∀ k : ℕ, k < 68 → ¬ IsPandigital (revAdd^[k] 19194993409160)) ∧
      IsPandigital (revAdd^[68] 19194993409160)
```

- `first_hit_75_10205893945` · line 557 · unverified · axioms unavailable

```lean
theorem first_hit_75_10205893945 :
    (∀ k : ℕ, k < 75 → ¬ IsPandigital (revAdd^[k] 10205893945)) ∧
      IsPandigital (revAdd^[75] 10205893945)
```

- `first_hit_67_191889680400170` · line 563 · unverified · axioms unavailable

```lean
theorem first_hit_67_191889680400170 :
    (∀ k : ℕ, k < 67 → ¬ IsPandigital (revAdd^[k] 191889680400170)) ∧
      IsPandigital (revAdd^[67] 191889680400170)
```

- `first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · unverified · axioms unavailable

```lean
theorem first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
    (∀ k : ℕ, k < 73 → ¬ IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
      IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `padded_of_word` · line 583 · unverified · axioms unavailable

```lean
lemma padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length=r)
    (hd : ∀ d ∈ W, d<10) : Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `low_word` · line 587 · unverified · axioms unavailable

```lean
lemma low_word (r : ℕ) (W : List ℕ) (hr : r≤W.length) (hd : ∀ d∈W, d<10) :
    Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10^r) = W.take r
```

- `high_word` · line 594 · unverified · axioms unavailable

```lean
lemma high_word (r : ℕ) (W : List ℕ) (hr : r≤W.length) (hd : ∀ d∈W, d<10) :
    Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10^(W.length-r)) = W.drop (W.length-r)
```

- `reverse_low_high` · line 601 · unverified · axioms unavailable

```lean
lemma reverse_low_high (r : ℕ) (W : List ℕ) (hr : r≤W.length) (hd : ∀ d∈W, d<10) :
    Nat.ofDigits 10 W.reverse % 10^r = fixedReverse r (Nat.ofDigits 10 W / 10^(W.length-r)) ∧
    Nat.ofDigits 10 W.reverse / 10^(W.length-r) = fixedReverse r (Nat.ofDigits 10 W % 10^r)
```

- `boundary_step` · line 612 · unverified · axioms unavailable

```lean
lemma boundary_step (n r : ℕ) (hr : r≤(Nat.digits 10 n).length) :
    let L
```

- `boundary_digits_hit` · line 631 · unverified · axioms unavailable

```lean
lemma boundary_digits_hit (n r : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (hh : ∀ d<10, d ∈ Nat.digitsAppend 10 r (n%10^r) ∨
      d ∈ Nat.digitsAppend 10 r (n/10^((Nat.digits 10 n).length-r))) : IsPandigital n
```

- `boundary_simulation` · line 657 · unverified · axioms unavailable

```lean
lemma boundary_simulation (n r : ℕ) (hr : r≤(Nat.digits 10 n).length) :
    ∃ c≤1, ends r (revAdd n) = nextEnds r c (ends r n)
```

- `hits_implies_pandigital` · line 712 · unverified · axioms unavailable

```lean
lemma hits_implies_pandigital (n r : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (h : hits r (ends r n) = true) : IsPandigital n
```

- `avoidance_projects` · line 717 · unverified · axioms unavailable

```lean
lemma avoidance_projects (n r T : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (ha : ∀ k≤T, ¬ IsPandigital (revAdd^[k] n)) : avoids r T (ends r n) = true
```

- `hitting_of_boundary_test` · line 742 · unverified · axioms unavailable

```lean
lemma hitting_of_boundary_test (n r T : ℕ) (hr : r≤(Nat.digits 10 n).length)
    (ht : avoids r T (ends r n) = false) : ∃ k≤T, IsPandigital (revAdd^[k] n)
```

- `ends_bounds` · line 753 · unverified · axioms unavailable

```lean
lemma ends_bounds (n r : ℕ) (hr : r≤(Nat.digits 10 n).length) (hp : 0<r) :
    (ends r n).1 < 10^r ∧ (ends r n).2 < 10^r ∧ 10^(r-1) ≤ (ends r n).2
```

- `uniform_of_boundary_tests` · line 773 · unverified · axioms unavailable

```lean
lemma uniform_of_boundary_tests (r T S : ℕ) (hr : 0<r)
    (large : ∀ a b : Fin (10^r), 10^(r-1)≤b.val → avoids r T (a.val,b.val)=false)
    (small : ∀ n : Fin (10^r), 0<n.val → ∃ k≤S, IsPandigital (revAdd^[k] n.val)) :
    ∃ c : ℕ, ∀ n : ℕ, 0<n → ∃ k<c, IsPandigital (revAdd^[k] n)
```

- `uniform_bound_ge_76` · line 794 · unverified · axioms unavailable

```lean
theorem uniform_bound_ge_76 {c : ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
    76 ≤ c
```

- `cycle_certificate` · line 809 · unverified · axioms unavailable

```lean
theorem cycle_certificate : ∀ i : Fin 8,
    hits 10 (cycleState i) = false ∧
    nextEnds 10 (if cycleCarry i then 1 else 0) (cycleState i) = cycleState (cycleNext i)
```

- `cycle_avoids` · line 814 · unverified · axioms unavailable

```lean
theorem cycle_avoids (T : ℕ) (i : Fin 8) : avoids 10 T (cycleState i) = true
```

- `no_boundary_test_ten` · line 823 · unverified · axioms unavailable

```lean
theorem no_boundary_test_ten (T : ℕ) :
    ¬ (∀ a b : Fin (10^10), 10^9 ≤ b.val → avoids 10 T (a.val,b.val) = false)
```

- `word_eleven_iff` · line 834 · unverified · axioms unavailable

```lean
lemma word_eleven_iff (L : List ℕ) :
    11 ∣ Nat.ofDigits 10 L ↔ (11 : ℤ) ∣ (L.map (fun x : ℕ => (x : ℤ))).alternatingSum
```

- `reverse_preserves_eleven` · line 841 · unverified · axioms unavailable

```lean
lemma reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) :
    11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `step_preserves_eleven` · line 848 · unverified · axioms unavailable

```lean
lemma step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `iterate_preserves_eleven` · line 851 · unverified · axioms unavailable

```lean
lemma iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `all_after_six_divisible_eleven` · line 858 · unverified · axioms unavailable

```lean
theorem all_after_six_divisible_eleven (n k : ℕ) (hk : 6≤k) : 11 ∣ revAdd^[k] n
```

- `credit_le` · line 873 · unverified · axioms unavailable

```lean
lemma credit_le (e : ℕ) : credit e ≤ 3
```

- `potential_check` · line 876 · unverified · axioms unavailable

```lean
lemma potential_check : ∀ e : Fin 19, ∀ c : Fin 2, 0<e.val →
    2*(if e.val+c.val<10 then 0 else 1) +
      credit (e.val%10 + if e.val+c.val<10 then e.val+c.val else (e.val+c.val)/10)
      ≤ 1+credit e.val
```

- `fixedReverse_one` · line 881 · unverified · axioms unavailable

```lean
lemma fixedReverse_one (a : ℕ) (ha : a<10) : fixedReverse 1 a=a
```

- `step_potential` · line 889 · unverified · axioms unavailable

```lean
lemma step_potential (n : ℕ) (hn : 0<n) :
    2*width (revAdd n)+credit (endpoint (revAdd n)) ≤ 2*width n+credit (endpoint n)+1
```

### [`2026-12-09-02-WidthFull.lean`](lean/2026-12-09-02-WidthFull.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

- `ReverseAddWidth.credit_le` · line 873 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddWidth.credit_le (e : ℕ) : ReverseAddWidth.credit e ≤ 3
```

- `ReverseAddWidth.potential_check` · line 876 · verified · axioms none

```lean
ReverseAddWidth.potential_check (e : Fin 19) (c : Fin 2) :
  0 < ↑e →
    (2 * if ↑e + ↑c < 10 then 0 else 1) +
        ReverseAddWidth.credit (↑e % 10 + if ↑e + ↑c < 10 then ↑e + ↑c else (↑e + ↑c) / 10) ≤
      1 + ReverseAddWidth.credit ↑e
```

- `ReverseAddWidth.fixedReverse_one` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.fixedReverse_one (a : ℕ) (ha : a < 10) : ReverseAddBoundary.fixedReverse 1 a = a
```

- `ReverseAddWidth.step_potential` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.step_potential (n : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + 1
```

- `ReverseAddWidth.iterate_potential` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.iterate_potential (n k : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd^[k] n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd^[k] n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + k
```

- `ReverseAddWidth.width_upper_bound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_upper_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length + (k + 3) / 2
```

### [`2026-12-09-02-WidthLower.lean`](lean/2026-12-09-02-WidthLower.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

- `ReverseAddWidth.credit_le` · line 873 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddWidth.credit_le (e : ℕ) : ReverseAddWidth.credit e ≤ 3
```

- `ReverseAddWidth.potential_check` · line 876 · verified · axioms none

```lean
ReverseAddWidth.potential_check (e : Fin 19) (c : Fin 2) :
  0 < ↑e →
    (2 * if ↑e + ↑c < 10 then 0 else 1) +
        ReverseAddWidth.credit (↑e % 10 + if ↑e + ↑c < 10 then ↑e + ↑c else (↑e + ↑c) / 10) ≤
      1 + ReverseAddWidth.credit ↑e
```

- `ReverseAddWidth.fixedReverse_one` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.fixedReverse_one (a : ℕ) (ha : a < 10) : ReverseAddBoundary.fixedReverse 1 a = a
```

- `ReverseAddWidth.step_potential` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.step_potential (n : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + 1
```

- `ReverseAddWidth.iterate_potential` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.iterate_potential (n k : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd^[k] n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd^[k] n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + k
```

- `ReverseAddWidth.width_upper_bound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_upper_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length + (k + 3) / 2
```

- `ReverseAddWidth.width_lower_bound` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_lower_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 n).length + k / 5 ≤ (Nat.digits 10 (revAdd^[k] n)).length
```

### [`2026-12-09-02-Salvage.lean`](lean/2026-12-09-02-Salvage.lean)

**verified.**

- `ReverseAddInvestigation.ofDigits_eq_zero_iff` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.ofDigits_eq_zero_iff (L : List ℕ) : Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0
```

- `ReverseAddInvestigation.reverse_positive` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.reverse_positive (n : ℕ) (hn : 0 < n) : 0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddInvestigation.revAdd_gt` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n
```

- `ReverseAddInvestigation.iterate_lower_bound` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n
```

- `ReverseAddInvestigation.orbit_strictMono` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono fun k => revAdd^[k] n
```

- `ReverseAddInvestigation.target_iff_uniform` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddInvestigation.target_iff_uniform :
  ((∀ (n : ℕ), 1 ≤ n → ∃ k, IsPandigital (revAdd^[k] n)) ∧
      ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCarry.carry_le_one` · line 72 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : ReverseAddCarry.nextCarry s c ≤ 1
```

- `ReverseAddCarry.digit_lt_ten` · line 76 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.digit_lt_ten (s c : ℕ) : ReverseAddCarry.outputDigit s c < 10
```

- `ReverseAddCarry.column_equation` · line 80 · verified · axioms `propext`

```lean
ReverseAddCarry.column_equation (s c : ℕ) : ReverseAddCarry.outputDigit s c + 10 * ReverseAddCarry.nextCarry s c = s + c
```

- `ReverseAddCarry.carry_cases` · line 84 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1
```

- `ReverseAddCarry.mirrored_columns` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
  ReverseAddCarry.outputDigit s c = ReverseAddCarry.outputDigit s d ∨
    ReverseAddCarry.outputDigit s c + 1 = ReverseAddCarry.outputDigit s d ∨
      ReverseAddCarry.outputDigit s d + 1 = ReverseAddCarry.outputDigit s c ∨
        ReverseAddCarry.outputDigit s c = 0 ∧ ReverseAddCarry.outputDigit s d = 9 ∨
          ReverseAddCarry.outputDigit s c = 9 ∧ ReverseAddCarry.outputDigit s d = 0
```

- `ReverseAddCarry.equal_carry_of_non_nine` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarry.equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) :
  ReverseAddCarry.nextCarry s c = ReverseAddCarry.nextCarry s d
```

- `ReverseAddCarry.zero_digit_cases` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarry.zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
  ReverseAddCarry.outputDigit s c = 0 ↔ s = 0 ∧ c = 0 ∨ s = 9 ∧ c = 1 ∨ s = 10 ∧ c = 0
```

- `ReverseAddPairs.mirrorValue_outer` · line 114 · verified · axioms `propext`

```lean
ReverseAddPairs.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddPairs.mirrorValue (a :: (L ++ [b])) =
    a + b + 10 * ReverseAddPairs.mirrorValue L + 10 ^ (L.length + 1) * (a + b)
```

- `ReverseAddPairs.pair_choice` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
  ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a + b = s ∧ (0 < s → 0 < b)
```

- `ReverseAddPairs.exists_missing_word` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  ∃ d W,
    (d = 2 ∨ d = 3) ∧
      W.length = L.length ∧
        (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧
          ReverseAddPairs.mirrorValue W = ReverseAddPairs.mirrorValue L ∧
            ∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0
```

- `ReverseAddPairs.exists_missing_seed` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.exists_missing_seed (n : ℕ) (hn : 0 < n) :
  ∃ m,
    0 < m ∧
      (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
        revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m)
```

- `ReverseAddPairs.iterate_eq_of_first_eq` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n) {k : ℕ} (hk : 0 < k) :
  revAdd^[k] m = revAdd^[k] n
```

- `ReverseAddPairs.uniform_iff_missing_two_or_three` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddPairs.uniform_iff_missing_two_or_three (c : ℕ) :
  (∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∀ (n : ℕ), 0 < n → 2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddGrowth.reverse_word_mod` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_mod (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L.reverse % 10 = Nat.ofDigits 10 L / 10 ^ (L.length - 1)
```

- `ReverseAddGrowth.reverse_word_lower` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddGrowth.reverse_word_lower (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
  Nat.ofDigits 10 L % 10 * 10 ^ (L.length - 1) ≤ Nat.ofDigits 10 L.reverse
```

- `ReverseAddGrowth.length_eq_of_bounds` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.length_eq_of_bounds (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : n < 10 ^ (K + 1)) :
  (Nat.digits 10 n).length = K + 1
```

- `ReverseAddGrowth.endpoint_doubles` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.endpoint_doubles (K n : ℕ) (lo : 10 ^ K ≤ n) (hi : revAdd n < 10 ^ (K + 1)) :
  2 * ReverseAddGrowth.endpointSum K n ≤ ReverseAddGrowth.endpointSum K (revAdd n)
```

- `ReverseAddGrowth.iterates_mono` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.iterates_mono (n : ℕ) : Monotone fun k => revAdd^[k] n
```

- `ReverseAddGrowth.growth_within_five` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_within_five (K n : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + 1) ≤ revAdd^[5] n
```

- `ReverseAddGrowth.growth_blocks` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddGrowth.growth_blocks (K n t : ℕ) (lo : 10 ^ K ≤ n) : 10 ^ (K + t) ≤ revAdd^[5 * t] n
```

- `ReverseAddEleven.mirrorValue_outer` · line 330 · verified · axioms `propext`

```lean
ReverseAddEleven.mirrorValue_outer (a b : ℕ) (L : List ℕ) :
  ReverseAddEleven.mirrorValue (a :: (L ++ [b])) =
    (a + b) * (1 + 10 ^ (L.length + 1)) + 10 * ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.mirror_even` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ ReverseAddEleven.mirrorValue L
```

- `ReverseAddEleven.step_length_le` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_length_le (n : ℕ) : (Nat.digits 10 (revAdd n)).length ≤ (Nat.digits 10 n).length + 1
```

- `ReverseAddEleven.even_length_within_five` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.even_length_within_five (n : ℕ) (hn : 0 < n) : ∃ k ≤ 5, Even (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddEleven.multiple_eleven_within_six` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.multiple_eleven_within_six (n : ℕ) (hn : 0 < n) : ∃ k ≤ 6, 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.uniform_iff_multiples_of_eleven` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.uniform_iff_multiples_of_eleven :
  (∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    ∃ c, ∀ (n : ℕ), 0 < n → 11 ∣ n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddEleven.six_steps_sharp` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.six_steps_sharp : (∀ k < 6, ¬11 ∣ revAdd^[k] 100) ∧ 11 ∣ revAdd^[6] 100
```

- `ReverseAddEleven.five_steps_sharp` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.five_steps_sharp : revAdd^[4] 1000 < 10000 ∧ 10000 ≤ revAdd^[5] 1000
```

- `ReverseAddCarryEval.normalize_value` · line 460 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_value (L : List ℕ) (c : ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize L c) = Nat.ofDigits 10 L + c
```

- `ReverseAddCarryEval.normalize_digits` · line 469 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) (a : ℕ) :
  a ∈ ReverseAddCarryEval.normalize L c → a < 10
```

- `ReverseAddCarryEval.normalize_mirrored_value` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCarryEval.normalize_mirrored_value (L : List ℕ) :
  Nat.ofDigits 10 (ReverseAddCarryEval.normalize (List.zipWith (fun x1 x2 => x1 + x2) L L.reverse) 0) =
    Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
```

- `ReverseAddCertificates.verify_delay` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.verify_delay (wanted : List ℕ) (d k n : ℕ) :
  have places := fun t =>
    Nat.rec (motive := fun x => ℕ → List ℕ) (fun x => [])
      (fun x prior z => if z = 0 then [] else z % 10 :: prior (z / 10)) t;
  have allPresent := fun ds => wanted.all fun digit => ds.contains digit;
  have hit := fun t =>
    Nat.rec (motive := fun x => ℕ → Bool) (fun z => decide (z < 10 ^ d) && allPresent (places d z))
      (fun x prior z =>
        decide (z < 10 ^ d) && !allPresent (places d z) && prior (z + Nat.ofDigits 10 (places d z).reverse))
      t;
  hit k n = true →
    (∀ j < k, ¬∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[j] n)) ∧ ∀ t ∈ wanted, t ∈ Nat.digits 10 (revAdd^[k] n)
```

- `ReverseAddCertificates.first_hit_71_1909530004030` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_71_1909530004030 :
  (∀ k < 71, ¬IsPandigital (revAdd^[k] 1909530004030)) ∧ IsPandigital (revAdd^[71] 1909530004030)
```

- `ReverseAddCertificates.first_hit_68_19194993409160` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_68_19194993409160 :
  (∀ k < 68, ¬IsPandigital (revAdd^[k] 19194993409160)) ∧ IsPandigital (revAdd^[68] 19194993409160)
```

- `ReverseAddCertificates.first_hit_75_10205893945` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_75_10205893945 :
  (∀ k < 75, ¬IsPandigital (revAdd^[k] 10205893945)) ∧ IsPandigital (revAdd^[75] 10205893945)
```

- `ReverseAddCertificates.first_hit_67_191889680400170` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_67_191889680400170 :
  (∀ k < 67, ¬IsPandigital (revAdd^[k] 191889680400170)) ∧ IsPandigital (revAdd^[67] 191889680400170)
```

- `ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_73_4998140000000000000000000000000000000000000000000000000000004998140 :
  (∀ k < 73, ¬IsPandigital (revAdd^[k] 4998140000000000000000000000000000000000000000000000000000004998140)) ∧
    IsPandigital (revAdd^[73] 4998140000000000000000000000000000000000000000000000000000004998140)
```

- `ReverseAddBoundary.padded_of_word` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.padded_of_word (r : ℕ) (W : List ℕ) (hl : W.length = r) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W) = W
```

- `ReverseAddBoundary.low_word` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.low_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W % 10 ^ r) = List.take r W
```

- `ReverseAddBoundary.high_word` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.high_word (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.digitsAppend 10 r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) = List.drop (W.length - r) W
```

- `ReverseAddBoundary.reverse_low_high` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.reverse_low_high (r : ℕ) (W : List ℕ) (hr : r ≤ W.length) (hd : ∀ d ∈ W, d < 10) :
  Nat.ofDigits 10 W.reverse % 10 ^ r = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W / 10 ^ (W.length - r)) ∧
    Nat.ofDigits 10 W.reverse / 10 ^ (W.length - r) = ReverseAddBoundary.fixedReverse r (Nat.ofDigits 10 W % 10 ^ r)
```

- `ReverseAddBoundary.boundary_step` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_step (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  have L := (Nat.digits 10 n).length;
  have a := n % 10 ^ r;
  have b := n / 10 ^ (L - r);
  ∃ c ≤ 1,
    revAdd n % 10 ^ r = (a + ReverseAddBoundary.fixedReverse r b) % 10 ^ r ∧
      revAdd n / 10 ^ (L - r) = b + ReverseAddBoundary.fixedReverse r a + c
```

- `ReverseAddBoundary.boundary_digits_hit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_digits_hit (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (hh :
    ∀ d < 10,
      d ∈ Nat.digitsAppend 10 r (n % 10 ^ r) ∨ d ∈ Nat.digitsAppend 10 r (n / 10 ^ ((Nat.digits 10 n).length - r))) :
  IsPandigital n
```

- `ReverseAddBoundary.boundary_simulation` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.boundary_simulation (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) :
  ∃ c ≤ 1, ReverseAddBoundary.ends r (revAdd n) = ReverseAddBoundary.nextEnds r c (ReverseAddBoundary.ends r n)
```

- `ReverseAddBoundary.hits_implies_pandigital` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hits_implies_pandigital (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (h : ReverseAddBoundary.hits r (ReverseAddBoundary.ends r n) = true) : IsPandigital n
```

- `ReverseAddBoundary.avoidance_projects` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.avoidance_projects (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ha : ∀ k ≤ T, ¬IsPandigital (revAdd^[k] n)) : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = true
```

- `ReverseAddBoundary.hitting_of_boundary_test` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.hitting_of_boundary_test (n r T : ℕ) (hr : r ≤ (Nat.digits 10 n).length)
  (ht : ReverseAddBoundary.avoids r T (ReverseAddBoundary.ends r n) = false) : ∃ k ≤ T, IsPandigital (revAdd^[k] n)
```

- `ReverseAddBoundary.ends_bounds` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.ends_bounds (n r : ℕ) (hr : r ≤ (Nat.digits 10 n).length) (hp : 0 < r) :
  (ReverseAddBoundary.ends r n).1 < 10 ^ r ∧
    (ReverseAddBoundary.ends r n).2 < 10 ^ r ∧ 10 ^ (r - 1) ≤ (ReverseAddBoundary.ends r n).2
```

- `ReverseAddBoundary.uniform_of_boundary_tests` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.uniform_of_boundary_tests (r T S : ℕ) (hr : 0 < r)
  (large : ∀ (a b : Fin (10 ^ r)), 10 ^ (r - 1) ≤ ↑b → ReverseAddBoundary.avoids r T (↑a, ↑b) = false)
  (small : ∀ (n : Fin (10 ^ r)), 0 < ↑n → ∃ k ≤ S, IsPandigital (revAdd^[k] ↑n)) :
  ∃ c, ∀ (n : ℕ), 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)
```

- `ReverseAddCertificates.uniform_bound_ge_76` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.uniform_bound_ge_76 {c : ℕ} (h : ∀ (n : ℕ), 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n)) :
  76 ≤ c
```

- `ReverseAddBoundary.cycle_certificate` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_certificate (i : Fin 8) :
  ReverseAddBoundary.hits 10 (ReverseAddBoundary.cycleState i) = false ∧
    ReverseAddBoundary.nextEnds 10 (if ReverseAddBoundary.cycleCarry i = true then 1 else 0)
        (ReverseAddBoundary.cycleState i) =
      ReverseAddBoundary.cycleState (ReverseAddBoundary.cycleNext i)
```

- `ReverseAddBoundary.cycle_avoids` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_avoids (T : ℕ) (i : Fin 8) :
  ReverseAddBoundary.avoids 10 T (ReverseAddBoundary.cycleState i) = true
```

- `ReverseAddBoundary.no_boundary_test_ten` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.no_boundary_test_ten (T : ℕ) :
  ¬∀ (a b : Fin (10 ^ 10)), 10 ^ 9 ≤ ↑b → ReverseAddBoundary.avoids 10 T (↑a, ↑b) = false
```

- `ReverseAddEleven.word_eleven_iff` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.word_eleven_iff (L : List ℕ) : 11 ∣ Nat.ofDigits 10 L ↔ 11 ∣ (List.map (fun x => ↑x) L).alternatingSum
```

- `ReverseAddEleven.reverse_preserves_eleven` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.reverse_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddEleven.step_preserves_eleven` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.step_preserves_eleven (n : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd n
```

- `ReverseAddEleven.iterate_preserves_eleven` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.iterate_preserves_eleven (n k : ℕ) (hn : 11 ∣ n) : 11 ∣ revAdd^[k] n
```

- `ReverseAddEleven.all_after_six_divisible_eleven` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddEleven.all_after_six_divisible_eleven (n k : ℕ) (hk : 6 ≤ k) : 11 ∣ revAdd^[k] n
```

- `ReverseAddWidth.credit_le` · line 873 · verified · axioms `Quot.sound`, `propext`

```lean
ReverseAddWidth.credit_le (e : ℕ) : ReverseAddWidth.credit e ≤ 3
```

- `ReverseAddWidth.potential_check` · line 876 · verified · axioms none

```lean
ReverseAddWidth.potential_check (e : Fin 19) (c : Fin 2) :
  0 < ↑e →
    (2 * if ↑e + ↑c < 10 then 0 else 1) +
        ReverseAddWidth.credit (↑e % 10 + if ↑e + ↑c < 10 then ↑e + ↑c else (↑e + ↑c) / 10) ≤
      1 + ReverseAddWidth.credit ↑e
```

- `ReverseAddWidth.fixedReverse_one` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.fixedReverse_one (a : ℕ) (ha : a < 10) : ReverseAddBoundary.fixedReverse 1 a = a
```

- `ReverseAddWidth.step_potential` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.step_potential (n : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + 1
```

- `ReverseAddWidth.iterate_potential` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.iterate_potential (n k : ℕ) (hn : 0 < n) :
  2 * ReverseAddWidth.width (revAdd^[k] n) + ReverseAddWidth.credit (ReverseAddWidth.endpoint (revAdd^[k] n)) ≤
    2 * ReverseAddWidth.width n + ReverseAddWidth.credit (ReverseAddWidth.endpoint n) + k
```

- `ReverseAddWidth.width_upper_bound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_upper_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 (revAdd^[k] n)).length ≤ (Nat.digits 10 n).length + (k + 3) / 2
```

- `ReverseAddWidth.width_lower_bound` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddWidth.width_lower_bound (n k : ℕ) (hn : 0 < n) :
  (Nat.digits 10 n).length + k / 5 ≤ (Nat.digits 10 (revAdd^[k] n)).length
```

- `ReverseAddCopies.digits_copy` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.digits_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.digits 10 (n + 10 ^ s * n) = Nat.digits 10 n ++ List.replicate (s - (Nat.digits 10 n).length) 0 ++ Nat.digits 10 n
```

- `ReverseAddCopies.rev_copy` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.rev_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  Nat.ofDigits 10 (Nat.digits 10 (n + 10 ^ s * n)).reverse =
    Nat.ofDigits 10 (Nat.digits 10 n).reverse + 10 ^ s * Nat.ofDigits 10 (Nat.digits 10 n).reverse
```

- `ReverseAddCopies.revAdd_copy` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.revAdd_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) :
  revAdd (n + 10 ^ s * n) = revAdd n + 10 ^ s * revAdd n
```

- `ReverseAddCopies.iterate_mono` · line 998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_mono (n i j : ℕ) (h : i ≤ j) : revAdd^[i] n ≤ revAdd^[j] n
```

- `ReverseAddCopies.iterate_copy` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.iterate_copy (n s t k : ℕ) (hn : 0 < n) (hk : k ≤ t) (hs : (Nat.digits 10 (revAdd^[t] n)).length ≤ s) :
  revAdd^[k] (n + 10 ^ s * n) = revAdd^[k] n + 10 ^ s * revAdd^[k] n
```

- `ReverseAddCopies.pandigital_copy` · line 1016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.pandigital_copy (n s : ℕ) (hn : 0 < n) (hs : (Nat.digits 10 n).length ≤ s) (h : IsPandigital n) :
  IsPandigital (n + 10 ^ s * n)
```

- `ReverseAddCopies.power_step` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.power_step (s : ℕ) : revAdd (10 ^ s) = 1 + 10 ^ s
```

- `ReverseAddCopies.one_at_thirty_eight` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.one_at_thirty_eight : IsPandigital (revAdd^[38] 1) ∧ (Nat.digits 10 (revAdd^[38] 1)).length ≤ 17
```

- `ReverseAddCopies.large_power_hit` · line 1037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.large_power_hit (s : ℕ) (hs : 17 ≤ s) : IsPandigital (revAdd^[39] (10 ^ s))
```

- `ReverseAddCopies.small_power_certificate` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.small_power_certificate (s : Fin 17) :
  ReverseAddCopies.smallPowerHit s < 54 ∧ IsPandigital (revAdd^[ReverseAddCopies.smallPowerHit s] (10 ^ ↑s))
```

- `ReverseAddCopies.powers_of_ten_hit_before_54` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCopies.powers_of_ten_hit_before_54 (s : ℕ) : ∃ k < 54, IsPandigital (revAdd^[k] (10 ^ s))
```

- `ReverseAddCertificates.first_hit_65_1514996950730000` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_65_1514996950730000 :
  (∀ k < 65, ¬IsPandigital (revAdd^[k] 1514996950730000)) ∧ IsPandigital (revAdd^[65] 1514996950730000)
```

- `ReverseAddCertificates.first_hit_53_10` · line 1065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddCertificates.first_hit_53_10 : (∀ k < 53, ¬IsPandigital (revAdd^[k] 10)) ∧ IsPandigital (revAdd^[53] 10)
```

- `ReverseAddBoundary.cycle_cannot_extend_one_column` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ReverseAddBoundary.cycle_cannot_extend_one_column (a b : Fin 10) :
  ReverseAddBoundary.followsCycle 5 0 (ReverseAddBoundary.extendedCycleState 0 ↑a ↑b) = false
```

## Beaten and unfiled work

- [`oeis-a249280.lean`](unfiled/oeis-a249280.lean) · unfiled · Proof attempt for A249280: Repeatedly apply 'Reverse and add' to n. a(n) gives the number of steps needed to reach a sum containing each digit from 0 to 9 at · `type_of% @OMA.S_oeis_a249280.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
