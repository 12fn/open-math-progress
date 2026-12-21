# oeis-a395008

A395008: Numbers k representable as a sum of three squares at which the minimal three-square spread s3(k) reaches a new record value, where

[Left to Solve](https://lefttosolve.com/p/oeis-a395008) · [OEIS A395008](https://oeis.org/A395008)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T10:12:54Z
- Time spent · 149 min
- Outcome · released (gap)

**Approach.** Prove the spread specification and fourfold scaling; bound spreads by explicit integral reflections and quaternion similarities; verify all inputs through 65535; eliminate odd square factors over the finite exceptional cores; reduce the exact record recurrence to a uniform estimate on the remaining squarefree integers.

**Where it broke.** ThreeSquareSpread.RemainingSquarefreeBound: for every squarefree n>65535 with n%8!=7 and n%3!=2, produce natural x>=y>=z with n=x^2+y^2+z^2 and 148*(x-z)^2<=81*n. The reflection proof covers n%3=2, but its two-sided divisibility descent fails in the other residue classes. The quaternion construction lifts representations by square multipliers and does not supply this estimate at squarefree n. The finite certificate supplies no unbounded quantifier.

**Salvage.** `ThreeSquareSpread.initial_terms`, `ThreeSquareSpread.power_four_record`, `ThreeSquareSpread.infinitely_many_records`, `ThreeSquareSpread.record_does_not_always_scale`, `ThreeSquareSpread.record_four_imp_record`, `ThreeSquareSpread.sequence_upper_bound`, `ThreeSquareSpread.sequence_strictMono`, `ModThreeSpread.balanced_of_mod_three`, `ModThreeSpread.balanced_squarefree_mod_three`, `ThreeSquareSpread.not_record_mod_three`, `ThreeSquareSpread.not_record_nine`, `ThreeSquareSpread.not_record_twentyfive`, `ThreeSquareSpread.not_record_fortynine`, `FiniteSpread.narrow_to_65535`, `ThreeSquareSpread.record_set_to_65535`, `ThreeSquareSpread.recurrence_through31`, `ThreeSquareSpread.eventual_period_from_finite_cores`, `QuaternionBalance.normalized_balancing`, `QuaternionBalance.exists_long_quaternion`, `QuaternionBalance.large_odd_square_narrow`, `SmallMultiplier.narrow_small_prime`, `QuaternionBalance.exceptional_core_prime_lift`, `ThreeSquareSpread.scaling_from_remaining_squarefree`, `ThreeSquareSpread.main_from_remaining_squarefree`, `ThreeSquareSpread.five_odd_prime_narrow`, `ThreeSquareSpread.five_odd_square_narrow`, `ThreeSquareSpread.not_record_mod_three_two`, `ThreeSquareSpread.no_record_mod_three_two`, `DenominatorObstruction.denominator_not_narrow`, `ModThreeSpread.no_three_reflection_mod_one`

**Closeness (self-estimate).** The first conjunct is proved. The recurrence is proved for every index 13 through 31, and the exact record set is proved through 65535. The full target follows formally from one explicit sufficient squarefree estimate, but that estimate remains unproved on an unbounded domain.

**Recorded Lean result.** Unproved mathematical goal: ThreeSquareSpread.RemainingSquarefreeBound. All 30 retained results pass the combined modular audit with only propext, Classical.choice and Quot.sound. The missing estimate is an explicit hypothesis, not an axiom.

**Dead-end summary.**

DEAD END: The remaining gap is an unbounded estimate for squarefree sums of three squares, not the fourfold scaling identity or the finite initial record list.

The exact first twelve terms are proved. The exact record set is proved through 65,535, and the recurrence is proved for every index from 13 through 31. Independent enumeration through 2,000,000 found 42 records consistent with the conjecture; the latter range is numerical evidence only.

The checked theorem `ThreeSquareSpread.main_from_remaining_squarefree` derives the original target from this sufficient hypothesis:

For every squarefree natural number n>65,535 with n not congruent to 7 modulo 8 and n not congruent to 2 modulo 3, there are natural numbers x>=y>=z such that

    n = x^2+y^2+z^2,     148*(x-z)^2 <= 81*n.

This hypothesis remains unproved. It is an explicit parameter of the reduction, not an axiom. Its truth is sufficient for the target; no equivalence with the target is asserted.

An original reflection argument proves that a represented integer n congruent to 2 modulo 3 has a representation with twice the squared spread at most n, unless n is five times a square. It maximizes 2x+y and uses two integral reflections fixing that quantity to force divisibility by every power of three. The exception is removed for four-free inputs by factoring the odd square multiplier and using the small-core lifting theorem. Descent through powers of four then proves `ThreeSquareSpread.no_record_mod_three_two`: no record index is congruent to two modulo three, without a size restriction. Separate arguments exclude multiples of 9, 25 and 49 above 256 as records.

The eighteen exceptional cores below 1,259 are

    1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258.

Every odd-prime-square multiple of one of these cores that exceeds 1,258 satisfies the narrowness bound above. For primes below 62,500, explicit triples are checked in the kernel. For larger odd multipliers, Legendre's theorem supplies a quaternion with its first normalized coordinate between 23/25 and 116/125; a rational box certificate for quaternion rotations proves the geometric bound. This closes the small-core lifting step but leaves the squarefree estimate.

The denominator-three method has an exact obstruction in the remaining class 1 modulo 3: a three-square representation in that class has exactly one nonzero coordinate modulo three, so no signed coordinate sum is divisible by three. In the squarefree class 0 modulo three, the two integral reflections needed by the divisibility induction are no longer simultaneously available. More generally, a fixed finite family of rational rotations cannot balance every given input: if D clears their denominators, any integral output from (1+Dt,D,0) retains an absolute coordinate 1+Dt and has spread at least 1+D(t-1). Other representations of the same integer may still be narrow, so this is not a counterexample to the conjecture.

The assertion that every record scales to a record is false: 10 is a record but 40 is not. The reverse implication from a record at 4m to a record at m is proved. A separate conditional theorem proves eventual scaling with some positive index period from finiteness of the four-free record cores; it does not determine period five or cutoff thirteen.

No counterexample to the target and no implication to a specific well-known open problem has been established. The unresolved step is mathematical, and is recorded as a gap. The partial proofs and the exact conditional reduction are in `salvage.lean`; the informal arguments are in `proof.md`.

All thirty retained results pass the combined modular audit. Their axiom audits contain only `propext`, `Classical.choice`, and `Quot.sound`. The standalone source includes the individually checked certificates.

The all-in-one standalone source recheck did not complete. The individual certificate checks and the combined modular audit of all thirty retained results passed.

**Logged details.**

- 2026-12-09T10:12:54Z · released · 149m

**Lean files.** [`Algebra.lean`](lean/Algebra.lean), [`ArrayScratch.lean`](lean/ArrayScratch.lean), [`AsyncDecideTest.lean`](lean/AsyncDecideTest.lean), [`Bounded.lean`](lean/unverified/Bounded.lean), [`BoundedList.lean`](lean/unverified/BoundedList.lean), [`BoundedTest.lean`](lean/BoundedTest.lean), [`Bounds.lean`](lean/unverified/Bounds.lean), [`BoundsTest.lean`](lean/BoundsTest.lean), [`CheckNames.lean`](lean/unverified/CheckNames.lean), [`Combined.lean`](lean/unverified/Combined.lean), [`Connection.lean`](lean/unverified/Connection.lean), [`DenominatorObstruction.lean`](lean/DenominatorObstruction.lean), [`Eventual.lean`](lean/unverified/Eventual.lean), [`EventualTest.lean`](lean/EventualTest.lean), [`ExtraModThree.lean`](lean/unverified/ExtraModThree.lean), [`ExtraTest.lean`](lean/unverified/ExtraTest.lean), [`FinalSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/FinalSalvage.lean), [`Finite.lean`](lean/Finite.lean), [`Five.lean`](lean/unverified/Five.lean), [`FiveConnection.lean`](lean/unverified/FiveConnection.lean), [`FiveTest.lean`](lean/FiveTest.lean), [`FullSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/FullSalvage.lean), [`Initial.lean`](lean/unverified/Initial.lean), [`InitialTest.lean`](lean/InitialTest.lean), [`Legendre.lean`](lean/Legendre.lean), [`ModThree.lean`](lean/ModThree.lean), [`ModThreeSorting.lean`](lean/ModThreeSorting.lean), [`ModularAudit.lean`](lean/unverified/ModularAudit.lean), [`Nine.lean`](lean/unverified/Nine.lean), [`NineTest.lean`](lean/NineTest.lean), [`OriginalReduction.lean`](lean/unverified/OriginalReduction.lean), [`Own.lean`](lean/unverified/Own.lean), [`Progress.lean`](lean/Progress.lean), [`QNames.lean`](lean/unverified/QNames.lean), [`Quaternion.lean`](lean/Quaternion.lean), [`QuaternionBase.lean`](lean/QuaternionBase.lean), [`QuaternionBoxTest.lean`](lean/QuaternionBoxTest.lean), [`QuaternionCover.lean`](lean/unverified/QuaternionCover.lean), [`QuaternionExists.lean`](lean/QuaternionExists.lean), [`QuaternionGroup0.lean`](lean/unverified/QuaternionGroup0.lean), [`QuaternionGroup1.lean`](lean/unverified/QuaternionGroup1.lean), [`QuaternionGroup2.lean`](lean/unverified/QuaternionGroup2.lean), [`QuaternionGroup3.lean`](lean/unverified/QuaternionGroup3.lean), [`QuaternionHelpers.lean`](lean/QuaternionHelpers.lean), [`QuaternionLarge.lean`](lean/QuaternionLarge.lean), [`QuaternionLift.lean`](lean/QuaternionLift.lean), [`RemainingGenericTest.lean`](lean/RemainingGenericTest.lean), [`RemainingReduction.lean`](lean/unverified/RemainingReduction.lean), [`RemainingTest.lean`](lean/unverified/RemainingTest.lean), [`ReorderedSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/ReorderedSalvage.lean), [`SalvageAudit.lean`](lean/SalvageAudit.lean), [`Scratch.lean`](lean/Scratch.lean), [`Seven.lean`](lean/unverified/Seven.lean), [`SevenCertificate.lean`](lean/SevenCertificate.lean), [`SevenConnection.lean`](lean/unverified/SevenConnection.lean), [`SevenDescent.lean`](lean/unverified/SevenDescent.lean), [`SevenTest.lean`](lean/SevenTest.lean), [`SmallCoreLifting.lean`](lean/unverified/SmallCoreLifting.lean), [`SmallMultiplier.lean`](lean/SmallMultiplier.lean), [`Sort.lean`](lean/unverified/Sort.lean), [`SortTest.lean`](lean/SortTest.lean), [`Sorting.lean`](lean/unverified/Sorting.lean), [`Spec.lean`](lean/Spec.lean), [`SquarefreeModThree.lean`](lean/SquarefreeModThree.lean), [`UnboundedReduction.lean`](lean/unverified/UnboundedReduction.lean), [`UnboundedTest.lean`](lean/UnboundedTest.lean), [`VerifiedSalvageBase.lean`](lean/VerifiedSalvageBase.lean), [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/Salvage.lean)

## Lemma index

### [`Algebra.lean`](lean/Algebra.lean)

**verified.**

- `SpreadDescent.reflection_norm` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
SpreadDescent.reflection_norm (x y z : ℤ) :
  (-x + 2 * y + 2 * z) ^ 2 + (2 * x - y + 2 * z) ^ 2 + (2 * x + 2 * y - z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `SpreadDescent.reflection_integral` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
SpreadDescent.reflection_integral (x y z : ℤ) (h : 3 ∣ x + y + z) :
  3 ∣ -x + 2 * y + 2 * z ∧ 3 ∣ 2 * x - y + 2 * z ∧ 3 ∣ 2 * x + 2 * y - z
```

- `SpreadDescent.reflection_rep` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SpreadDescent.reflection_rep (x y z : ℤ) (h : 3 ∣ x + y + z) :
  ((-x + 2 * y + 2 * z) / 3) ^ 2 + ((2 * x - y + 2 * z) / 3) ^ 2 + ((2 * x + 2 * y - z) / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
```

### [`ArrayScratch.lean`](lean/ArrayScratch.lean)

**verified.**

No named theorems or lemmas found.

### [`AsyncDecideTest.lean`](lean/AsyncDecideTest.lean)

**verified.**

- `SmallMultiplier.block0` · line 36 · verified · axioms `propext`

```lean
SmallMultiplier.block0 (i : Fin 250) :
  SmallMultiplier.Row (0 + ↑i) SmallMultiplier.rows0[↑i]!.1 SmallMultiplier.rows0[↑i]!.2
```

- `SmallMultiplier.block1` · line 37 · verified · axioms `propext`

```lean
SmallMultiplier.block1 (i : Fin 250) :
  SmallMultiplier.Row (250 + ↑i) SmallMultiplier.rows1[↑i]!.1 SmallMultiplier.rows1[↑i]!.2
```

- `SmallMultiplier.block2` · line 38 · verified · axioms `propext`

```lean
SmallMultiplier.block2 (i : Fin 250) :
  SmallMultiplier.Row (500 + ↑i) SmallMultiplier.rows2[↑i]!.1 SmallMultiplier.rows2[↑i]!.2
```

- `SmallMultiplier.block3` · line 39 · verified · axioms `propext`

```lean
SmallMultiplier.block3 (i : Fin 250) :
  SmallMultiplier.Row (750 + ↑i) SmallMultiplier.rows3[↑i]!.1 SmallMultiplier.rows3[↑i]!.2
```

- `SmallMultiplier.block4` · line 40 · verified · axioms `propext`

```lean
SmallMultiplier.block4 (i : Fin 250) :
  SmallMultiplier.Row (1000 + ↑i) SmallMultiplier.rows4[↑i]!.1 SmallMultiplier.rows4[↑i]!.2
```

- `SmallMultiplier.block5` · line 41 · verified · axioms `propext`

```lean
SmallMultiplier.block5 (i : Fin 250) :
  SmallMultiplier.Row (1250 + ↑i) SmallMultiplier.rows5[↑i]!.1 SmallMultiplier.rows5[↑i]!.2
```

- `SmallMultiplier.block6` · line 42 · verified · axioms `propext`

```lean
SmallMultiplier.block6 (i : Fin 250) :
  SmallMultiplier.Row (1500 + ↑i) SmallMultiplier.rows6[↑i]!.1 SmallMultiplier.rows6[↑i]!.2
```

- `SmallMultiplier.block7` · line 43 · verified · axioms `propext`

```lean
SmallMultiplier.block7 (i : Fin 250) :
  SmallMultiplier.Row (1750 + ↑i) SmallMultiplier.rows7[↑i]!.1 SmallMultiplier.rows7[↑i]!.2
```

- `SmallMultiplier.block8` · line 44 · verified · axioms `propext`

```lean
SmallMultiplier.block8 (i : Fin 250) :
  SmallMultiplier.Row (2000 + ↑i) SmallMultiplier.rows8[↑i]!.1 SmallMultiplier.rows8[↑i]!.2
```

- `SmallMultiplier.block9` · line 45 · verified · axioms `propext`

```lean
SmallMultiplier.block9 (i : Fin 250) :
  SmallMultiplier.Row (2250 + ↑i) SmallMultiplier.rows9[↑i]!.1 SmallMultiplier.rows9[↑i]!.2
```

### [`Bounded.lean`](lean/unverified/Bounded.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `not_record_4free_below` · line 5 · unverified · axioms unavailable

```lean
theorem not_record_4free_below (n : ℕ) (hg : 445<n) (hu : n≤65535)
    (h4 : ¬4∣n) : ¬Record n
```

- `record_scaling_below` · line 18 · unverified · axioms unavailable

```lean
theorem record_scaling_below {k : ℕ} (hk : 445 < k) (hu : k ≤ 65535) :
    Record k ↔ ∃ m, 112 ≤ m ∧ Record m ∧ k=4*m
```

### [`BoundedList.lean`](lean/unverified/BoundedList.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `expected_small` · line 7 · unverified · axioms unavailable

```lean
theorem expected_small {n : ℕ} (hn : n≤445) :
    n∈expectedRecords ↔ n∈(#[1,4,10,16,37,58,64,130,148,232,256,445]:Array ℕ)
```

- `expected_large` · line 12 · unverified · axioms unavailable

```lean
theorem expected_large {n : ℕ} (hn : 445<n) (hu : n≤65535) :
    n∈expectedRecords ↔ ∃ m, m∈expectedRecords ∧ 112 ≤ m ∧ n=4*m
```

- `record_set_to_65535` · line 19 · unverified · axioms unavailable

```lean
theorem record_set_to_65535 {n : ℕ} (hu : n≤65535) :
    n∈recordsThrough n ↔ n∈expectedRecords
```

- `bounded_record_count` · line 35 · unverified · axioms unavailable

```lean
theorem bounded_record_count {k : ℕ} (hk : k≤65536) :
    Nat.count (fun j => j∈recordsThrough j) k =
    (expectedRecords.toFinset.filter (fun j => j<k)).card
```

- `bounded_entry` · line 48 · unverified · axioms unavailable

```lean
theorem bounded_entry {i k : ℕ} (hk : k≤65535) (hm : k∈expectedRecords)
    (hc : (expectedRecords.toFinset.filter (fun j => j<k)).card=i) : a (i+1)=k
```

- `entry1` · line 54 · unverified · axioms unavailable

```lean
theorem entry1 : a 1=1
```

- `entry2` · line 57 · unverified · axioms unavailable

```lean
theorem entry2 : a 2=4
```

- `entry3` · line 60 · unverified · axioms unavailable

```lean
theorem entry3 : a 3=10
```

- `entry4` · line 63 · unverified · axioms unavailable

```lean
theorem entry4 : a 4=16
```

- `entry5` · line 66 · unverified · axioms unavailable

```lean
theorem entry5 : a 5=37
```

- `entry6` · line 69 · unverified · axioms unavailable

```lean
theorem entry6 : a 6=58
```

- `entry7` · line 72 · unverified · axioms unavailable

```lean
theorem entry7 : a 7=64
```

- `entry8` · line 75 · unverified · axioms unavailable

```lean
theorem entry8 : a 8=130
```

- `entry9` · line 78 · unverified · axioms unavailable

```lean
theorem entry9 : a 9=148
```

- `entry10` · line 81 · unverified · axioms unavailable

```lean
theorem entry10 : a 10=232
```

- `entry11` · line 84 · unverified · axioms unavailable

```lean
theorem entry11 : a 11=256
```

- `entry12` · line 87 · unverified · axioms unavailable

```lean
theorem entry12 : a 12=445
```

- `entry13` · line 90 · unverified · axioms unavailable

```lean
theorem entry13 : a 13=520
```

- `entry14` · line 93 · unverified · axioms unavailable

```lean
theorem entry14 : a 14=592
```

- `entry15` · line 96 · unverified · axioms unavailable

```lean
theorem entry15 : a 15=928
```

- `entry16` · line 99 · unverified · axioms unavailable

```lean
theorem entry16 : a 16=1024
```

- `entry17` · line 102 · unverified · axioms unavailable

```lean
theorem entry17 : a 17=1780
```

- `entry18` · line 105 · unverified · axioms unavailable

```lean
theorem entry18 : a 18=2080
```

- `entry19` · line 108 · unverified · axioms unavailable

```lean
theorem entry19 : a 19=2368
```

- `entry20` · line 111 · unverified · axioms unavailable

```lean
theorem entry20 : a 20=3712
```

- `entry21` · line 114 · unverified · axioms unavailable

```lean
theorem entry21 : a 21=4096
```

- `entry22` · line 117 · unverified · axioms unavailable

```lean
theorem entry22 : a 22=7120
```

- `entry23` · line 120 · unverified · axioms unavailable

```lean
theorem entry23 : a 23=8320
```

- `entry24` · line 123 · unverified · axioms unavailable

```lean
theorem entry24 : a 24=9472
```

- `entry25` · line 126 · unverified · axioms unavailable

```lean
theorem entry25 : a 25=14848
```

- `entry26` · line 129 · unverified · axioms unavailable

```lean
theorem entry26 : a 26=16384
```

- `entry27` · line 132 · unverified · axioms unavailable

```lean
theorem entry27 : a 27=28480
```

- `entry28` · line 135 · unverified · axioms unavailable

```lean
theorem entry28 : a 28=33280
```

- `entry29` · line 138 · unverified · axioms unavailable

```lean
theorem entry29 : a 29=37888
```

- `entry30` · line 141 · unverified · axioms unavailable

```lean
theorem entry30 : a 30=59392
```

- `entry31` · line 144 · unverified · axioms unavailable

```lean
theorem entry31 : a 31=65536
```

- `recurrence_through31` · line 152 · unverified · axioms unavailable

```lean
theorem recurrence_through31 (n : ℕ) (hn : 13≤n) (hu : n≤31) : a n=4*a (n-5)
```

### [`BoundedTest.lean`](lean/BoundedTest.lean)

**verified (not standalone, imports `Finite.lean`).**

- `ThreeSquareSpread.inner_loop` · line 54 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
  (forIn L init fun y s =>
        if ThreeSquareSpread.Good n z y then
          pure
            (ForInStep.yield
              (some (min (s.getD (ThreeSquareSpread.root n z y - z)) (ThreeSquareSpread.root n z y - z))))
        else pure (ForInStep.yield s)).run =
    List.foldl (ThreeSquareSpread.cell n z) init L
```

- `ThreeSquareSpread.spread_eq` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_eq (n : ℕ) :
  OMA.S_oeis_a395008.spread n = List.foldl (ThreeSquareSpread.row n) none (ThreeSquareSpread.zs n)
```

- `ThreeSquareSpread.cell_attains` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.cell_attains (n z y w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.cell n z s y) w ↔
    ThreeSquareSpread.Attains s w ∨ ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.row_attains` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.row_attains (n z w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.row n s z) w ↔
    ThreeSquareSpread.Attains s w ∨
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.scan_attains` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.scan_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔
    ∃ z ∈ ThreeSquareSpread.zs n,
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.spread_attains` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔ ∃ x y z, ThreeSquareSpread.Rep n x y z ∧ x - z ≤ w
```

- `ThreeSquareSpread.even_of_rep` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.even_of_rep {n x y z : ℕ} (h : ThreeSquareSpread.Rep (4 * n) x y z) :
  x = 2 * (x / 2) ∧ y = 2 * (y / 2) ∧ z = 2 * (z / 2)
```

- `ThreeSquareSpread.four_attains` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.four_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread (4 * n)) w ↔
    ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) (w / 2)
```

- `ThreeSquareSpread.spread_four` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_four (n : ℕ) :
  OMA.S_oeis_a395008.spread (4 * n) = Option.map (fun x => 2 * x) (OMA.S_oeis_a395008.spread n)
```

- `ThreeSquareSpread.records_eq` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.records_eq (b : ℕ) : OMA.S_oeis_a395008.recordsThrough b = (ThreeSquareSpread.F b).2
```

- `ThreeSquareSpread.F_succ` · line 226 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.F_succ (b : ℕ) : ThreeSquareSpread.F (b + 1) = ThreeSquareSpread.stp (ThreeSquareSpread.F b) (b + 1)
```

- `ThreeSquareSpread.mem_stp` · line 231 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (ThreeSquareSpread.stp st k).2) : x ∈ st.2 ∨ x = k
```

- `ThreeSquareSpread.mem_stp_of_mem` · line 239 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (ThreeSquareSpread.stp st k).2
```

- `ThreeSquareSpread.le_of_mem_F` · line 247 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.le_of_mem_F (b x : ℕ) : x ∈ (ThreeSquareSpread.F b).2 → x ≤ b
```

- `ThreeSquareSpread.step_peak` · line 260 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.step_peak (s : ℕ × Array ℕ) (k : ℕ) :
  (ThreeSquareSpread.stp s k).1 = max s.1 (ThreeSquareSpread.width k)
```

- `ThreeSquareSpread.peak_lt` · line 269 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.peak_lt (b r : ℕ) :
  (ThreeSquareSpread.F b).1 < r ↔ 0 < r ∧ ∀ (i : ℕ), 0 < i → i ≤ b → ThreeSquareSpread.width i < r
```

- `ThreeSquareSpread.record_iff` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_iff {k : ℕ} (hk : 0 < k) :
  ThreeSquareSpread.Record k ↔
    0 < ThreeSquareSpread.width k ∧ ∀ (i : ℕ), 0 < i → i < k → ThreeSquareSpread.width i < ThreeSquareSpread.width k
```

- `ThreeSquareSpread.width_four` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_four (n : ℕ) : ThreeSquareSpread.width (4 * n) = 2 * ThreeSquareSpread.width n
```

- `ThreeSquareSpread.width_scale` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_scale (b t : ℕ) : ThreeSquareSpread.width (4 ^ t * b) = 2 ^ t * ThreeSquareSpread.width b
```

- `ThreeSquareSpread.width_sq_le` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_sq_le (n : ℕ) : ThreeSquareSpread.width n ^ 2 ≤ n
```

- `ThreeSquareSpread.width_power_four` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_power_four (t : ℕ) : ThreeSquareSpread.width (4 ^ t) = 2 ^ t
```

- `ThreeSquareSpread.power_four_record` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.power_four_record (t : ℕ) : 4 ^ t ∈ OMA.S_oeis_a395008.recordsThrough (4 ^ t)
```

- `ThreeSquareSpread.infinitely_many_records` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.infinitely_many_records : {k | k ∈ OMA.S_oeis_a395008.recordsThrough k}.Infinite
```

- `ThreeSquareSpread.record_does_not_always_scale` · line 353 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_does_not_always_scale :
  10 ∈ OMA.S_oeis_a395008.recordsThrough 10 ∧ 40 ∉ OMA.S_oeis_a395008.recordsThrough 40
```

- `ThreeSquareSpread.record_four_imp_record` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_four_imp_record (n : ℕ) (hn : 0 < n) (hr : 4 * n ∈ OMA.S_oeis_a395008.recordsThrough (4 * n)) :
  n ∈ OMA.S_oeis_a395008.recordsThrough n
```

- `ThreeSquareSpread.sequence_upper_bound` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.sequence_upper_bound (n : ℕ) : OMA.S_oeis_a395008.a n ≤ 4 ^ (n - 1)
```

- `ThreeSquareSpread.sequence_strictMono` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.sequence_strictMono : StrictMono fun i => OMA.S_oeis_a395008.a (i + 1)
```

- `ThreeSquareSpread.mem_F_iff` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (ThreeSquareSpread.F b).2 ↔ k ∈ (ThreeSquareSpread.F k).2
```

- `ThreeSquareSpread.chunk1` · line 392 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk1 :
  List.foldl ThreeSquareSpread.stp (0, #[]) (List.range' 1 80) = (8, #[1, 4, 10, 16, 37, 58, 64])
```

- `ThreeSquareSpread.chunk2` · line 397 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk2 :
  List.foldl ThreeSquareSpread.stp (8, #[1, 4, 10, 16, 37, 58, 64]) (List.range' 81 60) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130])
```

- `ThreeSquareSpread.chunk3` · line 402 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk3 :
  List.foldl ThreeSquareSpread.stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) (List.range' 141 50) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `ThreeSquareSpread.chunk4` · line 407 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk4 :
  List.foldl ThreeSquareSpread.stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) (List.range' 191 40) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `ThreeSquareSpread.chunk5` · line 412 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk5 :
  List.foldl ThreeSquareSpread.stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) (List.range' 231 35) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk6` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk6 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 266 30) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk7` · line 422 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk7 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 296 30) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk8` · line 427 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk8 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 326 25) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk9` · line 432 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk9 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 351 25) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk10` · line 437 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk10 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 376 20) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk11` · line 442 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk11 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 396 20) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk12` · line 447 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk12 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 416 15) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

63 more declarations are in [`BoundedTest.lean`](lean/BoundedTest.lean).

### [`Bounds.lean`](lean/unverified/Bounds.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `narrow_width` · line 7 · unverified · axioms unavailable

```lean
theorem narrow_width (n : ℕ) (hn : Narrow n) : 148*(width n)^2 ≤ 81*n
```

- `narrow_mul_square` · line 14 · unverified · axioms unavailable

```lean
theorem narrow_mul_square {m : ℕ} (hm : Narrow m) (d : ℕ) : Narrow (m*d^2)
```

- `seed_445` · line 20 · unverified · axioms unavailable

```lean
private theorem seed_445 : width 445 = 17
```

- `seed_130` · line 21 · unverified · axioms unavailable

```lean
private theorem seed_130 : width 130 = 9
```

- `seed_148` · line 22 · unverified · axioms unavailable

```lean
private theorem seed_148 : width 148 = 12
```

- `seed_232` · line 23 · unverified · axioms unavailable

```lean
private theorem seed_232 : width 232 = 14
```

- `seed_256` · line 24 · unverified · axioms unavailable

```lean
private theorem seed_256 : width 256 = 16
```

- `lower_envelope` · line 26 · unverified · axioms unavailable

```lean
theorem lower_envelope (n : ℕ) (hn : 445 < n) :
    ∃ b, 0 < b ∧ b < n ∧ 81*n ≤ 148*(width b)^2
```

- `not_record_of_narrow` · line 45 · unverified · axioms unavailable

```lean
theorem not_record_of_narrow {n : ℕ} (hn : 445 < n) (h : Narrow n) : ¬ Record n
```

- `finite_check` · line 133 · unverified · axioms unavailable

```lean
private theorem finite_check : ∀ i : Fin 1259, 0 < i.val → i.val % 4 ≠ 0 →
    i.val % 8 ≠ 7 → i.val ∉ exceptions → valid i.val codes[i.val]!
```

- `small_narrow` · line 136 · unverified · axioms unavailable

```lean
theorem small_narrow {n : ℕ} (hn : 0 < n) (hu : n ≤ 1258) (h4 : ¬ 4 ∣ n)
    (h8 : n%8 ≠ 7) (he : n ∉ exceptions) : Narrow n
```

- `bad_values` · line 143 · unverified · axioms unavailable

```lean
private theorem bad_values : exceptions.all (fun n => decide (81*n < 148*(width n)^2)) = true
```

- `exception_not_narrow` · line 146 · unverified · axioms unavailable

```lean
theorem exception_not_narrow {n : ℕ} (h : n ∈ exceptions) : ¬ Narrow n
```

- `exception_not_record` · line 150 · unverified · axioms unavailable

```lean
theorem exception_not_record {n : ℕ} (hg : 445 < n) (h : n ∈ exceptions) : ¬ Record n
```

- `rep_mod_eight` · line 172 · unverified · axioms unavailable

```lean
private theorem rep_mod_eight {n x y z : ℕ} (h : Rep n x y z) : n%8 ≠ 7
```

- `record_mod_eight` · line 179 · unverified · axioms unavailable

```lean
theorem record_mod_eight {n : ℕ} (hn : 0 < n) (hr : Record n) : n%8≠7
```

- `odd_prime_square_mod_eight` · line 187 · unverified · axioms unavailable

```lean
theorem odd_prime_square_mod_eight {p : ℕ} (hp : p.Prime) (h2 : p≠2) :
    p^2 ≡ 1 [MOD 8]
```

### [`BoundsTest.lean`](lean/BoundsTest.lean)

**verified.**

- `ThreeSquareSpread.inner_loop` · line 53 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
  (forIn L init fun y s =>
        if ThreeSquareSpread.Good n z y then
          pure
            (ForInStep.yield
              (some (min (s.getD (ThreeSquareSpread.root n z y - z)) (ThreeSquareSpread.root n z y - z))))
        else pure (ForInStep.yield s)).run =
    List.foldl (ThreeSquareSpread.cell n z) init L
```

- `ThreeSquareSpread.spread_eq` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_eq (n : ℕ) :
  OMA.S_oeis_a395008.spread n = List.foldl (ThreeSquareSpread.row n) none (ThreeSquareSpread.zs n)
```

- `ThreeSquareSpread.cell_attains` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.cell_attains (n z y w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.cell n z s y) w ↔
    ThreeSquareSpread.Attains s w ∨ ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.row_attains` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.row_attains (n z w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.row n s z) w ↔
    ThreeSquareSpread.Attains s w ∨
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.scan_attains` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.scan_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔
    ∃ z ∈ ThreeSquareSpread.zs n,
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.spread_attains` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔ ∃ x y z, ThreeSquareSpread.Rep n x y z ∧ x - z ≤ w
```

- `ThreeSquareSpread.even_of_rep` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.even_of_rep {n x y z : ℕ} (h : ThreeSquareSpread.Rep (4 * n) x y z) :
  x = 2 * (x / 2) ∧ y = 2 * (y / 2) ∧ z = 2 * (z / 2)
```

- `ThreeSquareSpread.four_attains` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.four_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread (4 * n)) w ↔
    ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) (w / 2)
```

- `ThreeSquareSpread.spread_four` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_four (n : ℕ) :
  OMA.S_oeis_a395008.spread (4 * n) = Option.map (fun x => 2 * x) (OMA.S_oeis_a395008.spread n)
```

- `ThreeSquareSpread.records_eq` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.records_eq (b : ℕ) : OMA.S_oeis_a395008.recordsThrough b = (ThreeSquareSpread.F b).2
```

- `ThreeSquareSpread.F_succ` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.F_succ (b : ℕ) : ThreeSquareSpread.F (b + 1) = ThreeSquareSpread.stp (ThreeSquareSpread.F b) (b + 1)
```

- `ThreeSquareSpread.mem_stp` · line 230 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (ThreeSquareSpread.stp st k).2) : x ∈ st.2 ∨ x = k
```

- `ThreeSquareSpread.mem_stp_of_mem` · line 238 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (ThreeSquareSpread.stp st k).2
```

- `ThreeSquareSpread.le_of_mem_F` · line 246 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.le_of_mem_F (b x : ℕ) : x ∈ (ThreeSquareSpread.F b).2 → x ≤ b
```

- `ThreeSquareSpread.step_peak` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.step_peak (s : ℕ × Array ℕ) (k : ℕ) :
  (ThreeSquareSpread.stp s k).1 = max s.1 (ThreeSquareSpread.width k)
```

- `ThreeSquareSpread.peak_lt` · line 268 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.peak_lt (b r : ℕ) :
  (ThreeSquareSpread.F b).1 < r ↔ 0 < r ∧ ∀ (i : ℕ), 0 < i → i ≤ b → ThreeSquareSpread.width i < r
```

- `ThreeSquareSpread.record_iff` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_iff {k : ℕ} (hk : 0 < k) :
  ThreeSquareSpread.Record k ↔
    0 < ThreeSquareSpread.width k ∧ ∀ (i : ℕ), 0 < i → i < k → ThreeSquareSpread.width i < ThreeSquareSpread.width k
```

- `ThreeSquareSpread.width_four` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_four (n : ℕ) : ThreeSquareSpread.width (4 * n) = 2 * ThreeSquareSpread.width n
```

- `ThreeSquareSpread.width_scale` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_scale (b t : ℕ) : ThreeSquareSpread.width (4 ^ t * b) = 2 ^ t * ThreeSquareSpread.width b
```

- `ThreeSquareSpread.narrow_width` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.narrow_width (n : ℕ) (hn : ThreeSquareSpread.Narrow n) : 148 * ThreeSquareSpread.width n ^ 2 ≤ 81 * n
```

- `ThreeSquareSpread.narrow_mul_square` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.narrow_mul_square {m : ℕ} (hm : ThreeSquareSpread.Narrow m) (d : ℕ) :
  ThreeSquareSpread.Narrow (m * d ^ 2)
```

- `ThreeSquareSpread.seed_445` · line 329 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.seed_445 : ThreeSquareSpread.width 445 = 17
```

- `ThreeSquareSpread.seed_130` · line 330 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.seed_130 : ThreeSquareSpread.width 130 = 9
```

- `ThreeSquareSpread.seed_148` · line 331 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.seed_148 : ThreeSquareSpread.width 148 = 12
```

- `ThreeSquareSpread.seed_232` · line 332 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.seed_232 : ThreeSquareSpread.width 232 = 14
```

- `ThreeSquareSpread.seed_256` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.seed_256 : ThreeSquareSpread.width 256 = 16
```

- `ThreeSquareSpread.lower_envelope` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.lower_envelope (n : ℕ) (hn : 445 < n) :
  ∃ b, 0 < b ∧ b < n ∧ 81 * n ≤ 148 * ThreeSquareSpread.width b ^ 2
```

- `ThreeSquareSpread.not_record_of_narrow` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.not_record_of_narrow {n : ℕ} (hn : 445 < n) (h : ThreeSquareSpread.Narrow n) :
  ¬ThreeSquareSpread.Record n
```

- `ThreeSquareSpread.finite_check` · line 442 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.finite_check (i : Fin 1259) :
  0 < ↑i →
    ↑i % 4 ≠ 0 →
      ↑i % 8 ≠ 7 → ↑i ∉ ThreeSquareSpread.exceptions → ThreeSquareSpread.valid (↑i) ThreeSquareSpread.codes[↑i]!
```

- `ThreeSquareSpread.small_narrow` · line 445 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.small_narrow {n : ℕ} (hn : 0 < n) (hu : n ≤ 1258) (h4 : ¬4 ∣ n) (h8 : n % 8 ≠ 7)
  (he : n ∉ ThreeSquareSpread.exceptions) : ThreeSquareSpread.Narrow n
```

- `ThreeSquareSpread.bad_values` · line 452 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.bad_values :
  (ThreeSquareSpread.exceptions.all fun n => decide (81 * n < 148 * ThreeSquareSpread.width n ^ 2)) = true
```

- `ThreeSquareSpread.exception_not_narrow` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.exception_not_narrow {n : ℕ} (h : n ∈ ThreeSquareSpread.exceptions) : ¬ThreeSquareSpread.Narrow n
```

- `ThreeSquareSpread.exception_not_record` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.exception_not_record {n : ℕ} (hg : 445 < n) (h : n ∈ ThreeSquareSpread.exceptions) :
  ¬ThreeSquareSpread.Record n
```

- `ThreeSquareSpread.rep_mod_eight` · line 481 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.rep_mod_eight {n x y z : ℕ} (h : ThreeSquareSpread.Rep n x y z) : n % 8 ≠ 7
```

- `ThreeSquareSpread.record_mod_eight` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_mod_eight {n : ℕ} (hn : 0 < n) (hr : ThreeSquareSpread.Record n) : n % 8 ≠ 7
```

- `ThreeSquareSpread.odd_prime_square_mod_eight` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.odd_prime_square_mod_eight {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) : p ^ 2 ≡ 1 [MOD 8]
```

### [`CheckNames.lean`](lean/unverified/CheckNames.lean)

**unverified — fails.**

First error

> Unknown constant `Int.emod_modEq`

No named theorems or lemmas found.

### [`Combined.lean`](lean/unverified/Combined.lean)

**unverified — fails.**

First error

> Type mismatch
>   StrictMono.strictMonoOn (pow_right_strictMono₀ (of_decide_eq_true (id (Eq.refl true))))
> has type
>   ∀ (s : Set ℕ), StrictMonoOn (fun x => 4 ^ x) s
> but is expected to have type
>   StrictMonoOn (fun t => 4 ^ t) {n | ∀ (hf : {k | k ∈ recordsThrough k}.Finite), n < hf.toFinset.card}

- `inner_loop` · line 53 · unverified · axioms unavailable

```lean
private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init
```

- `spread_eq` · line 62 · unverified · axioms unavailable

```lean
theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none
```

- `cell_attains` · line 79 · unverified · axioms unavailable

```lean
private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w
```

- `row_attains` · line 85 · unverified · axioms unavailable

```lean
private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `scan_attains` · line 93 · unverified · axioms unavailable

```lean
theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `spread_attains` · line 108 · unverified · axioms unavailable

```lean
theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w
```

- `even_of_rep` · line 142 · unverified · axioms unavailable

```lean
private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2)
```

- `four_attains` · line 155 · unverified · axioms unavailable

```lean
theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2)
```

- `spread_four` · line 174 · unverified · axioms unavailable

```lean
theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·)
```

- `records_eq` · line 208 · unverified · axioms unavailable

```lean
theorem records_eq (b : ℕ) : recordsThrough b = (F b).2
```

- `F_succ` · line 225 · unverified · axioms unavailable

```lean
theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1)
```

- `mem_stp` · line 230 · unverified · axioms unavailable

```lean
theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k
```

- `mem_stp_of_mem` · line 238 · unverified · axioms unavailable

```lean
theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2
```

- `le_of_mem_F` · line 246 · unverified · axioms unavailable

```lean
theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b
```

- `step_peak` · line 259 · unverified · axioms unavailable

```lean
theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k)
```

- `peak_lt` · line 268 · unverified · axioms unavailable

```lean
theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r
```

- `record_iff` · line 285 · unverified · axioms unavailable

```lean
theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k
```

- `width_four` · line 298 · unverified · axioms unavailable

```lean
theorem width_four (n : ℕ) : width (4*n) = 2*width n
```

- `width_scale` · line 303 · unverified · axioms unavailable

```lean
theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b
```

- `width_sq_le` · line 314 · unverified · axioms unavailable

```lean
theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n
```

- `width_power_four` · line 330 · unverified · axioms unavailable

```lean
theorem width_power_four (t : ℕ) : width (4^t) = 2^t
```

- `power_four_record` · line 334 · unverified · axioms unavailable

```lean
theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t)
```

- `infinitely_many_records` · line 344 · unverified · axioms unavailable

```lean
theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k}
```

- `record_does_not_always_scale` · line 352 · unverified · axioms unavailable

```lean
theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40
```

- `record_four_imp_record` · line 355 · unverified · axioms unavailable

```lean
theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n
```

- `sequence_upper_bound` · line 365 · unverified · axioms unavailable

```lean
theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1)
```

- `sequence_strictMono` · line 371 · unverified · axioms unavailable

```lean
theorem sequence_strictMono : StrictMono (fun i => a (i+1))
```

### [`Connection.lean`](lean/unverified/Connection.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `width_bound_mod_three` · line 5 · unverified · axioms unavailable

```lean
theorem width_bound_mod_three {n : ℕ} (hn : n%3=2)
    (hex : ∀ y : ℕ, n ≠ 5*y^2) : 2*(width n)^2 ≤ n
```

- `half_lower_envelope` · line 20 · unverified · axioms unavailable

```lean
theorem half_lower_envelope (n : ℕ) (hn : 256 < n) :
    ∃ b : ℕ, 0 < b ∧ b < n ∧ n ≤ 2*(width b)^2
```

- `not_record_mod_three` · line 49 · unverified · axioms unavailable

```lean
theorem not_record_mod_three {n : ℕ} (hg : 256 < n) (hn : n%3=2)
    (hex : ∀ y : ℕ, n ≠ 5*y^2) : n ∉ recordsThrough n
```

- `width_bound_nine` · line 58 · unverified · axioms unavailable

```lean
theorem width_bound_nine {n : ℕ} (hdiv : 9 ∣ n) : 2*(width n)^2 ≤ n
```

- `not_record_nine` · line 84 · unverified · axioms unavailable

```lean
theorem not_record_nine {n : ℕ} (hg : 256 < n) (hdiv : 9 ∣ n) :
    n ∉ recordsThrough n
```

### [`DenominatorObstruction.lean`](lean/DenominatorObstruction.lean)

**verified.**

- `DenominatorObstruction.integral_column` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.integral_column {D t : ℤ} {a b u : Fin 3 → ℤ}
  (h : ∀ (i : Fin 3), D * u i = a i * (1 + D * t) + D * b i) : ∃ c, ∀ (i : Fin 3), a i = D * c i
```

- `DenominatorObstruction.integral_unit_vector` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.integral_unit_vector {a b c : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
  a = 1 ∧ b = 0 ∧ c = 0 ∨
    a = -1 ∧ b = 0 ∧ c = 0 ∨
      a = 0 ∧ b = 1 ∧ c = 0 ∨ a = 0 ∧ b = -1 ∧ c = 0 ∨ a = 0 ∧ b = 0 ∧ c = 1 ∨ a = 0 ∧ b = 0 ∧ c = -1
```

- `DenominatorObstruction.small_coordinates` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.small_coordinates {D v w : ℤ} (hD : 0 ≤ D) (h : v ^ 2 + w ^ 2 = D ^ 2) : |v| ≤ D ∧ |w| ≤ D
```

- `DenominatorObstruction.span_lower` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.span_lower {x D u v w : ℤ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hn : u ^ 2 + v ^ 2 + w ^ 2 = x ^ 2 + D ^ 2)
  (hu : |u| = x) : x - D ≤ DenominatorObstruction.span u v w
```

- `DenominatorObstruction.forced_coordinate` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.forced_coordinate {x : ℤ} (hx : 0 ≤ x) {a b u : Fin 3 → ℤ} (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
  (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0) (hu : ∀ (i : Fin 3), u i = a i * x + b i) :
  |u 0| = x ∨ |u 1| = x ∨ |u 2| = x
```

- `DenominatorObstruction.span_symmetric_one` · line 60 · verified · axioms `propext`

```lean
DenominatorObstruction.span_symmetric_one (u v w : ℤ) :
  DenominatorObstruction.span v u w = DenominatorObstruction.span u v w
```

- `DenominatorObstruction.span_symmetric_two` · line 62 · verified · axioms `propext`

```lean
DenominatorObstruction.span_symmetric_two (u v w : ℤ) :
  DenominatorObstruction.span w v u = DenominatorObstruction.span u v w
```

- `DenominatorObstruction.denominator_lower_bound` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.denominator_lower_bound {D t : ℤ} (hD : 0 < D) (ht : 0 ≤ t) {a b u : Fin 3 → ℤ}
  (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = D ^ 2) (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = D ^ 2)
  (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0) (hu : ∀ (i : Fin 3), D * u i = a i * (1 + D * t) + D * b i) :
  1 + D * t - D ≤ DenominatorObstruction.span (u 0) (u 1) (u 2)
```

- `DenominatorObstruction.denominator_not_narrow` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
DenominatorObstruction.denominator_not_narrow {D t : ℤ} (hD : 0 < D) (ht : 5 ≤ t) {a b u : Fin 3 → ℤ}
  (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = D ^ 2) (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = D ^ 2)
  (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0) (hu : ∀ (i : Fin 3), D * u i = a i * (1 + D * t) + D * b i) :
  81 * ((1 + D * t) ^ 2 + D ^ 2) < 148 * DenominatorObstruction.span (u 0) (u 1) (u 2) ^ 2
```

- `ModThreeSpread.no_three_reflection_mod_one` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.no_three_reflection_mod_one {x y z : ℤ} (hn : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 1) : ¬3 ∣ x + y + z
```

### [`Eventual.lean`](lean/unverified/Eventual.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `tail_scaling_from_finite_cores` · line 6 · unverified · axioms unavailable

```lean
theorem tail_scaling_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ K : ℕ, 0 < K ∧ Record K ∧ ∀ k, 4*K ≤ k →
      (Record k ↔ ∃ m, K ≤ m ∧ Record m ∧ k=4*m)
```

- `count_tail_scaled` · line 65 · unverified · axioms unavailable

```lean
theorem count_tail_scaled {p : ℕ → Prop} [DecidablePred p]
    (K : ℕ) (h : ∀ k, 4*K ≤ k → (p k ↔ ∃ j, K ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : K ≤ m) :
    Nat.count p (4 * m) + Nat.count p K = Nat.count p m + Nat.count p (4*K)
```

- `eventual_period_from_finite_cores` · line 111 · unverified · axioms unavailable

```lean
theorem eventual_period_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ h N : ℕ, 0 < h ∧ ∀ n, N ≤ n → a (n+h)=4*a n
```

### [`EventualTest.lean`](lean/EventualTest.lean)

**verified.**

- `ThreeSquareSpread.inner_loop` · line 53 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
  (forIn L init fun y s =>
        if ThreeSquareSpread.Good n z y then
          pure
            (ForInStep.yield
              (some (min (s.getD (ThreeSquareSpread.root n z y - z)) (ThreeSquareSpread.root n z y - z))))
        else pure (ForInStep.yield s)).run =
    List.foldl (ThreeSquareSpread.cell n z) init L
```

- `ThreeSquareSpread.spread_eq` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_eq (n : ℕ) :
  OMA.S_oeis_a395008.spread n = List.foldl (ThreeSquareSpread.row n) none (ThreeSquareSpread.zs n)
```

- `ThreeSquareSpread.cell_attains` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.cell_attains (n z y w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.cell n z s y) w ↔
    ThreeSquareSpread.Attains s w ∨ ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.row_attains` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.row_attains (n z w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.row n s z) w ↔
    ThreeSquareSpread.Attains s w ∨
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.scan_attains` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.scan_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔
    ∃ z ∈ ThreeSquareSpread.zs n,
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.spread_attains` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔ ∃ x y z, ThreeSquareSpread.Rep n x y z ∧ x - z ≤ w
```

- `ThreeSquareSpread.even_of_rep` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.even_of_rep {n x y z : ℕ} (h : ThreeSquareSpread.Rep (4 * n) x y z) :
  x = 2 * (x / 2) ∧ y = 2 * (y / 2) ∧ z = 2 * (z / 2)
```

- `ThreeSquareSpread.four_attains` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.four_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread (4 * n)) w ↔
    ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) (w / 2)
```

- `ThreeSquareSpread.spread_four` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_four (n : ℕ) :
  OMA.S_oeis_a395008.spread (4 * n) = Option.map (fun x => 2 * x) (OMA.S_oeis_a395008.spread n)
```

- `ThreeSquareSpread.records_eq` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.records_eq (b : ℕ) : OMA.S_oeis_a395008.recordsThrough b = (ThreeSquareSpread.F b).2
```

- `ThreeSquareSpread.F_succ` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.F_succ (b : ℕ) : ThreeSquareSpread.F (b + 1) = ThreeSquareSpread.stp (ThreeSquareSpread.F b) (b + 1)
```

- `ThreeSquareSpread.mem_stp` · line 230 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (ThreeSquareSpread.stp st k).2) : x ∈ st.2 ∨ x = k
```

- `ThreeSquareSpread.mem_stp_of_mem` · line 238 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (ThreeSquareSpread.stp st k).2
```

- `ThreeSquareSpread.le_of_mem_F` · line 246 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.le_of_mem_F (b x : ℕ) : x ∈ (ThreeSquareSpread.F b).2 → x ≤ b
```

- `ThreeSquareSpread.step_peak` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.step_peak (s : ℕ × Array ℕ) (k : ℕ) :
  (ThreeSquareSpread.stp s k).1 = max s.1 (ThreeSquareSpread.width k)
```

- `ThreeSquareSpread.peak_lt` · line 268 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.peak_lt (b r : ℕ) :
  (ThreeSquareSpread.F b).1 < r ↔ 0 < r ∧ ∀ (i : ℕ), 0 < i → i ≤ b → ThreeSquareSpread.width i < r
```

- `ThreeSquareSpread.record_iff` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_iff {k : ℕ} (hk : 0 < k) :
  ThreeSquareSpread.Record k ↔
    0 < ThreeSquareSpread.width k ∧ ∀ (i : ℕ), 0 < i → i < k → ThreeSquareSpread.width i < ThreeSquareSpread.width k
```

- `ThreeSquareSpread.width_four` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_four (n : ℕ) : ThreeSquareSpread.width (4 * n) = 2 * ThreeSquareSpread.width n
```

- `ThreeSquareSpread.width_scale` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_scale (b t : ℕ) : ThreeSquareSpread.width (4 ^ t * b) = 2 ^ t * ThreeSquareSpread.width b
```

- `ThreeSquareSpread.width_sq_le` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_sq_le (n : ℕ) : ThreeSquareSpread.width n ^ 2 ≤ n
```

- `ThreeSquareSpread.width_power_four` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_power_four (t : ℕ) : ThreeSquareSpread.width (4 ^ t) = 2 ^ t
```

- `ThreeSquareSpread.power_four_record` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.power_four_record (t : ℕ) : 4 ^ t ∈ OMA.S_oeis_a395008.recordsThrough (4 ^ t)
```

- `ThreeSquareSpread.infinitely_many_records` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.infinitely_many_records : {k | k ∈ OMA.S_oeis_a395008.recordsThrough k}.Infinite
```

- `ThreeSquareSpread.record_does_not_always_scale` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_does_not_always_scale :
  10 ∈ OMA.S_oeis_a395008.recordsThrough 10 ∧ 40 ∉ OMA.S_oeis_a395008.recordsThrough 40
```

- `ThreeSquareSpread.record_four_imp_record` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_four_imp_record (n : ℕ) (hn : 0 < n) (hr : 4 * n ∈ OMA.S_oeis_a395008.recordsThrough (4 * n)) :
  n ∈ OMA.S_oeis_a395008.recordsThrough n
```

- `ThreeSquareSpread.sequence_upper_bound` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.sequence_upper_bound (n : ℕ) : OMA.S_oeis_a395008.a n ≤ 4 ^ (n - 1)
```

- `ThreeSquareSpread.sequence_strictMono` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.sequence_strictMono : StrictMono fun i => OMA.S_oeis_a395008.a (i + 1)
```

- `ThreeSquareSpread.tail_scaling_from_finite_cores` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.tail_scaling_from_finite_cores {B : ℕ}
  (hfree : ∀ (n : ℕ), B < n → ¬4 ∣ n → ¬ThreeSquareSpread.Record n) :
  ∃ K,
    0 < K ∧
      ThreeSquareSpread.Record K ∧
        ∀ (k : ℕ), 4 * K ≤ k → (ThreeSquareSpread.Record k ↔ ∃ m, K ≤ m ∧ ThreeSquareSpread.Record m ∧ k = 4 * m)
```

- `ThreeSquareSpread.count_tail_scaled` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.count_tail_scaled {p : ℕ → Prop} [DecidablePred p] (K : ℕ)
  (h : ∀ (k : ℕ), 4 * K ≤ k → (p k ↔ ∃ j, K ≤ j ∧ p j ∧ k = 4 * j)) (m : ℕ) (hm : K ≤ m) :
  Nat.count p (4 * m) + Nat.count p K = Nat.count p m + Nat.count p (4 * K)
```

- `ThreeSquareSpread.eventual_period_from_finite_cores` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.eventual_period_from_finite_cores {B : ℕ}
  (hfree : ∀ (n : ℕ), B < n → ¬4 ∣ n → ¬ThreeSquareSpread.Record n) :
  ∃ h N, 0 < h ∧ ∀ (n : ℕ), N ≤ n → OMA.S_oeis_a395008.a (n + h) = 4 * OMA.S_oeis_a395008.a n
```

### [`ExtraModThree.lean`](lean/unverified/ExtraModThree.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `five_odd_prime_narrow` · line 4 · unverified · axioms unavailable

```lean
theorem five_odd_prime_narrow {p : ℕ} (hp : p.Prime) (h2 : p≠2) : Narrow (5*p^2)
```

- `five_odd_square_narrow` · line 13 · unverified · axioms unavailable

```lean
theorem five_odd_square_narrow {y : ℕ} (hy : 1 < y) (hodd : ¬2 ∣ y) : Narrow (5*y^2)
```

- `not_record_mod_three_two` · line 19 · unverified · axioms unavailable

```lean
theorem not_record_mod_three_two {n : ℕ} (hg : 445 < n) (hn : n%3=2)
    (h4 : ¬4 ∣ n) : n ∉ recordsThrough n
```

- `no_record_mod_three_two` · line 38 · unverified · axioms unavailable

```lean
theorem no_record_mod_three_two (n : ℕ) (hn : n%3=2) : n ∉ recordsThrough n
```

### [`ExtraTest.lean`](lean/unverified/ExtraTest.lean)

**unverified (not standalone, imports `SmallCoreLifting.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallCoreLifting'

- `inner_loop` · line 52 · unverified · axioms unavailable

```lean
private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init
```

- `spread_eq` · line 61 · unverified · axioms unavailable

```lean
theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none
```

- `cell_attains` · line 78 · unverified · axioms unavailable

```lean
private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w
```

- `row_attains` · line 84 · unverified · axioms unavailable

```lean
private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `scan_attains` · line 92 · unverified · axioms unavailable

```lean
theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `spread_attains` · line 107 · unverified · axioms unavailable

```lean
theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w
```

- `even_of_rep` · line 141 · unverified · axioms unavailable

```lean
private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2)
```

- `four_attains` · line 154 · unverified · axioms unavailable

```lean
theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2)
```

- `spread_four` · line 173 · unverified · axioms unavailable

```lean
theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·)
```

- `records_eq` · line 207 · unverified · axioms unavailable

```lean
theorem records_eq (b : ℕ) : recordsThrough b = (F b).2
```

- `F_succ` · line 224 · unverified · axioms unavailable

```lean
theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1)
```

- `mem_stp` · line 229 · unverified · axioms unavailable

```lean
theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k
```

- `mem_stp_of_mem` · line 237 · unverified · axioms unavailable

```lean
theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2
```

- `le_of_mem_F` · line 245 · unverified · axioms unavailable

```lean
theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b
```

- `step_peak` · line 258 · unverified · axioms unavailable

```lean
theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k)
```

- `peak_lt` · line 267 · unverified · axioms unavailable

```lean
theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r
```

- `record_iff` · line 284 · unverified · axioms unavailable

```lean
theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k
```

- `width_four` · line 297 · unverified · axioms unavailable

```lean
theorem width_four (n : ℕ) : width (4*n) = 2*width n
```

- `width_scale` · line 302 · unverified · axioms unavailable

```lean
theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b
```

- `width_sq_le` · line 313 · unverified · axioms unavailable

```lean
theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n
```

- `width_power_four` · line 329 · unverified · axioms unavailable

```lean
theorem width_power_four (t : ℕ) : width (4^t) = 2^t
```

- `power_four_record` · line 333 · unverified · axioms unavailable

```lean
theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t)
```

- `infinitely_many_records` · line 343 · unverified · axioms unavailable

```lean
theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k}
```

- `record_does_not_always_scale` · line 351 · unverified · axioms unavailable

```lean
theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40
```

- `record_four_imp_record` · line 354 · unverified · axioms unavailable

```lean
theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n
```

- `sequence_upper_bound` · line 364 · unverified · axioms unavailable

```lean
theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1)
```

- `sequence_strictMono` · line 370 · unverified · axioms unavailable

```lean
theorem sequence_strictMono : StrictMono (fun i => a (i+1))
```

- `mem_F_iff` · line 378 · unverified · axioms unavailable

```lean
theorem mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (F b).2 ↔ k ∈ (F k).2
```

- `chunk1` · line 390 · unverified · axioms unavailable

```lean
theorem chunk1 :
    (List.range' 1 80).foldl stp (0, #[]) =
    (8, #[1, 4, 10, 16, 37, 58, 64])
```

- `chunk2` · line 395 · unverified · axioms unavailable

```lean
theorem chunk2 :
    (List.range' 81 60).foldl stp (8, #[1, 4, 10, 16, 37, 58, 64]) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130])
```

- `chunk3` · line 400 · unverified · axioms unavailable

```lean
theorem chunk3 :
    (List.range' 141 50).foldl stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `chunk4` · line 405 · unverified · axioms unavailable

```lean
theorem chunk4 :
    (List.range' 191 40).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `chunk5` · line 410 · unverified · axioms unavailable

```lean
theorem chunk5 :
    (List.range' 231 35).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk6` · line 415 · unverified · axioms unavailable

```lean
theorem chunk6 :
    (List.range' 266 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk7` · line 420 · unverified · axioms unavailable

```lean
theorem chunk7 :
    (List.range' 296 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk8` · line 425 · unverified · axioms unavailable

```lean
theorem chunk8 :
    (List.range' 326 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk9` · line 430 · unverified · axioms unavailable

```lean
theorem chunk9 :
    (List.range' 351 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk10` · line 435 · unverified · axioms unavailable

```lean
theorem chunk10 :
    (List.range' 376 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk11` · line 440 · unverified · axioms unavailable

```lean
theorem chunk11 :
    (List.range' 396 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk12` · line 445 · unverified · axioms unavailable

```lean
theorem chunk12 :
    (List.range' 416 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

38 more declarations are in [`ExtraTest.lean`](lean/unverified/ExtraTest.lean).

### [`FinalSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/FinalSalvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `inner_loop` · line 58 · unverified · axioms unavailable

```lean
private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init
```

- `spread_eq` · line 67 · unverified · axioms unavailable

```lean
theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none
```

- `cell_attains` · line 84 · unverified · axioms unavailable

```lean
private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w
```

- `row_attains` · line 90 · unverified · axioms unavailable

```lean
private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `scan_attains` · line 98 · unverified · axioms unavailable

```lean
theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `spread_attains` · line 113 · unverified · axioms unavailable

```lean
theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w
```

- `even_of_rep` · line 147 · unverified · axioms unavailable

```lean
private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2)
```

- `four_attains` · line 160 · unverified · axioms unavailable

```lean
theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2)
```

- `spread_four` · line 179 · unverified · axioms unavailable

```lean
theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·)
```

- `records_eq` · line 213 · unverified · axioms unavailable

```lean
theorem records_eq (b : ℕ) : recordsThrough b = (F b).2
```

- `F_succ` · line 230 · unverified · axioms unavailable

```lean
theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1)
```

- `mem_stp` · line 235 · unverified · axioms unavailable

```lean
theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k
```

- `mem_stp_of_mem` · line 243 · unverified · axioms unavailable

```lean
theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2
```

- `le_of_mem_F` · line 251 · unverified · axioms unavailable

```lean
theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b
```

- `step_peak` · line 264 · unverified · axioms unavailable

```lean
theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k)
```

- `peak_lt` · line 273 · unverified · axioms unavailable

```lean
theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r
```

- `record_iff` · line 290 · unverified · axioms unavailable

```lean
theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k
```

- `width_four` · line 303 · unverified · axioms unavailable

```lean
theorem width_four (n : ℕ) : width (4*n) = 2*width n
```

- `width_scale` · line 308 · unverified · axioms unavailable

```lean
theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b
```

- `block0` · line 327 · unverified · axioms unavailable

```lean
theorem block0 : ∀ i : Fin 256, 1258 < 0+i.val → (0+i.val)%4≠0 → (0+i.val)%8≠7 → Valid (0+i.val) codes0[i.val]!
```

- `block1` · line 329 · unverified · axioms unavailable

```lean
theorem block1 : ∀ i : Fin 256, 1258 < 256+i.val → (256+i.val)%4≠0 → (256+i.val)%8≠7 → Valid (256+i.val) codes1[i.val]!
```

- `block2` · line 331 · unverified · axioms unavailable

```lean
theorem block2 : ∀ i : Fin 256, 1258 < 512+i.val → (512+i.val)%4≠0 → (512+i.val)%8≠7 → Valid (512+i.val) codes2[i.val]!
```

- `block3` · line 333 · unverified · axioms unavailable

```lean
theorem block3 : ∀ i : Fin 256, 1258 < 768+i.val → (768+i.val)%4≠0 → (768+i.val)%8≠7 → Valid (768+i.val) codes3[i.val]!
```

- `block4` · line 335 · unverified · axioms unavailable

```lean
theorem block4 : ∀ i : Fin 256, 1258 < 1024+i.val → (1024+i.val)%4≠0 → (1024+i.val)%8≠7 → Valid (1024+i.val) codes4[i.val]!
```

- `block5` · line 337 · unverified · axioms unavailable

```lean
theorem block5 : ∀ i : Fin 256, 1258 < 1280+i.val → (1280+i.val)%4≠0 → (1280+i.val)%8≠7 → Valid (1280+i.val) codes5[i.val]!
```

- `block6` · line 339 · unverified · axioms unavailable

```lean
theorem block6 : ∀ i : Fin 256, 1258 < 1536+i.val → (1536+i.val)%4≠0 → (1536+i.val)%8≠7 → Valid (1536+i.val) codes6[i.val]!
```

- `block7` · line 341 · unverified · axioms unavailable

```lean
theorem block7 : ∀ i : Fin 256, 1258 < 1792+i.val → (1792+i.val)%4≠0 → (1792+i.val)%8≠7 → Valid (1792+i.val) codes7[i.val]!
```

- `block8` · line 343 · unverified · axioms unavailable

```lean
theorem block8 : ∀ i : Fin 256, 1258 < 2048+i.val → (2048+i.val)%4≠0 → (2048+i.val)%8≠7 → Valid (2048+i.val) codes8[i.val]!
```

- `block9` · line 345 · unverified · axioms unavailable

```lean
theorem block9 : ∀ i : Fin 256, 1258 < 2304+i.val → (2304+i.val)%4≠0 → (2304+i.val)%8≠7 → Valid (2304+i.val) codes9[i.val]!
```

- `block10` · line 347 · unverified · axioms unavailable

```lean
theorem block10 : ∀ i : Fin 256, 1258 < 2560+i.val → (2560+i.val)%4≠0 → (2560+i.val)%8≠7 → Valid (2560+i.val) codes10[i.val]!
```

- `block11` · line 349 · unverified · axioms unavailable

```lean
theorem block11 : ∀ i : Fin 256, 1258 < 2816+i.val → (2816+i.val)%4≠0 → (2816+i.val)%8≠7 → Valid (2816+i.val) codes11[i.val]!
```

- `block12` · line 351 · unverified · axioms unavailable

```lean
theorem block12 : ∀ i : Fin 256, 1258 < 3072+i.val → (3072+i.val)%4≠0 → (3072+i.val)%8≠7 → Valid (3072+i.val) codes12[i.val]!
```

- `block13` · line 353 · unverified · axioms unavailable

```lean
theorem block13 : ∀ i : Fin 256, 1258 < 3328+i.val → (3328+i.val)%4≠0 → (3328+i.val)%8≠7 → Valid (3328+i.val) codes13[i.val]!
```

- `block14` · line 355 · unverified · axioms unavailable

```lean
theorem block14 : ∀ i : Fin 256, 1258 < 3584+i.val → (3584+i.val)%4≠0 → (3584+i.val)%8≠7 → Valid (3584+i.val) codes14[i.val]!
```

- `block15` · line 357 · unverified · axioms unavailable

```lean
theorem block15 : ∀ i : Fin 256, 1258 < 3840+i.val → (3840+i.val)%4≠0 → (3840+i.val)%8≠7 → Valid (3840+i.val) codes15[i.val]!
```

- `block16` · line 359 · unverified · axioms unavailable

```lean
theorem block16 : ∀ i : Fin 256, 1258 < 4096+i.val → (4096+i.val)%4≠0 → (4096+i.val)%8≠7 → Valid (4096+i.val) codes16[i.val]!
```

- `block17` · line 361 · unverified · axioms unavailable

```lean
theorem block17 : ∀ i : Fin 256, 1258 < 4352+i.val → (4352+i.val)%4≠0 → (4352+i.val)%8≠7 → Valid (4352+i.val) codes17[i.val]!
```

- `block18` · line 363 · unverified · axioms unavailable

```lean
theorem block18 : ∀ i : Fin 256, 1258 < 4608+i.val → (4608+i.val)%4≠0 → (4608+i.val)%8≠7 → Valid (4608+i.val) codes18[i.val]!
```

- `block19` · line 365 · unverified · axioms unavailable

```lean
theorem block19 : ∀ i : Fin 256, 1258 < 4864+i.val → (4864+i.val)%4≠0 → (4864+i.val)%8≠7 → Valid (4864+i.val) codes19[i.val]!
```

- `block20` · line 367 · unverified · axioms unavailable

```lean
theorem block20 : ∀ i : Fin 256, 1258 < 5120+i.val → (5120+i.val)%4≠0 → (5120+i.val)%8≠7 → Valid (5120+i.val) codes20[i.val]!
```

1,350 more declarations are in [`FinalSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/FinalSalvage.lean).

### [`Finite.lean`](lean/Finite.lean)

**verified.**

- `FiniteSpread.block0` · line 13 · verified · axioms `propext`

```lean
FiniteSpread.block0 (i : Fin 256) :
  1258 < 0 + ↑i → (0 + ↑i) % 4 ≠ 0 → (0 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (0 + ↑i) FiniteSpread.codes0[↑i]!
```

- `FiniteSpread.block1` · line 15 · verified · axioms `propext`

```lean
FiniteSpread.block1 (i : Fin 256) :
  1258 < 256 + ↑i → (256 + ↑i) % 4 ≠ 0 → (256 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (256 + ↑i) FiniteSpread.codes1[↑i]!
```

- `FiniteSpread.block2` · line 17 · verified · axioms `propext`

```lean
FiniteSpread.block2 (i : Fin 256) :
  1258 < 512 + ↑i → (512 + ↑i) % 4 ≠ 0 → (512 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (512 + ↑i) FiniteSpread.codes2[↑i]!
```

- `FiniteSpread.block3` · line 19 · verified · axioms `propext`

```lean
FiniteSpread.block3 (i : Fin 256) :
  1258 < 768 + ↑i → (768 + ↑i) % 4 ≠ 0 → (768 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (768 + ↑i) FiniteSpread.codes3[↑i]!
```

- `FiniteSpread.block4` · line 21 · verified · axioms `propext`

```lean
FiniteSpread.block4 (i : Fin 256) :
  1258 < 1024 + ↑i → (1024 + ↑i) % 4 ≠ 0 → (1024 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (1024 + ↑i) FiniteSpread.codes4[↑i]!
```

- `FiniteSpread.block5` · line 23 · verified · axioms `propext`

```lean
FiniteSpread.block5 (i : Fin 256) :
  1258 < 1280 + ↑i → (1280 + ↑i) % 4 ≠ 0 → (1280 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (1280 + ↑i) FiniteSpread.codes5[↑i]!
```

- `FiniteSpread.block6` · line 25 · verified · axioms `propext`

```lean
FiniteSpread.block6 (i : Fin 256) :
  1258 < 1536 + ↑i → (1536 + ↑i) % 4 ≠ 0 → (1536 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (1536 + ↑i) FiniteSpread.codes6[↑i]!
```

- `FiniteSpread.block7` · line 27 · verified · axioms `propext`

```lean
FiniteSpread.block7 (i : Fin 256) :
  1258 < 1792 + ↑i → (1792 + ↑i) % 4 ≠ 0 → (1792 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (1792 + ↑i) FiniteSpread.codes7[↑i]!
```

- `FiniteSpread.block8` · line 29 · verified · axioms `propext`

```lean
FiniteSpread.block8 (i : Fin 256) :
  1258 < 2048 + ↑i → (2048 + ↑i) % 4 ≠ 0 → (2048 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (2048 + ↑i) FiniteSpread.codes8[↑i]!
```

- `FiniteSpread.block9` · line 31 · verified · axioms `propext`

```lean
FiniteSpread.block9 (i : Fin 256) :
  1258 < 2304 + ↑i → (2304 + ↑i) % 4 ≠ 0 → (2304 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (2304 + ↑i) FiniteSpread.codes9[↑i]!
```

- `FiniteSpread.block10` · line 33 · verified · axioms `propext`

```lean
FiniteSpread.block10 (i : Fin 256) :
  1258 < 2560 + ↑i →
    (2560 + ↑i) % 4 ≠ 0 → (2560 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (2560 + ↑i) FiniteSpread.codes10[↑i]!
```

- `FiniteSpread.block11` · line 35 · verified · axioms `propext`

```lean
FiniteSpread.block11 (i : Fin 256) :
  1258 < 2816 + ↑i →
    (2816 + ↑i) % 4 ≠ 0 → (2816 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (2816 + ↑i) FiniteSpread.codes11[↑i]!
```

- `FiniteSpread.block12` · line 37 · verified · axioms `propext`

```lean
FiniteSpread.block12 (i : Fin 256) :
  1258 < 3072 + ↑i →
    (3072 + ↑i) % 4 ≠ 0 → (3072 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (3072 + ↑i) FiniteSpread.codes12[↑i]!
```

- `FiniteSpread.block13` · line 39 · verified · axioms `propext`

```lean
FiniteSpread.block13 (i : Fin 256) :
  1258 < 3328 + ↑i →
    (3328 + ↑i) % 4 ≠ 0 → (3328 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (3328 + ↑i) FiniteSpread.codes13[↑i]!
```

- `FiniteSpread.block14` · line 41 · verified · axioms `propext`

```lean
FiniteSpread.block14 (i : Fin 256) :
  1258 < 3584 + ↑i →
    (3584 + ↑i) % 4 ≠ 0 → (3584 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (3584 + ↑i) FiniteSpread.codes14[↑i]!
```

- `FiniteSpread.block15` · line 43 · verified · axioms `propext`

```lean
FiniteSpread.block15 (i : Fin 256) :
  1258 < 3840 + ↑i →
    (3840 + ↑i) % 4 ≠ 0 → (3840 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (3840 + ↑i) FiniteSpread.codes15[↑i]!
```

- `FiniteSpread.block16` · line 45 · verified · axioms `propext`

```lean
FiniteSpread.block16 (i : Fin 256) :
  1258 < 4096 + ↑i →
    (4096 + ↑i) % 4 ≠ 0 → (4096 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (4096 + ↑i) FiniteSpread.codes16[↑i]!
```

- `FiniteSpread.block17` · line 47 · verified · axioms `propext`

```lean
FiniteSpread.block17 (i : Fin 256) :
  1258 < 4352 + ↑i →
    (4352 + ↑i) % 4 ≠ 0 → (4352 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (4352 + ↑i) FiniteSpread.codes17[↑i]!
```

- `FiniteSpread.block18` · line 49 · verified · axioms `propext`

```lean
FiniteSpread.block18 (i : Fin 256) :
  1258 < 4608 + ↑i →
    (4608 + ↑i) % 4 ≠ 0 → (4608 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (4608 + ↑i) FiniteSpread.codes18[↑i]!
```

- `FiniteSpread.block19` · line 51 · verified · axioms `propext`

```lean
FiniteSpread.block19 (i : Fin 256) :
  1258 < 4864 + ↑i →
    (4864 + ↑i) % 4 ≠ 0 → (4864 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (4864 + ↑i) FiniteSpread.codes19[↑i]!
```

- `FiniteSpread.block20` · line 53 · verified · axioms `propext`

```lean
FiniteSpread.block20 (i : Fin 256) :
  1258 < 5120 + ↑i →
    (5120 + ↑i) % 4 ≠ 0 → (5120 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (5120 + ↑i) FiniteSpread.codes20[↑i]!
```

- `FiniteSpread.block21` · line 55 · verified · axioms `propext`

```lean
FiniteSpread.block21 (i : Fin 256) :
  1258 < 5376 + ↑i →
    (5376 + ↑i) % 4 ≠ 0 → (5376 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (5376 + ↑i) FiniteSpread.codes21[↑i]!
```

- `FiniteSpread.block22` · line 57 · verified · axioms `propext`

```lean
FiniteSpread.block22 (i : Fin 256) :
  1258 < 5632 + ↑i →
    (5632 + ↑i) % 4 ≠ 0 → (5632 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (5632 + ↑i) FiniteSpread.codes22[↑i]!
```

- `FiniteSpread.block23` · line 59 · verified · axioms `propext`

```lean
FiniteSpread.block23 (i : Fin 256) :
  1258 < 5888 + ↑i →
    (5888 + ↑i) % 4 ≠ 0 → (5888 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (5888 + ↑i) FiniteSpread.codes23[↑i]!
```

- `FiniteSpread.block24` · line 61 · verified · axioms `propext`

```lean
FiniteSpread.block24 (i : Fin 256) :
  1258 < 6144 + ↑i →
    (6144 + ↑i) % 4 ≠ 0 → (6144 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (6144 + ↑i) FiniteSpread.codes24[↑i]!
```

- `FiniteSpread.block25` · line 63 · verified · axioms `propext`

```lean
FiniteSpread.block25 (i : Fin 256) :
  1258 < 6400 + ↑i →
    (6400 + ↑i) % 4 ≠ 0 → (6400 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (6400 + ↑i) FiniteSpread.codes25[↑i]!
```

- `FiniteSpread.block26` · line 65 · verified · axioms `propext`

```lean
FiniteSpread.block26 (i : Fin 256) :
  1258 < 6656 + ↑i →
    (6656 + ↑i) % 4 ≠ 0 → (6656 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (6656 + ↑i) FiniteSpread.codes26[↑i]!
```

- `FiniteSpread.block27` · line 67 · verified · axioms `propext`

```lean
FiniteSpread.block27 (i : Fin 256) :
  1258 < 6912 + ↑i →
    (6912 + ↑i) % 4 ≠ 0 → (6912 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (6912 + ↑i) FiniteSpread.codes27[↑i]!
```

- `FiniteSpread.block28` · line 69 · verified · axioms `propext`

```lean
FiniteSpread.block28 (i : Fin 256) :
  1258 < 7168 + ↑i →
    (7168 + ↑i) % 4 ≠ 0 → (7168 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (7168 + ↑i) FiniteSpread.codes28[↑i]!
```

- `FiniteSpread.block29` · line 71 · verified · axioms `propext`

```lean
FiniteSpread.block29 (i : Fin 256) :
  1258 < 7424 + ↑i →
    (7424 + ↑i) % 4 ≠ 0 → (7424 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (7424 + ↑i) FiniteSpread.codes29[↑i]!
```

- `FiniteSpread.block30` · line 73 · verified · axioms `propext`

```lean
FiniteSpread.block30 (i : Fin 256) :
  1258 < 7680 + ↑i →
    (7680 + ↑i) % 4 ≠ 0 → (7680 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (7680 + ↑i) FiniteSpread.codes30[↑i]!
```

- `FiniteSpread.block31` · line 75 · verified · axioms `propext`

```lean
FiniteSpread.block31 (i : Fin 256) :
  1258 < 7936 + ↑i →
    (7936 + ↑i) % 4 ≠ 0 → (7936 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (7936 + ↑i) FiniteSpread.codes31[↑i]!
```

- `FiniteSpread.block32` · line 77 · verified · axioms `propext`

```lean
FiniteSpread.block32 (i : Fin 256) :
  1258 < 8192 + ↑i →
    (8192 + ↑i) % 4 ≠ 0 → (8192 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (8192 + ↑i) FiniteSpread.codes32[↑i]!
```

- `FiniteSpread.block33` · line 79 · verified · axioms `propext`

```lean
FiniteSpread.block33 (i : Fin 256) :
  1258 < 8448 + ↑i →
    (8448 + ↑i) % 4 ≠ 0 → (8448 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (8448 + ↑i) FiniteSpread.codes33[↑i]!
```

- `FiniteSpread.block34` · line 81 · verified · axioms `propext`

```lean
FiniteSpread.block34 (i : Fin 256) :
  1258 < 8704 + ↑i →
    (8704 + ↑i) % 4 ≠ 0 → (8704 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (8704 + ↑i) FiniteSpread.codes34[↑i]!
```

- `FiniteSpread.block35` · line 83 · verified · axioms `propext`

```lean
FiniteSpread.block35 (i : Fin 256) :
  1258 < 8960 + ↑i →
    (8960 + ↑i) % 4 ≠ 0 → (8960 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (8960 + ↑i) FiniteSpread.codes35[↑i]!
```

- `FiniteSpread.block36` · line 85 · verified · axioms `propext`

```lean
FiniteSpread.block36 (i : Fin 256) :
  1258 < 9216 + ↑i →
    (9216 + ↑i) % 4 ≠ 0 → (9216 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (9216 + ↑i) FiniteSpread.codes36[↑i]!
```

- `FiniteSpread.block37` · line 87 · verified · axioms `propext`

```lean
FiniteSpread.block37 (i : Fin 256) :
  1258 < 9472 + ↑i →
    (9472 + ↑i) % 4 ≠ 0 → (9472 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (9472 + ↑i) FiniteSpread.codes37[↑i]!
```

- `FiniteSpread.block38` · line 89 · verified · axioms `propext`

```lean
FiniteSpread.block38 (i : Fin 256) :
  1258 < 9728 + ↑i →
    (9728 + ↑i) % 4 ≠ 0 → (9728 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (9728 + ↑i) FiniteSpread.codes38[↑i]!
```

- `FiniteSpread.block39` · line 91 · verified · axioms `propext`

```lean
FiniteSpread.block39 (i : Fin 256) :
  1258 < 9984 + ↑i →
    (9984 + ↑i) % 4 ≠ 0 → (9984 + ↑i) % 8 ≠ 7 → FiniteSpread.Valid (9984 + ↑i) FiniteSpread.codes39[↑i]!
```

217 more declarations are in [`Finite.lean`](lean/Finite.lean).

### [`Five.lean`](lean/unverified/Five.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℤ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `five_geometric_large` · line 4 · unverified · axioms unavailable

```lean
theorem five_geometric_large {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hxz : 3*z < x) (hxy : x ≤ 2*y) :
    2*span (4*x-3*z) (3*x+4*z) (5*y) ≤ 5*x
```

- `five_geometric_small` · line 13 · unverified · axioms unavailable

```lean
theorem five_geometric_small {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hxz : 3*z < x) (hxy : 2*y < x) :
    span (4*x-3*z) (3*x+4*z) (5*y) ≤ 4*(x-z)
```

- `five_rep_norm` · line 22 · unverified · axioms unavailable

```lean
theorem five_rep_norm (x y z : ℤ) :
    (4*x-3*z)^2+(3*x+4*z)^2+(5*y)^2=25*(x^2+y^2+z^2)
```

- `five_rep_bound` · line 25 · unverified · axioms unavailable

```lean
theorem five_rep_bound {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    Balanced (25*n) ∨ ∃ a b c : ℤ,
      a^2+b^2+c^2=25*n ∧ span a b c ≤ 4*(x-z)
```

- `five_zero_coordinate` · line 49 · unverified · axioms unavailable

```lean
theorem five_zero_coordinate {x y z : ℤ} (h : 5 ∣ x^2+y^2+z^2) :
    5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z
```

- `five_binary_div` · line 66 · unverified · axioms unavailable

```lean
theorem five_binary_div {x y : ℤ} (hn : 5 ∣ x^2+y^2) (hx : 5 ∣ x) : 5 ∣ y
```

- `twentyfive_rotation` · line 71 · unverified · axioms unavailable

```lean
theorem twentyfive_rotation {x y : ℤ} (hn : 25 ∣ x^2+y^2) (hx : ¬5∣x) :
    (25 ∣ 3*x-4*y ∧ 25 ∣ 4*x+3*y) ∨
    (25 ∣ 3*x+4*y ∧ 25 ∣ -4*x+3*y)
```

- `descent_twentyfive_plane` · line 92 · unverified · axioms unavailable

```lean
theorem descent_twentyfive_plane {n x y z : ℤ} (he : x^2+y^2+z^2=25*n)
    (hz : 5 ∣ z) : ∃ a b c : ℤ, a^2+b^2+c^2=n
```

- `descent_twentyfive` · line 111 · unverified · axioms unavailable

```lean
theorem descent_twentyfive (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=25*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n
```

### [`FiveConnection.lean`](lean/unverified/FiveConnection.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `nat_rep_of_int` · line 5 · unverified · axioms unavailable

```lean
theorem nat_rep_of_int {n : ℕ} {a b c : ℤ} (he : a^2+b^2+c^2=(n:ℤ)) :
    ∃ x y z : ℕ, Rep n x y z ∧ (x-z:ℕ) = (ModThreeSpread.span a b c).toNat
```

- `width_le_int_span` · line 19 · unverified · axioms unavailable

```lean
theorem width_le_int_span {n : ℕ} {a b c : ℤ} (he : a^2+b^2+c^2=(n:ℤ)) :
    (width n:ℤ) ≤ ModThreeSpread.span a b c
```

- `width_bound_of_balanced` · line 28 · unverified · axioms unavailable

```lean
theorem width_bound_of_balanced {n : ℕ} (hn : ModThreeSpread.Balanced (n:ℤ)) :
    2*(width n)^2 ≤ n
```

- `width_bound_twentyfive` · line 38 · unverified · axioms unavailable

```lean
theorem width_bound_twentyfive (m : ℕ) :
    2*(width (25*m))^2 ≤ 25*m ∨ width (25*m) ≤ 4*width m
```

- `not_record_twentyfive` · line 69 · unverified · axioms unavailable

```lean
theorem not_record_twentyfive {n : ℕ} (hg : 256 < n) (hdiv : 25 ∣ n) :
    n ∉ recordsThrough n
```

### [`FiveTest.lean`](lean/FiveTest.lean)

**verified.**

- `ModThreeSpread.span_nonneg` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_nonneg (x y z : ℤ) : 0 ≤ ModThreeSpread.span x y z
```

- `ModThreeSpread.span_ordered` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : ModThreeSpread.span x y z = x - z
```

- `ModThreeSpread.geometric_plus` · line 22 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)
```

- `ModThreeSpread.geometric_minus` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y - 2 * z) (2 * x + y - 2 * z) (2 * x - 2 * y + z) ≤ 3 * (x + y)
```

- `ModThreeSpread.reflection_norm` · line 56 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_norm (x y z : ℤ) :
  (-x + 2 * y + 2 * z) ^ 2 + (2 * x - y + 2 * z) ^ 2 + (2 * x + 2 * y - z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `ModThreeSpread.reflection_integral` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_integral (x y z : ℤ) (h : 3 ∣ x + y + z) :
  3 ∣ -x + 2 * y + 2 * z ∧ 3 ∣ 2 * x - y + 2 * z ∧ 3 ∣ 2 * x + 2 * y - z
```

- `ModThreeSpread.reflection_rep` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_rep (x y z : ℤ) (h : 3 ∣ x + y + z) :
  ((-x + 2 * y + 2 * z) / 3) ^ 2 + ((2 * x - y + 2 * z) / 3) ^ 2 + ((2 * x + 2 * y - z) / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
```

- `ModThreeSpread.span_three` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.span_three (x y z : ℤ) : ModThreeSpread.span (3 * x) (3 * y) (3 * z) = 3 * ModThreeSpread.span x y z
```

- `ModThreeSpread.balanced_of_linear` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_linear {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : 2 * ModThreeSpread.span x y z ≤ x + y) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.reflected_balanced` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflected_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hd : 3 ∣ x - y + z)
  (hw : 2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)) :
  ModThreeSpread.Balanced n
```

- `ModThreeSpread.ordered_balanced` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.ordered_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
  (hd : 3 ∣ x - y + z ∨ 3 ∣ x - y - z) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.residue_alternative` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.residue_alternative {x y z : ℤ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2) :
  3 ∣ x - 2 * y ∧ 3 ∣ z ∨ 3 ∣ x - y + z ∨ 3 ∣ x - y - z
```

- `ModThreeSpread.maximizer_ordered` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_ordered {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) : 0 ≤ y ∧ y ≤ x ∧ |z| ≤ y
```

- `ModThreeSpread.exists_maximizer` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.exists_maximizer {n : ℤ} (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n) :
  ∃ x y z, ModThreeSpread.Maximizer n x y z
```

- `ModThreeSpread.maximizer_divisible` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible {n x y z : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n)
  (h : ModThreeSpread.Maximizer n x y z) : 3 ∣ x - 2 * y ∧ 3 ∣ z
```

- `ModThreeSpread.maximizer_images` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_images {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) (hd : 3 ∣ x - 2 * y ∧ 3 ∣ z) :
  (∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = -(x - 2 * y) + 2 * z) ∧
    ∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = x - 2 * y + 2 * z
```

- `ModThreeSpread.maximizer_divisible_pow` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible_pow {n : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n) (k : ℕ)
  (x y z : ℤ) : ModThreeSpread.Maximizer n x y z → 3 ^ k ∣ x - 2 * y ∧ 3 ^ k ∣ z
```

- `ModThreeSpread.eq_zero_of_three_pow_dvd` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ (k : ℕ), 3 ^ k ∣ x) : x = 0
```

- `ModThreeSpread.balanced_of_mod_three` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_mod_three {n : ℤ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℤ), n ≠ 5 * y ^ 2) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.sorted_representation` · line 249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.sorted_representation {n : ℤ} (h : ModThreeSpread.Balanced n) :
  ∃ x y z, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.balanced_nat` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_nat {n : ℕ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℕ), n ≠ 5 * y ^ 2) : ∃ x y, ∃ z ≤ y, y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.five_geometric_large` · line 309 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.five_geometric_large {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hxz : 3 * z < x)
  (hxy : x ≤ 2 * y) : 2 * ModThreeSpread.span (4 * x - 3 * z) (3 * x + 4 * z) (5 * y) ≤ 5 * x
```

- `ModThreeSpread.five_geometric_small` · line 318 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.five_geometric_small {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hxz : 3 * z < x)
  (hxy : 2 * y < x) : ModThreeSpread.span (4 * x - 3 * z) (3 * x + 4 * z) (5 * y) ≤ 4 * (x - z)
```

- `ModThreeSpread.five_rep_norm` · line 327 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.five_rep_norm (x y z : ℤ) :
  (4 * x - 3 * z) ^ 2 + (3 * x + 4 * z) ^ 2 + (5 * y) ^ 2 = 25 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `ModThreeSpread.five_rep_bound` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.five_rep_bound {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
  ModThreeSpread.Balanced (25 * n) ∨ ∃ a b c, a ^ 2 + b ^ 2 + c ^ 2 = 25 * n ∧ ModThreeSpread.span a b c ≤ 4 * (x - z)
```

- `ModThreeSpread.five_zero_coordinate` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.five_zero_coordinate {x y z : ℤ} (h : 5 ∣ x ^ 2 + y ^ 2 + z ^ 2) : 5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z
```

- `ModThreeSpread.five_binary_div` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.five_binary_div {x y : ℤ} (hn : 5 ∣ x ^ 2 + y ^ 2) (hx : 5 ∣ x) : 5 ∣ y
```

- `ModThreeSpread.twentyfive_rotation` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.twentyfive_rotation {x y : ℤ} (hn : 25 ∣ x ^ 2 + y ^ 2) (hx : ¬5 ∣ x) :
  25 ∣ 3 * x - 4 * y ∧ 25 ∣ 4 * x + 3 * y ∨ 25 ∣ 3 * x + 4 * y ∧ 25 ∣ -4 * x + 3 * y
```

- `ModThreeSpread.descent_twentyfive_plane` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.descent_twentyfive_plane {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = 25 * n) (hz : 5 ∣ z) :
  ∃ a b c, a ^ 2 + b ^ 2 + c ^ 2 = n
```

- `ModThreeSpread.descent_twentyfive` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.descent_twentyfive (n : ℤ) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = 25 * n) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n
```

### [`FullSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/FullSalvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `inner_loop` · line 55 · unverified · axioms unavailable

```lean
private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init
```

- `spread_eq` · line 64 · unverified · axioms unavailable

```lean
theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none
```

- `cell_attains` · line 81 · unverified · axioms unavailable

```lean
private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w
```

- `row_attains` · line 87 · unverified · axioms unavailable

```lean
private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `scan_attains` · line 95 · unverified · axioms unavailable

```lean
theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `spread_attains` · line 110 · unverified · axioms unavailable

```lean
theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w
```

- `even_of_rep` · line 144 · unverified · axioms unavailable

```lean
private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2)
```

- `four_attains` · line 157 · unverified · axioms unavailable

```lean
theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2)
```

- `spread_four` · line 176 · unverified · axioms unavailable

```lean
theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·)
```

- `records_eq` · line 210 · unverified · axioms unavailable

```lean
theorem records_eq (b : ℕ) : recordsThrough b = (F b).2
```

- `F_succ` · line 227 · unverified · axioms unavailable

```lean
theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1)
```

- `mem_stp` · line 232 · unverified · axioms unavailable

```lean
theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k
```

- `mem_stp_of_mem` · line 240 · unverified · axioms unavailable

```lean
theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2
```

- `le_of_mem_F` · line 248 · unverified · axioms unavailable

```lean
theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b
```

- `step_peak` · line 261 · unverified · axioms unavailable

```lean
theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k)
```

- `peak_lt` · line 270 · unverified · axioms unavailable

```lean
theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r
```

- `record_iff` · line 287 · unverified · axioms unavailable

```lean
theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k
```

- `width_four` · line 300 · unverified · axioms unavailable

```lean
theorem width_four (n : ℕ) : width (4*n) = 2*width n
```

- `width_scale` · line 305 · unverified · axioms unavailable

```lean
theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b
```

- `block0` · line 324 · unverified · axioms unavailable

```lean
theorem block0 : ∀ i : Fin 256, 1258 < 0+i.val → (0+i.val)%4≠0 → (0+i.val)%8≠7 → Valid (0+i.val) codes0[i.val]!
```

- `block1` · line 326 · unverified · axioms unavailable

```lean
theorem block1 : ∀ i : Fin 256, 1258 < 256+i.val → (256+i.val)%4≠0 → (256+i.val)%8≠7 → Valid (256+i.val) codes1[i.val]!
```

- `block2` · line 328 · unverified · axioms unavailable

```lean
theorem block2 : ∀ i : Fin 256, 1258 < 512+i.val → (512+i.val)%4≠0 → (512+i.val)%8≠7 → Valid (512+i.val) codes2[i.val]!
```

- `block3` · line 330 · unverified · axioms unavailable

```lean
theorem block3 : ∀ i : Fin 256, 1258 < 768+i.val → (768+i.val)%4≠0 → (768+i.val)%8≠7 → Valid (768+i.val) codes3[i.val]!
```

- `block4` · line 332 · unverified · axioms unavailable

```lean
theorem block4 : ∀ i : Fin 256, 1258 < 1024+i.val → (1024+i.val)%4≠0 → (1024+i.val)%8≠7 → Valid (1024+i.val) codes4[i.val]!
```

- `block5` · line 334 · unverified · axioms unavailable

```lean
theorem block5 : ∀ i : Fin 256, 1258 < 1280+i.val → (1280+i.val)%4≠0 → (1280+i.val)%8≠7 → Valid (1280+i.val) codes5[i.val]!
```

- `block6` · line 336 · unverified · axioms unavailable

```lean
theorem block6 : ∀ i : Fin 256, 1258 < 1536+i.val → (1536+i.val)%4≠0 → (1536+i.val)%8≠7 → Valid (1536+i.val) codes6[i.val]!
```

- `block7` · line 338 · unverified · axioms unavailable

```lean
theorem block7 : ∀ i : Fin 256, 1258 < 1792+i.val → (1792+i.val)%4≠0 → (1792+i.val)%8≠7 → Valid (1792+i.val) codes7[i.val]!
```

- `block8` · line 340 · unverified · axioms unavailable

```lean
theorem block8 : ∀ i : Fin 256, 1258 < 2048+i.val → (2048+i.val)%4≠0 → (2048+i.val)%8≠7 → Valid (2048+i.val) codes8[i.val]!
```

- `block9` · line 342 · unverified · axioms unavailable

```lean
theorem block9 : ∀ i : Fin 256, 1258 < 2304+i.val → (2304+i.val)%4≠0 → (2304+i.val)%8≠7 → Valid (2304+i.val) codes9[i.val]!
```

- `block10` · line 344 · unverified · axioms unavailable

```lean
theorem block10 : ∀ i : Fin 256, 1258 < 2560+i.val → (2560+i.val)%4≠0 → (2560+i.val)%8≠7 → Valid (2560+i.val) codes10[i.val]!
```

- `block11` · line 346 · unverified · axioms unavailable

```lean
theorem block11 : ∀ i : Fin 256, 1258 < 2816+i.val → (2816+i.val)%4≠0 → (2816+i.val)%8≠7 → Valid (2816+i.val) codes11[i.val]!
```

- `block12` · line 348 · unverified · axioms unavailable

```lean
theorem block12 : ∀ i : Fin 256, 1258 < 3072+i.val → (3072+i.val)%4≠0 → (3072+i.val)%8≠7 → Valid (3072+i.val) codes12[i.val]!
```

- `block13` · line 350 · unverified · axioms unavailable

```lean
theorem block13 : ∀ i : Fin 256, 1258 < 3328+i.val → (3328+i.val)%4≠0 → (3328+i.val)%8≠7 → Valid (3328+i.val) codes13[i.val]!
```

- `block14` · line 352 · unverified · axioms unavailable

```lean
theorem block14 : ∀ i : Fin 256, 1258 < 3584+i.val → (3584+i.val)%4≠0 → (3584+i.val)%8≠7 → Valid (3584+i.val) codes14[i.val]!
```

- `block15` · line 354 · unverified · axioms unavailable

```lean
theorem block15 : ∀ i : Fin 256, 1258 < 3840+i.val → (3840+i.val)%4≠0 → (3840+i.val)%8≠7 → Valid (3840+i.val) codes15[i.val]!
```

- `block16` · line 356 · unverified · axioms unavailable

```lean
theorem block16 : ∀ i : Fin 256, 1258 < 4096+i.val → (4096+i.val)%4≠0 → (4096+i.val)%8≠7 → Valid (4096+i.val) codes16[i.val]!
```

- `block17` · line 358 · unverified · axioms unavailable

```lean
theorem block17 : ∀ i : Fin 256, 1258 < 4352+i.val → (4352+i.val)%4≠0 → (4352+i.val)%8≠7 → Valid (4352+i.val) codes17[i.val]!
```

- `block18` · line 360 · unverified · axioms unavailable

```lean
theorem block18 : ∀ i : Fin 256, 1258 < 4608+i.val → (4608+i.val)%4≠0 → (4608+i.val)%8≠7 → Valid (4608+i.val) codes18[i.val]!
```

- `block19` · line 362 · unverified · axioms unavailable

```lean
theorem block19 : ∀ i : Fin 256, 1258 < 4864+i.val → (4864+i.val)%4≠0 → (4864+i.val)%8≠7 → Valid (4864+i.val) codes19[i.val]!
```

- `block20` · line 364 · unverified · axioms unavailable

```lean
theorem block20 : ∀ i : Fin 256, 1258 < 5120+i.val → (5120+i.val)%4≠0 → (5120+i.val)%8≠7 → Valid (5120+i.val) codes20[i.val]!
```

1,336 more declarations are in [`FullSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/FullSalvage.lean).

### [`Initial.lean`](lean/unverified/Initial.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `mem_F_iff` · line 5 · unverified · axioms unavailable

```lean
theorem mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (F b).2 ↔ k ∈ (F k).2
```

- `chunk1` · line 17 · unverified · axioms unavailable

```lean
theorem chunk1 :
    (List.range' 1 80).foldl stp (0, #[]) =
    (8, #[1, 4, 10, 16, 37, 58, 64])
```

- `chunk2` · line 22 · unverified · axioms unavailable

```lean
theorem chunk2 :
    (List.range' 81 60).foldl stp (8, #[1, 4, 10, 16, 37, 58, 64]) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130])
```

- `chunk3` · line 27 · unverified · axioms unavailable

```lean
theorem chunk3 :
    (List.range' 141 50).foldl stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `chunk4` · line 32 · unverified · axioms unavailable

```lean
theorem chunk4 :
    (List.range' 191 40).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `chunk5` · line 37 · unverified · axioms unavailable

```lean
theorem chunk5 :
    (List.range' 231 35).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk6` · line 42 · unverified · axioms unavailable

```lean
theorem chunk6 :
    (List.range' 266 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk7` · line 47 · unverified · axioms unavailable

```lean
theorem chunk7 :
    (List.range' 296 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk8` · line 52 · unverified · axioms unavailable

```lean
theorem chunk8 :
    (List.range' 326 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk9` · line 57 · unverified · axioms unavailable

```lean
theorem chunk9 :
    (List.range' 351 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk10` · line 62 · unverified · axioms unavailable

```lean
theorem chunk10 :
    (List.range' 376 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk11` · line 67 · unverified · axioms unavailable

```lean
theorem chunk11 :
    (List.range' 396 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk12` · line 72 · unverified · axioms unavailable

```lean
theorem chunk12 :
    (List.range' 416 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk13` · line 77 · unverified · axioms unavailable

```lean
theorem chunk13 :
    (List.range' 431 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445])
```

- `range_split` · line 82 · unverified · axioms unavailable

```lean
theorem range_split : List.range' 1 445 = List.range' 1 80 ++
    (List.range' 81 60 ++
    (List.range' 141 50 ++
    (List.range' 191 40 ++
    (List.range' 231 35 ++
    (List.range' 266 30 ++
    (List.range' 296 30 ++
    (List.range' 326 25 ++
    (List.range' 351 25 ++
    (List.range' 376 20 ++
    (List.range' 396 20 ++
    (List.range' 416 15 ++
    (List.range' 431 15))))))))))))
```

- `F_445` · line 97 · unverified · axioms unavailable

```lean
theorem F_445 : F 445 = (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445])
```

- `initial_record_set` · line 104 · unverified · axioms unavailable

```lean
theorem initial_record_set (k : ℕ) (hk : k ≤ 445) :
    k ∈ recordsThrough k ↔ k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)
```

- `count_initial` · line 109 · unverified · axioms unavailable

```lean
private theorem count_initial {k : ℕ} (hk : k ≤ 446) :
    Nat.count (fun j => j ∈ recordsThrough j) k =
    Nat.count (fun j => j ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) k
```

- `initial_entry` · line 118 · unverified · axioms unavailable

```lean
private theorem initial_entry {i k : ℕ} (hk : k ≤ 445)
    (hm : k ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ))
    (hc : Nat.count (fun j => j ∈ (#[1,4,10,16,37,58,64,130,148,232,256,445] : Array ℕ)) k=i) :
    a (i+1)=k
```

- `initial_terms` · line 126 · unverified · axioms unavailable

```lean
theorem initial_terms : (List.range 12).map (fun i => a (i+1)) =
    [1,4,10,16,37,58,64,130,148,232,256,445]
```

### [`InitialTest.lean`](lean/InitialTest.lean)

**verified.**

- `ThreeSquareSpread.inner_loop` · line 53 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
  (forIn L init fun y s =>
        if ThreeSquareSpread.Good n z y then
          pure
            (ForInStep.yield
              (some (min (s.getD (ThreeSquareSpread.root n z y - z)) (ThreeSquareSpread.root n z y - z))))
        else pure (ForInStep.yield s)).run =
    List.foldl (ThreeSquareSpread.cell n z) init L
```

- `ThreeSquareSpread.spread_eq` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_eq (n : ℕ) :
  OMA.S_oeis_a395008.spread n = List.foldl (ThreeSquareSpread.row n) none (ThreeSquareSpread.zs n)
```

- `ThreeSquareSpread.cell_attains` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.cell_attains (n z y w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.cell n z s y) w ↔
    ThreeSquareSpread.Attains s w ∨ ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.row_attains` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.row_attains (n z w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.row n s z) w ↔
    ThreeSquareSpread.Attains s w ∨
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.scan_attains` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.scan_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔
    ∃ z ∈ ThreeSquareSpread.zs n,
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.spread_attains` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔ ∃ x y z, ThreeSquareSpread.Rep n x y z ∧ x - z ≤ w
```

- `ThreeSquareSpread.even_of_rep` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.even_of_rep {n x y z : ℕ} (h : ThreeSquareSpread.Rep (4 * n) x y z) :
  x = 2 * (x / 2) ∧ y = 2 * (y / 2) ∧ z = 2 * (z / 2)
```

- `ThreeSquareSpread.four_attains` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.four_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread (4 * n)) w ↔
    ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) (w / 2)
```

- `ThreeSquareSpread.spread_four` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_four (n : ℕ) :
  OMA.S_oeis_a395008.spread (4 * n) = Option.map (fun x => 2 * x) (OMA.S_oeis_a395008.spread n)
```

- `ThreeSquareSpread.records_eq` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.records_eq (b : ℕ) : OMA.S_oeis_a395008.recordsThrough b = (ThreeSquareSpread.F b).2
```

- `ThreeSquareSpread.F_succ` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.F_succ (b : ℕ) : ThreeSquareSpread.F (b + 1) = ThreeSquareSpread.stp (ThreeSquareSpread.F b) (b + 1)
```

- `ThreeSquareSpread.mem_stp` · line 230 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (ThreeSquareSpread.stp st k).2) : x ∈ st.2 ∨ x = k
```

- `ThreeSquareSpread.mem_stp_of_mem` · line 238 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (ThreeSquareSpread.stp st k).2
```

- `ThreeSquareSpread.le_of_mem_F` · line 246 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.le_of_mem_F (b x : ℕ) : x ∈ (ThreeSquareSpread.F b).2 → x ≤ b
```

- `ThreeSquareSpread.step_peak` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.step_peak (s : ℕ × Array ℕ) (k : ℕ) :
  (ThreeSquareSpread.stp s k).1 = max s.1 (ThreeSquareSpread.width k)
```

- `ThreeSquareSpread.peak_lt` · line 268 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.peak_lt (b r : ℕ) :
  (ThreeSquareSpread.F b).1 < r ↔ 0 < r ∧ ∀ (i : ℕ), 0 < i → i ≤ b → ThreeSquareSpread.width i < r
```

- `ThreeSquareSpread.record_iff` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_iff {k : ℕ} (hk : 0 < k) :
  ThreeSquareSpread.Record k ↔
    0 < ThreeSquareSpread.width k ∧ ∀ (i : ℕ), 0 < i → i < k → ThreeSquareSpread.width i < ThreeSquareSpread.width k
```

- `ThreeSquareSpread.width_four` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_four (n : ℕ) : ThreeSquareSpread.width (4 * n) = 2 * ThreeSquareSpread.width n
```

- `ThreeSquareSpread.width_scale` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_scale (b t : ℕ) : ThreeSquareSpread.width (4 ^ t * b) = 2 ^ t * ThreeSquareSpread.width b
```

- `ThreeSquareSpread.mem_F_iff` · line 314 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (ThreeSquareSpread.F b).2 ↔ k ∈ (ThreeSquareSpread.F k).2
```

- `ThreeSquareSpread.chunk1` · line 326 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk1 :
  List.foldl ThreeSquareSpread.stp (0, #[]) (List.range' 1 80) = (8, #[1, 4, 10, 16, 37, 58, 64])
```

- `ThreeSquareSpread.chunk2` · line 331 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk2 :
  List.foldl ThreeSquareSpread.stp (8, #[1, 4, 10, 16, 37, 58, 64]) (List.range' 81 60) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130])
```

- `ThreeSquareSpread.chunk3` · line 336 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk3 :
  List.foldl ThreeSquareSpread.stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) (List.range' 141 50) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `ThreeSquareSpread.chunk4` · line 341 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk4 :
  List.foldl ThreeSquareSpread.stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) (List.range' 191 40) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `ThreeSquareSpread.chunk5` · line 346 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk5 :
  List.foldl ThreeSquareSpread.stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) (List.range' 231 35) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk6` · line 351 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk6 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 266 30) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk7` · line 356 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk7 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 296 30) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk8` · line 361 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk8 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 326 25) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk9` · line 366 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk9 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 351 25) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk10` · line 371 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk10 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 376 20) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk11` · line 376 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk11 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 396 20) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk12` · line 381 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk12 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 416 15) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `ThreeSquareSpread.chunk13` · line 386 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.chunk13 :
  List.foldl ThreeSquareSpread.stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) (List.range' 431 15) =
    (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445])
```

- `ThreeSquareSpread.range_split` · line 391 · verified · axioms none

```lean
ThreeSquareSpread.range_split :
  List.range' 1 445 =
    List.range' 1 80 ++
      (List.range' 81 60 ++
        (List.range' 141 50 ++
          (List.range' 191 40 ++
            (List.range' 231 35 ++
              (List.range' 266 30 ++
                (List.range' 296 30 ++
                  (List.range' 326 25 ++
                    (List.range' 351 25 ++
                      (List.range' 376 20 ++ (List.range' 396 20 ++ (List.range' 416 15 ++ List.range' 431 15)))))))))))
```

- `ThreeSquareSpread.F_445` · line 406 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.F_445 : ThreeSquareSpread.F 445 = (17, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445])
```

- `ThreeSquareSpread.initial_record_set` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.initial_record_set (k : ℕ) (hk : k ≤ 445) :
  k ∈ OMA.S_oeis_a395008.recordsThrough k ↔ k ∈ #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]
```

- `ThreeSquareSpread.count_initial` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.count_initial {k : ℕ} (hk : k ≤ 446) :
  Nat.count (fun j => j ∈ OMA.S_oeis_a395008.recordsThrough j) k =
    Nat.count (fun j => j ∈ #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]) k
```

- `ThreeSquareSpread.initial_entry` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.initial_entry {i k : ℕ} (hk : k ≤ 445) (hm : k ∈ #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445])
  (hc : Nat.count (fun j => j ∈ #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]) k = i) :
  OMA.S_oeis_a395008.a (i + 1) = k
```

- `ThreeSquareSpread.initial_terms` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.initial_terms :
  List.map (fun i => OMA.S_oeis_a395008.a (i + 1)) (List.range 12) = [1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445]
```

### [`Legendre.lean`](lean/Legendre.lean)

**verified.**

- `QuaternionBalance.ThreeSquares.three_squares_of_squarefree` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.three_squares_of_squarefree
  (T :
    ∀ (m : ℕ),
      Squarefree m → m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 → ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = m)
  (k : ℕ) : k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6 → ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = k
```

- `QuaternionBalance.ThreeSquares.dvd_of_dvd_sq_add` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.dvd_of_dvd_sq_add (p : ℕ) [Fact (Nat.Prime p)] (hp : p % 4 = 3) (m R : ℤ)
  (hmR : ↑p ∣ m - R ^ 2) (hpm : ¬↑p ∣ m) (e y : ℤ) (h : ↑p ∣ e ^ 2 + m * y ^ 2) : ↑p ∣ e ∧ ↑p ∣ y
```

- `QuaternionBalance.ThreeSquares.even_padicValNat_sq_add` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.even_padicValNat_sq_add (p : ℕ) [Fact (Nat.Prime p)] (hp : p % 4 = 3) (m R : ℤ)
  (hmR : ↑p ∣ m - R ^ 2) (hpm : ¬↑p ∣ m) (N : ℕ) (e y : ℤ) : ↑N = e ^ 2 + m * y ^ 2 → Even (padicValNat p N)
```

- `QuaternionBalance.ThreeSquares.form_is_two_squares` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
  (hQ : ∀ (p : ℕ), Nat.Prime p → p % 4 = 3 → ¬p ∣ Q) (G : ℕ) (R e y : ℤ) (h1 : ↑m = R ^ 2 + ↑G)
  (h2 : ↑Q * ↑G = e ^ 2 + ↑m * y ^ 2) (h3 : ↑m ∣ R - e) : ∃ u w, G = u ^ 2 + w ^ 2
```

- `QuaternionBalance.ThreeSquares.mink` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
  ∃ x y z,
    ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ ↑Q * (↑Q * x + b * y + ↑m * z) ^ 2 + (↑Q * x + b * y) ^ 2 + ↑m * y ^ 2 < 2 * ↑m * ↑Q
```

- `QuaternionBalance.ThreeSquares.three_squares_core` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
  (hQm : m ∣ Q + 1) (hQ : ∀ (p : ℕ), Nat.Prime p → p % 4 = 3 → ¬p ∣ Q) (hb : ↑Q * h = b ^ 2 + ↑m) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = m
```

- `QuaternionBalance.ThreeSquares.exists_sq_add_dvd` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ↑(-m)) : ∃ b, ↑q ∣ b ^ 2 + m
```

- `QuaternionBalance.ThreeSquares.jacobi_eq_neg_one` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : ↑m ∣ a + 1) : jacobiSym a m = jacobiSym (-1) m
```

- `QuaternionBalance.ThreeSquares.exists_aux_one` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
  ∃ Q b h, 0 < Q ∧ m ∣ Q + 1 ∧ (∀ (p : ℕ), Nat.Prime p → p % 4 = 3 → ¬p ∣ Q) ∧ ↑Q * h = b ^ 2 + ↑m
```

- `QuaternionBalance.ThreeSquares.exists_aux_two` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
  ∃ Q b h, 0 < Q ∧ m ∣ Q + 1 ∧ (∀ (p : ℕ), Nat.Prime p → p % 4 = 3 → ¬p ∣ Q) ∧ ↑Q * h = b ^ 2 + ↑m
```

- `QuaternionBalance.ThreeSquares.exists_aux_three` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
  ∃ Q b h, 0 < Q ∧ m ∣ Q + 1 ∧ (∀ (p : ℕ), Nat.Prime p → p % 4 = 3 → ¬p ∣ Q) ∧ ↑Q * h = b ^ 2 + ↑m
```

- `QuaternionBalance.ThreeSquares.three_squares_squarefree` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.three_squares_squarefree (m : ℕ) (hm : Squarefree m)
  (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = m
```

- `QuaternionBalance.ThreeSquares.primitive` · line 534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.ThreeSquares.primitive {n : ℕ} (h4 : ¬4 ∣ n) (h7 : n % 8 ≠ 7) : ∃ x y z, n = x ^ 2 + y ^ 2 + z ^ 2
```

### [`ModThree.lean`](lean/ModThree.lean)

**verified.**

- `ModThreeSpread.span_nonneg` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_nonneg (x y z : ℤ) : 0 ≤ ModThreeSpread.span x y z
```

- `ModThreeSpread.span_ordered` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : ModThreeSpread.span x y z = x - z
```

- `ModThreeSpread.geometric_plus` · line 22 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)
```

- `ModThreeSpread.geometric_minus` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y - 2 * z) (2 * x + y - 2 * z) (2 * x - 2 * y + z) ≤ 3 * (x + y)
```

- `ModThreeSpread.reflection_norm` · line 56 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_norm (x y z : ℤ) :
  (-x + 2 * y + 2 * z) ^ 2 + (2 * x - y + 2 * z) ^ 2 + (2 * x + 2 * y - z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `ModThreeSpread.reflection_integral` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_integral (x y z : ℤ) (h : 3 ∣ x + y + z) :
  3 ∣ -x + 2 * y + 2 * z ∧ 3 ∣ 2 * x - y + 2 * z ∧ 3 ∣ 2 * x + 2 * y - z
```

- `ModThreeSpread.reflection_rep` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_rep (x y z : ℤ) (h : 3 ∣ x + y + z) :
  ((-x + 2 * y + 2 * z) / 3) ^ 2 + ((2 * x - y + 2 * z) / 3) ^ 2 + ((2 * x + 2 * y - z) / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
```

- `ModThreeSpread.span_three` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.span_three (x y z : ℤ) : ModThreeSpread.span (3 * x) (3 * y) (3 * z) = 3 * ModThreeSpread.span x y z
```

- `ModThreeSpread.balanced_of_linear` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_linear {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : 2 * ModThreeSpread.span x y z ≤ x + y) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.reflected_balanced` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflected_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hd : 3 ∣ x - y + z)
  (hw : 2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)) :
  ModThreeSpread.Balanced n
```

- `ModThreeSpread.ordered_balanced` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.ordered_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
  (hd : 3 ∣ x - y + z ∨ 3 ∣ x - y - z) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.residue_alternative` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.residue_alternative {x y z : ℤ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2) :
  3 ∣ x - 2 * y ∧ 3 ∣ z ∨ 3 ∣ x - y + z ∨ 3 ∣ x - y - z
```

- `ModThreeSpread.maximizer_ordered` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_ordered {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) : 0 ≤ y ∧ y ≤ x ∧ |z| ≤ y
```

- `ModThreeSpread.exists_maximizer` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.exists_maximizer {n : ℤ} (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n) :
  ∃ x y z, ModThreeSpread.Maximizer n x y z
```

- `ModThreeSpread.maximizer_divisible` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible {n x y z : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n)
  (h : ModThreeSpread.Maximizer n x y z) : 3 ∣ x - 2 * y ∧ 3 ∣ z
```

- `ModThreeSpread.maximizer_images` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_images {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) (hd : 3 ∣ x - 2 * y ∧ 3 ∣ z) :
  (∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = -(x - 2 * y) + 2 * z) ∧
    ∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = x - 2 * y + 2 * z
```

- `ModThreeSpread.maximizer_divisible_pow` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible_pow {n : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n) (k : ℕ)
  (x y z : ℤ) : ModThreeSpread.Maximizer n x y z → 3 ^ k ∣ x - 2 * y ∧ 3 ^ k ∣ z
```

- `ModThreeSpread.eq_zero_of_three_pow_dvd` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ (k : ℕ), 3 ^ k ∣ x) : x = 0
```

- `ModThreeSpread.balanced_of_mod_three` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_mod_three {n : ℤ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℤ), n ≠ 5 * y ^ 2) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.sorted_representation` · line 249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.sorted_representation {n : ℤ} (h : ModThreeSpread.Balanced n) :
  ∃ x y z, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.balanced_nat` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_nat {n : ℕ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℕ), n ≠ 5 * y ^ 2) : ∃ x y, ∃ z ≤ y, y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

### [`ModThreeSorting.lean`](lean/ModThreeSorting.lean)

**verified.**

- `ModThreeSpread.span_nonneg` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_nonneg (x y z : ℤ) : 0 ≤ ModThreeSpread.span x y z
```

- `ModThreeSpread.span_ordered` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : ModThreeSpread.span x y z = x - z
```

- `ModThreeSpread.geometric_plus` · line 22 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)
```

- `ModThreeSpread.geometric_minus` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y - 2 * z) (2 * x + y - 2 * z) (2 * x - 2 * y + z) ≤ 3 * (x + y)
```

- `ModThreeSpread.reflection_norm` · line 56 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_norm (x y z : ℤ) :
  (-x + 2 * y + 2 * z) ^ 2 + (2 * x - y + 2 * z) ^ 2 + (2 * x + 2 * y - z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `ModThreeSpread.reflection_integral` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_integral (x y z : ℤ) (h : 3 ∣ x + y + z) :
  3 ∣ -x + 2 * y + 2 * z ∧ 3 ∣ 2 * x - y + 2 * z ∧ 3 ∣ 2 * x + 2 * y - z
```

- `ModThreeSpread.reflection_rep` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_rep (x y z : ℤ) (h : 3 ∣ x + y + z) :
  ((-x + 2 * y + 2 * z) / 3) ^ 2 + ((2 * x - y + 2 * z) / 3) ^ 2 + ((2 * x + 2 * y - z) / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
```

- `ModThreeSpread.span_three` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.span_three (x y z : ℤ) : ModThreeSpread.span (3 * x) (3 * y) (3 * z) = 3 * ModThreeSpread.span x y z
```

- `ModThreeSpread.balanced_of_linear` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_linear {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : 2 * ModThreeSpread.span x y z ≤ x + y) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.reflected_balanced` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflected_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hd : 3 ∣ x - y + z)
  (hw : 2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)) :
  ModThreeSpread.Balanced n
```

- `ModThreeSpread.ordered_balanced` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.ordered_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
  (hd : 3 ∣ x - y + z ∨ 3 ∣ x - y - z) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.residue_alternative` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.residue_alternative {x y z : ℤ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2) :
  3 ∣ x - 2 * y ∧ 3 ∣ z ∨ 3 ∣ x - y + z ∨ 3 ∣ x - y - z
```

- `ModThreeSpread.maximizer_ordered` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_ordered {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) : 0 ≤ y ∧ y ≤ x ∧ |z| ≤ y
```

- `ModThreeSpread.exists_maximizer` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.exists_maximizer {n : ℤ} (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n) :
  ∃ x y z, ModThreeSpread.Maximizer n x y z
```

- `ModThreeSpread.maximizer_divisible` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible {n x y z : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n)
  (h : ModThreeSpread.Maximizer n x y z) : 3 ∣ x - 2 * y ∧ 3 ∣ z
```

- `ModThreeSpread.maximizer_images` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_images {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) (hd : 3 ∣ x - 2 * y ∧ 3 ∣ z) :
  (∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = -(x - 2 * y) + 2 * z) ∧
    ∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = x - 2 * y + 2 * z
```

- `ModThreeSpread.maximizer_divisible_pow` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible_pow {n : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n) (k : ℕ)
  (x y z : ℤ) : ModThreeSpread.Maximizer n x y z → 3 ^ k ∣ x - 2 * y ∧ 3 ^ k ∣ z
```

- `ModThreeSpread.eq_zero_of_three_pow_dvd` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ (k : ℕ), 3 ^ k ∣ x) : x = 0
```

- `ModThreeSpread.balanced_of_mod_three` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_mod_three {n : ℤ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℤ), n ≠ 5 * y ^ 2) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.sorted_representation` · line 249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.sorted_representation {n : ℤ} (h : ModThreeSpread.Balanced n) :
  ∃ x y z, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.balanced_nat` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_nat {n : ℕ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℕ), n ≠ 5 * y ^ 2) : ∃ x y, ∃ z ≤ y, y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.sorted_norm_span` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.sorted_norm_span (a b c : ℤ) :
  ∃ x y z, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧ x - z = ModThreeSpread.span a b c
```

### [`ModularAudit.lean`](lean/unverified/ModularAudit.lean)

**unverified (not standalone, imports `Finite.lean`, `QuaternionBase.lean`, `QuaternionGroup0.lean`, `QuaternionGroup1.lean`, `QuaternionGroup2.lean`, `QuaternionGroup3.lean`, `SevenCertificate.lean`, `SmallMultiplier.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuaternionGroup0'

- `inner_loop` · line 59 · unverified · axioms unavailable

```lean
private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init
```

- `spread_eq` · line 68 · unverified · axioms unavailable

```lean
theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none
```

- `cell_attains` · line 85 · unverified · axioms unavailable

```lean
private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w
```

- `row_attains` · line 91 · unverified · axioms unavailable

```lean
private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `scan_attains` · line 99 · unverified · axioms unavailable

```lean
theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w
```

- `spread_attains` · line 114 · unverified · axioms unavailable

```lean
theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w
```

- `even_of_rep` · line 148 · unverified · axioms unavailable

```lean
private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2)
```

- `four_attains` · line 161 · unverified · axioms unavailable

```lean
theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2)
```

- `spread_four` · line 180 · unverified · axioms unavailable

```lean
theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·)
```

- `records_eq` · line 214 · unverified · axioms unavailable

```lean
theorem records_eq (b : ℕ) : recordsThrough b = (F b).2
```

- `F_succ` · line 231 · unverified · axioms unavailable

```lean
theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1)
```

- `mem_stp` · line 236 · unverified · axioms unavailable

```lean
theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k
```

- `mem_stp_of_mem` · line 244 · unverified · axioms unavailable

```lean
theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2
```

- `le_of_mem_F` · line 252 · unverified · axioms unavailable

```lean
theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b
```

- `step_peak` · line 265 · unverified · axioms unavailable

```lean
theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k)
```

- `peak_lt` · line 274 · unverified · axioms unavailable

```lean
theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r
```

- `record_iff` · line 291 · unverified · axioms unavailable

```lean
theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k
```

- `width_four` · line 304 · unverified · axioms unavailable

```lean
theorem width_four (n : ℕ) : width (4*n) = 2*width n
```

- `width_scale` · line 309 · unverified · axioms unavailable

```lean
theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b
```

- `width_sq_le` · line 320 · unverified · axioms unavailable

```lean
theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n
```

- `width_power_four` · line 336 · unverified · axioms unavailable

```lean
theorem width_power_four (t : ℕ) : width (4^t) = 2^t
```

- `power_four_record` · line 340 · unverified · axioms unavailable

```lean
theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t)
```

- `infinitely_many_records` · line 350 · unverified · axioms unavailable

```lean
theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k}
```

- `record_does_not_always_scale` · line 358 · unverified · axioms unavailable

```lean
theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40
```

- `record_four_imp_record` · line 361 · unverified · axioms unavailable

```lean
theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n
```

- `sequence_upper_bound` · line 371 · unverified · axioms unavailable

```lean
theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1)
```

- `sequence_strictMono` · line 377 · unverified · axioms unavailable

```lean
theorem sequence_strictMono : StrictMono (fun i => a (i+1))
```

- `mem_F_iff` · line 385 · unverified · axioms unavailable

```lean
theorem mem_F_iff {k b : ℕ} (hkb : k ≤ b) : k ∈ (F b).2 ↔ k ∈ (F k).2
```

- `chunk1` · line 397 · unverified · axioms unavailable

```lean
theorem chunk1 :
    (List.range' 1 80).foldl stp (0, #[]) =
    (8, #[1, 4, 10, 16, 37, 58, 64])
```

- `chunk2` · line 402 · unverified · axioms unavailable

```lean
theorem chunk2 :
    (List.range' 81 60).foldl stp (8, #[1, 4, 10, 16, 37, 58, 64]) =
    (9, #[1, 4, 10, 16, 37, 58, 64, 130])
```

- `chunk3` · line 407 · unverified · axioms unavailable

```lean
theorem chunk3 :
    (List.range' 141 50).foldl stp (9, #[1, 4, 10, 16, 37, 58, 64, 130]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `chunk4` · line 412 · unverified · axioms unavailable

```lean
theorem chunk4 :
    (List.range' 191 40).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148])
```

- `chunk5` · line 417 · unverified · axioms unavailable

```lean
theorem chunk5 :
    (List.range' 231 35).foldl stp (12, #[1, 4, 10, 16, 37, 58, 64, 130, 148]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk6` · line 422 · unverified · axioms unavailable

```lean
theorem chunk6 :
    (List.range' 266 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk7` · line 427 · unverified · axioms unavailable

```lean
theorem chunk7 :
    (List.range' 296 30).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk8` · line 432 · unverified · axioms unavailable

```lean
theorem chunk8 :
    (List.range' 326 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk9` · line 437 · unverified · axioms unavailable

```lean
theorem chunk9 :
    (List.range' 351 25).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk10` · line 442 · unverified · axioms unavailable

```lean
theorem chunk10 :
    (List.range' 376 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk11` · line 447 · unverified · axioms unavailable

```lean
theorem chunk11 :
    (List.range' 396 20).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

- `chunk12` · line 452 · unverified · axioms unavailable

```lean
theorem chunk12 :
    (List.range' 416 15).foldl stp (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256]) =
    (16, #[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256])
```

161 more declarations are in [`ModularAudit.lean`](lean/unverified/ModularAudit.lean).

### [`Nine.lean`](lean/unverified/Nine.lean)

**unverified — fails.**

First error

> unknown tactic

- `residues_zero_three` · line 4 · unverified · axioms unavailable

```lean
theorem residues_zero_three {x y z : ℤ} (h : 3 ∣ x^2+y^2+z^2) :
    (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∨ (¬3 ∣ x ∧ ¬3 ∣ y ∧ ¬3 ∣ z)
```

- `sign_residue_one` · line 16 · unverified · axioms unavailable

```lean
theorem sign_residue_one (x : ℤ) (hx : ¬3∣x) :
    ∃ a : ℤ, a^2=x^2 ∧ a%3=1
```

- `descent_nine` · line 24 · unverified · axioms unavailable

```lean
theorem descent_nine (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=9*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n
```

- `balanced_nine_of_rep` · line 57 · unverified · axioms unavailable

```lean
theorem balanced_nine_of_rep {n : ℤ} (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) :
    Balanced (9*n)
```

- `balanced_nine` · line 67 · unverified · axioms unavailable

```lean
theorem balanced_nine {n : ℤ} (hdiv : 9 ∣ n)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) : Balanced n
```

### [`NineTest.lean`](lean/NineTest.lean)

**verified.**

- `ModThreeSpread.span_nonneg` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_nonneg (x y z : ℤ) : 0 ≤ ModThreeSpread.span x y z
```

- `ModThreeSpread.span_ordered` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : ModThreeSpread.span x y z = x - z
```

- `ModThreeSpread.geometric_plus` · line 22 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)
```

- `ModThreeSpread.geometric_minus` · line 36 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y - 2 * z) (2 * x + y - 2 * z) (2 * x - 2 * y + z) ≤ 3 * (x + y)
```

- `ModThreeSpread.reflection_norm` · line 56 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_norm (x y z : ℤ) :
  (-x + 2 * y + 2 * z) ^ 2 + (2 * x - y + 2 * z) ^ 2 + (2 * x + 2 * y - z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `ModThreeSpread.reflection_integral` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_integral (x y z : ℤ) (h : 3 ∣ x + y + z) :
  3 ∣ -x + 2 * y + 2 * z ∧ 3 ∣ 2 * x - y + 2 * z ∧ 3 ∣ 2 * x + 2 * y - z
```

- `ModThreeSpread.reflection_rep` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_rep (x y z : ℤ) (h : 3 ∣ x + y + z) :
  ((-x + 2 * y + 2 * z) / 3) ^ 2 + ((2 * x - y + 2 * z) / 3) ^ 2 + ((2 * x + 2 * y - z) / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
```

- `ModThreeSpread.span_three` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.span_three (x y z : ℤ) : ModThreeSpread.span (3 * x) (3 * y) (3 * z) = 3 * ModThreeSpread.span x y z
```

- `ModThreeSpread.balanced_of_linear` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_linear {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : 2 * ModThreeSpread.span x y z ≤ x + y) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.reflected_balanced` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflected_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hd : 3 ∣ x - y + z)
  (hw : 2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)) :
  ModThreeSpread.Balanced n
```

- `ModThreeSpread.ordered_balanced` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.ordered_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
  (hd : 3 ∣ x - y + z ∨ 3 ∣ x - y - z) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.residue_alternative` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.residue_alternative {x y z : ℤ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2) :
  3 ∣ x - 2 * y ∧ 3 ∣ z ∨ 3 ∣ x - y + z ∨ 3 ∣ x - y - z
```

- `ModThreeSpread.maximizer_ordered` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_ordered {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) : 0 ≤ y ∧ y ≤ x ∧ |z| ≤ y
```

- `ModThreeSpread.exists_maximizer` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.exists_maximizer {n : ℤ} (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n) :
  ∃ x y z, ModThreeSpread.Maximizer n x y z
```

- `ModThreeSpread.maximizer_divisible` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible {n x y z : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n)
  (h : ModThreeSpread.Maximizer n x y z) : 3 ∣ x - 2 * y ∧ 3 ∣ z
```

- `ModThreeSpread.maximizer_images` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_images {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) (hd : 3 ∣ x - 2 * y ∧ 3 ∣ z) :
  (∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = -(x - 2 * y) + 2 * z) ∧
    ∃ a b c, ModThreeSpread.Maximizer n a b c ∧ 3 * c = x - 2 * y + 2 * z
```

- `ModThreeSpread.maximizer_divisible_pow` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_divisible_pow {n : ℤ} (hn : n % 3 = 2) (hbad : ¬ModThreeSpread.Balanced n) (k : ℕ)
  (x y z : ℤ) : ModThreeSpread.Maximizer n x y z → 3 ^ k ∣ x - 2 * y ∧ 3 ^ k ∣ z
```

- `ModThreeSpread.eq_zero_of_three_pow_dvd` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ (k : ℕ), 3 ^ k ∣ x) : x = 0
```

- `ModThreeSpread.balanced_of_mod_three` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_mod_three {n : ℤ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℤ), n ≠ 5 * y ^ 2) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.sorted_representation` · line 249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.sorted_representation {n : ℤ} (h : ModThreeSpread.Balanced n) :
  ∃ x y z, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.balanced_nat` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_nat {n : ℕ} (hn : n % 3 = 2) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n)
  (hex : ∀ (y : ℕ), n ≠ 5 * y ^ 2) : ∃ x y, ∃ z ≤ y, y ≤ x ∧ x ^ 2 + y ^ 2 + z ^ 2 = n ∧ 2 * (x - z) ^ 2 ≤ n
```

- `ModThreeSpread.residues_zero_three` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.residues_zero_three {x y z : ℤ} (h : 3 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
  3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∨ ¬3 ∣ x ∧ ¬3 ∣ y ∧ ¬3 ∣ z
```

- `ModThreeSpread.sign_residue_one` · line 321 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.sign_residue_one (x : ℤ) (hx : ¬3 ∣ x) : ∃ a, a ^ 2 = x ^ 2 ∧ a % 3 = 1
```

- `ModThreeSpread.descent_nine` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.descent_nine (n : ℤ) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = 9 * n) : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n
```

- `ModThreeSpread.balanced_nine_of_rep` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_nine_of_rep {n : ℤ} (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n) :
  ModThreeSpread.Balanced (9 * n)
```

- `ModThreeSpread.balanced_nine` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_nine {n : ℤ} (hdiv : 9 ∣ n) (hrep : ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n) :
  ModThreeSpread.Balanced n
```

### [`OriginalReduction.lean`](lean/unverified/OriginalReduction.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `count_congr_below` · line 22 · unverified · axioms unavailable

```lean
private theorem count_congr_below {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {n : ℕ} (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n
```

- `first_entry` · line 30 · unverified · axioms unavailable

```lean
private theorem first_entry (h : H1) {i k : ℕ} (hk : k ≤ 445)
    (hmem : k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
    (hc : Nat.count (fun j =>
      j ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)) k = i) :
    a (i + 1) = k
```

- `count_scaled` · line 39 · unverified · axioms unavailable

```lean
private theorem count_scaled {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ k, 445 < k → (p k ↔ ∃ j, 112 ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : 112 ≤ m) :
    Nat.count p (4 * m) + Nat.count p 112 = Nat.count p m + Nat.count p 446
```

- `main` · line 84 · unverified · axioms unavailable

```lean
theorem main : H1 → H2 →
    ((List.range 12).map (fun i => a (i + 1)) = [1,4,10,16,37,58,64,130,148,232,256,445] ∧
      ∀ n : ℕ, 13 ≤ n → a n=4*a (n-5))
```

### [`Own.lean`](lean/unverified/Own.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

- `width_sq_le` · line 5 · unverified · axioms unavailable

```lean
theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n
```

- `width_power_four` · line 21 · unverified · axioms unavailable

```lean
theorem width_power_four (t : ℕ) : width (4^t) = 2^t
```

- `power_four_record` · line 25 · unverified · axioms unavailable

```lean
theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t)
```

- `infinitely_many_records` · line 35 · unverified · axioms unavailable

```lean
theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k}
```

- `record_does_not_always_scale` · line 43 · unverified · axioms unavailable

```lean
theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40
```

- `record_four_imp_record` · line 46 · unverified · axioms unavailable

```lean
theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n
```

- `sequence_upper_bound` · line 56 · unverified · axioms unavailable

```lean
theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1)
```

- `sequence_strictMono` · line 62 · unverified · axioms unavailable

```lean
theorem sequence_strictMono : StrictMono (fun i => a (i+1))
```

### [`Progress.lean`](lean/Progress.lean)

**verified.**

- `ThreeSquareSpread.inner_loop` · line 53 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
  (forIn L init fun y s =>
        if ThreeSquareSpread.Good n z y then
          pure
            (ForInStep.yield
              (some (min (s.getD (ThreeSquareSpread.root n z y - z)) (ThreeSquareSpread.root n z y - z))))
        else pure (ForInStep.yield s)).run =
    List.foldl (ThreeSquareSpread.cell n z) init L
```

- `ThreeSquareSpread.spread_eq` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_eq (n : ℕ) :
  OMA.S_oeis_a395008.spread n = List.foldl (ThreeSquareSpread.row n) none (ThreeSquareSpread.zs n)
```

- `ThreeSquareSpread.cell_attains` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.cell_attains (n z y w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.cell n z s y) w ↔
    ThreeSquareSpread.Attains s w ∨ ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.row_attains` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.row_attains (n z w : ℕ) (s : Option ℕ) :
  ThreeSquareSpread.Attains (ThreeSquareSpread.row n s z) w ↔
    ThreeSquareSpread.Attains s w ∨
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.scan_attains` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.scan_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔
    ∃ z ∈ ThreeSquareSpread.zs n,
      ∃ y ∈ ThreeSquareSpread.ys n z, ThreeSquareSpread.Good n z y ∧ ThreeSquareSpread.root n z y - z ≤ w
```

- `ThreeSquareSpread.spread_attains` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) w ↔ ∃ x y z, ThreeSquareSpread.Rep n x y z ∧ x - z ≤ w
```

- `ThreeSquareSpread.even_of_rep` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.even_of_rep {n x y z : ℕ} (h : ThreeSquareSpread.Rep (4 * n) x y z) :
  x = 2 * (x / 2) ∧ y = 2 * (y / 2) ∧ z = 2 * (z / 2)
```

- `ThreeSquareSpread.four_attains` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.four_attains (n w : ℕ) :
  ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread (4 * n)) w ↔
    ThreeSquareSpread.Attains (OMA.S_oeis_a395008.spread n) (w / 2)
```

- `ThreeSquareSpread.spread_four` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.spread_four (n : ℕ) :
  OMA.S_oeis_a395008.spread (4 * n) = Option.map (fun x => 2 * x) (OMA.S_oeis_a395008.spread n)
```

- `ThreeSquareSpread.records_eq` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.records_eq (b : ℕ) : OMA.S_oeis_a395008.recordsThrough b = (ThreeSquareSpread.F b).2
```

- `ThreeSquareSpread.F_succ` · line 225 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.F_succ (b : ℕ) : ThreeSquareSpread.F (b + 1) = ThreeSquareSpread.stp (ThreeSquareSpread.F b) (b + 1)
```

- `ThreeSquareSpread.mem_stp` · line 230 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (ThreeSquareSpread.stp st k).2) : x ∈ st.2 ∨ x = k
```

- `ThreeSquareSpread.mem_stp_of_mem` · line 238 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (ThreeSquareSpread.stp st k).2
```

- `ThreeSquareSpread.le_of_mem_F` · line 246 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.le_of_mem_F (b x : ℕ) : x ∈ (ThreeSquareSpread.F b).2 → x ≤ b
```

- `ThreeSquareSpread.step_peak` · line 259 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.step_peak (s : ℕ × Array ℕ) (k : ℕ) :
  (ThreeSquareSpread.stp s k).1 = max s.1 (ThreeSquareSpread.width k)
```

- `ThreeSquareSpread.peak_lt` · line 268 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.peak_lt (b r : ℕ) :
  (ThreeSquareSpread.F b).1 < r ↔ 0 < r ∧ ∀ (i : ℕ), 0 < i → i ≤ b → ThreeSquareSpread.width i < r
```

- `ThreeSquareSpread.record_iff` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_iff {k : ℕ} (hk : 0 < k) :
  ThreeSquareSpread.Record k ↔
    0 < ThreeSquareSpread.width k ∧ ∀ (i : ℕ), 0 < i → i < k → ThreeSquareSpread.width i < ThreeSquareSpread.width k
```

- `ThreeSquareSpread.width_four` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_four (n : ℕ) : ThreeSquareSpread.width (4 * n) = 2 * ThreeSquareSpread.width n
```

- `ThreeSquareSpread.width_scale` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_scale (b t : ℕ) : ThreeSquareSpread.width (4 ^ t * b) = 2 ^ t * ThreeSquareSpread.width b
```

- `ThreeSquareSpread.width_sq_le` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_sq_le (n : ℕ) : ThreeSquareSpread.width n ^ 2 ≤ n
```

- `ThreeSquareSpread.width_power_four` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.width_power_four (t : ℕ) : ThreeSquareSpread.width (4 ^ t) = 2 ^ t
```

- `ThreeSquareSpread.power_four_record` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.power_four_record (t : ℕ) : 4 ^ t ∈ OMA.S_oeis_a395008.recordsThrough (4 ^ t)
```

- `ThreeSquareSpread.infinitely_many_records` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.infinitely_many_records : {k | k ∈ OMA.S_oeis_a395008.recordsThrough k}.Infinite
```

- `ThreeSquareSpread.record_does_not_always_scale` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_does_not_always_scale :
  10 ∈ OMA.S_oeis_a395008.recordsThrough 10 ∧ 40 ∉ OMA.S_oeis_a395008.recordsThrough 40
```

- `ThreeSquareSpread.record_four_imp_record` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.record_four_imp_record (n : ℕ) (hn : 0 < n) (hr : 4 * n ∈ OMA.S_oeis_a395008.recordsThrough (4 * n)) :
  n ∈ OMA.S_oeis_a395008.recordsThrough n
```

- `ThreeSquareSpread.sequence_upper_bound` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.sequence_upper_bound (n : ℕ) : OMA.S_oeis_a395008.a n ≤ 4 ^ (n - 1)
```

- `ThreeSquareSpread.sequence_strictMono` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquareSpread.sequence_strictMono : StrictMono fun i => OMA.S_oeis_a395008.a (i + 1)
```

- `ModThreeSpread.span_nonneg` · line 383 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_nonneg (x y z : ℤ) : 0 ≤ ModThreeSpread.span x y z
```

- `ModThreeSpread.span_ordered` · line 389 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : ModThreeSpread.span x y z = x - z
```

- `ModThreeSpread.geometric_plus` · line 395 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)
```

- `ModThreeSpread.geometric_minus` · line 409 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hgap : y + 2 * z < x) :
  2 * ModThreeSpread.span (-x - 2 * y - 2 * z) (2 * x + y - 2 * z) (2 * x - 2 * y + z) ≤ 3 * (x + y)
```

- `ModThreeSpread.reflection_norm` · line 429 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_norm (x y z : ℤ) :
  (-x + 2 * y + 2 * z) ^ 2 + (2 * x - y + 2 * z) ^ 2 + (2 * x + 2 * y - z) ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `ModThreeSpread.reflection_integral` · line 433 · verified · axioms `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_integral (x y z : ℤ) (h : 3 ∣ x + y + z) :
  3 ∣ -x + 2 * y + 2 * z ∧ 3 ∣ 2 * x - y + 2 * z ∧ 3 ∣ 2 * x + 2 * y - z
```

- `ModThreeSpread.reflection_rep` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflection_rep (x y z : ℤ) (h : 3 ∣ x + y + z) :
  ((-x + 2 * y + 2 * z) / 3) ^ 2 + ((2 * x - y + 2 * z) / 3) ^ 2 + ((2 * x + 2 * y - z) / 3) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2
```

- `ModThreeSpread.span_three` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.span_three (x y z : ℤ) : ModThreeSpread.span (3 * x) (3 * y) (3 * z) = 3 * ModThreeSpread.span x y z
```

- `ModThreeSpread.balanced_of_linear` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.balanced_of_linear {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : 2 * ModThreeSpread.span x y z ≤ x + y) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.reflected_balanced` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.reflected_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hx : 0 ≤ x) (hy : 0 ≤ y)
  (hd : 3 ∣ x - y + z)
  (hw : 2 * ModThreeSpread.span (-x - 2 * y + 2 * z) (2 * x + y + 2 * z) (2 * x - 2 * y - z) ≤ 3 * (x + y)) :
  ModThreeSpread.Balanced n
```

- `ModThreeSpread.ordered_balanced` · line 483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.ordered_balanced {n x y z : ℤ} (he : x ^ 2 + y ^ 2 + z ^ 2 = n) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
  (hd : 3 ∣ x - y + z ∨ 3 ∣ x - y - z) : ModThreeSpread.Balanced n
```

- `ModThreeSpread.residue_alternative` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.residue_alternative {x y z : ℤ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2) :
  3 ∣ x - 2 * y ∧ 3 ∣ z ∨ 3 ∣ x - y + z ∨ 3 ∣ x - y - z
```

- `ModThreeSpread.maximizer_ordered` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModThreeSpread.maximizer_ordered {n x y z : ℤ} (h : ModThreeSpread.Maximizer n x y z) : 0 ≤ y ∧ y ≤ x ∧ |z| ≤ y
```

33 more declarations are in [`Progress.lean`](lean/Progress.lean).

### [`QNames.lean`](lean/unverified/QNames.lean)

**unverified — fails.**

First error

> Unknown constant `Array.getElem!_eq_getElem`

No named theorems or lemmas found.

### [`Quaternion.lean`](lean/Quaternion.lean)

**verified.**

- `QuaternionBalance.span_nonneg` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.span_nonneg (x y z : ℝ) : 0 ≤ QuaternionBalance.span x y z
```

- `QuaternionBalance.span_bound` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.span_bound {a b c H : ℝ} (hH : 0 ≤ H) (hab : |a| - |b| ≤ H) (hac : |a| - |c| ≤ H)
  (hba : |b| - |a| ≤ H) (hbc : |b| - |c| ≤ H) (hca : |c| - |a| ≤ H) (hcb : |c| - |b| ≤ H) :
  QuaternionBalance.span a b c ≤ H
```

- `QuaternionBalance.pair_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.pair_bound {a b H s : ℝ} (hs : s = -1 ∨ s = 0 ∨ s = 1) (hp : a - s * b ≤ H) (hm : -a - s * b ≤ H) :
  |a| - |b| ≤ H
```

- `QuaternionBalance.triangle0` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle0 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : 2 * y ≤ x) (h1 : 2 * A ≤ 2 * U)
  (h2 : 2 * A + B ≤ 2 * U + V) (h3 : 2 * A + B + C ≤ 2 * U + V) : A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle1` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle1 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hyx : y ≤ x) (hyz : x ≤ 2 * (y - z))
  (h1 : 2 * A + B ≤ 2 * U + V) (h2 : 2 * A + 2 * B ≤ 2 * U + 2 * V) (h3 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V) :
  A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle2` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle2 {x y z A B C U V : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) (hzx : x ≤ 2 * z)
  (h1 : 2 * A + B + C ≤ 2 * U + V) (h2 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V)
  (h3 : 2 * A + 2 * B + 2 * C ≤ 2 * U + 2 * V) : A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle3` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle3 {x y z A B C U V : ℝ} (hxy : x ≤ 2 * y) (hzx : 2 * z ≤ x) (hyz : 2 * (y - z) ≤ x)
  (h1 : 2 * A + B ≤ 2 * U + V) (h2 : 2 * A + B + C ≤ 2 * U + V) (h3 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V) :
  A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.norm_identity` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.norm_identity (a b c d x y z : ℝ) :
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z) ^ 2 +
        (2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z) ^ 2 +
      (2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z) ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.product_bounds` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.product_bounds {x y l u v w : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) (hx : l ≤ x ∧ x ≤ u) (hy : v ≤ y ∧ y ≤ w) :
  l * v ≤ x * y ∧ x * y ≤ u * w
```

- `QuaternionBalance.b_bounds` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.b_bounds {a b B C al ah Bl Bh Cl Ch bl bh : ℝ} (ha0 : 0 ≤ al) (hBl : 0 ≤ Bl) (hCl : 0 ≤ Cl)
  (hbl : 0 ≤ bl) (hbh : 0 ≤ bh) (hb : 0 ≤ b) (ha : al ≤ a ∧ a ≤ ah) (hB : Bl ≤ B ∧ B ≤ Bh) (hC : Cl ≤ C ∧ C ≤ Ch)
  (hn : a ^ 2 + b ^ 2 * (1 + B ^ 2 + C ^ 2) = 1) (hlo : bl ^ 2 * (1 + Bh ^ 2 + Ch ^ 2) ≤ 1 - ah ^ 2)
  (hhi : 1 - al ^ 2 ≤ bh ^ 2 * (1 + Bl ^ 2 + Cl ^ 2)) : bl ≤ b ∧ b ≤ bh
```

- `QuaternionBalance.finish0` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.finish0 {a b c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : QuaternionBalance.span a b c ≤ 13 / 25 * (x + y)) :
  11 * QuaternionBalance.span a b c ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.finish1` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.finish1 {a b c x y z : ℝ} (hx : 0 ≤ x) (h : QuaternionBalance.span a b c ≤ 147 / 200 * x) :
  11 * QuaternionBalance.span a b c ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

### [`QuaternionBase.lean`](lean/QuaternionBase.lean)

**verified (not standalone, imports `QuaternionHelpers.lean`).**

- `QuaternionBalance.Qnorm0` · line 295 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm0.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q0 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q0 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q0 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale0` · line 299 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale0.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q0 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q0 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q0 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q0 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast0` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast0 (a b c d x y z : ℤ) :
  QuaternionBalance.Q0 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q0 a b c d x y z).1, ↑(QuaternionBalance.Q0 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q0 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm1` · line 313 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm1.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q1 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q1 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q1 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale1` · line 317 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale1.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q1 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q1 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q1 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q1 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast1` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast1 (a b c d x y z : ℤ) :
  QuaternionBalance.Q1 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q1 a b c d x y z).1, ↑(QuaternionBalance.Q1 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q1 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm2` · line 331 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm2.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q2 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q2 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q2 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale2` · line 335 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale2.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q2 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q2 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q2 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q2 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast2` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast2 (a b c d x y z : ℤ) :
  QuaternionBalance.Q2 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q2 a b c d x y z).1, ↑(QuaternionBalance.Q2 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q2 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm3` · line 349 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm3.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q3 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q3 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q3 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale3` · line 353 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale3.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q3 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q3 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q3 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q3 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast3` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast3 (a b c d x y z : ℤ) :
  QuaternionBalance.Q3 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q3 a b c d x y z).1, ↑(QuaternionBalance.Q3 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q3 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm4` · line 367 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm4.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q4 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q4 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q4 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale4` · line 371 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale4.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q4 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q4 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q4 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q4 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast4` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast4 (a b c d x y z : ℤ) :
  QuaternionBalance.Q4 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q4 a b c d x y z).1, ↑(QuaternionBalance.Q4 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q4 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm5` · line 385 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm5.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q5 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q5 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q5 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale5` · line 389 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale5.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q5 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q5 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q5 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q5 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast5` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast5 (a b c d x y z : ℤ) :
  QuaternionBalance.Q5 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q5 a b c d x y z).1, ↑(QuaternionBalance.Q5 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q5 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm6` · line 403 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm6.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q6 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q6 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q6 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale6` · line 407 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale6.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q6 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q6 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q6 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q6 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast6` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast6 (a b c d x y z : ℤ) :
  QuaternionBalance.Q6 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q6 a b c d x y z).1, ↑(QuaternionBalance.Q6 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q6 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm7` · line 421 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm7.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q7 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q7 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q7 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale7` · line 425 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale7.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q7 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q7 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q7 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q7 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast7` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast7 (a b c d x y z : ℤ) :
  QuaternionBalance.Q7 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q7 a b c d x y z).1, ↑(QuaternionBalance.Q7 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q7 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm8` · line 439 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm8.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q8 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q8 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q8 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale8` · line 443 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale8.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q8 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q8 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q8 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q8 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast8` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast8 (a b c d x y z : ℤ) :
  QuaternionBalance.Q8 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q8 a b c d x y z).1, ↑(QuaternionBalance.Q8 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q8 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm9` · line 457 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm9.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q9 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q9 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q9 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale9` · line 461 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale9.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q9 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q9 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q9 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q9 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast9` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast9 (a b c d x y z : ℤ) :
  QuaternionBalance.Q9 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q9 a b c d x y z).1, ↑(QuaternionBalance.Q9 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q9 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm10` · line 475 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm10.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q10 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q10 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q10 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale10` · line 479 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale10.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q10 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q10 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q10 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q10 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast10` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast10 (a b c d x y z : ℤ) :
  QuaternionBalance.Q10 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q10 a b c d x y z).1, ↑(QuaternionBalance.Q10 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q10 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm11` · line 493 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm11.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q11 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q11 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q11 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale11` · line 497 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale11.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q11 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q11 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q11 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q11 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast11` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast11 (a b c d x y z : ℤ) :
  QuaternionBalance.Q11 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q11 a b c d x y z).1, ↑(QuaternionBalance.Q11 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q11 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm12` · line 511 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm12.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q12 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q12 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q12 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.Qscale12` · line 515 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qscale12.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z r : R) :
  QuaternionBalance.Q12 (r * a) (r * b) (r * c) (r * d) x y z =
    (r ^ 2 * (QuaternionBalance.Q12 a b c d x y z).1, r ^ 2 * (QuaternionBalance.Q12 a b c d x y z).2.1,
      r ^ 2 * (QuaternionBalance.Q12 a b c d x y z).2.2)
```

- `QuaternionBalance.Qcast12` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.Qcast12 (a b c d x y z : ℤ) :
  QuaternionBalance.Q12 ↑a ↑b ↑c ↑d ↑x ↑y ↑z =
    (↑(QuaternionBalance.Q12 a b c d x y z).1, ↑(QuaternionBalance.Q12 a b c d x y z).2.1,
      ↑(QuaternionBalance.Q12 a b c d x y z).2.2)
```

- `QuaternionBalance.Qnorm13` · line 529 · verified · axioms `Quot.sound`, `propext`

```lean
QuaternionBalance.Qnorm13.{u_1} {R : Type u_1} [CommRing R] (a b c d x y z : R) :
  (QuaternionBalance.Q13 a b c d x y z).1 ^ 2 + (QuaternionBalance.Q13 a b c d x y z).2.1 ^ 2 +
      (QuaternionBalance.Q13 a b c d x y z).2.2 ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

395 more declarations are in [`QuaternionBase.lean`](lean/QuaternionBase.lean).

### [`QuaternionBoxTest.lean`](lean/QuaternionBoxTest.lean)

**verified.**

- `QuaternionBalance.span_nonneg` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.span_nonneg (x y z : ℝ) : 0 ≤ QuaternionBalance.span x y z
```

- `QuaternionBalance.span_bound` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.span_bound {a b c H : ℝ} (hH : 0 ≤ H) (hab : |a| - |b| ≤ H) (hac : |a| - |c| ≤ H)
  (hba : |b| - |a| ≤ H) (hbc : |b| - |c| ≤ H) (hca : |c| - |a| ≤ H) (hcb : |c| - |b| ≤ H) :
  QuaternionBalance.span a b c ≤ H
```

- `QuaternionBalance.pair_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.pair_bound {a b H s : ℝ} (hs : s = -1 ∨ s = 0 ∨ s = 1) (hp : a - s * b ≤ H) (hm : -a - s * b ≤ H) :
  |a| - |b| ≤ H
```

- `QuaternionBalance.triangle0` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle0 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : 2 * y ≤ x) (h1 : 2 * A ≤ 2 * U)
  (h2 : 2 * A + B ≤ 2 * U + V) (h3 : 2 * A + B + C ≤ 2 * U + V) : A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle1` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle1 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hyx : y ≤ x) (hyz : x ≤ 2 * (y - z))
  (h1 : 2 * A + B ≤ 2 * U + V) (h2 : 2 * A + 2 * B ≤ 2 * U + 2 * V) (h3 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V) :
  A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle2` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle2 {x y z A B C U V : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) (hzx : x ≤ 2 * z)
  (h1 : 2 * A + B + C ≤ 2 * U + V) (h2 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V)
  (h3 : 2 * A + 2 * B + 2 * C ≤ 2 * U + 2 * V) : A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle3` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle3 {x y z A B C U V : ℝ} (hxy : x ≤ 2 * y) (hzx : 2 * z ≤ x) (hyz : 2 * (y - z) ≤ x)
  (h1 : 2 * A + B ≤ 2 * U + V) (h2 : 2 * A + B + C ≤ 2 * U + V) (h3 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V) :
  A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.norm_identity` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.norm_identity (a b c d x y z : ℝ) :
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z) ^ 2 +
        (2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z) ^ 2 +
      (2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z) ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.product_bounds` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.product_bounds {x y l u v w : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) (hx : l ≤ x ∧ x ≤ u) (hy : v ≤ y ∧ y ≤ w) :
  l * v ≤ x * y ∧ x * y ≤ u * w
```

- `QuaternionBalance.b_bounds` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.b_bounds {a b B C al ah Bl Bh Cl Ch bl bh : ℝ} (ha0 : 0 ≤ al) (hBl : 0 ≤ Bl) (hCl : 0 ≤ Cl)
  (hbl : 0 ≤ bl) (hbh : 0 ≤ bh) (hb : 0 ≤ b) (ha : al ≤ a ∧ a ≤ ah) (hB : Bl ≤ B ∧ B ≤ Bh) (hC : Cl ≤ C ∧ C ≤ Ch)
  (hn : a ^ 2 + b ^ 2 * (1 + B ^ 2 + C ^ 2) = 1) (hlo : bl ^ 2 * (1 + Bh ^ 2 + Ch ^ 2) ≤ 1 - ah ^ 2)
  (hhi : 1 - al ^ 2 ≤ bh ^ 2 * (1 + Bl ^ 2 + Cl ^ 2)) : bl ≤ b ∧ b ≤ bh
```

- `QuaternionBalance.finish0` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.finish0 {a b c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : QuaternionBalance.span a b c ≤ 13 / 25 * (x + y)) :
  11 * QuaternionBalance.span a b c ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.finish1` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.finish1 {a b c x y z : ℝ} (hx : 0 ≤ x) (h : QuaternionBalance.span a b c ≤ 147 / 200 * x) :
  11 * QuaternionBalance.span a b c ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.box0` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.box0 (a b c d B C x y z : ℝ) (hb : 0 ≤ b) (hc : c = b * B) (hd : d = b * C)
  (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (ha : 23 / 25 ≤ a ∧ a ≤ 231 / 250) (hB : 0 ≤ B ∧ B ≤ 1 / 32)
  (hC : 0 ≤ C ∧ C ≤ 1 / 16) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2 * y ≤ x) :
  11 *
      QuaternionBalance.span
          ((2 * (a * d) + -2 * (b * c)) * x + (1 * a ^ 2 + 1 * b ^ 2 + -1 * c ^ 2 + -1 * d ^ 2) * y +
            (2 * (a * c) + 2 * (b * d)) * z)
          ((-1 * a ^ 2 + 1 * b ^ 2 + -1 * c ^ 2 + 1 * d ^ 2) * x + (2 * (a * d) + 2 * (b * c)) * y +
            (-2 * (a * b) + 2 * (c * d)) * z)
          ((-2 * (a * b) + -2 * (c * d)) * x + (-2 * (a * c) + 2 * (b * d)) * y +
            (1 * a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 + 1 * d ^ 2) * z) ^
        2 ≤
    6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

### [`QuaternionCover.lean`](lean/unverified/QuaternionCover.lean)

**unverified (not standalone, imports `QuaternionBase.lean`, `QuaternionGroup0.lean`, `QuaternionGroup1.lean`, `QuaternionGroup2.lean`, `QuaternionGroup3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuaternionGroup0'

- `normalized_balancing` · line 10 · unverified · axioms unavailable

```lean
theorem normalized_balancing (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ 1) (hC : 0 ≤ C ∧ C ≤ 1) (hCB : C ≤ B)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*(x^2+y^2+z^2)
```

### [`QuaternionExists.lean`](lean/QuaternionExists.lean)

**verified (not standalone, imports `Legendre.lean`).**

- `QuaternionBalance.sorted_three_squares` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.sorted_three_squares {m : ℕ} (hr : ∃ x y z, m = x ^ 2 + y ^ 2 + z ^ 2) :
  ∃ b c, ∃ d ≤ c, c ≤ b ∧ m = b ^ 2 + c ^ 2 + d ^ 2
```

- `QuaternionBalance.exists_long_quaternion` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.exists_long_quaternion (L : ℕ) (hL : 62500 ≤ L) (hodd : Odd L) :
  ∃ a b c, ∃ d ≤ c, c ≤ b ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = L ∧ 23 / 25 * √↑L ≤ ↑a ∧ ↑a ≤ 116 / 125 * √↑L
```

### [`QuaternionGroup0.lean`](lean/unverified/QuaternionGroup0.lean)

**unverified (not standalone, imports `QuaternionHelpers.lean`) — fails.**

First error

> 20-minute limit reached

- `box0` · line 8 · unverified · axioms unavailable

```lean
theorem box0 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*z) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(x)+(0)*(y)+(0)*(z)) ((0)*(x)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+(0)*(z)) ((0)*(x)+(0)*(y)+((-1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box4` · line 137 · unverified · axioms unavailable

```lean
theorem box4 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (1/32:ℝ) ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box8` · line 266 · unverified · axioms unavailable

```lean
theorem box8 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box12` · line 395 · unverified · axioms unavailable

```lean
theorem box12 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box16` · line 524 · unverified · axioms unavailable

```lean
theorem box16 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box20` · line 653 · unverified · axioms unavailable

```lean
theorem box20 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box24` · line 782 · unverified · axioms unavailable

```lean
theorem box24 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box28` · line 911 · unverified · axioms unavailable

```lean
theorem box28 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box32` · line 1040 · unverified · axioms unavailable

```lean
theorem box32 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box36` · line 1169 · unverified · axioms unavailable

```lean
theorem box36 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box40` · line 1298 · unverified · axioms unavailable

```lean
theorem box40 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box44` · line 1427 · unverified · axioms unavailable

```lean
theorem box44 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box48` · line 1556 · unverified · axioms unavailable

```lean
theorem box48 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box52` · line 1685 · unverified · axioms unavailable

```lean
theorem box52 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box56` · line 1814 · unverified · axioms unavailable

```lean
theorem box56 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box60` · line 1943 · unverified · axioms unavailable

```lean
theorem box60 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box64` · line 2072 · unverified · axioms unavailable

```lean
theorem box64 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box68` · line 2201 · unverified · axioms unavailable

```lean
theorem box68 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box72` · line 2330 · unverified · axioms unavailable

```lean
theorem box72 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box76` · line 2459 · unverified · axioms unavailable

```lean
theorem box76 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box80` · line 2588 · unverified · axioms unavailable

```lean
theorem box80 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box84` · line 2717 · unverified · axioms unavailable

```lean
theorem box84 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box88` · line 2846 · unverified · axioms unavailable

```lean
theorem box88 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box92` · line 2975 · unverified · axioms unavailable

```lean
theorem box92 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box96` · line 3104 · unverified · axioms unavailable

```lean
theorem box96 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box100` · line 3233 · unverified · axioms unavailable

```lean
theorem box100 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box104` · line 3362 · unverified · axioms unavailable

```lean
theorem box104 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box108` · line 3491 · unverified · axioms unavailable

```lean
theorem box108 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box112` · line 3620 · unverified · axioms unavailable

```lean
theorem box112 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box116` · line 3749 · unverified · axioms unavailable

```lean
theorem box116 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box120` · line 3878 · unverified · axioms unavailable

```lean
theorem box120 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box124` · line 4007 · unverified · axioms unavailable

```lean
theorem box124 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box128` · line 4136 · unverified · axioms unavailable

```lean
theorem box128 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box132` · line 4265 · unverified · axioms unavailable

```lean
theorem box132 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box136` · line 4394 · unverified · axioms unavailable

```lean
theorem box136 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box140` · line 4523 · unverified · axioms unavailable

```lean
theorem box140 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box144` · line 4652 · unverified · axioms unavailable

```lean
theorem box144 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box148` · line 4781 · unverified · axioms unavailable

```lean
theorem box148 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box152` · line 4910 · unverified · axioms unavailable

```lean
theorem box152 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box156` · line 5039 · unverified · axioms unavailable

```lean
theorem box156 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

6 more declarations are in [`QuaternionGroup0.lean`](lean/unverified/QuaternionGroup0.lean).

### [`QuaternionGroup1.lean`](lean/unverified/QuaternionGroup1.lean)

**unverified (not standalone, imports `QuaternionHelpers.lean`) — fails.**

First error

> 20-minute limit reached

- `box1` · line 8 · unverified · axioms unavailable

```lean
theorem box1 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box5` · line 137 · unverified · axioms unavailable

```lean
theorem box5 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box9` · line 266 · unverified · axioms unavailable

```lean
theorem box9 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box13` · line 395 · unverified · axioms unavailable

```lean
theorem box13 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box17` · line 524 · unverified · axioms unavailable

```lean
theorem box17 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box21` · line 653 · unverified · axioms unavailable

```lean
theorem box21 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box25` · line 782 · unverified · axioms unavailable

```lean
theorem box25 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box29` · line 911 · unverified · axioms unavailable

```lean
theorem box29 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box33` · line 1040 · unverified · axioms unavailable

```lean
theorem box33 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/16:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box37` · line 1169 · unverified · axioms unavailable

```lean
theorem box37 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box41` · line 1298 · unverified · axioms unavailable

```lean
theorem box41 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box45` · line 1427 · unverified · axioms unavailable

```lean
theorem box45 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box49` · line 1556 · unverified · axioms unavailable

```lean
theorem box49 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box53` · line 1685 · unverified · axioms unavailable

```lean
theorem box53 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box57` · line 1814 · unverified · axioms unavailable

```lean
theorem box57 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box61` · line 1943 · unverified · axioms unavailable

```lean
theorem box61 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box65` · line 2072 · unverified · axioms unavailable

```lean
theorem box65 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (9/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box69` · line 2201 · unverified · axioms unavailable

```lean
theorem box69 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box73` · line 2330 · unverified · axioms unavailable

```lean
theorem box73 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box77` · line 2459 · unverified · axioms unavailable

```lean
theorem box77 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box81` · line 2588 · unverified · axioms unavailable

```lean
theorem box81 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box85` · line 2717 · unverified · axioms unavailable

```lean
theorem box85 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box89` · line 2846 · unverified · axioms unavailable

```lean
theorem box89 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box93` · line 2975 · unverified · axioms unavailable

```lean
theorem box93 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box97` · line 3104 · unverified · axioms unavailable

```lean
theorem box97 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box101` · line 3233 · unverified · axioms unavailable

```lean
theorem box101 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box105` · line 3362 · unverified · axioms unavailable

```lean
theorem box105 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box109` · line 3491 · unverified · axioms unavailable

```lean
theorem box109 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (25/32:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box113` · line 3620 · unverified · axioms unavailable

```lean
theorem box113 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box117` · line 3749 · unverified · axioms unavailable

```lean
theorem box117 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box121` · line 3878 · unverified · axioms unavailable

```lean
theorem box121 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box125` · line 4007 · unverified · axioms unavailable

```lean
theorem box125 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box129` · line 4136 · unverified · axioms unavailable

```lean
theorem box129 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box133` · line 4265 · unverified · axioms unavailable

```lean
theorem box133 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box137` · line 4394 · unverified · axioms unavailable

```lean
theorem box137 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box141` · line 4523 · unverified · axioms unavailable

```lean
theorem box141 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box145` · line 4652 · unverified · axioms unavailable

```lean
theorem box145 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box149` · line 4781 · unverified · axioms unavailable

```lean
theorem box149 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box153` · line 4910 · unverified · axioms unavailable

```lean
theorem box153 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box157` · line 5039 · unverified · axioms unavailable

```lean
theorem box157 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

6 more declarations are in [`QuaternionGroup1.lean`](lean/unverified/QuaternionGroup1.lean).

### [`QuaternionGroup2.lean`](lean/unverified/QuaternionGroup2.lean)

**unverified (not standalone, imports `QuaternionHelpers.lean`) — fails.**

First error

> 20-minute limit reached

- `box2` · line 8 · unverified · axioms unavailable

```lean
theorem box2 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box6` · line 137 · unverified · axioms unavailable

```lean
theorem box6 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box10` · line 266 · unverified · axioms unavailable

```lean
theorem box10 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/16:ℝ) ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box14` · line 395 · unverified · axioms unavailable

```lean
theorem box14 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/8:ℝ) ≤ B ∧ B ≤ (3/16:ℝ))
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box18` · line 524 · unverified · axioms unavailable

```lean
theorem box18 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box22` · line 653 · unverified · axioms unavailable

```lean
theorem box22 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box26` · line 782 · unverified · axioms unavailable

```lean
theorem box26 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box30` · line 911 · unverified · axioms unavailable

```lean
theorem box30 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box34` · line 1040 · unverified · axioms unavailable

```lean
theorem box34 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box38` · line 1169 · unverified · axioms unavailable

```lean
theorem box38 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box42` · line 1298 · unverified · axioms unavailable

```lean
theorem box42 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (9/16:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box46` · line 1427 · unverified · axioms unavailable

```lean
theorem box46 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box50` · line 1556 · unverified · axioms unavailable

```lean
theorem box50 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box54` · line 1685 · unverified · axioms unavailable

```lean
theorem box54 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : 0 ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box58` · line 1814 · unverified · axioms unavailable

```lean
theorem box58 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box62` · line 1943 · unverified · axioms unavailable

```lean
theorem box62 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box66` · line 2072 · unverified · axioms unavailable

```lean
theorem box66 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (9/16:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box70` · line 2201 · unverified · axioms unavailable

```lean
theorem box70 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box74` · line 2330 · unverified · axioms unavailable

```lean
theorem box74 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box78` · line 2459 · unverified · axioms unavailable

```lean
theorem box78 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box82` · line 2588 · unverified · axioms unavailable

```lean
theorem box82 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box86` · line 2717 · unverified · axioms unavailable

```lean
theorem box86 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box90` · line 2846 · unverified · axioms unavailable

```lean
theorem box90 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box94` · line 2975 · unverified · axioms unavailable

```lean
theorem box94 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box98` · line 3104 · unverified · axioms unavailable

```lean
theorem box98 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box102` · line 3233 · unverified · axioms unavailable

```lean
theorem box102 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box106` · line 3362 · unverified · axioms unavailable

```lean
theorem box106 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box110` · line 3491 · unverified · axioms unavailable

```lean
theorem box110 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (25/32:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box114` · line 3620 · unverified · axioms unavailable

```lean
theorem box114 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box118` · line 3749 · unverified · axioms unavailable

```lean
theorem box118 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box122` · line 3878 · unverified · axioms unavailable

```lean
theorem box122 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (27/32:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box126` · line 4007 · unverified · axioms unavailable

```lean
theorem box126 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box130` · line 4136 · unverified · axioms unavailable

```lean
theorem box130 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box134` · line 4265 · unverified · axioms unavailable

```lean
theorem box134 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box138` · line 4394 · unverified · axioms unavailable

```lean
theorem box138 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box142` · line 4523 · unverified · axioms unavailable

```lean
theorem box142 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box146` · line 4652 · unverified · axioms unavailable

```lean
theorem box146 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box150` · line 4781 · unverified · axioms unavailable

```lean
theorem box150 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (29/32:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box154` · line 4910 · unverified · axioms unavailable

```lean
theorem box154 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box158` · line 5039 · unverified · axioms unavailable

```lean
theorem box158 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

6 more declarations are in [`QuaternionGroup2.lean`](lean/unverified/QuaternionGroup2.lean).

### [`QuaternionGroup3.lean`](lean/unverified/QuaternionGroup3.lean)

**unverified (not standalone, imports `QuaternionHelpers.lean`) — fails.**

First error

> 20-minute limit reached

- `box3` · line 8 · unverified · axioms unavailable

```lean
theorem box3 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/32:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box7` · line 137 · unverified · axioms unavailable

```lean
theorem box7 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/16:ℝ))
    (hC : (1/16:ℝ) ≤ C ∧ C ≤ (1/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box11` · line 266 · unverified · axioms unavailable

```lean
theorem box11 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : 0 ≤ B ∧ B ≤ (1/8:ℝ))
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box15` · line 395 · unverified · axioms unavailable

```lean
theorem box15 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/16:ℝ) ≤ B ∧ B ≤ (1/4:ℝ))
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box19` · line 524 · unverified · axioms unavailable

```lean
theorem box19 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box23` · line 653 · unverified · axioms unavailable

```lean
theorem box23 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/4:ℝ) ≤ B ∧ B ≤ (3/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box27` · line 782 · unverified · axioms unavailable

```lean
theorem box27 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box31` · line 911 · unverified · axioms unavailable

```lean
theorem box31 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/8:ℝ) ≤ B ∧ B ≤ (1/2:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box35` · line 1040 · unverified · axioms unavailable

```lean
theorem box35 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((-2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(-2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((2)*(a*c)+(-2)*(b*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box39` · line 1169 · unverified · axioms unavailable

```lean
theorem box39 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/4:ℝ) ≤ C ∧ C ≤ (3/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box43` · line 1298 · unverified · axioms unavailable

```lean
theorem box43 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (9/16:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box47` · line 1427 · unverified · axioms unavailable

```lean
theorem box47 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(-2)*(b*c))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(-2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box51` · line 1556 · unverified · axioms unavailable

```lean
theorem box51 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : 0 ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box55` · line 1685 · unverified · axioms unavailable

```lean
theorem box55 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/8:ℝ) ≤ C ∧ C ≤ (1/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*b)+(-2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box59` · line 1814 · unverified · axioms unavailable

```lean
theorem box59 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/8:ℝ) ≤ C ∧ C ≤ (1/2:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box63` · line 1943 · unverified · axioms unavailable

```lean
theorem box63 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box67` · line 2072 · unverified · axioms unavailable

```lean
theorem box67 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (1/2:ℝ) ≤ B ∧ B ≤ (5/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box71` · line 2201 · unverified · axioms unavailable

```lean
theorem box71 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box75` · line 2330 · unverified · axioms unavailable

```lean
theorem box75 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (5/8:ℝ) ≤ B ∧ B ≤ (11/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box79` · line 2459 · unverified · axioms unavailable

```lean
theorem box79 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box83` · line 2588 · unverified · axioms unavailable

```lean
theorem box83 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (11/16:ℝ) ≤ B ∧ B ≤ (3/4:ℝ))
    (hC : (11/16:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box87` · line 2717 · unverified · axioms unavailable

```lean
theorem box87 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box91` · line 2846 · unverified · axioms unavailable

```lean
theorem box91 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (11/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box95` · line 2975 · unverified · axioms unavailable

```lean
theorem box95 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box99` · line 3104 · unverified · axioms unavailable

```lean
theorem box99 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (1/2:ℝ) ≤ C ∧ C ≤ (5/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box103` · line 3233 · unverified · axioms unavailable

```lean
theorem box103 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (5/8:ℝ) ≤ C ∧ C ≤ (3/4:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box107` · line 3362 · unverified · axioms unavailable

```lean
theorem box107 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box111` · line 3491 · unverified · axioms unavailable

```lean
theorem box111 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (3/4:ℝ) ≤ B ∧ B ≤ (13/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box115` · line 3620 · unverified · axioms unavailable

```lean
theorem box115 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box119` · line 3749 · unverified · axioms unavailable

```lean
theorem box119 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box123` · line 3878 · unverified · axioms unavailable

```lean
theorem box123 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (27/32:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box127` · line 4007 · unverified · axioms unavailable

```lean
theorem box127 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (13/16:ℝ) ≤ B ∧ B ≤ (7/8:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box131` · line 4136 · unverified · axioms unavailable

```lean
theorem box131 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box135` · line 4265 · unverified · axioms unavailable

```lean
theorem box135 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box139` · line 4394 · unverified · axioms unavailable

```lean
theorem box139 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (3/4:ℝ) ≤ C ∧ C ≤ (13/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*c)+(2)*(b*d))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*b)+(-2)*(c*d))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box143` · line 4523 · unverified · axioms unavailable

```lean
theorem box143 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (13/16:ℝ) ≤ C ∧ C ≤ (7/8:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*d)+(2)*(b*c))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((-2)*(a*d)+(-2)*(b*c))*(z)) (((-1)*(a^2)+(1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box147` · line 4652 · unverified · axioms unavailable

```lean
theorem box147 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box151` · line 4781 · unverified · axioms unavailable

```lean
theorem box151 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (231/250:ℝ) ≤ a ∧ a ≤ (116/125:ℝ))
    (hB : (29/32:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : x ≤ 2*(y-z)) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*d)+(2)*(b*c))*(y)+((-2)*(a*c)+(2)*(b*d))*(z)) (((2)*(a*d)+(-2)*(b*c))*(x)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)) (((-2)*(a*c)+(-2)*(b*d))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box155` · line 4910 · unverified · axioms unavailable

```lean
theorem box155 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (7/8:ℝ) ≤ B ∧ B ≤ (15/16:ℝ))
    (hC : (15/16:ℝ) ≤ C ∧ C ≤ 1)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht₁ : x ≤ 2*y) (ht₂ : 2*z ≤ x) (ht₃ : 2*(y-z) ≤ x) :
    11*(span (((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*c)+(2)*(b*d))*(y)+((-2)*(a*d)+(2)*(b*c))*(z)) (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*b)+(2)*(c*d))*(y)+((1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(-1)*(d^2))*(z)) (((2)*(a*c)+(-2)*(b*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((2)*(a*b)+(2)*(c*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

- `box159` · line 5039 · unverified · axioms unavailable

```lean
theorem box159 (a b c d B C x y z : ℝ)
    (hb : 0 ≤ b) (hc : c=b*B) (hd : d=b*C)
    (hn : a^2+b^2+c^2+d^2=1)
    (ha : (23/25:ℝ) ≤ a ∧ a ≤ (231/250:ℝ))
    (hB : (15/16:ℝ) ≤ B ∧ B ≤ 1)
    (hC : (7/8:ℝ) ≤ C ∧ C ≤ (15/16:ℝ))
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (ht : 2*y ≤ x) :
    11*(span (((-2)*(a*d)+(-2)*(b*c))*(x)+((-2)*(a*c)+(2)*(b*d))*(y)+((-1)*(a^2)+(-1)*(b^2)+(1)*(c^2)+(1)*(d^2))*(z)) (((-1)*(a^2)+(1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(x)+((2)*(a*b)+(2)*(c*d))*(y)+((2)*(a*d)+(-2)*(b*c))*(z)) (((2)*(a*b)+(-2)*(c*d))*(x)+((1)*(a^2)+(-1)*(b^2)+(-1)*(c^2)+(1)*(d^2))*(y)+((-2)*(a*c)+(-2)*(b*d))*(z)))^2 ≤ 6*(x^2+y^2+z^2)
```

5 more declarations are in [`QuaternionGroup3.lean`](lean/unverified/QuaternionGroup3.lean).

### [`QuaternionHelpers.lean`](lean/QuaternionHelpers.lean)

**verified.**

- `QuaternionBalance.span_nonneg` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.span_nonneg (x y z : ℝ) : 0 ≤ QuaternionBalance.span x y z
```

- `QuaternionBalance.span_bound` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.span_bound {a b c H : ℝ} (hH : 0 ≤ H) (hab : |a| - |b| ≤ H) (hac : |a| - |c| ≤ H)
  (hba : |b| - |a| ≤ H) (hbc : |b| - |c| ≤ H) (hca : |c| - |a| ≤ H) (hcb : |c| - |b| ≤ H) :
  QuaternionBalance.span a b c ≤ H
```

- `QuaternionBalance.pair_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.pair_bound {a b H s : ℝ} (hs : s = -1 ∨ s = 0 ∨ s = 1) (hp : a - s * b ≤ H) (hm : -a - s * b ≤ H) :
  |a| - |b| ≤ H
```

- `QuaternionBalance.triangle0` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle0 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : 2 * y ≤ x) (h1 : 2 * A ≤ 2 * U)
  (h2 : 2 * A + B ≤ 2 * U + V) (h3 : 2 * A + B + C ≤ 2 * U + V) : A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle1` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle1 {x y z A B C U V : ℝ} (hz : 0 ≤ z) (hyx : y ≤ x) (hyz : x ≤ 2 * (y - z))
  (h1 : 2 * A + B ≤ 2 * U + V) (h2 : 2 * A + 2 * B ≤ 2 * U + 2 * V) (h3 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V) :
  A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle2` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle2 {x y z A B C U V : ℝ} (hzy : z ≤ y) (hyx : y ≤ x) (hzx : x ≤ 2 * z)
  (h1 : 2 * A + B + C ≤ 2 * U + V) (h2 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V)
  (h3 : 2 * A + 2 * B + 2 * C ≤ 2 * U + 2 * V) : A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.triangle3` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.triangle3 {x y z A B C U V : ℝ} (hxy : x ≤ 2 * y) (hzx : 2 * z ≤ x) (hyz : 2 * (y - z) ≤ x)
  (h1 : 2 * A + B ≤ 2 * U + V) (h2 : 2 * A + B + C ≤ 2 * U + V) (h3 : 2 * A + 2 * B + C ≤ 2 * U + 2 * V) :
  A * x + B * y + C * z ≤ U * x + V * y
```

- `QuaternionBalance.norm_identity` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.norm_identity (a b c d x y z : ℝ) :
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * x + 2 * (b * c - a * d) * y + 2 * (b * d + a * c) * z) ^ 2 +
        (2 * (b * c + a * d) * x + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * y + 2 * (c * d - a * b) * z) ^ 2 +
      (2 * (b * d - a * c) * x + 2 * (c * d + a * b) * y + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * z) ^ 2 =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.product_bounds` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.product_bounds {x y l u v w : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) (hx : l ≤ x ∧ x ≤ u) (hy : v ≤ y ∧ y ≤ w) :
  l * v ≤ x * y ∧ x * y ≤ u * w
```

- `QuaternionBalance.b_bounds` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.b_bounds {a b B C al ah Bl Bh Cl Ch bl bh : ℝ} (ha0 : 0 ≤ al) (hBl : 0 ≤ Bl) (hCl : 0 ≤ Cl)
  (hbl : 0 ≤ bl) (hbh : 0 ≤ bh) (hb : 0 ≤ b) (ha : al ≤ a ∧ a ≤ ah) (hB : Bl ≤ B ∧ B ≤ Bh) (hC : Cl ≤ C ∧ C ≤ Ch)
  (hn : a ^ 2 + b ^ 2 * (1 + B ^ 2 + C ^ 2) = 1) (hlo : bl ^ 2 * (1 + Bh ^ 2 + Ch ^ 2) ≤ 1 - ah ^ 2)
  (hhi : 1 - al ^ 2 ≤ bh ^ 2 * (1 + Bl ^ 2 + Cl ^ 2)) : bl ≤ b ∧ b ≤ bh
```

- `QuaternionBalance.finish0` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.finish0 {a b c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
  (h : QuaternionBalance.span a b c ≤ 13 / 25 * (x + y)) :
  11 * QuaternionBalance.span a b c ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

- `QuaternionBalance.finish1` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuaternionBalance.finish1 {a b c x y z : ℝ} (hx : 0 ≤ x) (h : QuaternionBalance.span a b c ≤ 147 / 200 * x) :
  11 * QuaternionBalance.span a b c ^ 2 ≤ 6 * (x ^ 2 + y ^ 2 + z ^ 2)
```

### [`QuaternionLarge.lean`](lean/QuaternionLarge.lean)

**verified (not standalone, imports `ModThreeSorting.lean`, `QuaternionExists.lean`, `QuaternionLift.lean`).**

2 declarations are in [`QuaternionLarge.lean`](lean/QuaternionLarge.lean).

### [`QuaternionLift.lean`](lean/QuaternionLift.lean)

**verified (not standalone, imports `QuaternionBase.lean`).**

2 declarations are in [`QuaternionLift.lean`](lean/QuaternionLift.lean).

### [`RemainingGenericTest.lean`](lean/RemainingGenericTest.lean)

**verified (not standalone, imports `Finite.lean`, `QuaternionLarge.lean`).**

72 declarations are in [`RemainingGenericTest.lean`](lean/RemainingGenericTest.lean).

### [`RemainingReduction.lean`](lean/unverified/RemainingReduction.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

2 declarations are in [`RemainingReduction.lean`](lean/unverified/RemainingReduction.lean).

### [`RemainingTest.lean`](lean/unverified/RemainingTest.lean)

**unverified (not standalone, imports `Finite.lean`, `SmallCoreLifting.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SmallCoreLifting'

72 declarations are in [`RemainingTest.lean`](lean/unverified/RemainingTest.lean).

### [`ReorderedSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/ReorderedSalvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,390 declarations are in [`ReorderedSalvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/ReorderedSalvage.lean).

### [`SalvageAudit.lean`](lean/SalvageAudit.lean)

**verified.**

465 declarations are in [`SalvageAudit.lean`](lean/SalvageAudit.lean).

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

No named theorems or lemmas found.

### [`Seven.lean`](lean/unverified/Seven.lean)

**unverified — fails.**

First error

> unknown tactic

1 declarations are in [`Seven.lean`](lean/unverified/Seven.lean).

### [`SevenCertificate.lean`](lean/SevenCertificate.lean)

**verified.**

50 declarations are in [`SevenCertificate.lean`](lean/SevenCertificate.lean).

### [`SevenConnection.lean`](lean/unverified/SevenConnection.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

2 declarations are in [`SevenConnection.lean`](lean/unverified/SevenConnection.lean).

### [`SevenDescent.lean`](lean/unverified/SevenDescent.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   HAdd ℤ ℤ ?m.22
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

3 declarations are in [`SevenDescent.lean`](lean/unverified/SevenDescent.lean).

### [`SevenTest.lean`](lean/SevenTest.lean)

**verified (not standalone, imports `SevenCertificate.lean`).**

25 declarations are in [`SevenTest.lean`](lean/SevenTest.lean).

### [`SmallCoreLifting.lean`](lean/unverified/SmallCoreLifting.lean)

**unverified (not standalone, imports `QuaternionCover.lean`, `QuaternionLarge.lean`, `SmallMultiplier.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'QuaternionCover'

1 declarations are in [`SmallCoreLifting.lean`](lean/unverified/SmallCoreLifting.lean).

### [`SmallMultiplier.lean`](lean/SmallMultiplier.lean)

**verified.**

252 declarations are in [`SmallMultiplier.lean`](lean/SmallMultiplier.lean).

### [`Sort.lean`](lean/unverified/Sort.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

1 declarations are in [`Sort.lean`](lean/unverified/Sort.lean).

### [`SortTest.lean`](lean/SortTest.lean)

**verified.**

22 declarations are in [`SortTest.lean`](lean/SortTest.lean).

### [`Sorting.lean`](lean/unverified/Sorting.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

1 declarations are in [`Sorting.lean`](lean/unverified/Sorting.lean).

### [`Spec.lean`](lean/Spec.lean)

**verified.**

19 declarations are in [`Spec.lean`](lean/Spec.lean).

### [`SquarefreeModThree.lean`](lean/SquarefreeModThree.lean)

**verified (not standalone, imports `ModThreeSorting.lean`).**

1 declarations are in [`SquarefreeModThree.lean`](lean/SquarefreeModThree.lean).

### [`UnboundedReduction.lean`](lean/unverified/UnboundedReduction.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a395008`

1 declarations are in [`UnboundedReduction.lean`](lean/unverified/UnboundedReduction.lean).

### [`UnboundedTest.lean`](lean/UnboundedTest.lean)

**verified.**

52 declarations are in [`UnboundedTest.lean`](lean/UnboundedTest.lean).

### [`VerifiedSalvageBase.lean`](lean/VerifiedSalvageBase.lean)

**verified.**

465 declarations are in [`VerifiedSalvageBase.lean`](lean/VerifiedSalvageBase.lean).

### [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

1,390 declarations are in [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A395008/lean/unverified/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a395008.lean`](unfiled/oeis-a395008.lean) · unfiled · Proof attempt for A395008: Numbers k representable as a sum of three squares at which the minimal three-square spread s3(k) reaches a new record value, where · `type_of% @OMA.S_oeis_a395008.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
