# oeis-a347943

A347943: Number of ordered pairs (m,k) such that A000009(m) + A000009(k) = n.

[Left to Solve](https://lefttosolve.com/p/oeis-a347943) · [OEIS A347943](https://oeis.org/A347943)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T06:58:42Z
- Time spent · 149 min
- Outcome · released (gap)

**Approach.** Derive the Euler recurrence Q(X)E(X)=E(X^2), certify a finite partition table and all ordered pair sums, and reduce the infinite assertion to a bound on unordered representations. Try induction on the largest index and on the represented total, strengthened uniqueness, convexity, parity, congruences, and asymptotic separation.

**Where it broke.** The lemma conjecture_equiv reduces the remaining goal to: for every n>29696, upperCount n<=3 and ((exists k, 2*q k=n) -> upperCount n=0). No argument propagates these conditions beyond the certified finite range. In induction on the largest index N, the sums q(N+1)+q(j) overlap previous sums; the sufficient separation q(N+1)>2*q(N) already fails at N=70, where q(70)=29927 and q(71)=32992. The Euler recurrence controls values individually but has not yielded the required bound on intersections of these sum sets.

**Salvage.** `OMA.S_oeis_a347943.q_eq_odds`, `OMA.S_oeis_a347943.q_monotone`, `OMA.S_oeis_a347943.q_pos`, `OMA.S_oeis_a347943.q_lt_succ`, `OMA.S_oeis_a347943.index_le_q_add_four`, `OMA.S_oeis_a347943.pair_indices_bounded`, `OMA.S_oeis_a347943.pairs_finite`, `OMA.S_oeis_a347943.subsetCount_zero`, `OMA.S_oeis_a347943.subsetCount_succ`, `OMA.S_oeis_a347943.q_eq_subsetCount`, `OMA.S_oeis_a347943.countRec_eq`, `OMA.S_oeis_a347943.q_eq_countRec`, `OMA.S_oeis_a347943.q_five`, `OMA.S_oeis_a347943.q_strictMono_tail`, `OMA.S_oeis_a347943.q_injective_large`, `OMA.S_oeis_a347943.pair_indices_of_le_q`, `OMA.S_oeis_a347943.a_eq_card_pairsBelow`, `OMA.S_oeis_a347943.a_eq_card_bounded`, `OMA.S_oeis_a347943.pairsBelow_card_decomposition`, `OMA.S_oeis_a347943.qSeries_hasProd`, `OMA.S_oeis_a347943.expanded_pentagonal_hasProd`, `OMA.S_oeis_a347943.qSeries_mul_pentagonal`, `OMA.S_oeis_a347943.q_pentagonal_recurrence`, `OMA.S_oeis_a347943.pentagonal_index_bound`, `OMA.S_oeis_a347943.eCoeff_eq`, `OMA.S_oeis_a347943.q_euler_recurrence`, `OMA.S_oeis_a347943.q_eq_of_euler_certificate`, `OMA.S_oeis_a347943.sqrt_pentagonal`, `OMA.S_oeis_a347943.pentagonal_candidates`, `OMA.S_oeis_a347943.fastECoeff_eq`, `OMA.S_oeis_a347943.eArray_fast_certificate`, `OMA.S_oeis_a347943.eArray_certificate`, `OMA.S_oeis_a347943.qArray_raw_certificate`, `OMA.S_oeis_a347943.qArray_certificate`, `OMA.S_oeis_a347943.q_eq_array`, `OMA.S_oeis_a347943.diagonal_card_le_one`, `OMA.S_oeis_a347943.diagonal_card_eq_one`, `OMA.S_oeis_a347943.no_progression_of_claim`, `OMA.S_oeis_a347943.a_decomposition`, `OMA.S_oeis_a347943.diagonalCount_le_one`, `OMA.S_oeis_a347943.diagonalCount_pos_iff`, `OMA.S_oeis_a347943.odd_a_iff`, `OMA.S_oeis_a347943.allowed_iff`, `OMA.S_oeis_a347943.conjecture_equiv`, `OMA.S_oeis_a347943.count_cons_normal`, `OMA.S_oeis_a347943.runCheck_sound`, `OMA.S_oeis_a347943.countsCheck_sound`, `OMA.S_oeis_a347943.count_map_eq_sum`, `OMA.S_oeis_a347943.allSums_count`, `OMA.S_oeis_a347943.sorted_sums_check_sound`, `OMA.S_oeis_a347943.mergeSafe_eq`, `OMA.S_oeis_a347943.sortSafe_perm`, `OMA.S_oeis_a347943.sortSafe_sorted`, `OMA.S_oeis_a347943.allSums_length`, `OMA.S_oeis_a347943.safe_sums_check_sound`, `OMA.S_oeis_a347943.sorted_check_200`, `OMA.S_oeis_a347943.pairsBelow_eq_array`, `OMA.S_oeis_a347943.bounded_claim`, `OMA.S_oeis_a347943.a_cutoff`, `OMA.S_oeis_a347943.q_first_three`, `OMA.S_oeis_a347943.shifted_one_has_seven`, `OMA.S_oeis_a347943.no_shifted_one_of_claim`, `OMA.S_oeis_a347943.progression_search_bounds`, `OMA.S_oeis_a347943.upperCount_eq_sum_rows`, `OMA.S_oeis_a347943.q_initial`, `OMA.S_oeis_a347943.rowCount_initial`, `OMA.S_oeis_a347943.shiftedCount_le_one`, `OMA.S_oeis_a347943.upperCount_plateau_formula`, `OMA.S_oeis_a347943.a_plateau_formula`, `OMA.S_oeis_a347943.qEulerTable_size`, `OMA.S_oeis_a347943.qEulerStep_correct`, `OMA.S_oeis_a347943.qEulerTable_correct`, `OMA.S_oeis_a347943.twoOddPartitions_without_one`, `OMA.S_oeis_a347943.q_add_two_le_succ`, `OMA.S_oeis_a347943.no_consecutive_q`, `OMA.S_oeis_a347943.shiftedCounts_disjoint`, `OMA.S_oeis_a347943.shiftedCounts_product_zero`, `OMA.S_oeis_a347943.q_mod_two_eq_pentagonal`, `OMA.S_oeis_a347943.q_odd_iff_pentagonal`

**Closeness (self-estimate).** Lean proves the exact assertion for every 29696<n<=487067746=q(200), and proves a(29696)=3. It also proves finiteness of every representation set, strict increase of q from index 5, the Euler recurrence and a correct evaluator, the exact diagonal/off-diagonal reduction, plateau contributions, gaps of at least 2 from index 8, and the pentagonal characterization of odd q-values. The uniform additive bound and exclusion of a nonconstant three-term progression above the cutoff remain unproved.

**Recorded Lean result.** No compiler error remains in salvage.lean. The unresolved mathematical goal is ∀ n : ℕ, 29696 < n → upperCount n ≤ 3 ∧ ((∃ k, 2*q k = n) → upperCount n = 0). The full theorem has no completed Lean proof.

**Dead-end summary.**

DEAD END: the uniform bound on additive representations remains unproved.

Let q(m) count partitions of m into distinct parts. Let U(n) count pairs
(i,j) with i<j and q(i)+q(j)=n, and let D(n) count indices k with
2q(k)=n. The Lean development proves that every representation set is
finite, a(n)=2U(n)+D(n), and D(n)<=1 for n>6. Consequently the exact
remaining assertion is

    forall n>29696, U(n)<=3 and ((exists k, 2q(k)=n) -> U(n)=0).

The Euler identity Q(X)E(X)=E(X^2) gives a proved coefficient recurrence
and a proved evaluator. A certified table and a sound sorted-sum checker
prove the requested membership for every 29696<n<=487067746=q(200).
The boundary value a(29696)=3 is also proved; its representations are
(53,68), (68,53), and (63,63).

Induction on the largest index does not close: the new sums overlap the
old sums, since q(71)=32992<2q(70)=59854. Decrementing both indices does
not preserve pair-sum equalities. Convexity compares only some index
configurations. Parity identifies the odd q-values with generalized
pentagonal indices, but leaves all-even coincidences. Fixed congruences
and leading asymptotics do not supply uniform separation. No reduction
to a separate well-known open problem has been established.

External computation checks all 79998600006 unordered tail pairs through
index 400000. Exact reconstruction and separate plateau checks find no
violation through q(400000), a 494-digit total bound. The last repeated
tail sum is 729124=q(38)+q(106)=q(88)+q(103). A separate selected-pattern
search through index 2000000 finds no progression or shifted-sum candidate
in 4323477252 lookups. These larger computations are evidence, not Lean
proofs of those larger bounds or of the universal assertion.

salvage.lean contains 79 audited public lemmas, including bounded_claim,
a_cutoff, conjecture_equiv, q_euler_recurrence, qEulerTable_correct,
a_plateau_formula, no_consecutive_q, and q_odd_iff_pentagonal. The file
compiles without sorry, native_decide, or new axioms; every audited axiom
list is contained in {propext, Classical.choice, Quot.sound}. The complete
lemma list and the precise failed step are recorded in failure.json.

**Logged details.**

- 2026-12-09T06:58:42Z · released · 149m

**Lean files.** [`Base.lean`](lean/Base.lean), [`EulerEvaluator.lean`](lean/EulerEvaluator.lean), [`NoConsecutive.lean`](lean/NoConsecutive.lean), [`PartitionParity.lean`](lean/PartitionParity.lean), [`PatternConsequences.lean`](lean/PatternConsequences.lean), [`PlateauDisjoint.lean`](lean/PlateauDisjoint.lean), [`PlateauFormula.lean`](lean/PlateauFormula.lean), [`RecurrenceDescentCheck.lean`](lean/RecurrenceDescentCheck.lean), [`SafeTest.lean`](lean/SafeTest.lean), [`Tail.lean`](lean/Tail.lean), [`bounded.lean`](lean/bounded.lean), [`certified.lean`](lean/unverified/certified.lean), [`checknames.lean`](lean/unverified/checknames.lean), [`complete-partials.lean`](lean/complete-partials.lean), [`count.lean`](lean/count.lean), [`euler200.lean`](lean/euler200.lean), [`euler_eval.lean`](lean/euler_eval.lean), [`fastcoeff.lean`](lean/fastcoeff.lean), [`pentagonal.lean`](lean/pentagonal.lean), [`runcheck.lean`](lean/runcheck.lean), [`safe_sort.lean`](lean/safe_sort.lean), [`Salvage.lean`](lean/Salvage.lean), [`scratch.lean`](lean/scratch.lean), [`sorttest.lean`](lean/unverified/sorttest.lean), [`table.lean`](lean/table.lean), [`working.lean`](lean/working.lean)

## Lemma index

### [`Base.lean`](lean/Base.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

- `OMA.S_oeis_a347943.subsetCount_zero` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

- `OMA.S_oeis_a347943.q_five` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_five : OMA.S_oeis_a347943.q 5 = 3
```

- `OMA.S_oeis_a347943.q_strictMono_tail` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_strictMono_tail : StrictMono fun n => OMA.S_oeis_a347943.q (n + 5)
```

- `OMA.S_oeis_a347943.q_injective_large` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
  (h : OMA.S_oeis_a347943.q i = OMA.S_oeis_a347943.q j) : i = j
```

- `OMA.S_oeis_a347943.pair_indices_of_le_q` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B)
  (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) : i < B ∧ j < B
```

- `OMA.S_oeis_a347943.a_eq_card_pairsBelow` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B) :
  OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow B n).card
```

- `OMA.S_oeis_a347943.a_eq_card_bounded` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_bounded (n : ℕ) : OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow (n + 4) n).card
```

- `OMA.S_oeis_a347943.pairsBelow_card_decomposition` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_card_decomposition (B n : ℕ) :
  (OMA.S_oeis_a347943.pairsBelow B n).card =
    2 * {ij ∈ OMA.S_oeis_a347943.pairsBelow B n | ij.1 < ij.2}.card +
      {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card
```

- `OMA.S_oeis_a347943.qSeries_hasProd` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_hasProd : HasProd (fun i => 1 + PowerSeries.X ^ (i + 1)) OMA.S_oeis_a347943.qSeries
```

- `OMA.S_oeis_a347943.expanded_pentagonal_hasProd` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.expanded_pentagonal_hasProd :
  HasProd (fun i => 1 - PowerSeries.X ^ ((i + 1) * 2)) ((PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ))
```

- `OMA.S_oeis_a347943.qSeries_mul_pentagonal` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_mul_pentagonal :
  OMA.S_oeis_a347943.qSeries * PowerSeries.pentagonalSeries ℤ =
    (PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_pentagonal_recurrence` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pentagonal_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then (PowerSeries.coeff (n / 2)) (PowerSeries.pentagonalSeries ℤ) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * (PowerSeries.coeff (n - i)) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.pentagonal_index_bound` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_index_bound (k : ℤ) : -↑(pentagonal k) ≤ k ∧ k ≤ ↑(pentagonal k)
```

- `OMA.S_oeis_a347943.eCoeff_eq` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eCoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.eCoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_euler_recurrence` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_euler_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then OMA.S_oeis_a347943.eCoeff (n / 2) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * OMA.S_oeis_a347943.eCoeff (n - i)
```

- `OMA.S_oeis_a347943.q_eq_of_euler_certificate` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_of_euler_certificate {N : ℕ} (v : ℕ → ℕ)
  (hv :
    ∀ (n : Fin (N + 1)),
      ↑(v ↑n) =
        (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
          ∑ i ∈ Finset.range ↑n, ↑(v i) * OMA.S_oeis_a347943.eCoeff (↑n - i))
  {n : ℕ} (hn : n ≤ N) : OMA.S_oeis_a347943.q n = v n
```

- `OMA.S_oeis_a347943.sqrt_pentagonal` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sqrt_pentagonal (k : ℤ) : (24 * pentagonal k + 1).sqrt = (6 * k - 1).natAbs
```

- `OMA.S_oeis_a347943.pentagonal_candidates` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_candidates (k : ℤ) :
  k = ↑(((24 * pentagonal k + 1).sqrt + 1) / 6) ∨ k = -↑(((24 * pentagonal k + 1).sqrt - 1) / 6)
```

- `OMA.S_oeis_a347943.fastECoeff_eq` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.fastECoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.fastECoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.eArray_fast_certificate` · line 489 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eArray_fast_certificate (n : Fin 201) :
  OMA.S_oeis_a347943.fastECoeff ↑n = OMA.S_oeis_a347943.eArrayValue ↑n
```

- `OMA.S_oeis_a347943.eArray_certificate` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eArray_certificate (n : Fin 201) : OMA.S_oeis_a347943.eCoeff ↑n = OMA.S_oeis_a347943.eArrayValue ↑n
```

- `OMA.S_oeis_a347943.qArray_raw_certificate` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_raw_certificate (n : Fin 201) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eArrayValue (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eArrayValue (↑n - i)
```

- `OMA.S_oeis_a347943.qArray_certificate` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_certificate (n : Fin 201) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eCoeff (↑n - i)
```

- `OMA.S_oeis_a347943.q_eq_array` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_array {n : ℕ} (hn : n ≤ 200) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.qArrayValue n
```

- `OMA.S_oeis_a347943.diagonal_card_le_one` · line 519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card ≤ 1
```

- `OMA.S_oeis_a347943.diagonal_card_eq_one` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B) (he : 2 * OMA.S_oeis_a347943.q k = n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card = 1
```

- `OMA.S_oeis_a347943.no_progression_of_claim` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_progression_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hk : 29696 < 2 * OMA.S_oeis_a347943.q k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) : i = j
```

- `OMA.S_oeis_a347943.a_decomposition` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_decomposition (n : ℕ) :
  OMA.S_oeis_a347943.a n = 2 * OMA.S_oeis_a347943.upperCount n + OMA.S_oeis_a347943.diagonalCount n
```

- `OMA.S_oeis_a347943.diagonalCount_le_one` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonalCount_le_one {n : ℕ} (hn : 6 < n) : OMA.S_oeis_a347943.diagonalCount n ≤ 1
```

- `OMA.S_oeis_a347943.diagonalCount_pos_iff` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonalCount_pos_iff (n : ℕ) :
  0 < OMA.S_oeis_a347943.diagonalCount n ↔ ∃ k, 2 * OMA.S_oeis_a347943.q k = n
```

- `OMA.S_oeis_a347943.odd_a_iff` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.odd_a_iff {n : ℕ} (hn : 6 < n) : Odd (OMA.S_oeis_a347943.a n) ↔ ∃ k, 2 * OMA.S_oeis_a347943.q k = n
```

- `OMA.S_oeis_a347943.allowed_iff` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allowed_iff {n : ℕ} (hn : 6 < n) :
  OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6} ↔
    OMA.S_oeis_a347943.upperCount n ≤ 3 ∧ ((∃ k, 2 * OMA.S_oeis_a347943.q k = n) → OMA.S_oeis_a347943.upperCount n = 0)
```

- `OMA.S_oeis_a347943.conjecture_equiv` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.conjecture_equiv :
  (∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}) ↔
    ∀ (n : ℕ),
      29696 < n →
        OMA.S_oeis_a347943.upperCount n ≤ 3 ∧
          ((∃ k, 2 * OMA.S_oeis_a347943.q k = n) → OMA.S_oeis_a347943.upperCount n = 0)
```

- `OMA.S_oeis_a347943.count_cons_normal` · line 625 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_cons_normal (n x : ℕ) (xs : List ℕ) :
  List.count n (x :: xs) = List.count n xs + if n = x then 1 else 0
```

- `OMA.S_oeis_a347943.runCheck_sound` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.runCheck_sound {cutoff x c : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) (x :: xs))
  (hc : OMA.S_oeis_a347943.runCheck cutoff x c xs = true) (n : ℕ) :
  cutoff < n → (List.count n xs + if n = x then c else 0) ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.countsCheck_sound` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countsCheck_sound {cutoff : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs)
  (hc : OMA.S_oeis_a347943.countsCheck cutoff xs = true) (n : ℕ) :
  cutoff < n → List.count n xs ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.count_map_eq_sum` · line 684 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
  List.count n (List.map v xs) = (List.map (fun i => if v i = n then 1 else 0) xs).sum
```

- `OMA.S_oeis_a347943.allSums_count` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allSums_count (v : ℕ → ℕ) (B n : ℕ) :
  List.count n (OMA.S_oeis_a347943.allSums v B) = {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card
```

- `OMA.S_oeis_a347943.sorted_sums_check_sound` · line 707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
  (hc :
    OMA.S_oeis_a347943.countsCheck cutoff ((OMA.S_oeis_a347943.allSums v B).mergeSort fun x y => decide (x ≤ y)) = true)
  (n : ℕ) : cutoff < n → {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.mergeSafe_eq` · line 727 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.mergeSafe_eq (d : ℕ) (xs ys : List ℕ) (hd : xs.length + ys.length ≤ d) :
  OMA.S_oeis_a347943.mergeSafe d xs ys = xs.merge ys fun x y => decide (x ≤ y)
```

- `OMA.S_oeis_a347943.sortSafe_perm` · line 753 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_perm (d : ℕ) (xs : List ℕ) : (OMA.S_oeis_a347943.sortSafe d xs).Perm xs
```

- `OMA.S_oeis_a347943.sorted_of_length_le_one` · line 770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_of_length_le_one (xs : List ℕ) (h : xs.length ≤ 1) : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs
```

- `OMA.S_oeis_a347943.sortSafe_sorted` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_sorted (d : ℕ) (xs : List ℕ) (hd : xs.length ≤ 2 ^ d) :
  List.Pairwise (fun x1 x2 => x1 ≤ x2) (OMA.S_oeis_a347943.sortSafe d xs)
```

- `OMA.S_oeis_a347943.allSums_length` · line 803 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allSums_length (v : ℕ → ℕ) (B : ℕ) : (OMA.S_oeis_a347943.allSums v B).length = B * B
```

- `OMA.S_oeis_a347943.safe_sums_check_sound` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.safe_sums_check_sound (v : ℕ → ℕ) (B cutoff d : ℕ) (hlen : B * B ≤ 2 ^ d)
  (hc : OMA.S_oeis_a347943.countsCheck cutoff (OMA.S_oeis_a347943.sortSafe d (OMA.S_oeis_a347943.allSums v B)) = true)
  (n : ℕ) : cutoff < n → {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card ∈ OMA.S_oeis_a347943.allowed
```

### [`EulerEvaluator.lean`](lean/EulerEvaluator.lean)

**verified (not standalone, imports `Base.lean`).**

- `OMA.S_oeis_a347943.qEulerTable_size` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qEulerTable_size (N : ℕ) : (OMA.S_oeis_a347943.qEulerTable N).size = N
```

- `OMA.S_oeis_a347943.qEulerStep_correct` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qEulerStep_correct {n : ℕ} {v : Array ℤ} (hv : ∀ i < n, v[i]?.getD 0 = ↑(OMA.S_oeis_a347943.q i)) :
  OMA.S_oeis_a347943.qEulerStep v n = ↑(OMA.S_oeis_a347943.q n)
```

- `OMA.S_oeis_a347943.qEulerTable_correct` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qEulerTable_correct {N i : ℕ} (hi : i < N) :
  (OMA.S_oeis_a347943.qEulerTable N)[i]?.getD 0 = ↑(OMA.S_oeis_a347943.q i)
```

### [`NoConsecutive.lean`](lean/NoConsecutive.lean)

**verified (not standalone, imports `Base.lean`).**

- `OMA.S_oeis_a347943.twoOddPartitions_without_one` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.twoOddPartitions_without_one (n : ℕ) (hn : 8 ≤ n) :
  ∃ p ∈ Nat.Partition.odds (n + 1), ∃ r ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts ∧ 1 ∉ r.parts ∧ p ≠ r
```

- `OMA.S_oeis_a347943.q_add_two_le_succ` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_add_two_le_succ {n : ℕ} (hn : 8 ≤ n) : OMA.S_oeis_a347943.q n + 2 ≤ OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.no_consecutive_q` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_consecutive_q {i j : ℕ} (hi : 8 ≤ i) : OMA.S_oeis_a347943.q i + 1 ≠ OMA.S_oeis_a347943.q j
```

### [`PartitionParity.lean`](lean/PartitionParity.lean)

**verified (not standalone, imports `Base.lean`).**

- `OMA.S_oeis_a347943.q_mod_two_eq_pentagonal` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_mod_two_eq_pentagonal (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries (ZMod 2))
```

- `OMA.S_oeis_a347943.q_odd_iff_pentagonal` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_odd_iff_pentagonal (n : ℕ) : Odd (OMA.S_oeis_a347943.q n) ↔ ∃ k, pentagonal k = n
```

### [`PatternConsequences.lean`](lean/PatternConsequences.lean)

**verified (not standalone, imports `Base.lean`).**

- `OMA.S_oeis_a347943.q_first_three` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_first_three (i : ℕ) (hi : i < 3) : OMA.S_oeis_a347943.q i = 1
```

- `OMA.S_oeis_a347943.shifted_one_has_seven` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shifted_one_has_seven {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = OMA.S_oeis_a347943.q k + 1) :
  7 ≤ OMA.S_oeis_a347943.a (OMA.S_oeis_a347943.q k + 1)
```

- `OMA.S_oeis_a347943.no_shifted_one_of_claim` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_shifted_one_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hn : 29696 < OMA.S_oeis_a347943.q k + 1) :
  OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j ≠ OMA.S_oeis_a347943.q k + 1
```

- `OMA.S_oeis_a347943.progression_search_bounds` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.progression_search_bounds {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k) (hij : i < j)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) :
  i < k ∧ k < j ∧ OMA.S_oeis_a347943.q j < 2 * OMA.S_oeis_a347943.q k
```

### [`PlateauDisjoint.lean`](lean/PlateauDisjoint.lean)

**verified (not standalone, imports `NoConsecutive.lean`, `PlateauFormula.lean`).**

- `OMA.S_oeis_a347943.shiftedCounts_disjoint` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shiftedCounts_disjoint {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a347943.shiftedCount 1 n = 0 ∨ OMA.S_oeis_a347943.shiftedCount 2 n = 0
```

- `OMA.S_oeis_a347943.shiftedCounts_product_zero` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shiftedCounts_product_zero {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a347943.shiftedCount 1 n * OMA.S_oeis_a347943.shiftedCount 2 n = 0
```

### [`PlateauFormula.lean`](lean/PlateauFormula.lean)

**verified (not standalone, imports `Base.lean`).**

- `OMA.S_oeis_a347943.upperCount_eq_sum_rows` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.upperCount_eq_sum_rows (n : ℕ) :
  OMA.S_oeis_a347943.upperCount n = ∑ i ∈ Finset.range (n + 4), OMA.S_oeis_a347943.rowCount i n
```

- `OMA.S_oeis_a347943.q_initial` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_initial (i : ℕ) (hi : i < 5) : OMA.S_oeis_a347943.q i = if i < 3 then 1 else 2
```

- `OMA.S_oeis_a347943.rowCount_initial` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.rowCount_initial {n i : ℕ} (hn : 4 < n) (hi : i < 5) :
  OMA.S_oeis_a347943.rowCount i n = OMA.S_oeis_a347943.shiftedCount (OMA.S_oeis_a347943.q i) n
```

- `OMA.S_oeis_a347943.shiftedCount_le_one` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shiftedCount_le_one {n c : ℕ} (hn : 4 < n) (hc : c ≤ 2) : OMA.S_oeis_a347943.shiftedCount c n ≤ 1
```

- `OMA.S_oeis_a347943.upperCount_plateau_formula` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.upperCount_plateau_formula {n : ℕ} (hn : 4 < n) :
  OMA.S_oeis_a347943.upperCount n =
    3 * OMA.S_oeis_a347943.shiftedCount 1 n + 2 * OMA.S_oeis_a347943.shiftedCount 2 n +
      OMA.S_oeis_a347943.tailUpperCount n
```

- `OMA.S_oeis_a347943.a_plateau_formula` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_plateau_formula {n : ℕ} (hn : 4 < n) :
  OMA.S_oeis_a347943.a n =
    6 * OMA.S_oeis_a347943.shiftedCount 1 n + 4 * OMA.S_oeis_a347943.shiftedCount 2 n +
        2 * OMA.S_oeis_a347943.tailUpperCount n +
      OMA.S_oeis_a347943.diagonalCount n
```

### [`RecurrenceDescentCheck.lean`](lean/RecurrenceDescentCheck.lean)

**verified (not standalone, imports `salvage.lean`).**

No named theorems or lemmas found.

### [`SafeTest.lean`](lean/SafeTest.lean)

**verified.**

- `OMA.S_oeis_a347943.count_cons_normal` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_cons_normal (n x : ℕ) (xs : List ℕ) :
  List.count n (x :: xs) = List.count n xs + if n = x then 1 else 0
```

- `OMA.S_oeis_a347943.runCheck_sound` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.runCheck_sound {cutoff x c : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) (x :: xs))
  (hc : OMA.S_oeis_a347943.runCheck cutoff x c xs = true) (n : ℕ) :
  cutoff < n → (List.count n xs + if n = x then c else 0) ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.countsCheck_sound` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countsCheck_sound {cutoff : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs)
  (hc : OMA.S_oeis_a347943.countsCheck cutoff xs = true) (n : ℕ) :
  cutoff < n → List.count n xs ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.count_map_eq_sum` · line 70 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
  List.count n (List.map v xs) = (List.map (fun i => if v i = n then 1 else 0) xs).sum
```

- `OMA.S_oeis_a347943.allSums_count` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allSums_count (v : ℕ → ℕ) (B n : ℕ) :
  List.count n (OMA.S_oeis_a347943.allSums v B) = {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card
```

- `OMA.S_oeis_a347943.sorted_sums_check_sound` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
  (hc :
    OMA.S_oeis_a347943.countsCheck cutoff ((OMA.S_oeis_a347943.allSums v B).mergeSort fun x y => decide (x ≤ y)) = true)
  (n : ℕ) : cutoff < n → {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.mergeSafe_eq` · line 113 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.mergeSafe_eq (d : ℕ) (xs ys : List ℕ) (hd : xs.length + ys.length ≤ d) :
  OMA.S_oeis_a347943.mergeSafe d xs ys = xs.merge ys fun x y => decide (x ≤ y)
```

- `OMA.S_oeis_a347943.sortSafe_perm` · line 139 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_perm (d : ℕ) (xs : List ℕ) : (OMA.S_oeis_a347943.sortSafe d xs).Perm xs
```

- `OMA.S_oeis_a347943.sorted_of_length_le_one` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_of_length_le_one (xs : List ℕ) (h : xs.length ≤ 1) : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs
```

- `OMA.S_oeis_a347943.sortSafe_sorted` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_sorted (d : ℕ) (xs : List ℕ) (hd : xs.length ≤ 2 ^ d) :
  List.Pairwise (fun x1 x2 => x1 ≤ x2) (OMA.S_oeis_a347943.sortSafe d xs)
```

### [`Tail.lean`](lean/Tail.lean)

**verified (not standalone, imports `Base.lean`).**

- `OMA.S_oeis_a347943.sorted_check_200` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_check_200 :
  OMA.S_oeis_a347943.countsCheck 29696
      (OMA.S_oeis_a347943.sortSafe 16 (OMA.S_oeis_a347943.allSums OMA.S_oeis_a347943.qArrayValue 200)) =
    true
```

- `OMA.S_oeis_a347943.pairsBelow_eq_array` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_eq_array {B n : ℕ} (hB : B ≤ 201) :
  OMA.S_oeis_a347943.pairsBelow B n =
    {ij ∈ Finset.range B ×ˢ Finset.range B |
      OMA.S_oeis_a347943.qArrayValue ij.1 + OMA.S_oeis_a347943.qArrayValue ij.2 = n}
```

- `OMA.S_oeis_a347943.bounded_claim` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 487067746) :
  OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}
```

- `OMA.S_oeis_a347943.a_cutoff` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_cutoff : OMA.S_oeis_a347943.a 29696 = 3
```

### [`bounded.lean`](lean/bounded.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

- `OMA.S_oeis_a347943.subsetCount_zero` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

- `OMA.S_oeis_a347943.q_five` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_five : OMA.S_oeis_a347943.q 5 = 3
```

- `OMA.S_oeis_a347943.q_strictMono_tail` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_strictMono_tail : StrictMono fun n => OMA.S_oeis_a347943.q (n + 5)
```

- `OMA.S_oeis_a347943.q_injective_large` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
  (h : OMA.S_oeis_a347943.q i = OMA.S_oeis_a347943.q j) : i = j
```

- `OMA.S_oeis_a347943.pair_indices_of_le_q` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B)
  (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) : i < B ∧ j < B
```

- `OMA.S_oeis_a347943.a_eq_card_pairsBelow` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B) :
  OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow B n).card
```

- `OMA.S_oeis_a347943.a_eq_card_bounded` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_bounded (n : ℕ) : OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow (n + 4) n).card
```

- `OMA.S_oeis_a347943.pairsBelow_card_decomposition` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_card_decomposition (B n : ℕ) :
  (OMA.S_oeis_a347943.pairsBelow B n).card =
    2 * {ij ∈ OMA.S_oeis_a347943.pairsBelow B n | ij.1 < ij.2}.card +
      {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card
```

- `OMA.S_oeis_a347943.countRec_eq_of_table` · line 300 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq_of_table {N : ℕ} (v : ℕ → ℕ → ℕ)
  (h0 : ∀ (n : Fin (N + 1)), v 0 ↑n = if ↑n = 0 then 1 else 0)
  (hs : ∀ (k : Fin N) (n : Fin (N + 1)), v (↑k + 1) ↑n = v ↑k ↑n + if ↑k + 1 ≤ ↑n then v (↑k) (↑n - (↑k + 1)) else 0)
  {k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) : OMA.S_oeis_a347943.countRec k n = v k n
```

- `OMA.S_oeis_a347943.partitionTable_valid` · line 399 · verified · axioms `propext`

```lean
OMA.S_oeis_a347943.partitionTable_valid :
  (∀ (n : Fin 73), OMA.S_oeis_a347943.tableValue 0 ↑n = if ↑n = 0 then 1 else 0) ∧
    ∀ (k : Fin 72) (n : Fin 73),
      OMA.S_oeis_a347943.tableValue (↑k + 1) ↑n =
        OMA.S_oeis_a347943.tableValue ↑k ↑n +
          if ↑k + 1 ≤ ↑n then OMA.S_oeis_a347943.tableValue (↑k) (↑n - (↑k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_table` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_table {n : ℕ} (hn : n ≤ 72) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.tableValue n n
```

- `OMA.S_oeis_a347943.q_seventy` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_seventy : OMA.S_oeis_a347943.q 70 = 29927
```

- `OMA.S_oeis_a347943.table_diagonal` · line 419 · verified · axioms `propext`

```lean
OMA.S_oeis_a347943.table_diagonal (n : Fin 73) : OMA.S_oeis_a347943.tableValue ↑n ↑n = OMA.S_oeis_a347943.qValue ↑n
```

- `OMA.S_oeis_a347943.q_eq_values` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_values {n : ℕ} (hn : n ≤ 72) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.qValue n
```

- `OMA.S_oeis_a347943.pairsBelow_eq_table` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_eq_table {B n : ℕ} (hB : B ≤ 73) :
  OMA.S_oeis_a347943.pairsBelow B n =
    {ij ∈ Finset.range B ×ˢ Finset.range B | OMA.S_oeis_a347943.qValue ij.1 + OMA.S_oeis_a347943.qValue ij.2 = n}
```

- `OMA.S_oeis_a347943.a_cutoff` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_cutoff : OMA.S_oeis_a347943.a 29696 = 3
```

- `OMA.S_oeis_a347943.diagonal_card_le_one` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card ≤ 1
```

- `OMA.S_oeis_a347943.diagonal_card_eq_one` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B) (he : 2 * OMA.S_oeis_a347943.q k = n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card = 1
```

- `OMA.S_oeis_a347943.no_progression_of_claim` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_progression_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hk : 29696 < 2 * OMA.S_oeis_a347943.q k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) : i = j
```

- `OMA.S_oeis_a347943.finite_check` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.finite_check (i j : Fin 70) :
  have n := OMA.S_oeis_a347943.qValue ↑i + OMA.S_oeis_a347943.qValue ↑j;
  29696 < n → n ≤ 29927 → (OMA.S_oeis_a347943.tablePairs n).card ∈ {0, 1, 2, 4, 6}
```

- `OMA.S_oeis_a347943.bounded_claim` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 29927) : OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}
```

### [`certified.lean`](lean/unverified/certified.lean)

**unverified — fails.**

First error

> Tactic `decide` failed for proposition
>   countsCheck 29696 ((allSums qArrayValue 200).mergeSort fun x y => decide (x ≤ y)) = true
> because its `Decidable` instance
>   instDecidableEqBool (countsCheck 29696 ((allSums qArrayValue 200).mergeSort fun x y => decide (x ≤ y))) true
> did not reduce to `isTrue` or `isFalse`.
> 
> Reduction got stuck at the `Decidable` instance
>   match countsCheck 29696 ((allSums qArrayValue 200).mergeSort fun x y => decide (x ≤ y)), true with
>   | false, false => isTrue ⋯
>   | false, true => isFalse ⋯
>   | true, false => isFalse ⋯
>   | true, true => isTrue ⋯

- `q_eq_odds` · line 8 · unverified · axioms unavailable

```lean
lemma q_eq_odds (n : ℕ) : q n = (Nat.Partition.odds n).card
```

- `q_monotone` · line 16 · unverified · axioms unavailable

```lean
lemma q_monotone : Monotone q
```

- `q_pos` · line 32 · unverified · axioms unavailable

```lean
lemma q_pos (n : ℕ) : 0 < q n
```

- `addOne_mem` · line 38 · unverified · axioms unavailable

```lean
private lemma addOne_mem {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) : addOne p ∈ Nat.Partition.odds (n+1)
```

- `oddPartition_without_one` · line 48 · unverified · axioms unavailable

```lean
private lemma oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) :
    ∃ p ∈ Nat.Partition.odds (n+1), 1 ∉ p.parts
```

- `q_lt_succ` · line 73 · unverified · axioms unavailable

```lean
lemma q_lt_succ {n : ℕ} (hn : 5 ≤ n) : q n < q (n+1)
```

- `index_le_q_add_four` · line 89 · unverified · axioms unavailable

```lean
lemma index_le_q_add_four (n : ℕ) : n ≤ q n + 4
```

- `pair_indices_bounded` · line 99 · unverified · axioms unavailable

```lean
lemma pair_indices_bounded {n i j : ℕ} (h : q i + q j = n) :
    i < n + 4 ∧ j < n + 4
```

- `pairs_finite` · line 107 · unverified · axioms unavailable

```lean
lemma pairs_finite (n : ℕ) :
    Set.Finite {ij : ℕ × ℕ | q ij.1 + q ij.2 = n}
```

- `subsetCount_zero` · line 118 · unverified · axioms unavailable

```lean
lemma subsetCount_zero (n : ℕ) : subsetCount 0 n = if n = 0 then 1 else 0
```

- `subsetCount_succ` · line 123 · unverified · axioms unavailable

```lean
lemma subsetCount_succ (k n : ℕ) :
    subsetCount (k+1) n = subsetCount k n +
      if k+1 ≤ n then subsetCount k (n-(k+1)) else 0
```

- `q_eq_subsetCount` · line 150 · unverified · axioms unavailable

```lean
lemma q_eq_subsetCount (n : ℕ) : q n = subsetCount n n
```

- `countRec_eq` · line 189 · unverified · axioms unavailable

```lean
lemma countRec_eq (k n : ℕ) : countRec k n = subsetCount k n
```

- `q_eq_countRec` · line 194 · unverified · axioms unavailable

```lean
lemma q_eq_countRec (n : ℕ) : q n = countRec n n
```

- `q_five` · line 198 · unverified · axioms unavailable

```lean
lemma q_five : q 5 = 3
```

- `q_strictMono_tail` · line 200 · unverified · axioms unavailable

```lean
lemma q_strictMono_tail : StrictMono (fun n => q (n+5))
```

- `q_injective_large` · line 205 · unverified · axioms unavailable

```lean
lemma q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
    (h : q i = q j) : i = j
```

- `pair_indices_of_le_q` · line 211 · unverified · axioms unavailable

```lean
lemma pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ q B)
    (h : q i + q j = n) : i < B ∧ j < B
```

- `a_eq_card_pairsBelow` · line 226 · unverified · axioms unavailable

```lean
lemma a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ q B) :
    a n = (pairsBelow B n).card
```

- `a_eq_card_bounded` · line 235 · unverified · axioms unavailable

```lean
lemma a_eq_card_bounded (n : ℕ) : a n = (pairsBelow (n+4) n).card
```

- `pairsBelow_card_decomposition` · line 243 · unverified · axioms unavailable

```lean
lemma pairsBelow_card_decomposition (B n : ℕ) :
    (pairsBelow B n).card =
      2 * ((pairsBelow B n).filter (fun ij => ij.1 < ij.2)).card +
        ((Finset.range B).filter (fun i => 2*q i = n)).card
```

- `qSeries_hasProd` · line 306 · unverified · axioms unavailable

```lean
lemma qSeries_hasProd : HasProd (fun i : ℕ => (1 + X^(i+1) : ℤ⟦X⟧)) qSeries
```

- `expanded_pentagonal_hasProd` · line 310 · unverified · axioms unavailable

```lean
lemma expanded_pentagonal_hasProd :
    HasProd (fun i : ℕ => (1 - X^((i+1)*2) : ℤ⟦X⟧))
      (PowerSeries.expand 2 (by decide) (pentagonalSeries ℤ))
```

- `qSeries_mul_pentagonal` · line 329 · unverified · axioms unavailable

```lean
lemma qSeries_mul_pentagonal :
    qSeries * pentagonalSeries ℤ = PowerSeries.expand 2 (by decide) (pentagonalSeries ℤ)
```

- `q_pentagonal_recurrence` · line 344 · unverified · axioms unavailable

```lean
lemma q_pentagonal_recurrence (n : ℕ) :
    (q n : ℤ) =
      (if 2 ∣ n then (pentagonalSeries ℤ).coeff (n/2) else 0) -
        ∑ i ∈ Finset.range n, (q i : ℤ) * (pentagonalSeries ℤ).coeff (n-i)
```

- `pentagonal_index_bound` · line 358 · unverified · axioms unavailable

```lean
lemma pentagonal_index_bound (k : ℤ) :
    -(pentagonal k : ℤ) ≤ k ∧ k ≤ (pentagonal k : ℤ)
```

- `eCoeff_eq` · line 376 · unverified · axioms unavailable

```lean
lemma eCoeff_eq (n : ℕ) : eCoeff n = (pentagonalSeries ℤ).coeff n
```

- `q_euler_recurrence` · line 402 · unverified · axioms unavailable

```lean
lemma q_euler_recurrence (n : ℕ) :
    (q n : ℤ) = (if 2 ∣ n then eCoeff (n/2) else 0) -
      ∑ i ∈ Finset.range n, (q i : ℤ) * eCoeff (n-i)
```

- `q_eq_of_euler_certificate` · line 410 · unverified · axioms unavailable

```lean
lemma q_eq_of_euler_certificate {N : ℕ} (v : ℕ → ℕ)
    (hv : ∀ n : Fin (N+1), (v n : ℤ) = (if 2 ∣ n.val then eCoeff (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (v i : ℤ) * eCoeff (n.val-i))
    {n : ℕ} (hn : n ≤ N) : q n = v n
```

- `sqrt_pentagonal` · line 438 · unverified · axioms unavailable

```lean
lemma sqrt_pentagonal (k : ℤ) : Nat.sqrt (24*pentagonal k+1) = (6*k-1).natAbs
```

- `pentagonal_candidates` · line 446 · unverified · axioms unavailable

```lean
lemma pentagonal_candidates (k : ℤ) :
    k = ((Nat.sqrt (24*pentagonal k+1)+1)/6 : ℕ) ∨
    k = -(((Nat.sqrt (24*pentagonal k+1)-1)/6 : ℕ) : ℤ)
```

- `fastECoeff_eq` · line 465 · unverified · axioms unavailable

```lean
lemma fastECoeff_eq (n : ℕ) : fastECoeff n = (PowerSeries.pentagonalSeries ℤ).coeff n
```

- `eArray_fast_certificate` · line 489 · unverified · axioms unavailable

```lean
lemma eArray_fast_certificate : ∀ n : Fin 201, fastECoeff n = eArrayValue n
```

- `eArray_certificate` · line 491 · unverified · axioms unavailable

```lean
lemma eArray_certificate : ∀ n : Fin 201, eCoeff n = eArrayValue n
```

- `qArray_raw_certificate` · line 496 · unverified · axioms unavailable

```lean
lemma qArray_raw_certificate : ∀ n : Fin 201,
    (qArrayValue n : ℤ) = (if 2 ∣ n.val then eArrayValue (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eArrayValue (n.val-i)
```

- `qArray_certificate` · line 501 · unverified · axioms unavailable

```lean
lemma qArray_certificate : ∀ n : Fin 201,
    (qArrayValue n : ℤ) = (if 2 ∣ n.val then eCoeff (n.val/2) else 0) -
      ∑ i ∈ Finset.range n.val, (qArrayValue i : ℤ) * eCoeff (n.val-i)
```

- `q_eq_array` · line 514 · unverified · axioms unavailable

```lean
lemma q_eq_array {n : ℕ} (hn : n ≤ 200) : q n = qArrayValue n
```

- `diagonal_card_le_one` · line 519 · unverified · axioms unavailable

```lean
lemma diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
    ((Finset.range B).filter (fun i => 2*q i = n)).card ≤ 1
```

- `diagonal_card_eq_one` · line 537 · unverified · axioms unavailable

```lean
lemma diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B)
    (he : 2*q k = n) :
    ((Finset.range B).filter (fun i => 2*q i = n)).card = 1
```

- `no_progression_of_claim` · line 545 · unverified · axioms unavailable

```lean
lemma no_progression_of_claim
    (hmain : ∀ n : ℕ, 29696 < n → a n ∈ ({0,1,2,4,6} : Finset ℕ))
    {i j k : ℕ} (hk : 29696 < 2*q k) (he : q i + q j = 2*q k) : i = j
```

- `a_decomposition` · line 579 · unverified · axioms unavailable

```lean
lemma a_decomposition (n : ℕ) : a n = 2*upperCount n + diagonalCount n
```

- `diagonalCount_le_one` · line 583 · unverified · axioms unavailable

```lean
lemma diagonalCount_le_one {n : ℕ} (hn : 6 < n) : diagonalCount n ≤ 1
```

- `diagonalCount_pos_iff` · line 586 · unverified · axioms unavailable

```lean
lemma diagonalCount_pos_iff (n : ℕ) : 0 < diagonalCount n ↔ ∃ k, 2*q k = n
```

- `odd_a_iff` · line 595 · unverified · axioms unavailable

```lean
lemma odd_a_iff {n : ℕ} (hn : 6 < n) : Odd (a n) ↔ ∃ k, 2*q k = n
```

- `allowed_iff` · line 600 · unverified · axioms unavailable

```lean
lemma allowed_iff {n : ℕ} (hn : 6 < n) :
    a n ∈ ({0,1,2,4,6} : Finset ℕ) ↔
      upperCount n ≤ 3 ∧ ((∃ k, 2*q k = n) → upperCount n = 0)
```

- `conjecture_equiv` · line 608 · unverified · axioms unavailable

```lean
lemma conjecture_equiv :
    (∀ n : ℕ, 29696 < n → a n ∈ ({0,1,2,4,6} : Finset ℕ)) ↔
    (∀ n : ℕ, 29696 < n → upperCount n ≤ 3 ∧
      ((∃ k, 2*q k = n) → upperCount n = 0))
```

- `count_cons_normal` · line 625 · unverified · axioms unavailable

```lean
lemma count_cons_normal (n x : ℕ) (xs : List ℕ) :
    (x::xs).count n = xs.count n + (if n=x then 1 else 0)
```

- `runCheck_sound` · line 629 · unverified · axioms unavailable

```lean
lemma runCheck_sound {cutoff x c : ℕ} {xs : List ℕ}
    (hs : (x :: xs).Pairwise (· ≤ ·)) (hc : runCheck cutoff x c xs = true) :
    ∀ n, cutoff < n → xs.count n + (if n = x then c else 0) ∈ allowed
```

- `countsCheck_sound` · line 671 · unverified · axioms unavailable

```lean
lemma countsCheck_sound {cutoff : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hc : countsCheck cutoff xs = true) :
    ∀ n, cutoff < n → xs.count n ∈ allowed
```

- `count_map_eq_sum` · line 684 · unverified · axioms unavailable

```lean
lemma count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (xs.map v).count n = (xs.map (fun i => if v i = n then 1 else 0)).sum
```

- `allSums_count` · line 690 · unverified · axioms unavailable

```lean
lemma allSums_count (v : ℕ → ℕ) (B n : ℕ) :
    (allSums v B).count n =
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card
```

- `sorted_sums_check_sound` · line 707 · unverified · axioms unavailable

```lean
lemma sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
    (hc : countsCheck cutoff ((allSums v B).mergeSort (fun x y => decide (x ≤ y))) = true) :
    ∀ n, cutoff < n →
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card ∈ allowed
```

- `sorted_check_200` · line 722 · unverified · axioms unavailable

```lean
lemma sorted_check_200 :
    countsCheck 29696 ((allSums qArrayValue 200).mergeSort (fun x y => decide (x ≤ y))) = true
```

- `pairsBelow_eq_array` · line 726 · unverified · axioms unavailable

```lean
lemma pairsBelow_eq_array {B n : ℕ} (hB : B ≤ 201) : pairsBelow B n =
    ((Finset.range B) ×ˢ (Finset.range B)).filter
      (fun ij => qArrayValue ij.1 + qArrayValue ij.2 = n)
```

- `bounded_claim` · line 735 · unverified · axioms unavailable

```lean
lemma bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 487067746) :
    a n ∈ ({0,1,2,4,6} : Finset ℕ)
```

- `a_cutoff` · line 741 · unverified · axioms unavailable

```lean
lemma a_cutoff : a 29696 = 3
```

### [`checknames.lean`](lean/unverified/checknames.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.Icc_succ_right`

No named theorems or lemmas found.

### [`complete-partials.lean`](lean/complete-partials.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

- `OMA.S_oeis_a347943.subsetCount_zero` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

- `OMA.S_oeis_a347943.q_five` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_five : OMA.S_oeis_a347943.q 5 = 3
```

- `OMA.S_oeis_a347943.q_strictMono_tail` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_strictMono_tail : StrictMono fun n => OMA.S_oeis_a347943.q (n + 5)
```

- `OMA.S_oeis_a347943.q_injective_large` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
  (h : OMA.S_oeis_a347943.q i = OMA.S_oeis_a347943.q j) : i = j
```

- `OMA.S_oeis_a347943.pair_indices_of_le_q` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B)
  (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) : i < B ∧ j < B
```

- `OMA.S_oeis_a347943.a_eq_card_pairsBelow` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B) :
  OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow B n).card
```

- `OMA.S_oeis_a347943.a_eq_card_bounded` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_bounded (n : ℕ) : OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow (n + 4) n).card
```

- `OMA.S_oeis_a347943.pairsBelow_card_decomposition` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_card_decomposition (B n : ℕ) :
  (OMA.S_oeis_a347943.pairsBelow B n).card =
    2 * {ij ∈ OMA.S_oeis_a347943.pairsBelow B n | ij.1 < ij.2}.card +
      {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card
```

- `OMA.S_oeis_a347943.countRec_eq_of_table` · line 300 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq_of_table {N : ℕ} (v : ℕ → ℕ → ℕ)
  (h0 : ∀ (n : Fin (N + 1)), v 0 ↑n = if ↑n = 0 then 1 else 0)
  (hs : ∀ (k : Fin N) (n : Fin (N + 1)), v (↑k + 1) ↑n = v ↑k ↑n + if ↑k + 1 ≤ ↑n then v (↑k) (↑n - (↑k + 1)) else 0)
  {k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) : OMA.S_oeis_a347943.countRec k n = v k n
```

- `OMA.S_oeis_a347943.partitionTable_valid` · line 399 · verified · axioms `propext`

```lean
OMA.S_oeis_a347943.partitionTable_valid :
  (∀ (n : Fin 73), OMA.S_oeis_a347943.tableValue 0 ↑n = if ↑n = 0 then 1 else 0) ∧
    ∀ (k : Fin 72) (n : Fin 73),
      OMA.S_oeis_a347943.tableValue (↑k + 1) ↑n =
        OMA.S_oeis_a347943.tableValue ↑k ↑n +
          if ↑k + 1 ≤ ↑n then OMA.S_oeis_a347943.tableValue (↑k) (↑n - (↑k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_table` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_table {n : ℕ} (hn : n ≤ 72) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.tableValue n n
```

- `OMA.S_oeis_a347943.q_seventy` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_seventy : OMA.S_oeis_a347943.q 70 = 29927
```

- `OMA.S_oeis_a347943.table_diagonal` · line 419 · verified · axioms `propext`

```lean
OMA.S_oeis_a347943.table_diagonal (n : Fin 73) : OMA.S_oeis_a347943.tableValue ↑n ↑n = OMA.S_oeis_a347943.qValue ↑n
```

- `OMA.S_oeis_a347943.q_eq_values` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_values {n : ℕ} (hn : n ≤ 72) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.qValue n
```

- `OMA.S_oeis_a347943.pairsBelow_eq_table` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_eq_table {B n : ℕ} (hB : B ≤ 73) :
  OMA.S_oeis_a347943.pairsBelow B n =
    {ij ∈ Finset.range B ×ˢ Finset.range B | OMA.S_oeis_a347943.qValue ij.1 + OMA.S_oeis_a347943.qValue ij.2 = n}
```

- `OMA.S_oeis_a347943.a_cutoff` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_cutoff : OMA.S_oeis_a347943.a 29696 = 3
```

- `OMA.S_oeis_a347943.diagonal_card_le_one` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card ≤ 1
```

- `OMA.S_oeis_a347943.diagonal_card_eq_one` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B) (he : 2 * OMA.S_oeis_a347943.q k = n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card = 1
```

- `OMA.S_oeis_a347943.no_progression_of_claim` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_progression_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hk : 29696 < 2 * OMA.S_oeis_a347943.q k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) : i = j
```

- `OMA.S_oeis_a347943.finite_check` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.finite_check (i j : Fin 70) :
  have n := OMA.S_oeis_a347943.qValue ↑i + OMA.S_oeis_a347943.qValue ↑j;
  29696 < n → n ≤ 29927 → (OMA.S_oeis_a347943.tablePairs n).card ∈ {0, 1, 2, 4, 6}
```

- `OMA.S_oeis_a347943.bounded_claim` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 29927) : OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}
```

- `OMA.S_oeis_a347943.a_decomposition` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_decomposition (n : ℕ) :
  OMA.S_oeis_a347943.a n = 2 * OMA.S_oeis_a347943.upperCount n + OMA.S_oeis_a347943.diagonalCount n
```

- `OMA.S_oeis_a347943.diagonalCount_le_one` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonalCount_le_one {n : ℕ} (hn : 6 < n) : OMA.S_oeis_a347943.diagonalCount n ≤ 1
```

- `OMA.S_oeis_a347943.diagonalCount_pos_iff` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonalCount_pos_iff (n : ℕ) :
  0 < OMA.S_oeis_a347943.diagonalCount n ↔ ∃ k, 2 * OMA.S_oeis_a347943.q k = n
```

- `OMA.S_oeis_a347943.odd_a_iff` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.odd_a_iff {n : ℕ} (hn : 6 < n) : Odd (OMA.S_oeis_a347943.a n) ↔ ∃ k, 2 * OMA.S_oeis_a347943.q k = n
```

- `OMA.S_oeis_a347943.allowed_iff` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allowed_iff {n : ℕ} (hn : 6 < n) :
  OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6} ↔
    OMA.S_oeis_a347943.upperCount n ≤ 3 ∧ ((∃ k, 2 * OMA.S_oeis_a347943.q k = n) → OMA.S_oeis_a347943.upperCount n = 0)
```

- `OMA.S_oeis_a347943.conjecture_equiv` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.conjecture_equiv :
  (∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}) ↔
    ∀ (n : ℕ),
      29696 < n →
        OMA.S_oeis_a347943.upperCount n ≤ 3 ∧
          ((∃ k, 2 * OMA.S_oeis_a347943.q k = n) → OMA.S_oeis_a347943.upperCount n = 0)
```

### [`count.lean`](lean/count.lean)

**verified.**

- `OMA.S_oeis_a347943.subsetCount_zero` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

### [`euler200.lean`](lean/euler200.lean)

**verified.**

- `OMA.S_oeis_a347943.qSeries_hasProd` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_hasProd : HasProd (fun i => 1 + PowerSeries.X ^ (i + 1)) OMA.S_oeis_a347943.qSeries
```

- `OMA.S_oeis_a347943.expanded_pentagonal_hasProd` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.expanded_pentagonal_hasProd :
  HasProd (fun i => 1 - PowerSeries.X ^ ((i + 1) * 2)) ((PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ))
```

- `OMA.S_oeis_a347943.qSeries_mul_pentagonal` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_mul_pentagonal :
  OMA.S_oeis_a347943.qSeries * PowerSeries.pentagonalSeries ℤ =
    (PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_pentagonal_recurrence` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pentagonal_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then (PowerSeries.coeff (n / 2)) (PowerSeries.pentagonalSeries ℤ) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * (PowerSeries.coeff (n - i)) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.pentagonal_index_bound` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_index_bound (k : ℤ) : -↑(pentagonal k) ≤ k ∧ k ≤ ↑(pentagonal k)
```

- `OMA.S_oeis_a347943.eCoeff_eq` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eCoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.eCoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_euler_recurrence` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_euler_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then OMA.S_oeis_a347943.eCoeff (n / 2) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * OMA.S_oeis_a347943.eCoeff (n - i)
```

- `OMA.S_oeis_a347943.q_eq_of_euler_certificate` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_of_euler_certificate {N : ℕ} (v : ℕ → ℕ)
  (hv :
    ∀ (n : Fin (N + 1)),
      ↑(v ↑n) =
        (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
          ∑ i ∈ Finset.range ↑n, ↑(v i) * OMA.S_oeis_a347943.eCoeff (↑n - i))
  {n : ℕ} (hn : n ≤ N) : OMA.S_oeis_a347943.q n = v n
```

- `OMA.S_oeis_a347943.eArray_certificate` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eArray_certificate (n : Fin 201) : OMA.S_oeis_a347943.eCoeff ↑n = OMA.S_oeis_a347943.eArrayValue ↑n
```

- `OMA.S_oeis_a347943.qArray_raw_certificate` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_raw_certificate (n : Fin 201) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eArrayValue (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eArrayValue (↑n - i)
```

- `OMA.S_oeis_a347943.qArray_certificate` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_certificate (n : Fin 201) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eCoeff (↑n - i)
```

- `OMA.S_oeis_a347943.q_eq_array` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_array {n : ℕ} (hn : n ≤ 200) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.qArrayValue n
```

### [`euler_eval.lean`](lean/euler_eval.lean)

**verified.**

- `OMA.S_oeis_a347943.qSeries_hasProd` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_hasProd : HasProd (fun i => 1 + PowerSeries.X ^ (i + 1)) OMA.S_oeis_a347943.qSeries
```

- `OMA.S_oeis_a347943.expanded_pentagonal_hasProd` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.expanded_pentagonal_hasProd :
  HasProd (fun i => 1 - PowerSeries.X ^ ((i + 1) * 2)) ((PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ))
```

- `OMA.S_oeis_a347943.qSeries_mul_pentagonal` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_mul_pentagonal :
  OMA.S_oeis_a347943.qSeries * PowerSeries.pentagonalSeries ℤ =
    (PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_pentagonal_recurrence` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pentagonal_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then (PowerSeries.coeff (n / 2)) (PowerSeries.pentagonalSeries ℤ) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * (PowerSeries.coeff (n - i)) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.pentagonal_index_bound` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_index_bound (k : ℤ) : -↑(pentagonal k) ≤ k ∧ k ≤ ↑(pentagonal k)
```

- `OMA.S_oeis_a347943.eCoeff_eq` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eCoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.eCoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_euler_recurrence` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_euler_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then OMA.S_oeis_a347943.eCoeff (n / 2) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * OMA.S_oeis_a347943.eCoeff (n - i)
```

- `OMA.S_oeis_a347943.q_eq_of_euler_certificate` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_of_euler_certificate {N : ℕ} (v : ℕ → ℕ)
  (hv :
    ∀ (n : Fin (N + 1)),
      ↑(v ↑n) =
        (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
          ∑ i ∈ Finset.range ↑n, ↑(v i) * OMA.S_oeis_a347943.eCoeff (↑n - i))
  {n : ℕ} (hn : n ≤ N) : OMA.S_oeis_a347943.q n = v n
```

- `OMA.S_oeis_a347943.qArray_certificate` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_certificate (n : Fin 73) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eCoeff (↑n - i)
```

- `OMA.S_oeis_a347943.q_eq_array` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_array {n : ℕ} (hn : n ≤ 72) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.qArrayValue n
```

### [`fastcoeff.lean`](lean/fastcoeff.lean)

**verified.**

- `OMA.S_oeis_a347943.sqrt_pentagonal` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sqrt_pentagonal (k : ℤ) : (24 * pentagonal k + 1).sqrt = (6 * k - 1).natAbs
```

- `OMA.S_oeis_a347943.pentagonal_candidates` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_candidates (k : ℤ) :
  k = ↑(((24 * pentagonal k + 1).sqrt + 1) / 6) ∨ k = -↑(((24 * pentagonal k + 1).sqrt - 1) / 6)
```

- `OMA.S_oeis_a347943.fastECoeff_eq` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.fastECoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.fastECoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

### [`pentagonal.lean`](lean/pentagonal.lean)

**verified.**

- `OMA.S_oeis_a347943.qSeries_hasProd` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_hasProd : HasProd (fun i => 1 + PowerSeries.X ^ (i + 1)) OMA.S_oeis_a347943.qSeries
```

- `OMA.S_oeis_a347943.expanded_pentagonal_hasProd` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.expanded_pentagonal_hasProd :
  HasProd (fun i => 1 - PowerSeries.X ^ ((i + 1) * 2)) ((PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ))
```

- `OMA.S_oeis_a347943.qSeries_mul_pentagonal` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_mul_pentagonal :
  OMA.S_oeis_a347943.qSeries * PowerSeries.pentagonalSeries ℤ =
    (PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_pentagonal_recurrence` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pentagonal_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then (PowerSeries.coeff (n / 2)) (PowerSeries.pentagonalSeries ℤ) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * (PowerSeries.coeff (n - i)) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.pentagonal_index_bound` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_index_bound (k : ℤ) : -↑(pentagonal k) ≤ k ∧ k ≤ ↑(pentagonal k)
```

- `OMA.S_oeis_a347943.eCoeff_eq` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eCoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.eCoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_euler_recurrence` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_euler_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then OMA.S_oeis_a347943.eCoeff (n / 2) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * OMA.S_oeis_a347943.eCoeff (n - i)
```

### [`runcheck.lean`](lean/runcheck.lean)

**verified.**

- `OMA.S_oeis_a347943.count_cons_normal` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_cons_normal (n x : ℕ) (xs : List ℕ) :
  List.count n (x :: xs) = List.count n xs + if n = x then 1 else 0
```

- `OMA.S_oeis_a347943.runCheck_sound` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.runCheck_sound {cutoff x c : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) (x :: xs))
  (hc : OMA.S_oeis_a347943.runCheck cutoff x c xs = true) (n : ℕ) :
  cutoff < n → (List.count n xs + if n = x then c else 0) ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.countsCheck_sound` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countsCheck_sound {cutoff : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs)
  (hc : OMA.S_oeis_a347943.countsCheck cutoff xs = true) (n : ℕ) :
  cutoff < n → List.count n xs ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.count_map_eq_sum` · line 70 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
  List.count n (List.map v xs) = (List.map (fun i => if v i = n then 1 else 0) xs).sum
```

- `OMA.S_oeis_a347943.allSums_count` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allSums_count (v : ℕ → ℕ) (B n : ℕ) :
  List.count n (OMA.S_oeis_a347943.allSums v B) = {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card
```

- `OMA.S_oeis_a347943.sorted_sums_check_sound` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
  (hc :
    OMA.S_oeis_a347943.countsCheck cutoff ((OMA.S_oeis_a347943.allSums v B).mergeSort fun x y => decide (x ≤ y)) = true)
  (n : ℕ) : cutoff < n → {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card ∈ OMA.S_oeis_a347943.allowed
```

### [`safe_sort.lean`](lean/safe_sort.lean)

**verified.**

- `OMA.S_oeis_a347943.mergeSafe_eq` · line 11 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.mergeSafe_eq (d : ℕ) (xs ys : List ℕ) (hd : xs.length + ys.length ≤ d) :
  OMA.S_oeis_a347943.mergeSafe d xs ys = xs.merge ys fun x y => decide (x ≤ y)
```

- `OMA.S_oeis_a347943.sortSafe_perm` · line 37 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_perm (d : ℕ) (xs : List ℕ) : (OMA.S_oeis_a347943.sortSafe d xs).Perm xs
```

- `OMA.S_oeis_a347943.sorted_of_length_le_one` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_of_length_le_one (xs : List ℕ) (h : xs.length ≤ 1) : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs
```

- `OMA.S_oeis_a347943.sortSafe_sorted` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_sorted (d : ℕ) (xs : List ℕ) (hd : xs.length ≤ 2 ^ d) :
  List.Pairwise (fun x1 x2 => x1 ≤ x2) (OMA.S_oeis_a347943.sortSafe d xs)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

- `OMA.S_oeis_a347943.subsetCount_zero` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

- `OMA.S_oeis_a347943.q_five` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_five : OMA.S_oeis_a347943.q 5 = 3
```

- `OMA.S_oeis_a347943.q_strictMono_tail` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_strictMono_tail : StrictMono fun n => OMA.S_oeis_a347943.q (n + 5)
```

- `OMA.S_oeis_a347943.q_injective_large` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
  (h : OMA.S_oeis_a347943.q i = OMA.S_oeis_a347943.q j) : i = j
```

- `OMA.S_oeis_a347943.pair_indices_of_le_q` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B)
  (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) : i < B ∧ j < B
```

- `OMA.S_oeis_a347943.a_eq_card_pairsBelow` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B) :
  OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow B n).card
```

- `OMA.S_oeis_a347943.a_eq_card_bounded` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_bounded (n : ℕ) : OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow (n + 4) n).card
```

- `OMA.S_oeis_a347943.pairsBelow_card_decomposition` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_card_decomposition (B n : ℕ) :
  (OMA.S_oeis_a347943.pairsBelow B n).card =
    2 * {ij ∈ OMA.S_oeis_a347943.pairsBelow B n | ij.1 < ij.2}.card +
      {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card
```

- `OMA.S_oeis_a347943.qSeries_hasProd` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_hasProd : HasProd (fun i => 1 + PowerSeries.X ^ (i + 1)) OMA.S_oeis_a347943.qSeries
```

- `OMA.S_oeis_a347943.expanded_pentagonal_hasProd` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.expanded_pentagonal_hasProd :
  HasProd (fun i => 1 - PowerSeries.X ^ ((i + 1) * 2)) ((PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ))
```

- `OMA.S_oeis_a347943.qSeries_mul_pentagonal` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qSeries_mul_pentagonal :
  OMA.S_oeis_a347943.qSeries * PowerSeries.pentagonalSeries ℤ =
    (PowerSeries.expand 2 ⋯) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_pentagonal_recurrence` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pentagonal_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then (PowerSeries.coeff (n / 2)) (PowerSeries.pentagonalSeries ℤ) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * (PowerSeries.coeff (n - i)) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.pentagonal_index_bound` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_index_bound (k : ℤ) : -↑(pentagonal k) ≤ k ∧ k ≤ ↑(pentagonal k)
```

- `OMA.S_oeis_a347943.eCoeff_eq` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eCoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.eCoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.q_euler_recurrence` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_euler_recurrence (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) =
    (if 2 ∣ n then OMA.S_oeis_a347943.eCoeff (n / 2) else 0) -
      ∑ i ∈ Finset.range n, ↑(OMA.S_oeis_a347943.q i) * OMA.S_oeis_a347943.eCoeff (n - i)
```

- `OMA.S_oeis_a347943.q_eq_of_euler_certificate` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_of_euler_certificate {N : ℕ} (v : ℕ → ℕ)
  (hv :
    ∀ (n : Fin (N + 1)),
      ↑(v ↑n) =
        (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
          ∑ i ∈ Finset.range ↑n, ↑(v i) * OMA.S_oeis_a347943.eCoeff (↑n - i))
  {n : ℕ} (hn : n ≤ N) : OMA.S_oeis_a347943.q n = v n
```

- `OMA.S_oeis_a347943.sqrt_pentagonal` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sqrt_pentagonal (k : ℤ) : (24 * pentagonal k + 1).sqrt = (6 * k - 1).natAbs
```

- `OMA.S_oeis_a347943.pentagonal_candidates` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pentagonal_candidates (k : ℤ) :
  k = ↑(((24 * pentagonal k + 1).sqrt + 1) / 6) ∨ k = -↑(((24 * pentagonal k + 1).sqrt - 1) / 6)
```

- `OMA.S_oeis_a347943.fastECoeff_eq` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.fastECoeff_eq (n : ℕ) :
  OMA.S_oeis_a347943.fastECoeff n = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries ℤ)
```

- `OMA.S_oeis_a347943.eArray_fast_certificate` · line 489 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eArray_fast_certificate (n : Fin 201) :
  OMA.S_oeis_a347943.fastECoeff ↑n = OMA.S_oeis_a347943.eArrayValue ↑n
```

- `OMA.S_oeis_a347943.eArray_certificate` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.eArray_certificate (n : Fin 201) : OMA.S_oeis_a347943.eCoeff ↑n = OMA.S_oeis_a347943.eArrayValue ↑n
```

- `OMA.S_oeis_a347943.qArray_raw_certificate` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_raw_certificate (n : Fin 201) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eArrayValue (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eArrayValue (↑n - i)
```

- `OMA.S_oeis_a347943.qArray_certificate` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qArray_certificate (n : Fin 201) :
  ↑(OMA.S_oeis_a347943.qArrayValue ↑n) =
    (if 2 ∣ ↑n then OMA.S_oeis_a347943.eCoeff (↑n / 2) else 0) -
      ∑ i ∈ Finset.range ↑n, ↑(OMA.S_oeis_a347943.qArrayValue i) * OMA.S_oeis_a347943.eCoeff (↑n - i)
```

- `OMA.S_oeis_a347943.q_eq_array` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_array {n : ℕ} (hn : n ≤ 200) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.qArrayValue n
```

- `OMA.S_oeis_a347943.diagonal_card_le_one` · line 519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card ≤ 1
```

- `OMA.S_oeis_a347943.diagonal_card_eq_one` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B) (he : 2 * OMA.S_oeis_a347943.q k = n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card = 1
```

- `OMA.S_oeis_a347943.no_progression_of_claim` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_progression_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hk : 29696 < 2 * OMA.S_oeis_a347943.q k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) : i = j
```

- `OMA.S_oeis_a347943.a_decomposition` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_decomposition (n : ℕ) :
  OMA.S_oeis_a347943.a n = 2 * OMA.S_oeis_a347943.upperCount n + OMA.S_oeis_a347943.diagonalCount n
```

- `OMA.S_oeis_a347943.diagonalCount_le_one` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonalCount_le_one {n : ℕ} (hn : 6 < n) : OMA.S_oeis_a347943.diagonalCount n ≤ 1
```

- `OMA.S_oeis_a347943.diagonalCount_pos_iff` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonalCount_pos_iff (n : ℕ) :
  0 < OMA.S_oeis_a347943.diagonalCount n ↔ ∃ k, 2 * OMA.S_oeis_a347943.q k = n
```

- `OMA.S_oeis_a347943.odd_a_iff` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.odd_a_iff {n : ℕ} (hn : 6 < n) : Odd (OMA.S_oeis_a347943.a n) ↔ ∃ k, 2 * OMA.S_oeis_a347943.q k = n
```

- `OMA.S_oeis_a347943.allowed_iff` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allowed_iff {n : ℕ} (hn : 6 < n) :
  OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6} ↔
    OMA.S_oeis_a347943.upperCount n ≤ 3 ∧ ((∃ k, 2 * OMA.S_oeis_a347943.q k = n) → OMA.S_oeis_a347943.upperCount n = 0)
```

- `OMA.S_oeis_a347943.conjecture_equiv` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.conjecture_equiv :
  (∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}) ↔
    ∀ (n : ℕ),
      29696 < n →
        OMA.S_oeis_a347943.upperCount n ≤ 3 ∧
          ((∃ k, 2 * OMA.S_oeis_a347943.q k = n) → OMA.S_oeis_a347943.upperCount n = 0)
```

- `OMA.S_oeis_a347943.count_cons_normal` · line 625 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_cons_normal (n x : ℕ) (xs : List ℕ) :
  List.count n (x :: xs) = List.count n xs + if n = x then 1 else 0
```

- `OMA.S_oeis_a347943.runCheck_sound` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.runCheck_sound {cutoff x c : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) (x :: xs))
  (hc : OMA.S_oeis_a347943.runCheck cutoff x c xs = true) (n : ℕ) :
  cutoff < n → (List.count n xs + if n = x then c else 0) ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.countsCheck_sound` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countsCheck_sound {cutoff : ℕ} {xs : List ℕ} (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs)
  (hc : OMA.S_oeis_a347943.countsCheck cutoff xs = true) (n : ℕ) :
  cutoff < n → List.count n xs ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.count_map_eq_sum` · line 684 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
  List.count n (List.map v xs) = (List.map (fun i => if v i = n then 1 else 0) xs).sum
```

- `OMA.S_oeis_a347943.allSums_count` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allSums_count (v : ℕ → ℕ) (B n : ℕ) :
  List.count n (OMA.S_oeis_a347943.allSums v B) = {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card
```

- `OMA.S_oeis_a347943.sorted_sums_check_sound` · line 707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
  (hc :
    OMA.S_oeis_a347943.countsCheck cutoff ((OMA.S_oeis_a347943.allSums v B).mergeSort fun x y => decide (x ≤ y)) = true)
  (n : ℕ) : cutoff < n → {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.mergeSafe_eq` · line 727 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.mergeSafe_eq (d : ℕ) (xs ys : List ℕ) (hd : xs.length + ys.length ≤ d) :
  OMA.S_oeis_a347943.mergeSafe d xs ys = xs.merge ys fun x y => decide (x ≤ y)
```

- `OMA.S_oeis_a347943.sortSafe_perm` · line 753 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_perm (d : ℕ) (xs : List ℕ) : (OMA.S_oeis_a347943.sortSafe d xs).Perm xs
```

- `OMA.S_oeis_a347943.sorted_of_length_le_one` · line 770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_of_length_le_one (xs : List ℕ) (h : xs.length ≤ 1) : List.Pairwise (fun x1 x2 => x1 ≤ x2) xs
```

- `OMA.S_oeis_a347943.sortSafe_sorted` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sortSafe_sorted (d : ℕ) (xs : List ℕ) (hd : xs.length ≤ 2 ^ d) :
  List.Pairwise (fun x1 x2 => x1 ≤ x2) (OMA.S_oeis_a347943.sortSafe d xs)
```

- `OMA.S_oeis_a347943.allSums_length` · line 803 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.allSums_length (v : ℕ → ℕ) (B : ℕ) : (OMA.S_oeis_a347943.allSums v B).length = B * B
```

- `OMA.S_oeis_a347943.safe_sums_check_sound` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.safe_sums_check_sound (v : ℕ → ℕ) (B cutoff d : ℕ) (hlen : B * B ≤ 2 ^ d)
  (hc : OMA.S_oeis_a347943.countsCheck cutoff (OMA.S_oeis_a347943.sortSafe d (OMA.S_oeis_a347943.allSums v B)) = true)
  (n : ℕ) : cutoff < n → {ij ∈ Finset.range B ×ˢ Finset.range B | v ij.1 + v ij.2 = n}.card ∈ OMA.S_oeis_a347943.allowed
```

- `OMA.S_oeis_a347943.sorted_check_200` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.sorted_check_200 :
  OMA.S_oeis_a347943.countsCheck 29696
      (OMA.S_oeis_a347943.sortSafe 16 (OMA.S_oeis_a347943.allSums OMA.S_oeis_a347943.qArrayValue 200)) =
    true
```

- `OMA.S_oeis_a347943.pairsBelow_eq_array` · line 829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_eq_array {B n : ℕ} (hB : B ≤ 201) :
  OMA.S_oeis_a347943.pairsBelow B n =
    {ij ∈ Finset.range B ×ˢ Finset.range B |
      OMA.S_oeis_a347943.qArrayValue ij.1 + OMA.S_oeis_a347943.qArrayValue ij.2 = n}
```

- `OMA.S_oeis_a347943.bounded_claim` · line 838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.bounded_claim {n : ℕ} (hn : 29696 < n) (hb : n ≤ 487067746) :
  OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6}
```

- `OMA.S_oeis_a347943.a_cutoff` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_cutoff : OMA.S_oeis_a347943.a 29696 = 3
```

- `OMA.S_oeis_a347943.q_first_three` · line 853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_first_three (i : ℕ) (hi : i < 3) : OMA.S_oeis_a347943.q i = 1
```

- `OMA.S_oeis_a347943.shifted_one_has_seven` · line 856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shifted_one_has_seven {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = OMA.S_oeis_a347943.q k + 1) :
  7 ≤ OMA.S_oeis_a347943.a (OMA.S_oeis_a347943.q k + 1)
```

- `OMA.S_oeis_a347943.no_shifted_one_of_claim` · line 879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_shifted_one_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hn : 29696 < OMA.S_oeis_a347943.q k + 1) :
  OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j ≠ OMA.S_oeis_a347943.q k + 1
```

- `OMA.S_oeis_a347943.progression_search_bounds` · line 894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.progression_search_bounds {i j k : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j) (hk : 5 ≤ k) (hij : i < j)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) :
  i < k ∧ k < j ∧ OMA.S_oeis_a347943.q j < 2 * OMA.S_oeis_a347943.q k
```

- `OMA.S_oeis_a347943.upperCount_eq_sum_rows` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.upperCount_eq_sum_rows (n : ℕ) :
  OMA.S_oeis_a347943.upperCount n = ∑ i ∈ Finset.range (n + 4), OMA.S_oeis_a347943.rowCount i n
```

- `OMA.S_oeis_a347943.q_initial` · line 930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_initial (i : ℕ) (hi : i < 5) : OMA.S_oeis_a347943.q i = if i < 3 then 1 else 2
```

- `OMA.S_oeis_a347943.rowCount_initial` · line 933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.rowCount_initial {n i : ℕ} (hn : 4 < n) (hi : i < 5) :
  OMA.S_oeis_a347943.rowCount i n = OMA.S_oeis_a347943.shiftedCount (OMA.S_oeis_a347943.q i) n
```

- `OMA.S_oeis_a347943.shiftedCount_le_one` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shiftedCount_le_one {n c : ℕ} (hn : 4 < n) (hc : c ≤ 2) : OMA.S_oeis_a347943.shiftedCount c n ≤ 1
```

- `OMA.S_oeis_a347943.upperCount_plateau_formula` · line 965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.upperCount_plateau_formula {n : ℕ} (hn : 4 < n) :
  OMA.S_oeis_a347943.upperCount n =
    3 * OMA.S_oeis_a347943.shiftedCount 1 n + 2 * OMA.S_oeis_a347943.shiftedCount 2 n +
      OMA.S_oeis_a347943.tailUpperCount n
```

- `OMA.S_oeis_a347943.a_plateau_formula` · line 979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_plateau_formula {n : ℕ} (hn : 4 < n) :
  OMA.S_oeis_a347943.a n =
    6 * OMA.S_oeis_a347943.shiftedCount 1 n + 4 * OMA.S_oeis_a347943.shiftedCount 2 n +
        2 * OMA.S_oeis_a347943.tailUpperCount n +
      OMA.S_oeis_a347943.diagonalCount n
```

- `OMA.S_oeis_a347943.qEulerTable_size` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qEulerTable_size (N : ℕ) : (OMA.S_oeis_a347943.qEulerTable N).size = N
```

- `OMA.S_oeis_a347943.qEulerStep_correct` · line 1000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qEulerStep_correct {n : ℕ} {v : Array ℤ} (hv : ∀ i < n, v[i]?.getD 0 = ↑(OMA.S_oeis_a347943.q i)) :
  OMA.S_oeis_a347943.qEulerStep v n = ↑(OMA.S_oeis_a347943.q n)
```

- `OMA.S_oeis_a347943.qEulerTable_correct` · line 1013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.qEulerTable_correct {N i : ℕ} (hi : i < N) :
  (OMA.S_oeis_a347943.qEulerTable N)[i]?.getD 0 = ↑(OMA.S_oeis_a347943.q i)
```

- `OMA.S_oeis_a347943.twoOddPartitions_without_one` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.twoOddPartitions_without_one (n : ℕ) (hn : 8 ≤ n) :
  ∃ p ∈ Nat.Partition.odds (n + 1), ∃ r ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts ∧ 1 ∉ r.parts ∧ p ≠ r
```

- `OMA.S_oeis_a347943.q_add_two_le_succ` · line 1090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_add_two_le_succ {n : ℕ} (hn : 8 ≤ n) : OMA.S_oeis_a347943.q n + 2 ≤ OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.no_consecutive_q` · line 1134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_consecutive_q {i j : ℕ} (hi : 8 ≤ i) : OMA.S_oeis_a347943.q i + 1 ≠ OMA.S_oeis_a347943.q j
```

- `OMA.S_oeis_a347943.shiftedCounts_disjoint` · line 1147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shiftedCounts_disjoint {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a347943.shiftedCount 1 n = 0 ∨ OMA.S_oeis_a347943.shiftedCount 2 n = 0
```

- `OMA.S_oeis_a347943.shiftedCounts_product_zero` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.shiftedCounts_product_zero {n : ℕ} (hn : 8 < n) :
  OMA.S_oeis_a347943.shiftedCount 1 n * OMA.S_oeis_a347943.shiftedCount 2 n = 0
```

- `OMA.S_oeis_a347943.q_mod_two_eq_pentagonal` · line 1174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_mod_two_eq_pentagonal (n : ℕ) :
  ↑(OMA.S_oeis_a347943.q n) = (PowerSeries.coeff n) (PowerSeries.pentagonalSeries (ZMod 2))
```

- `OMA.S_oeis_a347943.q_odd_iff_pentagonal` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_odd_iff_pentagonal (n : ℕ) : Odd (OMA.S_oeis_a347943.q n) ↔ ∃ k, pentagonal k = n
```

### [`scratch.lean`](lean/scratch.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

### [`sorttest.lean`](lean/unverified/sorttest.lean)

**unverified — fails.**

First error

> Tactic `decide` failed for proposition
>   ([2, 1].mergeSort fun x y => decide (x ≤ y)) = [1, 2]
> because its `Decidable` instance
>   instDecidableEqList ([2, 1].mergeSort fun x y => decide (x ≤ y)) [1, 2]
> did not reduce to `isTrue` or `isFalse`.
> 
> Reduction got stuck at the `Decidable` instance
>   match [2, 1].mergeSort fun x y => decide (x ≤ y) with
>   | [] =>
>     match [1, 2] with
>     | [] => isTrue ⋯
>     | head :: tail => isFalse ⋯
>   | a :: as =>
>     match [1, 2] with
>     | [] => isFalse ⋯
>     | b :: bs =>
>       match decEq a b with
>       | isTrue hab =>
>         match as.hasDecEq bs with
>         | isTrue habs => isTrue ⋯
>         | isFalse nabs => isFalse ⋯
>       | isFalse nab => isFalse ⋯

- `count_cons_normal` · line 15 · unverified · axioms unavailable

```lean
lemma count_cons_normal (n x : ℕ) (xs : List ℕ) :
    (x::xs).count n = xs.count n + (if n=x then 1 else 0)
```

- `runCheck_sound` · line 19 · unverified · axioms unavailable

```lean
lemma runCheck_sound {cutoff x c : ℕ} {xs : List ℕ}
    (hs : (x :: xs).Pairwise (· ≤ ·)) (hc : runCheck cutoff x c xs = true) :
    ∀ n, cutoff < n → xs.count n + (if n = x then c else 0) ∈ allowed
```

- `countsCheck_sound` · line 61 · unverified · axioms unavailable

```lean
lemma countsCheck_sound {cutoff : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hc : countsCheck cutoff xs = true) :
    ∀ n, cutoff < n → xs.count n ∈ allowed
```

- `count_map_eq_sum` · line 74 · unverified · axioms unavailable

```lean
lemma count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (xs.map v).count n = (xs.map (fun i => if v i = n then 1 else 0)).sum
```

- `allSums_count` · line 80 · unverified · axioms unavailable

```lean
lemma allSums_count (v : ℕ → ℕ) (B n : ℕ) :
    (allSums v B).count n =
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card
```

- `sorted_sums_check_sound` · line 97 · unverified · axioms unavailable

```lean
lemma sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
    (hc : countsCheck cutoff ((allSums v B).mergeSort (fun x y => decide (x ≤ y))) = true) :
    ∀ n, cutoff < n →
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card ∈ allowed
```

### [`table.lean`](lean/table.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

- `OMA.S_oeis_a347943.subsetCount_zero` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

- `OMA.S_oeis_a347943.q_five` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_five : OMA.S_oeis_a347943.q 5 = 3
```

- `OMA.S_oeis_a347943.q_strictMono_tail` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_strictMono_tail : StrictMono fun n => OMA.S_oeis_a347943.q (n + 5)
```

- `OMA.S_oeis_a347943.q_injective_large` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
  (h : OMA.S_oeis_a347943.q i = OMA.S_oeis_a347943.q j) : i = j
```

- `OMA.S_oeis_a347943.pair_indices_of_le_q` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B)
  (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) : i < B ∧ j < B
```

- `OMA.S_oeis_a347943.a_eq_card_pairsBelow` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B) :
  OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow B n).card
```

- `OMA.S_oeis_a347943.a_eq_card_bounded` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_bounded (n : ℕ) : OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow (n + 4) n).card
```

- `OMA.S_oeis_a347943.pairsBelow_card_decomposition` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_card_decomposition (B n : ℕ) :
  (OMA.S_oeis_a347943.pairsBelow B n).card =
    2 * {ij ∈ OMA.S_oeis_a347943.pairsBelow B n | ij.1 < ij.2}.card +
      {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card
```

- `OMA.S_oeis_a347943.countRec_eq_of_table` · line 300 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq_of_table {N : ℕ} (v : ℕ → ℕ → ℕ)
  (h0 : ∀ (n : Fin (N + 1)), v 0 ↑n = if ↑n = 0 then 1 else 0)
  (hs : ∀ (k : Fin N) (n : Fin (N + 1)), v (↑k + 1) ↑n = v ↑k ↑n + if ↑k + 1 ≤ ↑n then v (↑k) (↑n - (↑k + 1)) else 0)
  {k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) : OMA.S_oeis_a347943.countRec k n = v k n
```

- `OMA.S_oeis_a347943.partitionTable_valid` · line 399 · verified · axioms `propext`

```lean
OMA.S_oeis_a347943.partitionTable_valid :
  (∀ (n : Fin 73), OMA.S_oeis_a347943.tableValue 0 ↑n = if ↑n = 0 then 1 else 0) ∧
    ∀ (k : Fin 72) (n : Fin 73),
      OMA.S_oeis_a347943.tableValue (↑k + 1) ↑n =
        OMA.S_oeis_a347943.tableValue ↑k ↑n +
          if ↑k + 1 ≤ ↑n then OMA.S_oeis_a347943.tableValue (↑k) (↑n - (↑k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_table` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_table {n : ℕ} (hn : n ≤ 72) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.tableValue n n
```

- `OMA.S_oeis_a347943.q_seventy` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_seventy : OMA.S_oeis_a347943.q 70 = 29927
```

- `OMA.S_oeis_a347943.pairsBelow_eq_table` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_eq_table {B n : ℕ} (hB : B ≤ 73) :
  OMA.S_oeis_a347943.pairsBelow B n =
    {ij ∈ Finset.range B ×ˢ Finset.range B |
      OMA.S_oeis_a347943.tableValue ij.1 ij.1 + OMA.S_oeis_a347943.tableValue ij.2 ij.2 = n}
```

- `OMA.S_oeis_a347943.a_cutoff` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_cutoff : OMA.S_oeis_a347943.a 29696 = 3
```

- `OMA.S_oeis_a347943.diagonal_card_le_one` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_le_one {n B : ℕ} (hn : 6 < n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card ≤ 1
```

- `OMA.S_oeis_a347943.diagonal_card_eq_one` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.diagonal_card_eq_one {n B k : ℕ} (hn : 6 < n) (hk : k < B) (he : 2 * OMA.S_oeis_a347943.q k = n) :
  {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card = 1
```

- `OMA.S_oeis_a347943.no_progression_of_claim` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.no_progression_of_claim (hmain : ∀ (n : ℕ), 29696 < n → OMA.S_oeis_a347943.a n ∈ {0, 1, 2, 4, 6})
  {i j k : ℕ} (hk : 29696 < 2 * OMA.S_oeis_a347943.q k)
  (he : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = 2 * OMA.S_oeis_a347943.q k) : i = j
```

### [`working.lean`](lean/working.lean)

**verified.**

- `OMA.S_oeis_a347943.q_eq_odds` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_odds (n : ℕ) : OMA.S_oeis_a347943.q n = (Nat.Partition.odds n).card
```

- `OMA.S_oeis_a347943.q_monotone` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_monotone : Monotone OMA.S_oeis_a347943.q
```

- `OMA.S_oeis_a347943.q_pos` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_pos (n : ℕ) : 0 < OMA.S_oeis_a347943.q n
```

- `OMA.S_oeis_a347943.addOne_mem` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.addOne_mem {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.odds n) :
  OMA.S_oeis_a347943.addOne p ∈ Nat.Partition.odds (n + 1)
```

- `OMA.S_oeis_a347943.oddPartition_without_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.oddPartition_without_one (n : ℕ) (hn : 5 ≤ n) : ∃ p ∈ Nat.Partition.odds (n + 1), 1 ∉ p.parts
```

- `OMA.S_oeis_a347943.q_lt_succ` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_lt_succ {n : ℕ} (hn : 5 ≤ n) : OMA.S_oeis_a347943.q n < OMA.S_oeis_a347943.q (n + 1)
```

- `OMA.S_oeis_a347943.index_le_q_add_four` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.index_le_q_add_four (n : ℕ) : n ≤ OMA.S_oeis_a347943.q n + 4
```

- `OMA.S_oeis_a347943.pair_indices_bounded` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_bounded {n i j : ℕ} (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) :
  i < n + 4 ∧ j < n + 4
```

- `OMA.S_oeis_a347943.pairs_finite` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairs_finite (n : ℕ) : {ij | OMA.S_oeis_a347943.q ij.1 + OMA.S_oeis_a347943.q ij.2 = n}.Finite
```

- `OMA.S_oeis_a347943.subsetCount_zero` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_zero (n : ℕ) : OMA.S_oeis_a347943.subsetCount 0 n = if n = 0 then 1 else 0
```

- `OMA.S_oeis_a347943.subsetCount_succ` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.subsetCount_succ (k n : ℕ) :
  OMA.S_oeis_a347943.subsetCount (k + 1) n =
    OMA.S_oeis_a347943.subsetCount k n + if k + 1 ≤ n then OMA.S_oeis_a347943.subsetCount k (n - (k + 1)) else 0
```

- `OMA.S_oeis_a347943.q_eq_subsetCount` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_subsetCount (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.subsetCount n n
```

- `OMA.S_oeis_a347943.countRec_eq` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.countRec_eq (k n : ℕ) : OMA.S_oeis_a347943.countRec k n = OMA.S_oeis_a347943.subsetCount k n
```

- `OMA.S_oeis_a347943.q_eq_countRec` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_eq_countRec (n : ℕ) : OMA.S_oeis_a347943.q n = OMA.S_oeis_a347943.countRec n n
```

- `OMA.S_oeis_a347943.q_five` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_five : OMA.S_oeis_a347943.q 5 = 3
```

- `OMA.S_oeis_a347943.q_strictMono_tail` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_strictMono_tail : StrictMono fun n => OMA.S_oeis_a347943.q (n + 5)
```

- `OMA.S_oeis_a347943.q_injective_large` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.q_injective_large {i j : ℕ} (hi : 5 ≤ i) (hj : 5 ≤ j)
  (h : OMA.S_oeis_a347943.q i = OMA.S_oeis_a347943.q j) : i = j
```

- `OMA.S_oeis_a347943.pair_indices_of_le_q` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pair_indices_of_le_q {n B i j : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B)
  (h : OMA.S_oeis_a347943.q i + OMA.S_oeis_a347943.q j = n) : i < B ∧ j < B
```

- `OMA.S_oeis_a347943.a_eq_card_pairsBelow` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_pairsBelow {n B : ℕ} (hB : n ≤ OMA.S_oeis_a347943.q B) :
  OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow B n).card
```

- `OMA.S_oeis_a347943.a_eq_card_bounded` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.a_eq_card_bounded (n : ℕ) : OMA.S_oeis_a347943.a n = (OMA.S_oeis_a347943.pairsBelow (n + 4) n).card
```

- `OMA.S_oeis_a347943.pairsBelow_card_decomposition` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a347943.pairsBelow_card_decomposition (B n : ℕ) :
  (OMA.S_oeis_a347943.pairsBelow B n).card =
    2 * {ij ∈ OMA.S_oeis_a347943.pairsBelow B n | ij.1 < ij.2}.card +
      {i ∈ Finset.range B | 2 * OMA.S_oeis_a347943.q i = n}.card
```

## Beaten and unfiled work

- [`oeis-a347943.lean`](unfiled/oeis-a347943.lean) · unfiled · Proof attempt for A347943: Number of ordered pairs (m,k) such that A000009(m) + A000009(k) = n. · `type_of% @OMA.S_oeis_a347943.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
