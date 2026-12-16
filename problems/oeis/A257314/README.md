# oeis-a257314

A257314: a(1) = 18; a(2) = 19; for n > 2, a(n) is the smallest number of the form prime + 16 not already used which shares a factor with a(

[Left to Solve](https://lefttosolve.com/p/oeis-a257314) · [OEIS A257314](https://oeis.org/A257314)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T07:13:30Z
- Time spent · 32 min
- Outcome · released (gap)

**Approach.** Prove primality and injectivity by the history invariant and Dirichlet. Show surjectivity is equivalent to arbitrarily late multiples of 3. Under an omission extract a simple path of shared primes, analyze its last crossing of each cutoff, and also count distinct small successors forced by the first crossing.

**Where it broke.** ShiftedEKG.via_paths 3 requires exclusion of an infinite injective path of Move 3. Each vertex has finitely many successors, but their sizes need not decrease by anything proved here. In gap_alternative, an edge witnessed by exactly p*q can have q close to p. No contradiction follows from the simultaneous gaps up to p*q and q*X. Dirichlet provides no bound ensuring a smaller eligible multiple. The Chinese remainder argument rules out a fixed finite list of candidate multipliers.

**Salvage.** `ShiftedEKG.step`, `ShiftedEKG.atHead`, `ShiftedEKG.large`, `ShiftedEKG.gcd_gt`, `ShiftedEKG.history`, `ShiftedEKG.choice_spec`, `ShiftedEKG.invariant`, `ShiftedEKG.chosen`, `ShiftedEKG.distinct`, `ShiftedEKG.escapes`, `ShiftedEKG.earlier`, `ShiftedEKG.occurs`, `ShiftedEKG.recur_of_large`, `ShiftedEKG.transfer`, `ShiftedEKG.covers_of_recurrence`, `ShiftedEKG.index`, `ShiftedEKG.three_iff`, `ShiftedEKG.prime_values`, `ShiftedEKG.inj_values`, `ShiftedEKG.odd_divisor`, `ShiftedEKG.bounded`, `ShiftedEKG.bounded_small`, `ShiftedEKG.cross_factor`, `ShiftedEKG.smooth_bound`, `ShiftedEKG.small_multipliers`, `ShiftedEKG.gaps`, `ShiftedEKG.sufficient`, `ShiftedEKG.control`, `ShiftedEKG.last_exists`, `ShiftedEKG.last_spec`, `ShiftedEKG.path_indices`, `ShiftedEKG.clear_late`, `ShiftedEKG.ray`, `ShiftedEKG.finite_moves`, `ShiftedEKG.clear_mono`, `ShiftedEKG.last_crossing`, `ShiftedEKG.extra_factor`, `ShiftedEKG.gap_alternative`, `ShiftedEKG.missing_successor`, `ShiftedEKG.hit_by_count`, `ShiftedEKG.semiprime_forces`, `ShiftedEKG.tested_step`, `ShiftedEKG.tested_run`, `ShiftedEKG.first_eleven`, `ShiftedEKG.hit_seven`, `ShiftedEKG.through_eighty_seven`, `ShiftedEKG.hit_thirteen`, `ShiftedEKG.hit_of_mem`, `ShiftedEKG.small_targets`, `ShiftedEKG.hit_five`, `ShiftedEKG.hit_eleven`, `ShiftedEKG.composite_class`, `ShiftedEKG.no_fixed_list`, `ShiftedEKG.via_recurrence`, `ShiftedEKG.via_paths`, `ShiftedEKG.via_gaps`, `ShiftedEKG.via_counts`

**Closeness (self-estimate).** 25/100

**Recorded Lean result.** Unsolved goal at OMA.solution after applying ShiftedEKG.via_paths 3: ⊢ ¬∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move 3 (c j) (c (j + 1))

**Dead-end summary.**

DEAD END: A missed prime forces an infinite simple path of primes with simultaneous restrictions on their arithmetic progressions. The missing step is to exclude such a path.

Write x(i) for a(i+2). Call m eligible if m−16 is prime and call k B-rough if no d with 2 ≤ d ≤ B divides k. Let Clear(B,p,M) mean every eligible p k ≤ M has B-rough k.

If some prime is missed then every fixed divisor greater than 1 occurs only finitely often. Take the least prime shared by x(i) and x(i+1). Starting sufficiently late and skipping to the last occurrence of each successive shared prime gives an infinite path of distinct primes p → q. Each edge has an eligible B-rough witness m divisible by p q with Clear(B,p,m) and Clear(B,d,q) for every divisor d > 1 of m. The second inequality uses the next head, which is divisible by q. This is ShiftedEKG.ray. Each vertex has finite outdegree for B ≥ 3 by Dirichlet modulo 3 p. Finite outdegree alone does not exclude an infinite simple path.

At the last crossing p ≤ X < q, the vertex after q is also above X. Thus Clear(B,p,p q) and Clear(B,q,q X) hold simultaneously. ShiftedEKG.gap_alternative proves that for each B, either arbitrarily large primes s have Clear(B,s,M) for some M with M⁵ ≥ s¹², or every sufficiently large cutoff X has such a pair with p q−16 prime. For an extra factor d of m/(p q), use d⁵ ≤ q² to get d¹² ≤ q⁵, or d⁵ ≥ q² to get p¹² ≤ m⁵. The case m = p q leaves no extra factor. Neither alternative has been excluded.

ShiftedEKG.no_fixed_list rules out using any fixed finite list of multipliers by CRT and Dirichlet. ShiftedEKG.hit_by_count gives a separate finite sufficient condition for hitting one target. ShiftedEKG.semiprime_forces shows that visiting a product of two primes forces each eligible prime factor to occur. ShiftedEKG.small_targets checks all primes through 29. The recurrence of 3 and hence full surjectivity remain open here.

**Logged details.**

- 2026-12-13T07:13:30Z · released · 32m

**Lean files.** [`AgainstStatement.lean`](lean/AgainstStatement.lean), [`Trial.lean`](lean/Trial.lean), [`crt.lean`](lean/crt.lean), [`query.lean`](lean/unverified/query.lean), [`report.lean`](lean/report.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`AgainstStatement.lean`](lean/AgainstStatement.lean)

**verified.**

- `ShiftedEKG.step` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.step (i : ℕ) : f (i + 1) = ShiftedEKG.x (i + 1) :: f i
```

- `ShiftedEKG.atHead` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.atHead (i : ℕ) : a (i + 2) = ShiftedEKG.x i
```

- `ShiftedEKG.large` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.large (d : ℕ) (hd : Odd d) (N : ℕ) : ∃ m > N, Nat.Prime (m - 16) ∧ d ∣ m
```

- `ShiftedEKG.gcd_gt` · line 30 · verified · axioms `Quot.sound`, `propext`

```lean
ShiftedEKG.gcd_gt {b c d : ℕ} (hb : 0 < b) (hd : 1 < d) (hdb : d ∣ b) (hdc : d ∣ c) : 1 < b.gcd c
```

- `ShiftedEKG.history` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.history (i m : ℕ) : m ∈ f i ↔ m = 18 ∨ ∃ j ≤ i, ShiftedEKG.x j = m
```

- `ShiftedEKG.choice_spec` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.choice_spec (i : ℕ) (hi : 19 ≤ ShiftedEKG.x i) (ho : Odd (ShiftedEKG.x i)) :
  ShiftedEKG.x (i + 1) ∈ ShiftedEKG.pool i
```

- `ShiftedEKG.invariant` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.invariant (i : ℕ) : 19 ≤ ShiftedEKG.x i ∧ Odd (ShiftedEKG.x i) ∧ Nat.Prime (ShiftedEKG.x i - 16)
```

- `ShiftedEKG.chosen` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.chosen (i : ℕ) : ShiftedEKG.x (i + 1) ∈ ShiftedEKG.pool i
```

- `ShiftedEKG.distinct` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.distinct : Function.Injective ShiftedEKG.x
```

- `ShiftedEKG.escapes` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.escapes (B : ℕ) : ∃ J, ∀ i > J, B < ShiftedEKG.x i
```

- `ShiftedEKG.earlier` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.earlier {m d i : ℕ} (hp : Nat.Prime (m - 16)) (hd : 1 < d) (hdm : d ∣ m) (hdi : d ∣ ShiftedEKG.x i)
  (hlt : m < ShiftedEKG.x (i + 1)) : m = 18 ∨ ∃ j ≤ i, ShiftedEKG.x j = m
```

- `ShiftedEKG.occurs` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.occurs {d m : ℕ} (hd : 1 < d) (hr : ShiftedEKG.Recurs d) (hm : Nat.Prime (m - 16)) (hdm : d ∣ m)
  (hne : m ≠ 18) : ∃ j, ShiftedEKG.x j = m
```

- `ShiftedEKG.recur_of_large` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.recur_of_large {d : ℕ} (h : ∀ (B : ℕ), ∃ i, B < ShiftedEKG.x i ∧ d ∣ ShiftedEKG.x i) : ShiftedEKG.Recurs d
```

- `ShiftedEKG.transfer` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.transfer {d e : ℕ} (hd : 1 < d) (ho : Odd d) (hr : ShiftedEKG.Recurs d) (he : Odd e) : ShiftedEKG.Recurs e
```

- `ShiftedEKG.covers_of_recurrence` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.covers_of_recurrence {d : ℕ} (hd : 1 < d) (ho : Odd d) (hr : ShiftedEKG.Recurs d) : ShiftedEKG.Covers
```

- `ShiftedEKG.index` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.index {n : ℕ} (hn : 1 ≤ n) : n = 1 ∧ a n = 18 ∨ ∃ i, n = i + 2 ∧ a n = ShiftedEKG.x i
```

- `ShiftedEKG.three_iff` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.three_iff : ShiftedEKG.Recurs 3 ↔ ShiftedEKG.Covers
```

- `ShiftedEKG.prime_values` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.prime_values (n : ℕ) (hn : 1 ≤ n) : Nat.Prime (a n - 16)
```

- `ShiftedEKG.inj_values` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.inj_values : Set.InjOn (fun n => a n - 16) (Set.Ici 1)
```

- `ShiftedEKG.odd_divisor` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.odd_divisor {i d : ℕ} (hd : d ∣ ShiftedEKG.x i) : Odd d
```

- `ShiftedEKG.bounded` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded {d : ℕ} (hn : ¬ShiftedEKG.Covers) (hd : 1 < d) :
  ∃ B, ∀ (i : ℕ), d ∣ ShiftedEKG.x i → ShiftedEKG.x i ≤ B
```

- `ShiftedEKG.bounded_small` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded_small (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ C, ∀ (i d : ℕ), 1 < d → d ≤ B → d ∣ ShiftedEKG.x i → ShiftedEKG.x i ≤ C
```

- `ShiftedEKG.cross_factor` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.cross_factor (hn : ¬ShiftedEKG.Covers) {X : ℕ} (hX : 19 ≤ X) :
  ∃ i q r,
    Nat.Prime q ∧
      q ≤ X ∧
        q ∣ ShiftedEKG.x i ∧
          Nat.Prime r ∧ X < r ∧ q * r ∣ ShiftedEKG.x (i + 1) ∧ ∀ (s : ℕ), Nat.Prime s → s ∣ ShiftedEKG.x i → s ≤ X
```

- `ShiftedEKG.smooth_bound` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.smooth_bound (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ (i d : ℕ), T < ShiftedEKG.x (i + 1) → 1 < d → d ∣ ShiftedEKG.x i → B < d
```

- `ShiftedEKG.small_multipliers` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_multipliers (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T,
    ∀ (i q k : ℕ),
      T < ShiftedEKG.x (i + 1) →
        1 < q → q ∣ ShiftedEKG.x i → q * k < ShiftedEKG.x (i + 1) → Nat.Prime (q * k - 16) → ShiftedEKG.Rough B k
```

- `ShiftedEKG.gaps` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gaps (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ X > T, ∃ q, Nat.Prime q ∧ B < q ∧ q ≤ X ∧ ∀ k ≤ X, Nat.Prime (q * k - 16) → ShiftedEKG.Rough B k
```

- `ShiftedEKG.sufficient` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.sufficient (B : ℕ)
  (h :
    ∀ (T : ℕ),
      ∃ X > T, ∀ (q : ℕ), Nat.Prime q → B < q → q ≤ X → ∃ k ≤ X, Nat.Prime (q * k - 16) ∧ ¬ShiftedEKG.Rough B k) :
  ShiftedEKG.Covers
```

- `ShiftedEKG.control` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.control (i : ℕ) :
  Nat.Prime (ShiftedEKG.ctrl i) ∧ ShiftedEKG.ctrl i ∣ ShiftedEKG.x i ∧ ShiftedEKG.ctrl i ∣ ShiftedEKG.x (i + 1)
```

- `ShiftedEKG.last_exists` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_exists (hn : ¬ShiftedEKG.Covers) (i : ℕ) :
  ∃ j ≥ i, ShiftedEKG.ctrl j = ShiftedEKG.ctrl i ∧ ∀ k > j, ShiftedEKG.ctrl k ≠ ShiftedEKG.ctrl j
```

- `ShiftedEKG.last_spec` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_spec (hn : ¬ShiftedEKG.Covers) (i : ℕ) :
  i ≤ ShiftedEKG.lastIdx hn i ∧
    ShiftedEKG.ctrl (ShiftedEKG.lastIdx hn i) = ShiftedEKG.ctrl i ∧
      ∀ k > ShiftedEKG.lastIdx hn i, ShiftedEKG.ctrl k ≠ ShiftedEKG.ctrl (ShiftedEKG.lastIdx hn i)
```

- `ShiftedEKG.path_indices` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.path_indices (hn : ¬ShiftedEKG.Covers) (N : ℕ) :
  ∃ I,
    StrictMono I ∧
      (∀ (j : ℕ), N < I j) ∧
        Function.Injective (ShiftedEKG.ctrl ∘ I) ∧ ∀ (j : ℕ), ShiftedEKG.ctrl (I (j + 1)) = ShiftedEKG.ctrl (I j + 1)
```

- `ShiftedEKG.clear_late` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.clear_late (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ N,
    ∀ i > N,
      ShiftedEKG.Rough B (ShiftedEKG.x (i + 1)) ∧
        ∀ (d : ℕ), 1 < d → d ∣ ShiftedEKG.x i → ShiftedEKG.Clear B d (ShiftedEKG.x (i + 1))
```

- `ShiftedEKG.ray` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.ray (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move B (c j) (c (j + 1))
```

- `ShiftedEKG.finite_moves` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.finite_moves {B : ℕ} (hB : 3 ≤ B) (p : ℕ) : {q | ShiftedEKG.Move B p q}.Finite
```

- `ShiftedEKG.clear_mono` · line 404 · verified · axioms `propext`

```lean
ShiftedEKG.clear_mono {A B d M N : ℕ} (h : ShiftedEKG.Clear B d M) (hab : A ≤ B) (hnm : N ≤ M) : ShiftedEKG.Clear A d N
```

- `ShiftedEKG.last_crossing` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_crossing (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ X ≥ T, ∃ p q, p ≤ X ∧ X < q ∧ ShiftedEKG.Move B p q ∧ ShiftedEKG.Clear B q (q * X)
```

- `ShiftedEKG.extra_factor` · line 441 · verified · axioms `propext`

```lean
ShiftedEKG.extra_factor {p q m d : ℕ} (hpq : p ≤ q) (hd : 1 ≤ d) (hm : p * q * d ≤ m) : d ^ 12 ≤ q ^ 5 ∨ p ^ 12 ≤ m ^ 5
```

- `ShiftedEKG.gap_alternative` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gap_alternative (hn : ¬ShiftedEKG.Covers) (B : ℕ) : ShiftedEKG.LongGap B ∨ ShiftedEKG.PairGap B
```

- `ShiftedEKG.missing_successor` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.missing_successor {p i : ℕ} (hp : Nat.Prime p) (hn : ¬ShiftedEKG.Hits p)
  (hg : 1 < (p + 16).gcd (ShiftedEKG.x i)) : ShiftedEKG.x (i + 1) - 16 ∈ ShiftedEKG.smaller p
```

- `ShiftedEKG.hit_by_count` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_by_count {X p : ℕ} (hX : 19 ≤ X) (hp : Nat.Prime p)
  (hc : ∀ q ≤ X, Nat.Prime q → 2 < q → (ShiftedEKG.smaller p).card < (ShiftedEKG.connectors p q X).card) :
  ShiftedEKG.Hits p
```

- `ShiftedEKG.semiprime_forces` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.semiprime_forces {p t i : ℕ} (hp : Nat.Prime p) (hm : Nat.Prime (p + 16)) (ht : Nat.Prime t)
  (he : ShiftedEKG.x i = (p + 16) * t) : ShiftedEKG.Hits p
```

- `ShiftedEKG.tested_step` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_step {L : List ℕ} {i b : ℕ} (he : f i = L) (h : ShiftedEKG.testStep L b) : f (i + 1) = b :: L
```

- `ShiftedEKG.tested_run` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_run {L : List ℕ} {i : ℕ} (he : f i = L) (R : List ℕ) (h : ShiftedEKG.follows L R = true) :
  f (i + R.length) = R.reverse ++ L
```

- `ShiftedEKG.first_eleven` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.first_eleven : f 9 = [69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_seven` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_seven : ShiftedEKG.Hits 7
```

- `ShiftedEKG.through_eighty_seven` · line 640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.through_eighty_seven : f 13 = [87, 75, 207, 23, 69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_thirteen` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_thirteen : ShiftedEKG.Hits 13
```

- `ShiftedEKG.hit_of_mem` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_of_mem {p i : ℕ} (h : p + 16 ∈ f i) : ShiftedEKG.Hits p
```

- `ShiftedEKG.small_targets` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_targets (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 30) : ShiftedEKG.Hits p
```

- `ShiftedEKG.hit_five` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_five : ShiftedEKG.Hits 5
```

- `ShiftedEKG.hit_eleven` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_eleven : ShiftedEKG.Hits 11
```

- `ShiftedEKG.composite_class` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.composite_class (K : ℕ) :
  ∃ a d T, 0 < d ∧ a.Coprime d ∧ ∀ n > T, n ≡ a [MOD d] → ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (n * k - 16)
```

- `ShiftedEKG.no_fixed_list` · line 713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.no_fixed_list (K N : ℕ) : ∃ q > N, Nat.Prime q ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (q * k - 16)
```

- `ShiftedEKG.via_recurrence` · line 718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_recurrence (h : ShiftedEKG.Recurs 3) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

- `ShiftedEKG.via_paths` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_paths (B : ℕ) (h : ¬∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move B (c j) (c (j + 1))) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

- `ShiftedEKG.via_gaps` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_gaps (B : ℕ) (hl : ¬ShiftedEKG.LongGap B) (hp : ¬ShiftedEKG.PairGap B) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

- `ShiftedEKG.via_counts` · line 736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_counts
  (hc :
    ∀ (p : ℕ),
      Nat.Prime p →
        30 < p →
          ∃ X ≥ 19, ∀ q ≤ X, Nat.Prime q → 2 < q → (ShiftedEKG.smaller p).card < (ShiftedEKG.connectors p q X).card) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

### [`Trial.lean`](lean/Trial.lean)

**verified.**

- `ShiftedEKG.step` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.step (i : ℕ) : f (i + 1) = x (i + 1) :: f i
```

- `ShiftedEKG.atHead` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.atHead (i : ℕ) : a (i + 2) = x i
```

- `ShiftedEKG.large` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.large (d : ℕ) (hd : Odd d) (N : ℕ) : ∃ m > N, Nat.Prime (m - 16) ∧ d ∣ m
```

- `ShiftedEKG.gcd_gt` · line 41 · verified · axioms `Quot.sound`, `propext`

```lean
ShiftedEKG.gcd_gt {b c d : ℕ} (hb : 0 < b) (hd : 1 < d) (hdb : d ∣ b) (hdc : d ∣ c) : 1 < b.gcd c
```

- `ShiftedEKG.history` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.history (i m : ℕ) : m ∈ f i ↔ m = 18 ∨ ∃ j ≤ i, x j = m
```

- `ShiftedEKG.choice_spec` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.choice_spec (i : ℕ) (hi : 19 ≤ x i) (ho : Odd (x i)) : x (i + 1) ∈ pool i
```

- `ShiftedEKG.invariant` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.invariant (i : ℕ) : 19 ≤ x i ∧ Odd (x i) ∧ Nat.Prime (x i - 16)
```

- `ShiftedEKG.chosen` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.chosen (i : ℕ) : x (i + 1) ∈ pool i
```

- `ShiftedEKG.distinct` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.distinct : Function.Injective x
```

- `ShiftedEKG.escapes` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.escapes (B : ℕ) : ∃ J, ∀ i > J, B < x i
```

- `ShiftedEKG.earlier` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.earlier {m d i : ℕ} (hp : Nat.Prime (m - 16)) (hd : 1 < d) (hdm : d ∣ m) (hdi : d ∣ x i)
  (hlt : m < x (i + 1)) : m = 18 ∨ ∃ j ≤ i, x j = m
```

- `ShiftedEKG.occurs` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.occurs {d m : ℕ} (hd : 1 < d) (hr : Recurs d) (hm : Nat.Prime (m - 16)) (hdm : d ∣ m) (hne : m ≠ 18) :
  ∃ j, x j = m
```

- `ShiftedEKG.recur_of_large` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.recur_of_large {d : ℕ} (h : ∀ (B : ℕ), ∃ i, B < x i ∧ d ∣ x i) : Recurs d
```

- `ShiftedEKG.transfer` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.transfer {d e : ℕ} (hd : 1 < d) (ho : Odd d) (hr : Recurs d) (he : Odd e) : Recurs e
```

- `ShiftedEKG.covers_of_recurrence` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.covers_of_recurrence {d : ℕ} (hd : 1 < d) (ho : Odd d) (hr : Recurs d) : Covers
```

- `ShiftedEKG.index` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.index {n : ℕ} (hn : 1 ≤ n) : n = 1 ∧ a n = 18 ∨ ∃ i, n = i + 2 ∧ a n = x i
```

- `ShiftedEKG.three_iff` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.three_iff : Recurs 3 ↔ Covers
```

- `ShiftedEKG.prime_values` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.prime_values (n : ℕ) (hn : 1 ≤ n) : Nat.Prime (a n - 16)
```

- `ShiftedEKG.inj_values` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.inj_values : Set.InjOn (fun n => a n - 16) (Set.Ici 1)
```

- `ShiftedEKG.odd_divisor` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.odd_divisor {i d : ℕ} (hd : d ∣ x i) : Odd d
```

- `ShiftedEKG.bounded` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded {d : ℕ} (hn : ¬Covers) (hd : 1 < d) : ∃ B, ∀ (i : ℕ), d ∣ x i → x i ≤ B
```

- `ShiftedEKG.bounded_small` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded_small (hn : ¬Covers) (B : ℕ) : ∃ C, ∀ (i d : ℕ), 1 < d → d ≤ B → d ∣ x i → x i ≤ C
```

- `ShiftedEKG.cross_factor` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.cross_factor (hn : ¬Covers) {X : ℕ} (hX : 19 ≤ X) :
  ∃ i q r,
    Nat.Prime q ∧ q ≤ X ∧ q ∣ x i ∧ Nat.Prime r ∧ X < r ∧ q * r ∣ x (i + 1) ∧ ∀ (s : ℕ), Nat.Prime s → s ∣ x i → s ≤ X
```

- `ShiftedEKG.smooth_bound` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.smooth_bound (hn : ¬Covers) (B : ℕ) : ∃ T, ∀ (i d : ℕ), T < x (i + 1) → 1 < d → d ∣ x i → B < d
```

- `ShiftedEKG.small_multipliers` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_multipliers (hn : ¬Covers) (B : ℕ) :
  ∃ T, ∀ (i q k : ℕ), T < x (i + 1) → 1 < q → q ∣ x i → q * k < x (i + 1) → Nat.Prime (q * k - 16) → Rough B k
```

- `ShiftedEKG.gaps` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gaps (hn : ¬Covers) (B : ℕ) :
  ∃ T, ∀ X > T, ∃ q, Nat.Prime q ∧ B < q ∧ q ≤ X ∧ ∀ k ≤ X, Nat.Prime (q * k - 16) → Rough B k
```

- `ShiftedEKG.sufficient` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.sufficient (B : ℕ)
  (h : ∀ (T : ℕ), ∃ X > T, ∀ (q : ℕ), Nat.Prime q → B < q → q ≤ X → ∃ k ≤ X, Nat.Prime (q * k - 16) ∧ ¬Rough B k) :
  Covers
```

- `ShiftedEKG.control` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.control (i : ℕ) : Nat.Prime (ctrl i) ∧ ctrl i ∣ x i ∧ ctrl i ∣ x (i + 1)
```

- `ShiftedEKG.last_exists` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_exists (hn : ¬Covers) (i : ℕ) : ∃ j ≥ i, ctrl j = ctrl i ∧ ∀ k > j, ctrl k ≠ ctrl j
```

- `ShiftedEKG.last_spec` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_spec (hn : ¬Covers) (i : ℕ) :
  i ≤ lastIdx hn i ∧ ctrl (lastIdx hn i) = ctrl i ∧ ∀ k > lastIdx hn i, ctrl k ≠ ctrl (lastIdx hn i)
```

- `ShiftedEKG.path_indices` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.path_indices (hn : ¬Covers) (N : ℕ) :
  ∃ I,
    StrictMono I ∧ (∀ (j : ℕ), N < I j) ∧ Function.Injective (ctrl ∘ I) ∧ ∀ (j : ℕ), ctrl (I (j + 1)) = ctrl (I j + 1)
```

- `ShiftedEKG.clear_late` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.clear_late (hn : ¬Covers) (B : ℕ) :
  ∃ N, ∀ i > N, Rough B (x (i + 1)) ∧ ∀ (d : ℕ), 1 < d → d ∣ x i → Clear B d (x (i + 1))
```

- `ShiftedEKG.ray` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.ray (hn : ¬Covers) (B : ℕ) : ∃ c, Function.Injective c ∧ ∀ (j : ℕ), Move B (c j) (c (j + 1))
```

- `ShiftedEKG.finite_moves` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.finite_moves {B : ℕ} (hB : 3 ≤ B) (p : ℕ) : {q | Move B p q}.Finite
```

- `ShiftedEKG.clear_mono` · line 424 · verified · axioms `propext`

```lean
ShiftedEKG.clear_mono {A B d M N : ℕ} (h : Clear B d M) (hab : A ≤ B) (hnm : N ≤ M) : Clear A d N
```

- `ShiftedEKG.last_crossing` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_crossing (hn : ¬Covers) (B : ℕ) : ∃ T, ∀ X ≥ T, ∃ p q, p ≤ X ∧ X < q ∧ Move B p q ∧ Clear B q (q * X)
```

- `ShiftedEKG.extra_factor` · line 462 · verified · axioms `propext`

```lean
ShiftedEKG.extra_factor {p q m d : ℕ} (hpq : p ≤ q) (hd : 1 ≤ d) (hm : p * q * d ≤ m) : d ^ 12 ≤ q ^ 5 ∨ p ^ 12 ≤ m ^ 5
```

- `ShiftedEKG.gap_alternative` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gap_alternative (hn : ¬Covers) (B : ℕ) : LongGap B ∨ PairGap B
```

- `ShiftedEKG.missing_successor` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.missing_successor {p i : ℕ} (hp : Nat.Prime p) (hn : ¬Hits p) (hg : 1 < (p + 16).gcd (x i)) :
  x (i + 1) - 16 ∈ smaller p
```

- `ShiftedEKG.hit_by_count` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_by_count {X p : ℕ} (hX : 19 ≤ X) (hp : Nat.Prime p)
  (hc : ∀ q ≤ X, Nat.Prime q → 2 < q → (smaller p).card < (connectors p q X).card) : Hits p
```

- `ShiftedEKG.semiprime_forces` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.semiprime_forces {p t i : ℕ} (hp : Nat.Prime p) (hm : Nat.Prime (p + 16)) (ht : Nat.Prime t)
  (he : x i = (p + 16) * t) : Hits p
```

- `ShiftedEKG.tested_step` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_step {L : List ℕ} {i b : ℕ} (he : f i = L) (h : testStep L b) : f (i + 1) = b :: L
```

- `ShiftedEKG.tested_run` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_run {L : List ℕ} {i : ℕ} (he : f i = L) (R : List ℕ) (h : follows L R = true) :
  f (i + R.length) = R.reverse ++ L
```

- `ShiftedEKG.first_eleven` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.first_eleven : f 9 = [69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_seven` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_seven : Hits 7
```

- `ShiftedEKG.through_eighty_seven` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.through_eighty_seven : f 13 = [87, 75, 207, 23, 69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_thirteen` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_thirteen : Hits 13
```

- `ShiftedEKG.hit_of_mem` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_of_mem {p i : ℕ} (h : p + 16 ∈ f i) : Hits p
```

- `ShiftedEKG.small_targets` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_targets (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 30) : Hits p
```

### [`crt.lean`](lean/crt.lean)

**verified.**

- `composite_class` · line 2 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
composite_class (K : ℕ) :
  ∃ a d T, 0 < d ∧ a.Coprime d ∧ ∀ n > T, n ≡ a [MOD d] → ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (n * k - 16)
```

- `no_fixed_list` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
no_fixed_list (K N : ℕ) : ∃ q > N, Nat.Prime q ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (q * k - 16)
```

### [`query.lean`](lean/unverified/query.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.chineseRemainder_modEq_left`

No named theorems or lemmas found.

### [`report.lean`](lean/report.lean)

**verified.**

- `ShiftedEKG.step` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.step (i : ℕ) : f (i + 1) = ShiftedEKG.x (i + 1) :: f i
```

- `ShiftedEKG.atHead` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.atHead (i : ℕ) : a (i + 2) = ShiftedEKG.x i
```

- `ShiftedEKG.large` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.large (d : ℕ) (hd : Odd d) (N : ℕ) : ∃ m > N, Nat.Prime (m - 16) ∧ d ∣ m
```

- `ShiftedEKG.gcd_gt` · line 30 · verified · axioms `Quot.sound`, `propext`

```lean
ShiftedEKG.gcd_gt {b c d : ℕ} (hb : 0 < b) (hd : 1 < d) (hdb : d ∣ b) (hdc : d ∣ c) : 1 < b.gcd c
```

- `ShiftedEKG.history` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.history (i m : ℕ) : m ∈ f i ↔ m = 18 ∨ ∃ j ≤ i, ShiftedEKG.x j = m
```

- `ShiftedEKG.choice_spec` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.choice_spec (i : ℕ) (hi : 19 ≤ ShiftedEKG.x i) (ho : Odd (ShiftedEKG.x i)) :
  ShiftedEKG.x (i + 1) ∈ ShiftedEKG.pool i
```

- `ShiftedEKG.invariant` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.invariant (i : ℕ) : 19 ≤ ShiftedEKG.x i ∧ Odd (ShiftedEKG.x i) ∧ Nat.Prime (ShiftedEKG.x i - 16)
```

- `ShiftedEKG.chosen` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.chosen (i : ℕ) : ShiftedEKG.x (i + 1) ∈ ShiftedEKG.pool i
```

- `ShiftedEKG.distinct` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.distinct : Function.Injective ShiftedEKG.x
```

- `ShiftedEKG.escapes` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.escapes (B : ℕ) : ∃ J, ∀ i > J, B < ShiftedEKG.x i
```

- `ShiftedEKG.earlier` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.earlier {m d i : ℕ} (hp : Nat.Prime (m - 16)) (hd : 1 < d) (hdm : d ∣ m) (hdi : d ∣ ShiftedEKG.x i)
  (hlt : m < ShiftedEKG.x (i + 1)) : m = 18 ∨ ∃ j ≤ i, ShiftedEKG.x j = m
```

- `ShiftedEKG.occurs` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.occurs {d m : ℕ} (hd : 1 < d) (hr : ShiftedEKG.Recurs d) (hm : Nat.Prime (m - 16)) (hdm : d ∣ m)
  (hne : m ≠ 18) : ∃ j, ShiftedEKG.x j = m
```

- `ShiftedEKG.recur_of_large` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.recur_of_large {d : ℕ} (h : ∀ (B : ℕ), ∃ i, B < ShiftedEKG.x i ∧ d ∣ ShiftedEKG.x i) : ShiftedEKG.Recurs d
```

- `ShiftedEKG.transfer` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.transfer {d e : ℕ} (hd : 1 < d) (ho : Odd d) (hr : ShiftedEKG.Recurs d) (he : Odd e) : ShiftedEKG.Recurs e
```

- `ShiftedEKG.covers_of_recurrence` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.covers_of_recurrence {d : ℕ} (hd : 1 < d) (ho : Odd d) (hr : ShiftedEKG.Recurs d) : ShiftedEKG.Covers
```

- `ShiftedEKG.index` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.index {n : ℕ} (hn : 1 ≤ n) : n = 1 ∧ a n = 18 ∨ ∃ i, n = i + 2 ∧ a n = ShiftedEKG.x i
```

- `ShiftedEKG.three_iff` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.three_iff : ShiftedEKG.Recurs 3 ↔ ShiftedEKG.Covers
```

- `ShiftedEKG.prime_values` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.prime_values (n : ℕ) (hn : 1 ≤ n) : Nat.Prime (a n - 16)
```

- `ShiftedEKG.inj_values` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.inj_values : Set.InjOn (fun n => a n - 16) (Set.Ici 1)
```

- `ShiftedEKG.odd_divisor` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.odd_divisor {i d : ℕ} (hd : d ∣ ShiftedEKG.x i) : Odd d
```

- `ShiftedEKG.bounded` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded {d : ℕ} (hn : ¬ShiftedEKG.Covers) (hd : 1 < d) :
  ∃ B, ∀ (i : ℕ), d ∣ ShiftedEKG.x i → ShiftedEKG.x i ≤ B
```

- `ShiftedEKG.bounded_small` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded_small (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ C, ∀ (i d : ℕ), 1 < d → d ≤ B → d ∣ ShiftedEKG.x i → ShiftedEKG.x i ≤ C
```

- `ShiftedEKG.cross_factor` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.cross_factor (hn : ¬ShiftedEKG.Covers) {X : ℕ} (hX : 19 ≤ X) :
  ∃ i q r,
    Nat.Prime q ∧
      q ≤ X ∧
        q ∣ ShiftedEKG.x i ∧
          Nat.Prime r ∧ X < r ∧ q * r ∣ ShiftedEKG.x (i + 1) ∧ ∀ (s : ℕ), Nat.Prime s → s ∣ ShiftedEKG.x i → s ≤ X
```

- `ShiftedEKG.smooth_bound` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.smooth_bound (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ (i d : ℕ), T < ShiftedEKG.x (i + 1) → 1 < d → d ∣ ShiftedEKG.x i → B < d
```

- `ShiftedEKG.small_multipliers` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_multipliers (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T,
    ∀ (i q k : ℕ),
      T < ShiftedEKG.x (i + 1) →
        1 < q → q ∣ ShiftedEKG.x i → q * k < ShiftedEKG.x (i + 1) → Nat.Prime (q * k - 16) → ShiftedEKG.Rough B k
```

- `ShiftedEKG.gaps` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gaps (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ X > T, ∃ q, Nat.Prime q ∧ B < q ∧ q ≤ X ∧ ∀ k ≤ X, Nat.Prime (q * k - 16) → ShiftedEKG.Rough B k
```

- `ShiftedEKG.sufficient` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.sufficient (B : ℕ)
  (h :
    ∀ (T : ℕ),
      ∃ X > T, ∀ (q : ℕ), Nat.Prime q → B < q → q ≤ X → ∃ k ≤ X, Nat.Prime (q * k - 16) ∧ ¬ShiftedEKG.Rough B k) :
  ShiftedEKG.Covers
```

- `ShiftedEKG.control` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.control (i : ℕ) :
  Nat.Prime (ShiftedEKG.ctrl i) ∧ ShiftedEKG.ctrl i ∣ ShiftedEKG.x i ∧ ShiftedEKG.ctrl i ∣ ShiftedEKG.x (i + 1)
```

- `ShiftedEKG.last_exists` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_exists (hn : ¬ShiftedEKG.Covers) (i : ℕ) :
  ∃ j ≥ i, ShiftedEKG.ctrl j = ShiftedEKG.ctrl i ∧ ∀ k > j, ShiftedEKG.ctrl k ≠ ShiftedEKG.ctrl j
```

- `ShiftedEKG.last_spec` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_spec (hn : ¬ShiftedEKG.Covers) (i : ℕ) :
  i ≤ ShiftedEKG.lastIdx hn i ∧
    ShiftedEKG.ctrl (ShiftedEKG.lastIdx hn i) = ShiftedEKG.ctrl i ∧
      ∀ k > ShiftedEKG.lastIdx hn i, ShiftedEKG.ctrl k ≠ ShiftedEKG.ctrl (ShiftedEKG.lastIdx hn i)
```

- `ShiftedEKG.path_indices` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.path_indices (hn : ¬ShiftedEKG.Covers) (N : ℕ) :
  ∃ I,
    StrictMono I ∧
      (∀ (j : ℕ), N < I j) ∧
        Function.Injective (ShiftedEKG.ctrl ∘ I) ∧ ∀ (j : ℕ), ShiftedEKG.ctrl (I (j + 1)) = ShiftedEKG.ctrl (I j + 1)
```

- `ShiftedEKG.clear_late` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.clear_late (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ N,
    ∀ i > N,
      ShiftedEKG.Rough B (ShiftedEKG.x (i + 1)) ∧
        ∀ (d : ℕ), 1 < d → d ∣ ShiftedEKG.x i → ShiftedEKG.Clear B d (ShiftedEKG.x (i + 1))
```

- `ShiftedEKG.ray` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.ray (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move B (c j) (c (j + 1))
```

- `ShiftedEKG.finite_moves` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.finite_moves {B : ℕ} (hB : 3 ≤ B) (p : ℕ) : {q | ShiftedEKG.Move B p q}.Finite
```

- `ShiftedEKG.clear_mono` · line 404 · verified · axioms `propext`

```lean
ShiftedEKG.clear_mono {A B d M N : ℕ} (h : ShiftedEKG.Clear B d M) (hab : A ≤ B) (hnm : N ≤ M) : ShiftedEKG.Clear A d N
```

- `ShiftedEKG.last_crossing` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_crossing (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ X ≥ T, ∃ p q, p ≤ X ∧ X < q ∧ ShiftedEKG.Move B p q ∧ ShiftedEKG.Clear B q (q * X)
```

- `ShiftedEKG.extra_factor` · line 441 · verified · axioms `propext`

```lean
ShiftedEKG.extra_factor {p q m d : ℕ} (hpq : p ≤ q) (hd : 1 ≤ d) (hm : p * q * d ≤ m) : d ^ 12 ≤ q ^ 5 ∨ p ^ 12 ≤ m ^ 5
```

- `ShiftedEKG.gap_alternative` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gap_alternative (hn : ¬ShiftedEKG.Covers) (B : ℕ) : ShiftedEKG.LongGap B ∨ ShiftedEKG.PairGap B
```

- `ShiftedEKG.missing_successor` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.missing_successor {p i : ℕ} (hp : Nat.Prime p) (hn : ¬ShiftedEKG.Hits p)
  (hg : 1 < (p + 16).gcd (ShiftedEKG.x i)) : ShiftedEKG.x (i + 1) - 16 ∈ ShiftedEKG.smaller p
```

- `ShiftedEKG.hit_by_count` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_by_count {X p : ℕ} (hX : 19 ≤ X) (hp : Nat.Prime p)
  (hc : ∀ q ≤ X, Nat.Prime q → 2 < q → (ShiftedEKG.smaller p).card < (ShiftedEKG.connectors p q X).card) :
  ShiftedEKG.Hits p
```

- `ShiftedEKG.semiprime_forces` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.semiprime_forces {p t i : ℕ} (hp : Nat.Prime p) (hm : Nat.Prime (p + 16)) (ht : Nat.Prime t)
  (he : ShiftedEKG.x i = (p + 16) * t) : ShiftedEKG.Hits p
```

- `ShiftedEKG.tested_step` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_step {L : List ℕ} {i b : ℕ} (he : f i = L) (h : ShiftedEKG.testStep L b) : f (i + 1) = b :: L
```

- `ShiftedEKG.tested_run` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_run {L : List ℕ} {i : ℕ} (he : f i = L) (R : List ℕ) (h : ShiftedEKG.follows L R = true) :
  f (i + R.length) = R.reverse ++ L
```

- `ShiftedEKG.first_eleven` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.first_eleven : f 9 = [69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_seven` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_seven : ShiftedEKG.Hits 7
```

- `ShiftedEKG.through_eighty_seven` · line 640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.through_eighty_seven : f 13 = [87, 75, 207, 23, 69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_thirteen` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_thirteen : ShiftedEKG.Hits 13
```

- `ShiftedEKG.hit_of_mem` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_of_mem {p i : ℕ} (h : p + 16 ∈ f i) : ShiftedEKG.Hits p
```

- `ShiftedEKG.small_targets` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_targets (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 30) : ShiftedEKG.Hits p
```

- `ShiftedEKG.hit_five` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_five : ShiftedEKG.Hits 5
```

- `ShiftedEKG.hit_eleven` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_eleven : ShiftedEKG.Hits 11
```

- `ShiftedEKG.composite_class` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.composite_class (K : ℕ) :
  ∃ a d T, 0 < d ∧ a.Coprime d ∧ ∀ n > T, n ≡ a [MOD d] → ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (n * k - 16)
```

- `ShiftedEKG.no_fixed_list` · line 713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.no_fixed_list (K N : ℕ) : ∃ q > N, Nat.Prime q ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (q * k - 16)
```

- `ShiftedEKG.via_recurrence` · line 718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_recurrence (h : ShiftedEKG.Recurs 3) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

- `ShiftedEKG.via_paths` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_paths (B : ℕ) (h : ¬∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move B (c j) (c (j + 1))) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

- `ShiftedEKG.via_gaps` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_gaps (B : ℕ) (hl : ¬ShiftedEKG.LongGap B) (hp : ¬ShiftedEKG.PairGap B) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

- `ShiftedEKG.via_counts` · line 736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_counts
  (hc :
    ∀ (p : ℕ),
      Nat.Prime p →
        30 < p →
          ∃ X ≥ 19, ∀ q ≤ X, Nat.Prime q → 2 < q → (ShiftedEKG.smaller p).card < (ShiftedEKG.connectors p q X).card) :
  (∀ n ≥ 1, Nat.Prime (OMA.S_oeis_a257314.a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧ ∀ (p : ℕ), Nat.Prime p → ∃ n ≥ 1, OMA.S_oeis_a257314.a n = p + 16
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `ShiftedEKG.step` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.step (i : ℕ) : f (i + 1) = ShiftedEKG.x (i + 1) :: f i
```

- `ShiftedEKG.atHead` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.atHead (i : ℕ) : a (i + 2) = ShiftedEKG.x i
```

- `ShiftedEKG.large` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.large (d : ℕ) (hd : Odd d) (N : ℕ) : ∃ m > N, Nat.Prime (m - 16) ∧ d ∣ m
```

- `ShiftedEKG.gcd_gt` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
ShiftedEKG.gcd_gt {b c d : ℕ} (hb : 0 < b) (hd : 1 < d) (hdb : d ∣ b) (hdc : d ∣ c) : 1 < b.gcd c
```

- `ShiftedEKG.history` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.history (i m : ℕ) : m ∈ f i ↔ m = 18 ∨ ∃ j ≤ i, ShiftedEKG.x j = m
```

- `ShiftedEKG.choice_spec` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.choice_spec (i : ℕ) (hi : 19 ≤ ShiftedEKG.x i) (ho : Odd (ShiftedEKG.x i)) :
  ShiftedEKG.x (i + 1) ∈ ShiftedEKG.pool i
```

- `ShiftedEKG.invariant` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.invariant (i : ℕ) : 19 ≤ ShiftedEKG.x i ∧ Odd (ShiftedEKG.x i) ∧ Nat.Prime (ShiftedEKG.x i - 16)
```

- `ShiftedEKG.chosen` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.chosen (i : ℕ) : ShiftedEKG.x (i + 1) ∈ ShiftedEKG.pool i
```

- `ShiftedEKG.distinct` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.distinct : Function.Injective ShiftedEKG.x
```

- `ShiftedEKG.escapes` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.escapes (B : ℕ) : ∃ J, ∀ i > J, B < ShiftedEKG.x i
```

- `ShiftedEKG.earlier` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.earlier {m d i : ℕ} (hp : Nat.Prime (m - 16)) (hd : 1 < d) (hdm : d ∣ m) (hdi : d ∣ ShiftedEKG.x i)
  (hlt : m < ShiftedEKG.x (i + 1)) : m = 18 ∨ ∃ j ≤ i, ShiftedEKG.x j = m
```

- `ShiftedEKG.occurs` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.occurs {d m : ℕ} (hd : 1 < d) (hr : ShiftedEKG.Recurs d) (hm : Nat.Prime (m - 16)) (hdm : d ∣ m)
  (hne : m ≠ 18) : ∃ j, ShiftedEKG.x j = m
```

- `ShiftedEKG.recur_of_large` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.recur_of_large {d : ℕ} (h : ∀ (B : ℕ), ∃ i, B < ShiftedEKG.x i ∧ d ∣ ShiftedEKG.x i) : ShiftedEKG.Recurs d
```

- `ShiftedEKG.transfer` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.transfer {d e : ℕ} (hd : 1 < d) (ho : Odd d) (hr : ShiftedEKG.Recurs d) (he : Odd e) : ShiftedEKG.Recurs e
```

- `ShiftedEKG.covers_of_recurrence` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.covers_of_recurrence {d : ℕ} (hd : 1 < d) (ho : Odd d) (hr : ShiftedEKG.Recurs d) : ShiftedEKG.Covers
```

- `ShiftedEKG.index` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.index {n : ℕ} (hn : 1 ≤ n) : n = 1 ∧ a n = 18 ∨ ∃ i, n = i + 2 ∧ a n = ShiftedEKG.x i
```

- `ShiftedEKG.three_iff` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.three_iff : ShiftedEKG.Recurs 3 ↔ ShiftedEKG.Covers
```

- `ShiftedEKG.prime_values` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.prime_values (n : ℕ) (hn : 1 ≤ n) : Nat.Prime (a n - 16)
```

- `ShiftedEKG.inj_values` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.inj_values : Set.InjOn (fun n => a n - 16) (Set.Ici 1)
```

- `ShiftedEKG.odd_divisor` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.odd_divisor {i d : ℕ} (hd : d ∣ ShiftedEKG.x i) : Odd d
```

- `ShiftedEKG.bounded` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded {d : ℕ} (hn : ¬ShiftedEKG.Covers) (hd : 1 < d) :
  ∃ B, ∀ (i : ℕ), d ∣ ShiftedEKG.x i → ShiftedEKG.x i ≤ B
```

- `ShiftedEKG.bounded_small` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.bounded_small (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ C, ∀ (i d : ℕ), 1 < d → d ≤ B → d ∣ ShiftedEKG.x i → ShiftedEKG.x i ≤ C
```

- `ShiftedEKG.cross_factor` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.cross_factor (hn : ¬ShiftedEKG.Covers) {X : ℕ} (hX : 19 ≤ X) :
  ∃ i q r,
    Nat.Prime q ∧
      q ≤ X ∧
        q ∣ ShiftedEKG.x i ∧
          Nat.Prime r ∧ X < r ∧ q * r ∣ ShiftedEKG.x (i + 1) ∧ ∀ (s : ℕ), Nat.Prime s → s ∣ ShiftedEKG.x i → s ≤ X
```

- `ShiftedEKG.smooth_bound` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.smooth_bound (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ (i d : ℕ), T < ShiftedEKG.x (i + 1) → 1 < d → d ∣ ShiftedEKG.x i → B < d
```

- `ShiftedEKG.small_multipliers` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_multipliers (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T,
    ∀ (i q k : ℕ),
      T < ShiftedEKG.x (i + 1) →
        1 < q → q ∣ ShiftedEKG.x i → q * k < ShiftedEKG.x (i + 1) → Nat.Prime (q * k - 16) → ShiftedEKG.Rough B k
```

- `ShiftedEKG.gaps` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gaps (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ X > T, ∃ q, Nat.Prime q ∧ B < q ∧ q ≤ X ∧ ∀ k ≤ X, Nat.Prime (q * k - 16) → ShiftedEKG.Rough B k
```

- `ShiftedEKG.sufficient` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.sufficient (B : ℕ)
  (h :
    ∀ (T : ℕ),
      ∃ X > T, ∀ (q : ℕ), Nat.Prime q → B < q → q ≤ X → ∃ k ≤ X, Nat.Prime (q * k - 16) ∧ ¬ShiftedEKG.Rough B k) :
  ShiftedEKG.Covers
```

- `ShiftedEKG.control` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.control (i : ℕ) :
  Nat.Prime (ShiftedEKG.ctrl i) ∧ ShiftedEKG.ctrl i ∣ ShiftedEKG.x i ∧ ShiftedEKG.ctrl i ∣ ShiftedEKG.x (i + 1)
```

- `ShiftedEKG.last_exists` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_exists (hn : ¬ShiftedEKG.Covers) (i : ℕ) :
  ∃ j ≥ i, ShiftedEKG.ctrl j = ShiftedEKG.ctrl i ∧ ∀ k > j, ShiftedEKG.ctrl k ≠ ShiftedEKG.ctrl j
```

- `ShiftedEKG.last_spec` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_spec (hn : ¬ShiftedEKG.Covers) (i : ℕ) :
  i ≤ ShiftedEKG.lastIdx hn i ∧
    ShiftedEKG.ctrl (ShiftedEKG.lastIdx hn i) = ShiftedEKG.ctrl i ∧
      ∀ k > ShiftedEKG.lastIdx hn i, ShiftedEKG.ctrl k ≠ ShiftedEKG.ctrl (ShiftedEKG.lastIdx hn i)
```

- `ShiftedEKG.path_indices` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.path_indices (hn : ¬ShiftedEKG.Covers) (N : ℕ) :
  ∃ I,
    StrictMono I ∧
      (∀ (j : ℕ), N < I j) ∧
        Function.Injective (ShiftedEKG.ctrl ∘ I) ∧ ∀ (j : ℕ), ShiftedEKG.ctrl (I (j + 1)) = ShiftedEKG.ctrl (I j + 1)
```

- `ShiftedEKG.clear_late` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.clear_late (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ N,
    ∀ i > N,
      ShiftedEKG.Rough B (ShiftedEKG.x (i + 1)) ∧
        ∀ (d : ℕ), 1 < d → d ∣ ShiftedEKG.x i → ShiftedEKG.Clear B d (ShiftedEKG.x (i + 1))
```

- `ShiftedEKG.ray` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.ray (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move B (c j) (c (j + 1))
```

- `ShiftedEKG.finite_moves` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.finite_moves {B : ℕ} (hB : 3 ≤ B) (p : ℕ) : {q | ShiftedEKG.Move B p q}.Finite
```

- `ShiftedEKG.clear_mono` · line 420 · verified · axioms `propext`

```lean
ShiftedEKG.clear_mono {A B d M N : ℕ} (h : ShiftedEKG.Clear B d M) (hab : A ≤ B) (hnm : N ≤ M) : ShiftedEKG.Clear A d N
```

- `ShiftedEKG.last_crossing` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.last_crossing (hn : ¬ShiftedEKG.Covers) (B : ℕ) :
  ∃ T, ∀ X ≥ T, ∃ p q, p ≤ X ∧ X < q ∧ ShiftedEKG.Move B p q ∧ ShiftedEKG.Clear B q (q * X)
```

- `ShiftedEKG.extra_factor` · line 457 · verified · axioms `propext`

```lean
ShiftedEKG.extra_factor {p q m d : ℕ} (hpq : p ≤ q) (hd : 1 ≤ d) (hm : p * q * d ≤ m) : d ^ 12 ≤ q ^ 5 ∨ p ^ 12 ≤ m ^ 5
```

- `ShiftedEKG.gap_alternative` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.gap_alternative (hn : ¬ShiftedEKG.Covers) (B : ℕ) : ShiftedEKG.LongGap B ∨ ShiftedEKG.PairGap B
```

- `ShiftedEKG.missing_successor` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.missing_successor {p i : ℕ} (hp : Nat.Prime p) (hn : ¬ShiftedEKG.Hits p)
  (hg : 1 < (p + 16).gcd (ShiftedEKG.x i)) : ShiftedEKG.x (i + 1) - 16 ∈ ShiftedEKG.smaller p
```

- `ShiftedEKG.hit_by_count` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_by_count {X p : ℕ} (hX : 19 ≤ X) (hp : Nat.Prime p)
  (hc : ∀ q ≤ X, Nat.Prime q → 2 < q → (ShiftedEKG.smaller p).card < (ShiftedEKG.connectors p q X).card) :
  ShiftedEKG.Hits p
```

- `ShiftedEKG.semiprime_forces` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.semiprime_forces {p t i : ℕ} (hp : Nat.Prime p) (hm : Nat.Prime (p + 16)) (ht : Nat.Prime t)
  (he : ShiftedEKG.x i = (p + 16) * t) : ShiftedEKG.Hits p
```

- `ShiftedEKG.tested_step` · line 626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_step {L : List ℕ} {i b : ℕ} (he : f i = L) (h : ShiftedEKG.testStep L b) : f (i + 1) = b :: L
```

- `ShiftedEKG.tested_run` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.tested_run {L : List ℕ} {i : ℕ} (he : f i = L) (R : List ℕ) (h : ShiftedEKG.follows L R = true) :
  f (i + R.length) = R.reverse ++ L
```

- `ShiftedEKG.first_eleven` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.first_eleven : f 9 = [69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_seven` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_seven : ShiftedEKG.Hits 7
```

- `ShiftedEKG.through_eighty_seven` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.through_eighty_seven : f 13 = [87, 75, 207, 23, 69, 63, 35, 45, 39, 33, 27, 21, 57, 19, 18]
```

- `ShiftedEKG.hit_thirteen` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_thirteen : ShiftedEKG.Hits 13
```

- `ShiftedEKG.hit_of_mem` · line 665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_of_mem {p i : ℕ} (h : p + 16 ∈ f i) : ShiftedEKG.Hits p
```

- `ShiftedEKG.small_targets` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.small_targets (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 30) : ShiftedEKG.Hits p
```

- `ShiftedEKG.hit_five` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_five : ShiftedEKG.Hits 5
```

- `ShiftedEKG.hit_eleven` · line 683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.hit_eleven : ShiftedEKG.Hits 11
```

- `ShiftedEKG.composite_class` · line 687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.composite_class (K : ℕ) :
  ∃ a d T, 0 < d ∧ a.Coprime d ∧ ∀ n > T, n ≡ a [MOD d] → ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (n * k - 16)
```

- `ShiftedEKG.no_fixed_list` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.no_fixed_list (K N : ℕ) : ∃ q > N, Nat.Prime q ∧ ∀ (k : ℕ), 1 ≤ k → k ≤ K → ¬Nat.Prime (q * k - 16)
```

- `ShiftedEKG.via_recurrence` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_recurrence (h : ShiftedEKG.Recurs 3) : ShiftedEKG.Target
```

- `ShiftedEKG.via_paths` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_paths (B : ℕ) (h : ¬∃ c, Function.Injective c ∧ ∀ (j : ℕ), ShiftedEKG.Move B (c j) (c (j + 1))) :
  ShiftedEKG.Target
```

- `ShiftedEKG.via_gaps` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_gaps (B : ℕ) (hl : ¬ShiftedEKG.LongGap B) (hp : ¬ShiftedEKG.PairGap B) : ShiftedEKG.Target
```

- `ShiftedEKG.via_counts` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedEKG.via_counts
  (hc :
    ∀ (p : ℕ),
      Nat.Prime p →
        30 < p →
          ∃ X ≥ 19, ∀ q ≤ X, Nat.Prime q → 2 < q → (ShiftedEKG.smaller p).card < (ShiftedEKG.connectors p q X).card) :
  ShiftedEKG.Target
```

## Beaten and unfiled work

- [`oeis-a257314.lean`](unfiled/oeis-a257314.lean) · unfiled · Proof attempt for A257314: a(1) = 18; a(2) = 19; for n > 2, a(n) is the smallest number of the form prime + 16 not already used which shares a factor with a( · `type_of% @OMA.S_oeis_a257314.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
