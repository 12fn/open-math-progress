# oeis-a245626

A245626: a(n)= 1 (respectively, a(n)= 3) if up to 2^n the number of A245622-terms is more (respectively, less) than the number of A245623-t

[Left to Solve](https://lefttosolve.com/p/oeis-a245626) · [OEIS A245626](https://oeis.org/A245626)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:09:57Z
- Time spent · 18 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:10:00Z · released · 18m

**Lean files.** [`bits_test.lean`](lean/bits_test.lean), [`certificate.lean`](lean/certificate.lean), [`digitmask.lean`](lean/digitmask.lean), [`finite.lean`](lean/finite.lean), [`masks.lean`](lean/masks.lean), [`pairs.lean`](lean/pairs.lean), [`small.lean`](lean/small.lean), [`test20.lean`](lean/test20.lean), [`time12.lean`](lean/time12.lean), [`timeprime.lean`](lean/timeprime.lean)

## Lemma index

### [`bits_test.lean`](lean/bits_test.lean)

**verified.**

No named theorems or lemmas found.

### [`certificate.lean`](lean/certificate.lean)

**verified (not standalone, imports `digitmask.lean`, `masks.lean`).**

- `OMA.DecimalRace.primeMask_bit` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.primeMask_bit (N i : ℕ) : (OMA.DecimalRace.primeMask N).testBit i = true ↔ i < N ∧ Nat.Prime i
```

- `OMA.DecimalRace.computed_eq` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.computed_eq (N k s : ℕ) (sign : ℤ) (hN : N ≤ 10 ^ k) (hs : 0 < s) (hm : N / s + 1 < 2 ^ s - 1) :
  OMA.DecimalRace.computed N k s sign = {x ∈ Finset.range N | Nat.Prime x ∧ 0 < sign * OMA.DecimalRace.score x}.card
```

- `OMA.DecimalRace.computed_race` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.computed_race (n k s : ℕ) (hk : 2 ^ n < 10 ^ k) (hs : 0 < s) (hm : (2 ^ n + 1) / s + 1 < 2 ^ s - 1) :
  OMA.DecimalRace.computed (2 ^ n + 1) k s 1 = OMA.S_oeis_a245626.race 1 3 n ∧
    OMA.DecimalRace.computed (2 ^ n + 1) k s (-1) = OMA.S_oeis_a245626.race 3 1 n
```

### [`digitmask.lean`](lean/digitmask.lean)

**verified (not standalone, imports `pairs.lean`).**

- `OMA.DecimalRace.score_concat` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.score_concat (k h l : ℕ) (hl : l < 10 ^ k) :
  OMA.DecimalRace.score (h * 10 ^ k + l) = OMA.DecimalRace.score h + OMA.DecimalRace.score l
```

- `OMA.DecimalRace.blockMask_bit` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalRace.blockMask_bit (b : ℕ) (f : ℕ → ℕ) (d i : ℕ) :
  (OMA.DecimalRace.blockMask b f d).testBit i = true ↔ ∃ j < d, j * b ≤ i ∧ (f j).testBit (i - j * b) = true
```

- `OMA.DecimalRace.digitMask_bit` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.digitMask_bit (sign : ℤ) (k : ℕ) (t : ℤ) (i : ℕ) :
  (OMA.DecimalRace.digitMask sign k t).testBit i = true ↔ i < 10 ^ k ∧ 0 < t + sign * OMA.DecimalRace.score i
```

### [`finite.lean`](lean/finite.lean)

**verified.**

- `OMA.DecimalRace.small_race` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.small_race {n : ℕ} (hl : 4 ≤ n) (hu : n ≤ 10) :
  OMA.S_oeis_a245626.race 3 1 n ≤ OMA.S_oeis_a245626.race 1 3 n
```

### [`masks.lean`](lean/masks.lean)

**verified (not standalone, imports `pairs.lean`).**

- `OMA.DecimalRace.pack_bit` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.pack_bit (s : ℕ) (hs : 0 < s) (A : Finset ℕ) (j : ℕ) :
  (OMA.DecimalRace.pack s A).testBit j = true ↔ ∃ i ∈ A, s * i = j
```

- `OMA.DecimalRace.grid_eq_pack` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.grid_eq_pack (s m : ℕ) (hs : 0 < s) : OMA.DecimalRace.grid s m = OMA.DecimalRace.pack s (Finset.range m)
```

- `OMA.DecimalRace.grid_bit` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.grid_bit (s m j : ℕ) (hs : 0 < s) : (OMA.DecimalRace.grid s m).testBit j = true ↔ s ∣ j ∧ j < s * m
```

- `OMA.DecimalRace.pack_mod` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.pack_mod (s : ℕ) (A : Finset ℕ) (ha : A.card < 2 ^ s - 1) :
  OMA.DecimalRace.pack s A % (2 ^ s - 1) = A.card
```

- `OMA.DecimalRace.laneCount_spec` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.laneCount_spec (x s m r : ℕ) (hs : 0 < s) (hm : m < 2 ^ s - 1) :
  OMA.DecimalRace.laneCount x s m r = {i ∈ Finset.range m | x.testBit (s * i + r) = true}.card
```

- `OMA.DecimalRace.popCount_spec` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.popCount_spec (x s m : ℕ) (hs : 0 < s) (hm : m < 2 ^ s - 1) :
  OMA.DecimalRace.popCount x s m = {i ∈ Finset.range (m * s) | x.testBit i = true}.card
```

- `OMA.DecimalRace.withoutBits_bit` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalRace.withoutBits_bit (a b i : ℕ) :
  (OMA.DecimalRace.withoutBits a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i ≠ true
```

- `OMA.DecimalRace.sieve_bit` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.sieve_bit (N k i : ℕ) :
  (OMA.DecimalRace.sieve N k).testBit i = true ↔ 2 ≤ i ∧ i < N ∧ (Nat.Prime i ∨ k + 1 < i.minFac)
```

### [`pairs.lean`](lean/pairs.lean)

**verified.**

- `OMA.DecimalRace.conclusion_iff` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.conclusion_iff (n : ℕ) :
  (OMA.S_oeis_a245626.a n = 0 ∨ OMA.S_oeis_a245626.a n = 1) ∧
      OMA.S_oeis_a245626.race 3 1 n ≤ OMA.S_oeis_a245626.race 1 3 n ↔
    OMA.S_oeis_a245626.race 3 1 n ≤ OMA.S_oeis_a245626.race 1 3 n
```

- `OMA.DecimalRace.score_append` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.score_append (h d : ℕ) (hd : d < 10) :
  OMA.DecimalRace.score (h * 10 + d) = OMA.DecimalRace.score h + OMA.DecimalRace.value d
```

- `OMA.DecimalRace.flip_one` · line 31 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.DecimalRace.flip_one (t : ℤ) :
  OMA.DecimalRace.pos (t + 1) - OMA.DecimalRace.pos (t - 1) = OMA.DecimalRace.critical t
```

- `OMA.DecimalRace.sum_blocks` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.sum_blocks (f : ℕ → ℤ) (m b : ℕ) :
  ∑ x ∈ Finset.range (m * b), f x = ∑ h ∈ Finset.range m, ∑ d ∈ Finset.range b, f (h * b + d)
```

- `OMA.DecimalRace.flip_block` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.flip_block (W : ℕ → ℤ) (t : ℤ) (h : ℕ) :
  ∑ d ∈ Finset.range 10,
      W (h * 10 + d) *
        (OMA.DecimalRace.pos (t + OMA.DecimalRace.value d) - OMA.DecimalRace.pos (t - OMA.DecimalRace.value d)) =
    OMA.DecimalRace.critical t * (W (h * 10 + 1) - W (h * 10 + 3))
```

- `OMA.DecimalRace.excess_succ` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.excess_succ (k : ℕ) (W : ℕ → ℤ) (t : ℤ) :
  OMA.DecimalRace.excess (k + 1) W t =
    ∑ h ∈ Finset.range (10 ^ k),
        OMA.DecimalRace.critical (t + OMA.DecimalRace.score h) * (W (h * 10 + 1) - W (h * 10 + 3)) +
      ∑ d ∈ Finset.range 10, OMA.DecimalRace.excess k (fun h => W (h * 10 + d)) (t - OMA.DecimalRace.value d)
```

- `OMA.DecimalRace.place_units` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.place_units (hi : ℕ) (W : ℕ → ℤ) (t : ℤ) :
  OMA.DecimalRace.place hi 0 W t =
    ∑ h ∈ Finset.range (10 ^ hi),
      OMA.DecimalRace.critical (t + OMA.DecimalRace.score h) * (W (h * 10 + 1) - W (h * 10 + 3))
```

- `OMA.DecimalRace.place_lift` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.place_lift (hi lo : ℕ) (W : ℕ → ℤ) (t : ℤ) :
  OMA.DecimalRace.place hi (lo + 1) W t =
    ∑ d ∈ Finset.range 10, OMA.DecimalRace.place hi lo (fun x => W (x * 10 + d)) (t - OMA.DecimalRace.value d)
```

- `OMA.DecimalRace.excess_eq_sum_places` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.excess_eq_sum_places (k : ℕ) (W : ℕ → ℤ) (t : ℤ) :
  OMA.DecimalRace.excess k W t = ∑ j ∈ Finset.range k, OMA.DecimalRace.place (k - 1 - j) j W t
```

- `OMA.DecimalRace.excess_nonneg_of_antitone` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.excess_nonneg_of_antitone (k : ℕ) {W : ℕ → ℤ} (hw : Antitone W) (t : ℤ) :
  0 ≤ OMA.DecimalRace.excess k W t
```

- `OMA.DecimalRace.race_as_excess` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.race_as_excess (n k : ℕ) (hk : 2 ^ n < 10 ^ k) :
  ↑(OMA.S_oeis_a245626.race 1 3 n) - ↑(OMA.S_oeis_a245626.race 3 1 n) =
    OMA.DecimalRace.excess k (OMA.DecimalRace.primeWeight (2 ^ n + 1)) 0
```

- `OMA.DecimalRace.race_iff_places` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.race_iff_places (n k : ℕ) (hk : 2 ^ n < 10 ^ k) :
  (OMA.S_oeis_a245626.a n = 0 ∨ OMA.S_oeis_a245626.a n = 1) ∧
      OMA.S_oeis_a245626.race 3 1 n ≤ OMA.S_oeis_a245626.race 1 3 n ↔
    0 ≤ ∑ j ∈ Finset.range k, OMA.DecimalRace.place (k - 1 - j) j (OMA.DecimalRace.primeWeight (2 ^ n + 1)) 0
```

### [`small.lean`](lean/small.lean)

**verified (not standalone, imports `certificate.lean`).**

- `OMA.DecimalRace.counts_4` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_4 : OMA.S_oeis_a245626.race 1 3 4 = 1 ∧ OMA.S_oeis_a245626.race 3 1 4 = 1
```

- `OMA.DecimalRace.counts_5` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_5 : OMA.S_oeis_a245626.race 1 3 5 = 3 ∧ OMA.S_oeis_a245626.race 3 1 5 = 2
```

- `OMA.DecimalRace.counts_6` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_6 : OMA.S_oeis_a245626.race 1 3 6 = 5 ∧ OMA.S_oeis_a245626.race 3 1 6 = 5
```

- `OMA.DecimalRace.counts_7` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_7 : OMA.S_oeis_a245626.race 1 3 7 = 11 ∧ OMA.S_oeis_a245626.race 3 1 7 = 7
```

- `OMA.DecimalRace.counts_8` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_8 : OMA.S_oeis_a245626.race 1 3 8 = 24 ∧ OMA.S_oeis_a245626.race 3 1 8 = 10
```

- `OMA.DecimalRace.counts_9` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_9 : OMA.S_oeis_a245626.race 1 3 9 = 32 ∧ OMA.S_oeis_a245626.race 3 1 9 = 32
```

- `OMA.DecimalRace.counts_10` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_10 : OMA.S_oeis_a245626.race 1 3 10 = 57 ∧ OMA.S_oeis_a245626.race 3 1 10 = 51
```

- `OMA.DecimalRace.counts_11` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_11 : OMA.S_oeis_a245626.race 1 3 11 = 155 ∧ OMA.S_oeis_a245626.race 3 1 11 = 59
```

- `OMA.DecimalRace.counts_12` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_12 : OMA.S_oeis_a245626.race 1 3 12 = 198 ∧ OMA.S_oeis_a245626.race 3 1 12 = 185
```

- `OMA.DecimalRace.counts_13` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_13 : OMA.S_oeis_a245626.race 1 3 13 = 347 ∧ OMA.S_oeis_a245626.race 3 1 13 = 327
```

- `OMA.DecimalRace.counts_14` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_14 : OMA.S_oeis_a245626.race 1 3 14 = 853 ∧ OMA.S_oeis_a245626.race 3 1 14 = 443
```

- `OMA.DecimalRace.counts_15` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_15 : OMA.S_oeis_a245626.race 1 3 15 = 1466 ∧ OMA.S_oeis_a245626.race 3 1 15 = 929
```

- `OMA.DecimalRace.counts_16` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_16 : OMA.S_oeis_a245626.race 1 3 16 = 2243 ∧ OMA.S_oeis_a245626.race 3 1 16 = 2161
```

- `OMA.DecimalRace.counts_17` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_17 : OMA.S_oeis_a245626.race 1 3 17 = 5159 ∧ OMA.S_oeis_a245626.race 3 1 17 = 3234
```

- `OMA.DecimalRace.counts_18` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_18 : OMA.S_oeis_a245626.race 1 3 18 = 10543 ∧ OMA.S_oeis_a245626.race 3 1 18 = 5443
```

- `OMA.DecimalRace.counts_19` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_19 : OMA.S_oeis_a245626.race 1 3 19 = 15507 ∧ OMA.S_oeis_a245626.race 3 1 19 = 14570
```

- `OMA.DecimalRace.counts_20` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_20 : OMA.S_oeis_a245626.race 1 3 20 = 29073 ∧ OMA.S_oeis_a245626.race 3 1 20 = 26527
```

- `OMA.DecimalRace.counts_21` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_21 : OMA.S_oeis_a245626.race 1 3 21 = 75762 ∧ OMA.S_oeis_a245626.race 3 1 21 = 35552
```

- `OMA.DecimalRace.counts_22` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.counts_22 : OMA.S_oeis_a245626.race 1 3 22 = 109453 ∧ OMA.S_oeis_a245626.race 3 1 22 = 102812
```

- `OMA.DecimalRace.initial_range` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.initial_range (n : ℕ) (hl : 4 ≤ n) (hu : n ≤ 22) :
  (OMA.S_oeis_a245626.a n = 0 ∨ OMA.S_oeis_a245626.a n = 1) ∧
    OMA.S_oeis_a245626.race 3 1 n ≤ OMA.S_oeis_a245626.race 1 3 n
```

### [`test20.lean`](lean/test20.lean)

**verified (not standalone, imports `certificate.lean`).**

- `OMA.DecimalRace.computed_at_twenty` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.DecimalRace.computed_at_twenty :
  OMA.DecimalRace.computed (2 ^ 20 + 1) 7 20 1 = 29073 ∧ OMA.DecimalRace.computed (2 ^ 20 + 1) 7 20 (-1) = 26527
```

### [`time12.lean`](lean/time12.lean)

**verified (not standalone, imports `certificate.lean`).**

No named theorems or lemmas found.

### [`timeprime.lean`](lean/timeprime.lean)

**verified (not standalone, imports `certificate.lean`).**

No named theorems or lemmas found.

## Beaten and unfiled work

- [`oeis-a245626.lean`](unfiled/oeis-a245626.lean) · unfiled · Proof attempt for A245626: a(n)= 1 (respectively, a(n)= 3) if up to 2^n the number of A245622-terms is more (respectively, less) than the number of A245623-t · `type_of% @OMA.S_oeis_a245626.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
