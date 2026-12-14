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

**Lean files.** [`bits_test.lean`](lean/unverified/bits_test.lean), [`certificate.lean`](lean/unverified/certificate.lean), [`digitmask.lean`](lean/unverified/digitmask.lean), [`finite.lean`](lean/unverified/finite.lean), [`masks.lean`](lean/unverified/masks.lean), [`pairs.lean`](lean/unverified/pairs.lean), [`small.lean`](lean/unverified/small.lean), [`test20.lean`](lean/unverified/test20.lean), [`time12.lean`](lean/unverified/time12.lean), [`timeprime.lean`](lean/unverified/timeprime.lean)

## Lemma index

### [`bits_test.lean`](lean/unverified/bits_test.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`certificate.lean`](lean/unverified/certificate.lean)

**unverified (not standalone, imports `digitmask.lean`, `masks.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'masks'

- `primeMask_bit` · line 9 · unverified · axioms unavailable

```lean
theorem primeMask_bit (N i : ℕ) : (primeMask N).testBit i = true ↔ i < N ∧ i.Prime
```

- `computed_eq` · line 24 · unverified · axioms unavailable

```lean
theorem computed_eq (N k s : ℕ) (sign : ℤ) (hN : N ≤ 10^k)
    (hs : 0 < s) (hm : N/s+1 < 2^s-1) :
    computed N k s sign = ((range N).filter fun x => x.Prime ∧ 0 < sign * score x).card
```

- `computed_race` · line 40 · unverified · axioms unavailable

```lean
theorem computed_race (n k s : ℕ) (hk : 2^n < 10^k)
    (hs : 0 < s) (hm : (2^n+1)/s+1 < 2^s-1) :
    (computed (2^n+1) k s 1 = race 1 3 n) ∧
    (computed (2^n+1) k s (-1) = race 3 1 n)
```

### [`digitmask.lean`](lean/unverified/digitmask.lean)

**unverified (not standalone, imports `pairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'pairs'

- `score_concat` · line 6 · unverified · axioms unavailable

```lean
theorem score_concat (k h l : ℕ) (hl : l < 10^k) :
    score (h*10^k+l) = score h + score l
```

- `blockMask_bit` · line 25 · unverified · axioms unavailable

```lean
theorem blockMask_bit (b : ℕ) (f : ℕ → ℕ) (d i : ℕ) :
    (blockMask b f d).testBit i = true ↔ ∃ j < d, j*b ≤ i ∧ (f j).testBit (i-j*b) = true
```

- `digitMask_bit` · line 49 · unverified · axioms unavailable

```lean
theorem digitMask_bit (sign : ℤ) (k : ℕ) (t : ℤ) (i : ℕ) :
    (digitMask sign k t).testBit i = true ↔ i < 10^k ∧ 0 < t+sign*score i
```

### [`finite.lean`](lean/unverified/finite.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `small_race` · line 7 · unverified · axioms unavailable

```lean
theorem small_race {n : ℕ} (hl : 4 ≤ n) (hu : n ≤ 10) : race 3 1 n ≤ race 1 3 n
```

### [`masks.lean`](lean/unverified/masks.lean)

**unverified (not standalone, imports `pairs.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'pairs'

- `pack_bit` · line 9 · unverified · axioms unavailable

```lean
theorem pack_bit (s : ℕ) (hs : 0 < s) (A : Finset ℕ) (j : ℕ) :
    (pack s A).testBit j = true ↔ ∃ i ∈ A, s*i = j
```

- `grid_eq_pack` · line 19 · unverified · axioms unavailable

```lean
theorem grid_eq_pack (s m : ℕ) (hs : 0 < s) : grid s m = pack s (range m)
```

- `grid_bit` · line 24 · unverified · axioms unavailable

```lean
theorem grid_bit (s m j : ℕ) (hs : 0 < s) :
    (grid s m).testBit j = true ↔ s ∣ j ∧ j < s*m
```

- `pack_mod` · line 33 · unverified · axioms unavailable

```lean
theorem pack_mod (s : ℕ) (A : Finset ℕ) (ha : A.card < 2^s-1) :
    pack s A % (2^s-1) = A.card
```

- `laneCount_spec` · line 47 · unverified · axioms unavailable

```lean
theorem laneCount_spec (x s m r : ℕ) (hs : 0 < s) (hm : m < 2^s-1) :
    laneCount x s m r = ((range m).filter (fun i => x.testBit (s*i+r))).card
```

- `popCount_spec` · line 67 · unverified · axioms unavailable

```lean
theorem popCount_spec (x s m : ℕ) (hs : 0 < s) (hm : m < 2^s-1) :
    popCount x s m = ((range (m*s)).filter (fun i => x.testBit i)).card
```

- `withoutBits_bit` · line 78 · unverified · axioms unavailable

```lean
theorem withoutBits_bit (a b i : ℕ) :
    (withoutBits a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i ≠ true
```

- `sieve_bit` · line 90 · unverified · axioms unavailable

```lean
theorem sieve_bit (N k i : ℕ) : (sieve N k).testBit i = true ↔
    2 ≤ i ∧ i < N ∧ (i.Prime ∨ k+1 < i.minFac)
```

### [`pairs.lean`](lean/unverified/pairs.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `conclusion_iff` · line 6 · unverified · axioms unavailable

```lean
theorem conclusion_iff (n : ℕ) :
    ((a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n) ↔ race 3 1 n ≤ race 1 3 n
```

- `score_append` · line 15 · unverified · axioms unavailable

```lean
theorem score_append (h d : ℕ) (hd : d < 10) : score (h*10+d) = score h + value d
```

- `flip_one` · line 31 · unverified · axioms unavailable

```lean
theorem flip_one (t : ℤ) : pos (t+1) - pos (t-1) = critical t
```

- `sum_blocks` · line 35 · unverified · axioms unavailable

```lean
theorem sum_blocks (f : ℕ → ℤ) (m b : ℕ) :
    ∑ x ∈ range (m*b), f x = ∑ h ∈ range m, ∑ d ∈ range b, f (h*b+d)
```

- `flip_block` · line 42 · unverified · axioms unavailable

```lean
theorem flip_block (W : ℕ → ℤ) (t : ℤ) (h : ℕ) :
    ∑ d ∈ range 10, W (h*10+d) * (pos (t+value d) - pos (t-value d)) =
      critical t * (W (h*10+1) - W (h*10+3))
```

- `excess_succ` · line 52 · unverified · axioms unavailable

```lean
theorem excess_succ (k : ℕ) (W : ℕ → ℤ) (t : ℤ) :
    excess (k+1) W t =
      (∑ h ∈ range (10^k), critical (t+score h) * (W (h*10+1) - W (h*10+3))) +
      ∑ d ∈ range 10, excess k (fun h => W (h*10+d)) (t-value d)
```

- `place_units` · line 70 · unverified · axioms unavailable

```lean
theorem place_units (hi : ℕ) (W : ℕ → ℤ) (t : ℤ) : place hi 0 W t =
    ∑ h ∈ range (10^hi), critical (t+score h) * (W (h*10+1) - W (h*10+3))
```

- `place_lift` · line 74 · unverified · axioms unavailable

```lean
theorem place_lift (hi lo : ℕ) (W : ℕ → ℤ) (t : ℤ) : place hi (lo+1) W t =
    ∑ d ∈ range 10, place hi lo (fun x => W (x*10+d)) (t-value d)
```

- `excess_eq_sum_places` · line 82 · unverified · axioms unavailable

```lean
theorem excess_eq_sum_places (k : ℕ) (W : ℕ → ℤ) (t : ℤ) :
    excess k W t = ∑ j ∈ range k, place (k-1-j) j W t
```

- `excess_nonneg_of_antitone` · line 97 · unverified · axioms unavailable

```lean
theorem excess_nonneg_of_antitone (k : ℕ) {W : ℕ → ℤ} (hw : Antitone W) (t : ℤ) :
    0 ≤ excess k W t
```

- `race_as_excess` · line 114 · unverified · axioms unavailable

```lean
theorem race_as_excess (n k : ℕ) (hk : 2^n < 10^k) :
    (race 1 3 n : ℤ) - race 3 1 n = excess k (primeWeight (2^n+1)) 0
```

- `race_iff_places` · line 130 · unverified · axioms unavailable

```lean
theorem race_iff_places (n k : ℕ) (hk : 2^n < 10^k) :
    ((a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n) ↔
      0 ≤ ∑ j ∈ range k, place (k-1-j) j (primeWeight (2^n+1)) 0
```

### [`small.lean`](lean/unverified/small.lean)

**unverified (not standalone, imports `certificate.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'certificate'

- `counts_4` · line 8 · unverified · axioms unavailable

```lean
theorem counts_4 : race 1 3 4 = 1 ∧ race 3 1 4 = 1
```

- `counts_5` · line 13 · unverified · axioms unavailable

```lean
theorem counts_5 : race 1 3 5 = 3 ∧ race 3 1 5 = 2
```

- `counts_6` · line 18 · unverified · axioms unavailable

```lean
theorem counts_6 : race 1 3 6 = 5 ∧ race 3 1 6 = 5
```

- `counts_7` · line 23 · unverified · axioms unavailable

```lean
theorem counts_7 : race 1 3 7 = 11 ∧ race 3 1 7 = 7
```

- `counts_8` · line 28 · unverified · axioms unavailable

```lean
theorem counts_8 : race 1 3 8 = 24 ∧ race 3 1 8 = 10
```

- `counts_9` · line 33 · unverified · axioms unavailable

```lean
theorem counts_9 : race 1 3 9 = 32 ∧ race 3 1 9 = 32
```

- `counts_10` · line 38 · unverified · axioms unavailable

```lean
theorem counts_10 : race 1 3 10 = 57 ∧ race 3 1 10 = 51
```

- `counts_11` · line 43 · unverified · axioms unavailable

```lean
theorem counts_11 : race 1 3 11 = 155 ∧ race 3 1 11 = 59
```

- `counts_12` · line 48 · unverified · axioms unavailable

```lean
theorem counts_12 : race 1 3 12 = 198 ∧ race 3 1 12 = 185
```

- `counts_13` · line 53 · unverified · axioms unavailable

```lean
theorem counts_13 : race 1 3 13 = 347 ∧ race 3 1 13 = 327
```

- `counts_14` · line 58 · unverified · axioms unavailable

```lean
theorem counts_14 : race 1 3 14 = 853 ∧ race 3 1 14 = 443
```

- `counts_15` · line 63 · unverified · axioms unavailable

```lean
theorem counts_15 : race 1 3 15 = 1466 ∧ race 3 1 15 = 929
```

- `counts_16` · line 68 · unverified · axioms unavailable

```lean
theorem counts_16 : race 1 3 16 = 2243 ∧ race 3 1 16 = 2161
```

- `counts_17` · line 73 · unverified · axioms unavailable

```lean
theorem counts_17 : race 1 3 17 = 5159 ∧ race 3 1 17 = 3234
```

- `counts_18` · line 78 · unverified · axioms unavailable

```lean
theorem counts_18 : race 1 3 18 = 10543 ∧ race 3 1 18 = 5443
```

- `counts_19` · line 83 · unverified · axioms unavailable

```lean
theorem counts_19 : race 1 3 19 = 15507 ∧ race 3 1 19 = 14570
```

- `counts_20` · line 88 · unverified · axioms unavailable

```lean
theorem counts_20 : race 1 3 20 = 29073 ∧ race 3 1 20 = 26527
```

- `counts_21` · line 93 · unverified · axioms unavailable

```lean
theorem counts_21 : race 1 3 21 = 75762 ∧ race 3 1 21 = 35552
```

- `counts_22` · line 98 · unverified · axioms unavailable

```lean
theorem counts_22 : race 1 3 22 = 109453 ∧ race 3 1 22 = 102812
```

- `initial_range` · line 103 · unverified · axioms unavailable

```lean
theorem initial_range (n : ℕ) (hl : 4 ≤ n) (hu : n ≤ 22) :
    (a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n
```

### [`test20.lean`](lean/unverified/test20.lean)

**unverified (not standalone, imports `certificate.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'certificate'

- `computed_at_twenty` · line 7 · unverified · axioms unavailable

```lean
theorem computed_at_twenty :
    computed (2^20+1) 7 20 1 = 29073 ∧ computed (2^20+1) 7 20 (-1) = 26527
```

### [`time12.lean`](lean/unverified/time12.lean)

**unverified (not standalone, imports `certificate.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'certificate'

No named theorems or lemmas found.

### [`timeprime.lean`](lean/unverified/timeprime.lean)

**unverified (not standalone, imports `certificate.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'certificate'

No named theorems or lemmas found.
