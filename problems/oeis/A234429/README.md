# oeis-a234429

A234429: Numbers which are the digital sum of the square of some prime.

[Left to Solve](https://lefttosolve.com/p/oeis-a234429) · [OEIS A234429](https://oeis.org/A234429)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:10:53Z
- Time spent · 65 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:11:16Z · released · 65m

**Lean files.** [`balanced.lean`](lean/balanced.lean), [`batches.lean`](lean/batches.lean), [`blocks.lean`](lean/blocks.lean), [`bonferroni.lean`](lean/bonferroni.lean), [`brun.lean`](lean/brun.lean), [`concentration.lean`](lean/concentration.lean), [`divisor_count.lean`](lean/divisor_count.lean), [`exponential.lean`](lean/exponential.lean), [`fibers.lean`](lean/fibers.lean), [`finite.lean`](lean/finite.lean), [`finite_test.lean`](lean/finite_test.lean), [`gaps.lean`](lean/gaps.lean), [`growth.lean`](lean/growth.lean), [`implication.lean`](lean/implication.lean), [`large_factors.lean`](lean/large_factors.lean), [`model.lean`](lean/model.lean), [`moments.lean`](lean/moments.lean), [`obstruction.lean`](lean/obstruction.lean), [`prefix.lean`](lean/prefix.lean), [`prime_window.lean`](lean/prime_window.lean), [`progressions.lean`](lean/progressions.lean), [`Salvage.lean`](lean/Salvage.lean), [`series.lean`](lean/series.lean), [`sieve.lean`](lean/sieve.lean), [`sieve_weights.lean`](lean/sieve_weights.lean), [`square_sieve.lean`](lean/square_sieve.lean), [`suffix.lean`](lean/suffix.lean)

## Lemma index

### [`balanced.lean`](lean/balanced.lean)

**verified (not standalone, imports `blocks.lean`).**

- `A234429.blockVal_sum` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.blockVal_sum (k : ℕ) (l : List ℕ) (hb : ∀ d ∈ l, d < 10 ^ k) :
  digitSum (A234429.blockVal (10 ^ k) l) = (List.map digitSum l).sum
```

- `A234429.blockVal_lt` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.blockVal_lt (B : ℕ) (l : List ℕ) (_hB : 0 < B) (hb : ∀ d ∈ l, d < B) : A234429.blockVal B l < B ^ l.length
```

- `A234429.balanced_polynomial_add` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_polynomial_add (B : ℕ) (hB : 2 ≤ B) : A234429.balancedPoly B + (B + 1) = B ^ 4 + B ^ 2
```

- `A234429.balanced_linear_value` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_linear_value (B w : ℕ) (hB : 2 ≤ B) (hw : 0 < w) (hwB : w < B) :
  w * A234429.balancedPoly B = A234429.blockVal B [B - w, B - w - 1, w - 1, 0, w]
```

- `A234429.balanced_linear` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_linear (k w : ℕ) (hw : 0 < w) (hwB : w < 10 ^ k) :
  digitSum (w * A234429.balancedPoly (10 ^ k)) = 18 * k
```

- `A234429.balanced_square_value` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_square_value (B v : ℕ) (hv : 0 < v) (hvB : 2 * v < B) :
  v * A234429.balancedPoly B ^ 2 = A234429.blockVal B (A234429.squareBlockList B v)
```

- `A234429.decimal_pred` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_pred (n : ℕ) (hn : n % 10 ≠ 0) : digitSum n = digitSum (n - 1) + 1
```

- `A234429.balanced_square` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_square (k v : ℕ) (hv : 0 < v) (hvB : 2 * v < 10 ^ k) (h1 : v % 10 ≠ 0) (h2 : 2 * v % 10 ≠ 0) :
  digitSum (v * A234429.balancedPoly (10 ^ k) ^ 2) = 36 * k
```

- `A234429.balanced_square_lt` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_square_lt (k v : ℕ) (hv : 0 < v) (hvB : 2 * v < 10 ^ k) :
  v * A234429.balancedPoly (10 ^ k) ^ 2 < (10 ^ k) ^ 9
```

- `A234429.progression_digit_sum` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.progression_digit_sum (A t k : ℕ) (hA : 0 < A) (ht : t % 10 = 1) (hq : 2 * t ^ 2 < 10 ^ k)
  (hw : 2 * A * t < 10 ^ k) :
  digitSum ((A * (10 ^ k) ^ 9 + t * A234429.balancedPoly (10 ^ k)) ^ 2) = digitSum (A ^ 2) + 54 * k
```

### [`batches.lean`](lean/batches.lean)

**verified.**

- `A234429.iterSquare_eq` · line 11 · verified · axioms `propext`

```lean
A234429.iterSquare_eq (m e x : ℕ) : A234429.iterSquare m e x = x ^ 2 ^ e % m
```

- `A234429.proth_prime` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.proth_prime (k e a : ℕ) (hk : 0 < k) (hb : k < 2 ^ (e + 1))
  (h : A234429.iterSquare (k * 2 ^ (e + 1) + 1) e (a ^ k) = k * 2 ^ (e + 1)) : Nat.Prime (k * 2 ^ (e + 1) + 1)
```

- `A234429.validCertificate_sound` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.validCertificate_sound (s : ℕ) (c : A234429.Certificate) (h : A234429.validCertificate s c = true) : IsTerm s
```

- `A234429.checkBatch_sound` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.checkBatch_sound (s : ℕ) (cs : List A234429.Certificate) (h : A234429.checkBatch s cs = true) (i : ℕ)
  (hi : i < cs.length) : IsTerm (s + 3 * i)
```

- `A234429.certified_10_103` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_10_103 (i : ℕ) (hi : i < 32) : IsTerm (10 + 3 * i)
```

- `A234429.certified_106_199` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_106_199 (i : ℕ) (hi : i < 32) : IsTerm (106 + 3 * i)
```

- `A234429.certified_202_295` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_202_295 (i : ℕ) (hi : i < 32) : IsTerm (202 + 3 * i)
```

- `A234429.certified_298_391` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_298_391 (i : ℕ) (hi : i < 32) : IsTerm (298 + 3 * i)
```

- `A234429.certified_394_487` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_394_487 (i : ℕ) (hi : i < 32) : IsTerm (394 + 3 * i)
```

- `A234429.certified_490_583` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_490_583 (i : ℕ) (hi : i < 32) : IsTerm (490 + 3 * i)
```

- `A234429.certified_586_679` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_586_679 (i : ℕ) (hi : i < 32) : IsTerm (586 + 3 * i)
```

- `A234429.certified_682_775` · line 201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_682_775 (i : ℕ) (hi : i < 32) : IsTerm (682 + 3 * i)
```

- `A234429.certified_778_871` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_778_871 (i : ℕ) (hi : i < 32) : IsTerm (778 + 3 * i)
```

- `A234429.certified_874_967` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_874_967 (i : ℕ) (hi : i < 32) : IsTerm (874 + 3 * i)
```

- `A234429.certified_970_1063` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_970_1063 (i : ℕ) (hi : i < 32) : IsTerm (970 + 3 * i)
```

- `A234429.certified_1066_1159` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1066_1159 (i : ℕ) (hi : i < 32) : IsTerm (1066 + 3 * i)
```

- `A234429.certified_1162_1255` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1162_1255 (i : ℕ) (hi : i < 32) : IsTerm (1162 + 3 * i)
```

- `A234429.certified_1258_1351` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1258_1351 (i : ℕ) (hi : i < 32) : IsTerm (1258 + 3 * i)
```

- `A234429.certified_1354_1447` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1354_1447 (i : ℕ) (hi : i < 32) : IsTerm (1354 + 3 * i)
```

- `A234429.certified_1450_1543` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1450_1543 (i : ℕ) (hi : i < 32) : IsTerm (1450 + 3 * i)
```

- `A234429.certified_1546_1600` · line 324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1546_1600 (i : ℕ) (hi : i < 19) : IsTerm (1546 + 3 * i)
```

- `A234429.certified_through_1600` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_through_1600 (s : ℕ) (hs : 10 ≤ s) (hb : s ≤ 1600) (hm : s % 3 = 1) : IsTerm s
```

### [`blocks.lean`](lean/blocks.lean)

**verified.**

- `A234429.decimal_split` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_split (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10)
```

- `A234429.decimal_join` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_join (a b k : ℕ) (hb : b < 10 ^ k) : digitSum (a * 10 ^ k + b) = digitSum a + digitSum b
```

- `A234429.decimal_complement` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_complement (k n t : ℕ) (h : n + t + 1 = 10 ^ k) : digitSum n + digitSum t = 9 * k
```

- `A234429.square_blocks` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.square_blocks (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hcross : 2 * u * v ≤ 10 ^ k) (hlow : v ^ 2 < 10 ^ k) :
  (u * 10 ^ k - v) ^ 2 = ((u ^ 2 - 1) * 10 ^ k + (10 ^ k - 2 * u * v)) * 10 ^ k + v ^ 2
```

- `A234429.square_block_sum` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.square_block_sum (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hcross : 2 * u * v ≤ 10 ^ k) (hlow : v ^ 2 < 10 ^ k) :
  digitSum ((u * 10 ^ k - v) ^ 2) + digitSum (2 * u * v - 1) = 9 * k + digitSum (u ^ 2 - 1) + digitSum (v ^ 2)
```

- `A234429.separated_square` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separated_square (z j : ℕ) (h1 : 2 * z < 10 ^ j) (h2 : z ^ 2 < 10 ^ j) :
  digitSum ((10 ^ j + z) ^ 2) = 1 + digitSum (2 * z) + digitSum (z ^ 2)
```

- `A234429.two_blocks` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.two_blocks (u k : ℕ) (hu : 0 < u) (hk : 2 ≤ 10 ^ k) :
  digitSum (2 * (u * 10 ^ k - 1)) + 1 = digitSum (2 * u - 1) + 9 * k
```

- `A234429.shifted_square` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.shifted_square (u k j : ℕ) (hu : 0 < u) (hk : 2 * u ≤ 10 ^ k) (h1 : 2 * (u * 10 ^ k - 1) < 10 ^ j)
  (h2 : (u * 10 ^ k - 1) ^ 2 < 10 ^ j) : digitSum ((10 ^ j + (u * 10 ^ k - 1)) ^ 2) = 18 * k + digitSum (u ^ 2 - 1) + 1
```

- `A234429.prime_avoidance` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_avoidance (u k j Q : ℕ) (hu : 0 < u) (hk : 0 < k) (hj : 0 < j) (hQ : 0 < Q) (hdiv : Q.factorial ∣ j)
  (hsmooth : ∀ (r : ℕ), Nat.Prime r → r ∣ u → r ∣ 10) : (10 ^ j + (u * 10 ^ k - 1)).Coprime Q
```

- `A234429.rough_shift` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_shift (u k Q B : ℕ) (hu : 0 < u) (hk : 0 < k) (hQ : 0 < Q) (hs : u ∣ 10 ^ 7) (hcross : 2 * u ≤ 10 ^ k) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = 18 * k + digitSum (u ^ 2 - 1) + 1
```

- `A234429.admissible_offsets` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.admissible_offsets {s : ℕ} (h : s % 3 = 1) :
  ∃ u c, 0 < u ∧ u ≤ 78125 ∧ u ∣ 10 ^ 7 ∧ digitSum (u ^ 2 - 1) + 1 = c ∧ c ≤ 34 ∧ s % 18 = c % 18
```

- `A234429.large_rough_square` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.large_rough_square (s Q B : ℕ) (hs : 142 ≤ s) (hm : s % 3 = 1) (hQ : 0 < Q) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.separated_square_of` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separated_square_of (A z j : ℕ) (h1 : 2 * A * z < 10 ^ j) (h2 : z ^ 2 < 10 ^ j) :
  digitSum ((A * 10 ^ j + z) ^ 2) = digitSum (A ^ 2) + digitSum (2 * A * z) + digitSum (z ^ 2)
```

- `A234429.shifted_square_general` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.shifted_square_general (A u k j : ℕ) (hA : 0 < A) (hu : 0 < u) (h1 : 2 * A * u ≤ 10 ^ k)
  (h2 : 2 * A ^ 2 ≤ 10 ^ k) (h3 : 2 * A * (u * 10 ^ k - A) < 10 ^ j) (h4 : (u * 10 ^ k - A) ^ 2 < 10 ^ j) :
  digitSum ((A * 10 ^ j + (u * 10 ^ k - A)) ^ 2) + digitSum (2 * A ^ 2 - 1) =
    18 * k + digitSum (u ^ 2 - 1) + 2 * digitSum (A ^ 2)
```

- `A234429.separated_coprime` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separated_coprime (A z j Q : ℕ) (hj : 0 < j) (hQ : 0 < Q) (hjQ : Q.factorial ∣ j) (hz : z.Coprime 10)
  (hsm : ∀ (r : ℕ), Nat.Prime r → r ∣ A + z → r ∣ 10) : (A * 10 ^ j + z).Coprime Q
```

- `A234429.rough_separated` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_separated (A z Q B : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hz : z.Coprime 10)
  (hsm : ∀ (r : ℕ), Nat.Prime r → r ∣ A + z → r ∣ 10) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = digitSum (A ^ 2) + digitSum (2 * A * z) + digitSum (z ^ 2)
```

- `A234429.rough_general` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_general (A u k Q B : ℕ) (hA : 0 < A) (hu : 0 < u) (hk : 0 < k) (hQ : 0 < Q) (hAc : A.Coprime 10)
  (hus : u ∣ 10 ^ 7) (h1 : 2 * A * u ≤ 10 ^ k) (h2 : 2 * A ^ 2 ≤ 10 ^ k) :
  ∃ x,
    B < x ∧
      x.Coprime Q ∧ digitSum (x ^ 2) + digitSum (2 * A ^ 2 - 1) = 18 * k + digitSum (u ^ 2 - 1) + 2 * digitSum (A ^ 2)
```

- `A234429.rough_residue` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_residue (A u d s Q B : ℕ) (hA : 0 < A) (hu : 0 < u) (hQ : 0 < Q) (ha : A.Coprime 10)
  (hsmooth : u ∣ 10 ^ 7) (hd : d + digitSum (2 * A ^ 2 - 1) = digitSum (u ^ 2 - 1) + 2 * digitSum (A ^ 2))
  (hb1 : 2 * A * u ≤ 100) (hb2 : 2 * A ^ 2 ≤ 100) (hs : 36 + d ≤ s) (hres : s % 18 = d % 18) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.rough_square_from_37` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_square_from_37 (s Q B : ℕ) (hs : 37 ≤ s) (hm : s % 3 = 1) (hQ : 0 < Q) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.small_rough` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.small_rough (u v s Q B : ℕ) (hu : 0 < u) (hQ : 0 < Q) (hv : v.Coprime 10) (hs : u + v ∣ 10 ^ 7)
  (hval : digitSum (u ^ 2) + digitSum (2 * u * v) + digitSum (v ^ 2) = s) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.rough_square_from_13` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_square_from_13 (s Q B : ℕ) (hs : 13 ≤ s) (hm : s % 3 = 1) (hQ : 0 < Q) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

### [`bonferroni.lean`](lean/bonferroni.lean)

**verified (not standalone, imports `divisor_count.lean`).**

- `A234429.mem_smallSets` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.mem_smallSets {S T : Finset ℕ} {r : ℕ} : T ∈ A234429.smallSets S r ↔ T ⊆ S ∧ #T ≤ r
```

- `A234429.slice_sum` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.slice_sum (S : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) :
  ∑ T ∈ A234429.smallSets S r, f #T = ∑ j ∈ range (r + 1), ↑((#S).choose j) * f j
```

- `A234429.smallSets_card_bound` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.smallSets_card_bound (S : Finset ℕ) (r z : ℕ) (hs : #S ≤ z) (hz : 1 ≤ z) :
  #(A234429.smallSets S r) ≤ (r + 1) * z ^ r
```

- `A234429.rowProduct_dvd` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rowProduct_dvd (T : Finset ℕ) (m : ℕ) (hpr : ∀ p ∈ T, Nat.Prime p) : A234429.rowProduct T ∣ m ↔ ∀ p ∈ T, p ∣ m
```

- `A234429.bonferroni_row` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.bonferroni_row (S : Finset ℕ) (r m : ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) (hr : Odd r) :
  (∑ T ∈ A234429.smallSets S r, if A234429.rowProduct T ∣ m then (-1) ^ #T else 0) ≤ if ∀ p ∈ S, ¬p ∣ m then 1 else 0
```

### [`brun.lean`](lean/brun.lean)

**verified (not standalone, imports `sieve_weights.lean`).**

- `A234429.sieve_count_lower` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sieve_count_lower (a d L r : ℕ) (S : Finset ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, d.Coprime p)
  (hr : Odd r) (hmiss : ∀ i < L, ∃ p ∈ S, p ∣ a + d * i) :
  ↑L * ∑ T ∈ A234429.smallSets S r, A234429.signedWeight T ≤ ↑(#(A234429.smallSets S r))
```

- `A234429.sieve_survivor` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sieve_survivor (a d L z r : ℕ) (hcop : a.Coprime d) (hr : Odd r)
  (h : ↑(r + 1) * (↑z + 1) ^ r < ↑L * (1 / (↑z + 1) - (↑z + 2) ^ 2 / 2 ^ r)) :
  ∃ i < L, ∀ (p : ℕ), Nat.Prime p → p ≤ z + 1 → ¬p ∣ a + d * i
```

### [`concentration.lean`](lean/concentration.lean)

**verified (not standalone, imports `fibers.lean`, `moments.lean`, `prime_window.lean`).**

- `A234429.window_facts` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.window_facts {t p : ℕ} (hp : p ∈ A234429.primeWindow t) :
  Nat.Prime p ∧ p < 10 ^ (t + 5) ∧ 10 ^ (t + 5) ≤ 1000 * p ∧ p.Coprime 10
```

- `A234429.high_filter_size` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.high_filter_size (t : ℕ) (S : Finset ℕ) : #({p ∈ A234429.primeWindow t | p ^ 2 / 10 ^ (t + 5) ∈ S}) ≤ 1000 * #S
```

- `A234429.low_filter_size` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.low_filter_size (t : ℕ) (S : Finset ℕ) : #({p ∈ A234429.primeWindow t | p ^ 2 % 10 ^ (t + 5) ∈ S}) ≤ 40 * #S
```

- `A234429.good_blocks` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.good_blocks (t T : ℕ) (hT : 400000000 * (t + 5) ^ 3 < T ^ 4) :
  ∃ p ∈ A234429.primeWindow t,
    p ^ 2 / 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T ∧ p ^ 2 % 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T
```

- `A234429.nearby_prime_square` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.nearby_prime_square (t T : ℕ) (hT : 400000000 * (t + 5) ^ 3 < T ^ 4) :
  ∃ p, Nat.Prime p ∧ |↑(digitSum (p ^ 2)) - 9 * (↑t + 5)| < ↑T
```

### [`divisor_count.lean`](lean/divisor_count.lean)

**verified (not standalone, imports `sieve.lean`).**

- `A234429.affine_residue` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.affine_residue (a d m : ℕ) (hm : 0 < m) (hc : d.Coprime m) : ∃ v, ∀ (i : ℕ), m ∣ a + d * i ↔ i ≡ v [MOD m]
```

- `A234429.divisorCount_approx` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.divisorCount_approx (a d L m : ℕ) (hm : 0 < m) (hc : d.Coprime m) :
  |↑(A234429.divisorCount a d L m) - ↑L / ↑m| ≤ 1
```

### [`exponential.lean`](lean/exponential.lean)

**verified (not standalone, imports `concentration.lean`).**

- `A234429.block_sum_real` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_sum_real (f : ℕ → ℝ) (N : ℕ) : ∑ x ∈ range (N * 10), f x = ∑ n ∈ range N, ∑ d ∈ range 10, f (n * 10 + d)
```

- `A234429.digit_exp_pair` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_exp_pair (u v : ℝ) (hv : v ^ 2 ≤ 81) : rexp (u * v) + rexp (-(u * v)) ≤ 2 * rexp (81 * u ^ 2 / 2)
```

- `A234429.digit_exp_bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_exp_bound (u : ℝ) : ∑ d ∈ range 10, rexp (u * (2 * ↑d - 9)) ≤ 10 * rexp (81 * u ^ 2 / 2)
```

- `A234429.block_exp_bound` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_exp_bound (k : ℕ) (u : ℝ) :
  ∑ n ∈ range (10 ^ k), rexp (u * ↑(A234429.centered k n)) ≤ 10 ^ k * rexp (↑k * (81 * u ^ 2 / 2))
```

- `A234429.abs_exp_le_pair` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.abs_exp_le_pair {u : ℝ} (hu : 0 ≤ u) (t : ℕ) (z : ℤ) (hz : t ≤ z.natAbs) :
  rexp (u * ↑t) ≤ rexp (u * ↑z) + rexp (-u * ↑z)
```

- `A234429.block_exp_tail` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_exp_tail (k T : ℕ) (hk : 0 < k) : ↑(#(A234429.badBlocks k T)) ≤ 2 * 10 ^ k * rexp (-↑T ^ 2 / (162 * ↑k))
```

### [`fibers.lean`](lean/fibers.lean)

**verified.**

- `A234429.same_quotient` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.same_quotient (a b N : ℕ) (hN : 0 < N) (h : a / N = b / N) : b - a < N
```

- `A234429.high_block_inj_le` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.high_block_inj_le (p q N : ℕ) (hp : N ≤ 1000 * p) (hN : 0 < N) (hpq : p ≤ q) (hr : p % 1000 = q % 1000)
  (hb : p ^ 2 / N = q ^ 2 / N) : p = q
```

- `A234429.low_block_inj_le` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.low_block_inj_le (p q k : ℕ) (hpq : p ≤ q) (hp : p.Coprime 10) (hr : p % 20 = q % 20)
  (hh : 2 * p / 10 ^ k = 2 * q / 10 ^ k) (hb : p ^ 2 % 10 ^ k = q ^ 2 % 10 ^ k) : p = q
```

### [`finite.lean`](lean/finite.lean)

**verified.**

- `A234429.iterSquare_eq` · line 11 · verified · axioms `propext`

```lean
A234429.iterSquare_eq (m e x : ℕ) : A234429.iterSquare m e x = x ^ 2 ^ e % m
```

- `A234429.proth_prime` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.proth_prime (k e a : ℕ) (hk : 0 < k) (hb : k < 2 ^ (e + 1))
  (h : A234429.iterSquare (k * 2 ^ (e + 1) + 1) e (a ^ k) = k * 2 ^ (e + 1)) : Nat.Prime (k * 2 ^ (e + 1) + 1)
```

- `A234429.validCertificate_sound` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.validCertificate_sound (s : ℕ) (c : A234429.Certificate) (h : A234429.validCertificate s c = true) : IsTerm s
```

- `A234429.checkBatch_sound` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.checkBatch_sound (s : ℕ) (cs : List A234429.Certificate) (h : A234429.checkBatch s cs = true) (i : ℕ)
  (hi : i < cs.length) : IsTerm (s + 3 * i)
```

### [`finite_test.lean`](lean/finite_test.lean)

**verified.**

- `A234429.iterSquare_eq` · line 11 · verified · axioms `propext`

```lean
A234429.iterSquare_eq (m e x : ℕ) : A234429.iterSquare m e x = x ^ 2 ^ e % m
```

- `A234429.proth_prime` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.proth_prime (k e a : ℕ) (hk : 0 < k) (hb : k < 2 ^ (e + 1))
  (h : A234429.iterSquare (k * 2 ^ (e + 1) + 1) e (a ^ k) = k * 2 ^ (e + 1)) : Nat.Prime (k * 2 ^ (e + 1) + 1)
```

### [`gaps.lean`](lean/gaps.lean)

**verified (not standalone, imports `exponential.lean`).**

- `A234429.prime_outside_blocks` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_outside_blocks (t : ℕ) (S : Finset ℕ) (hc : 1040 * #S < #(A234429.primeWindow t)) :
  ∃ p ∈ A234429.primeWindow t, p ^ 2 / 10 ^ (t + 5) ∉ S ∧ p ^ 2 % 10 ^ (t + 5) ∉ S
```

- `A234429.gaussian_good_blocks` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.gaussian_good_blocks (t T : ℕ) (hT : 162 * (↑t + 5) * Real.log (208000 * (↑t + 5)) < ↑T ^ 2) :
  ∃ p ∈ A234429.primeWindow t,
    p ^ 2 / 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T ∧ p ^ 2 % 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T
```

- `A234429.gaussian_nearby_prime_square` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.gaussian_nearby_prime_square (t T : ℕ) (hT : 162 * (↑t + 5) * Real.log (208000 * (↑t + 5)) < ↑T ^ 2) :
  ∃ p, Nat.Prime p ∧ |↑(digitSum (p ^ 2)) - 9 * (↑t + 5)| < ↑T
```

### [`growth.lean`](lean/growth.lean)

**verified (not standalone, imports `concentration.lean`, `series.lean`).**

- `A234429.moment_sample` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.moment_sample (i : ℕ) :
  ∃ s,
    IsTerm s ∧
      9 * (1000000000 * (i + 1) ^ 4) < s + 1000000000 * (i + 1) ^ 3 ∧
        s < 9 * (1000000000 * (i + 1) ^ 4) + 1000000000 * (i + 1) ^ 3
```

- `A234429.samples_strict` · line 33 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.samples_strict {f : ℕ → ℕ}
  (h :
    ∀ (i : ℕ),
      9 * (1000000000 * (i + 1) ^ 4) < f i + 1000000000 * (i + 1) ^ 3 ∧
        f i < 9 * (1000000000 * (i + 1) ^ 4) + 1000000000 * (i + 1) ^ 3) :
  StrictMono f
```

- `A234429.term_set_infinite` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.term_set_infinite : (Set.ofPred IsTerm).Infinite
```

- `A234429.quartic_bound` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.quartic_bound (i : ℕ) : a (i + 1) ≤ 10000000000 * (i + 1) ^ 4
```

- `A234429.tail_step` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.tail_step (k : ℕ) : a (k + 4) + 3 ≤ a (k + 1 + 4)
```

- `A234429.tail_lower_bound` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.tail_lower_bound (k : ℕ) : 10 + 3 * k ≤ a (k + 4)
```

- `A234429.excess_monotone` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.excess_monotone : Monotone fun k => a (k + 4) - (10 + 3 * k)
```

### [`implication.lean`](lean/implication.lean)

**verified.**

- `A234429.difference_eq` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.difference_eq
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4))
  (n : ℕ) :
  (((A234429.coefficients n - if 1 ≤ n then A234429.coefficients (n - 1) else 0) -
        if 1 ≤ n then A234429.coefficients (n - 1) else 0) +
      if 2 ≤ n then A234429.coefficients (n - 2) else 0) =
    (((((if n = 5 then 1 else 0) + if n = 5 then 1 else 0) - if n = 4 then 1 else 0) - if n = 3 then 1 else 0) -
        if n = 2 then 1 else 0) +
      4 * if n = 1 then 1 else 0
```

- `A234429.initial_pair` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.initial_pair
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)) :
  a 4 = 10 ∧ a 5 = 13
```

- `A234429.linear_tail` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.linear_tail
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4))
  (k : ℕ) : a (k + 4) = 3 * k + 10 ∧ a (k + 5) = 3 * k + 13
```

- `A234429.every_admissible` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.every_admissible
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4))
  {s : ℕ} (hs : 10 ≤ s) (hr : s % 3 = 1) : IsTerm s
```

### [`large_factors.lean`](lean/large_factors.lean)

**verified (not standalone, imports `brun.lean`).**

- `A234429.brun_power_parameter` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.brun_power_parameter (v : ℕ) : (4 * v + 6) * (2 ^ v) ^ (4 * v + 5) * (2 * 2 ^ v) ≤ 2 ^ (10 * (v + 1) ^ 2)
```

- `A234429.rough_progression_index` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_progression_index (a d L v : ℕ) (hcop : a.Coprime d) (hL : 2 ^ (10 * (v + 1) ^ 2) < L) :
  ∃ i < L, ∀ (p : ℕ), Nat.Prime p → p ≤ 2 ^ v → ¬p ∣ a + d * i
```

- `A234429.exponential_rough_witness` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.exponential_rough_witness (s v : ℕ) (hs : 2000 * (v + 1) ^ 2 ≤ s) (hm : s % 3 = 1) :
  ∃ x < 10 ^ (s / 5), digitSum (x ^ 2) = s ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ x → 2 ^ v < p
```

### [`model.lean`](lean/model.lean)

**verified.**

- `A234429.digitSum_pos` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digitSum_pos (n : ℕ) (hn : 0 < n) : 0 < digitSum n
```

- `A234429.prime_square_allowed` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_square_allowed (s : ℕ) (h : IsTerm s) : A234429.allowed s
```

- `A234429.local_iff` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.local_iff (M : ℕ) (hc : ∀ (s : ℕ), 10 ≤ s → s ≤ M → s % 3 = 1 → IsTerm s) {s : ℕ} (hs : s ≤ M) :
  IsTerm s ↔ A234429.allowed s
```

- `A234429.allowed_count` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.allowed_count (k : ℕ) : Nat.count A234429.allowed (10 + 3 * k) = k + 3
```

- `A234429.local_rank` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.local_rank (M s : ℕ) (hc : ∀ (t : ℕ), 10 ≤ t → t ≤ M → t % 3 = 1 → IsTerm t) (hs : s ≤ M)
  (ha : A234429.allowed s) : Nat.nth IsTerm (Nat.count A234429.allowed s) = s
```

- `A234429.prefix_values` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prefix_values (M : ℕ) (hc : ∀ (s : ℕ), 10 ≤ s → s ≤ M → s % 3 = 1 → IsTerm s) (hM : 10 ≤ M) :
  a 1 = 4 ∧ a 2 = 7 ∧ a 3 = 9 ∧ ∀ (k : ℕ), 10 + 3 * k ≤ M → OMA.S_oeis_a234429.a (k + 4) = 10 + 3 * k
```

### [`moments.lean`](lean/moments.lean)

**verified (not standalone, imports `blocks.lean`).**

- `A234429.centered_append` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.centered_append (k n d : ℕ) (hd : d < 10) :
  A234429.centered (k + 1) (n * 10 + d) = A234429.centered k n + (2 * ↑d - 9)
```

- `A234429.sum_decimal_blocks` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sum_decimal_blocks (f : ℕ → ℤ) (N : ℕ) :
  ∑ x ∈ range (N * 10), f x = ∑ n ∈ range N, ∑ d ∈ range 10, f (n * 10 + d)
```

- `A234429.digit_moment_two` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_moment_two (x : ℤ) : ∑ d ∈ range 10, (x + (2 * ↑d - 9)) ^ 2 = 10 * x ^ 2 + 330
```

- `A234429.digit_moment_four` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_moment_four (x : ℤ) : ∑ d ∈ range 10, (x + (2 * ↑d - 9)) ^ 4 = 10 * x ^ 4 + 1980 * x ^ 2 + 19338
```

- `A234429.block_second_moment` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_second_moment (k : ℕ) : ∑ n ∈ range (10 ^ k), A234429.centered k n ^ 2 = 10 ^ k * (33 * ↑k)
```

- `A234429.block_fourth_moment` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_fourth_moment (k : ℕ) :
  5 * ∑ n ∈ range (10 ^ k), A234429.centered k n ^ 4 = 10 ^ k * (16335 * ↑k ^ 2 - 6666 * ↑k)
```

- `A234429.badBlocks_bound` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.badBlocks_bound (k t : ℕ) : #(A234429.badBlocks k t) * t ^ 4 ≤ 3267 * k ^ 2 * 10 ^ k
```

### [`obstruction.lean`](lean/obstruction.lean)

**verified.**

- `A234429.fixed_factor` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.fixed_factor (u k : ℕ) (hu : 0 < u) (hk : 0 < k) (h : (10 * u - 1).totient ∣ k) :
  ¬Nat.Prime (u * 10 ^ (k + 1) - 1)
```

- `A234429.finite_templates_miss` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.finite_templates_miss (U : Finset ℕ) (hu : ∀ u ∈ U, 0 < u) :
  ∃ M, 0 < M ∧ ∀ (t : ℕ), 0 < t → ∀ u ∈ U, ¬Nat.Prime (u * 10 ^ (M * t + 1) - 1)
```

### [`prefix.lean`](lean/prefix.lean)

**verified (not standalone, imports `batches.lean`, `growth.lean`, `implication.lean`, `series.lean`).**

- `A234429.verified_prefix` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.verified_prefix (k : ℕ) (hk : k ≤ 530) : a (k + 4) = 10 + 3 * k
```

- `A234429.verified_recurrence` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.verified_recurrence (n : ℕ) (hlo : 5 < n) (hhi : n ≤ 534) : ↑(a n) = 2 * ↑(a (n - 1)) - ↑(a (n - 2))
```

- `A234429.main_iff_arbitrarily_long_prefixes` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.main_iff_arbitrarily_long_prefixes :
  (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((PowerSeries.X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) =
        PowerSeries.X * (2 * PowerSeries.X ^ 4 - PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - PowerSeries.X + 4) ↔
    ∀ (b : ℕ), ∃ k ≥ b, a (k + 4) = 10 + 3 * k
```

### [`prime_window.lean`](lean/prime_window.lean)

**verified.**

- `A234429.size_for_window` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.size_for_window (t : ℕ) : (t + 5) ^ 2 ≤ 10 ^ (t + 2)
```

- `A234429.prime_window_size` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_window_size (t : ℕ) : 10 ^ (t + 5) ≤ 100 * (t + 5) * #(A234429.primeWindow t)
```

### [`progressions.lean`](lean/progressions.lean)

**verified (not standalone, imports `balanced.lean`).**

- `A234429.balanced_mod_ten` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_mod_ten (k : ℕ) (hk : 0 < k) : A234429.balancedPoly (10 ^ k) ≡ 9 [MOD 10]
```

- `A234429.progression_reduced` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.progression_reduced (A k : ℕ) (hk : 0 < k) (hA : A ∣ 10 ^ 40) :
  (A * (10 ^ k) ^ 9 + A234429.balancedPoly (10 ^ k)).Coprime (10 * A234429.balancedPoly (10 ^ k))
```

- `A234429.progression_offsets` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.progression_offsets (s : ℕ) (hs : 1600 < s) (hm : s % 3 = 1) :
  ∃ A k, 0 < A ∧ A ≤ 10 ^ 12 ∧ A ∣ 10 ^ 40 ∧ 27 ≤ k ∧ digitSum (A ^ 2) ≤ 106 ∧ digitSum (A ^ 2) + 54 * k = s
```

- `A234429.room_for_progression` · line 110 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.room_for_progression (k : ℕ) (hk : 27 ≤ k) :
  10 ^ 11 ≤ 10 ^ ((k - 4) / 2) ∧ 1000 * (10 ^ ((k - 4) / 2)) ^ 2 ≤ 10 ^ k
```

- `A234429.same_sum_progression` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.same_sum_progression (s : ℕ) (hs : 1600 < s) (hm : s % 3 = 1) :
  ∃ a d k,
    27 ≤ k ∧
      54 * k ≤ s ∧
        s ≤ 54 * k + 106 ∧
          a.Coprime d ∧ 0 < d ∧ ∀ i < 10 ^ ((k - 4) / 2), a + d * i < (10 ^ k) ^ 10 ∧ digitSum ((a + d * i) ^ 2) = s
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A234429.digitSum_pos` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digitSum_pos (n : ℕ) (hn : 0 < n) : 0 < digitSum n
```

- `A234429.prime_square_allowed` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_square_allowed (s : ℕ) (h : IsTerm s) : A234429.allowed s
```

- `A234429.local_iff` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.local_iff (M : ℕ) (hc : ∀ (s : ℕ), 10 ≤ s → s ≤ M → s % 3 = 1 → IsTerm s) {s : ℕ} (hs : s ≤ M) :
  IsTerm s ↔ A234429.allowed s
```

- `A234429.allowed_count` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.allowed_count (k : ℕ) : Nat.count A234429.allowed (10 + 3 * k) = k + 3
```

- `A234429.local_rank` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.local_rank (M s : ℕ) (hc : ∀ (t : ℕ), 10 ≤ t → t ≤ M → t % 3 = 1 → IsTerm t) (hs : s ≤ M)
  (ha : A234429.allowed s) : Nat.nth IsTerm (Nat.count A234429.allowed s) = s
```

- `A234429.prefix_values` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prefix_values (M : ℕ) (hc : ∀ (s : ℕ), 10 ≤ s → s ≤ M → s % 3 = 1 → IsTerm s) (hM : 10 ≤ M) :
  a 1 = 4 ∧ a 2 = 7 ∧ a 3 = 9 ∧ ∀ (k : ℕ), 10 + 3 * k ≤ M → OMA.S_oeis_a234429.a (k + 4) = 10 + 3 * k
```

- `A234429.series_criterion` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.series_criterion (f : ℕ → ℤ) :
  (X - 1) ^ 2 * PowerSeries.mk f = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4) ↔
    ∀ (n : ℕ),
      (((f n - if 1 ≤ n then f (n - 1) else 0) - if 1 ≤ n then f (n - 1) else 0) + if 2 ≤ n then f (n - 2) else 0) =
        (((((if n = 5 then 1 else 0) + if n = 5 then 1 else 0) - if n = 4 then 1 else 0) - if n = 3 then 1 else 0) -
            if n = 2 then 1 else 0) +
          ((((if n = 1 then 1 else 0) + if n = 1 then 1 else 0) + if n = 1 then 1 else 0) + if n = 1 then 1 else 0)
```

- `A234429.first_five` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.first_five : a 1 = 4 ∧ a 2 = 7 ∧ a 3 = 9 ∧ a 4 = 10 ∧ a 5 = 13
```

- `A234429.of_recurrence` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.of_recurrence
  (hr :
    ∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) :
  (∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
    ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)
```

- `A234429.main_of_coverage` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.main_of_coverage (hc : ∀ (s : ℕ), 10 ≤ s → s % 3 = 1 → IsTerm s) :
  (∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
    ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)
```

- `A234429.difference_eq` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.difference_eq
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4))
  (n : ℕ) :
  (((A234429.coefficients n - if 1 ≤ n then A234429.coefficients (n - 1) else 0) -
        if 1 ≤ n then A234429.coefficients (n - 1) else 0) +
      if 2 ≤ n then A234429.coefficients (n - 2) else 0) =
    (((((if n = 5 then 1 else 0) + if n = 5 then 1 else 0) - if n = 4 then 1 else 0) - if n = 3 then 1 else 0) -
        if n = 2 then 1 else 0) +
      4 * if n = 1 then 1 else 0
```

- `A234429.initial_pair` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.initial_pair
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)) :
  a 4 = 10 ∧ a 5 = 13
```

- `A234429.linear_tail` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.linear_tail
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4))
  (k : ℕ) : a (k + 4) = 3 * k + 10 ∧ a (k + 5) = 3 * k + 13
```

- `A234429.every_admissible` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.every_admissible
  (h :
    (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4))
  {s : ℕ} (hs : 10 ≤ s) (hr : s % 3 = 1) : IsTerm s
```

- `A234429.iterSquare_eq` · line 223 · verified · axioms `propext`

```lean
A234429.iterSquare_eq (m e x : ℕ) : A234429.iterSquare m e x = x ^ 2 ^ e % m
```

- `A234429.proth_prime` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.proth_prime (k e a : ℕ) (hk : 0 < k) (hb : k < 2 ^ (e + 1))
  (h : A234429.iterSquare (k * 2 ^ (e + 1) + 1) e (a ^ k) = k * 2 ^ (e + 1)) : Nat.Prime (k * 2 ^ (e + 1) + 1)
```

- `A234429.validCertificate_sound` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.validCertificate_sound (s : ℕ) (c : A234429.Certificate) (h : A234429.validCertificate s c = true) : IsTerm s
```

- `A234429.checkBatch_sound` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.checkBatch_sound (s : ℕ) (cs : List A234429.Certificate) (h : A234429.checkBatch s cs = true) (i : ℕ)
  (hi : i < cs.length) : IsTerm (s + 3 * i)
```

- `A234429.certified_10_103` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_10_103 (i : ℕ) (hi : i < 32) : IsTerm (10 + 3 * i)
```

- `A234429.certified_106_199` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_106_199 (i : ℕ) (hi : i < 32) : IsTerm (106 + 3 * i)
```

- `A234429.certified_202_295` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_202_295 (i : ℕ) (hi : i < 32) : IsTerm (202 + 3 * i)
```

- `A234429.certified_298_391` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_298_391 (i : ℕ) (hi : i < 32) : IsTerm (298 + 3 * i)
```

- `A234429.certified_394_487` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_394_487 (i : ℕ) (hi : i < 32) : IsTerm (394 + 3 * i)
```

- `A234429.certified_490_583` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_490_583 (i : ℕ) (hi : i < 32) : IsTerm (490 + 3 * i)
```

- `A234429.certified_586_679` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_586_679 (i : ℕ) (hi : i < 32) : IsTerm (586 + 3 * i)
```

- `A234429.certified_682_775` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_682_775 (i : ℕ) (hi : i < 32) : IsTerm (682 + 3 * i)
```

- `A234429.certified_778_871` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_778_871 (i : ℕ) (hi : i < 32) : IsTerm (778 + 3 * i)
```

- `A234429.certified_874_967` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_874_967 (i : ℕ) (hi : i < 32) : IsTerm (874 + 3 * i)
```

- `A234429.certified_970_1063` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_970_1063 (i : ℕ) (hi : i < 32) : IsTerm (970 + 3 * i)
```

- `A234429.certified_1066_1159` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1066_1159 (i : ℕ) (hi : i < 32) : IsTerm (1066 + 3 * i)
```

- `A234429.certified_1162_1255` · line 483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1162_1255 (i : ℕ) (hi : i < 32) : IsTerm (1162 + 3 * i)
```

- `A234429.certified_1258_1351` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1258_1351 (i : ℕ) (hi : i < 32) : IsTerm (1258 + 3 * i)
```

- `A234429.certified_1354_1447` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1354_1447 (i : ℕ) (hi : i < 32) : IsTerm (1354 + 3 * i)
```

- `A234429.certified_1450_1543` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1450_1543 (i : ℕ) (hi : i < 32) : IsTerm (1450 + 3 * i)
```

- `A234429.certified_1546_1600` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_1546_1600 (i : ℕ) (hi : i < 19) : IsTerm (1546 + 3 * i)
```

- `A234429.certified_through_1600` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.certified_through_1600 (s : ℕ) (hs : 10 ≤ s) (hb : s ≤ 1600) (hm : s % 3 = 1) : IsTerm s
```

- `A234429.decimal_split` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_split (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10)
```

- `A234429.decimal_join` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_join (a b k : ℕ) (hb : b < 10 ^ k) : digitSum (a * 10 ^ k + b) = digitSum a + digitSum b
```

- `A234429.decimal_complement` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_complement (k n t : ℕ) (h : n + t + 1 = 10 ^ k) : digitSum n + digitSum t = 9 * k
```

- `A234429.square_blocks` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.square_blocks (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hcross : 2 * u * v ≤ 10 ^ k) (hlow : v ^ 2 < 10 ^ k) :
  (u * 10 ^ k - v) ^ 2 = ((u ^ 2 - 1) * 10 ^ k + (10 ^ k - 2 * u * v)) * 10 ^ k + v ^ 2
```

- `A234429.square_block_sum` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.square_block_sum (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hcross : 2 * u * v ≤ 10 ^ k) (hlow : v ^ 2 < 10 ^ k) :
  digitSum ((u * 10 ^ k - v) ^ 2) + digitSum (2 * u * v - 1) = 9 * k + digitSum (u ^ 2 - 1) + digitSum (v ^ 2)
```

- `A234429.separated_square` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separated_square (z j : ℕ) (h1 : 2 * z < 10 ^ j) (h2 : z ^ 2 < 10 ^ j) :
  digitSum ((10 ^ j + z) ^ 2) = 1 + digitSum (2 * z) + digitSum (z ^ 2)
```

- `A234429.two_blocks` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.two_blocks (u k : ℕ) (hu : 0 < u) (hk : 2 ≤ 10 ^ k) :
  digitSum (2 * (u * 10 ^ k - 1)) + 1 = digitSum (2 * u - 1) + 9 * k
```

- `A234429.shifted_square` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.shifted_square (u k j : ℕ) (hu : 0 < u) (hk : 2 * u ≤ 10 ^ k) (h1 : 2 * (u * 10 ^ k - 1) < 10 ^ j)
  (h2 : (u * 10 ^ k - 1) ^ 2 < 10 ^ j) : digitSum ((10 ^ j + (u * 10 ^ k - 1)) ^ 2) = 18 * k + digitSum (u ^ 2 - 1) + 1
```

- `A234429.prime_avoidance` · line 681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_avoidance (u k j Q : ℕ) (hu : 0 < u) (hk : 0 < k) (hj : 0 < j) (hQ : 0 < Q) (hdiv : Q.factorial ∣ j)
  (hsmooth : ∀ (r : ℕ), Nat.Prime r → r ∣ u → r ∣ 10) : (10 ^ j + (u * 10 ^ k - 1)).Coprime Q
```

- `A234429.rough_shift` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_shift (u k Q B : ℕ) (hu : 0 < u) (hk : 0 < k) (hQ : 0 < Q) (hs : u ∣ 10 ^ 7) (hcross : 2 * u ≤ 10 ^ k) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = 18 * k + digitSum (u ^ 2 - 1) + 1
```

- `A234429.admissible_offsets` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.admissible_offsets {s : ℕ} (h : s % 3 = 1) :
  ∃ u c, 0 < u ∧ u ≤ 78125 ∧ u ∣ 10 ^ 7 ∧ digitSum (u ^ 2 - 1) + 1 = c ∧ c ≤ 34 ∧ s % 18 = c % 18
```

- `A234429.large_rough_square` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.large_rough_square (s Q B : ℕ) (hs : 142 ≤ s) (hm : s % 3 = 1) (hQ : 0 < Q) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.separated_square_of` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separated_square_of (A z j : ℕ) (h1 : 2 * A * z < 10 ^ j) (h2 : z ^ 2 < 10 ^ j) :
  digitSum ((A * 10 ^ j + z) ^ 2) = digitSum (A ^ 2) + digitSum (2 * A * z) + digitSum (z ^ 2)
```

- `A234429.shifted_square_general` · line 756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.shifted_square_general (A u k j : ℕ) (hA : 0 < A) (hu : 0 < u) (h1 : 2 * A * u ≤ 10 ^ k)
  (h2 : 2 * A ^ 2 ≤ 10 ^ k) (h3 : 2 * A * (u * 10 ^ k - A) < 10 ^ j) (h4 : (u * 10 ^ k - A) ^ 2 < 10 ^ j) :
  digitSum ((A * 10 ^ j + (u * 10 ^ k - A)) ^ 2) + digitSum (2 * A ^ 2 - 1) =
    18 * k + digitSum (u ^ 2 - 1) + 2 * digitSum (A ^ 2)
```

- `A234429.separated_coprime` · line 775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separated_coprime (A z j Q : ℕ) (hj : 0 < j) (hQ : 0 < Q) (hjQ : Q.factorial ∣ j) (hz : z.Coprime 10)
  (hsm : ∀ (r : ℕ), Nat.Prime r → r ∣ A + z → r ∣ 10) : (A * 10 ^ j + z).Coprime Q
```

- `A234429.rough_separated` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_separated (A z Q B : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hz : z.Coprime 10)
  (hsm : ∀ (r : ℕ), Nat.Prime r → r ∣ A + z → r ∣ 10) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = digitSum (A ^ 2) + digitSum (2 * A * z) + digitSum (z ^ 2)
```

- `A234429.rough_general` · line 810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_general (A u k Q B : ℕ) (hA : 0 < A) (hu : 0 < u) (hk : 0 < k) (hQ : 0 < Q) (hAc : A.Coprime 10)
  (hus : u ∣ 10 ^ 7) (h1 : 2 * A * u ≤ 10 ^ k) (h2 : 2 * A ^ 2 ≤ 10 ^ k) :
  ∃ x,
    B < x ∧
      x.Coprime Q ∧ digitSum (x ^ 2) + digitSum (2 * A ^ 2 - 1) = 18 * k + digitSum (u ^ 2 - 1) + 2 * digitSum (A ^ 2)
```

- `A234429.rough_residue` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_residue (A u d s Q B : ℕ) (hA : 0 < A) (hu : 0 < u) (hQ : 0 < Q) (ha : A.Coprime 10)
  (hsmooth : u ∣ 10 ^ 7) (hd : d + digitSum (2 * A ^ 2 - 1) = digitSum (u ^ 2 - 1) + 2 * digitSum (A ^ 2))
  (hb1 : 2 * A * u ≤ 100) (hb2 : 2 * A ^ 2 ≤ 100) (hs : 36 + d ≤ s) (hres : s % 18 = d % 18) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.rough_square_from_37` · line 857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_square_from_37 (s Q B : ℕ) (hs : 37 ≤ s) (hm : s % 3 = 1) (hQ : 0 < Q) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.small_rough` · line 868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.small_rough (u v s Q B : ℕ) (hu : 0 < u) (hQ : 0 < Q) (hv : v.Coprime 10) (hs : u + v ∣ 10 ^ 7)
  (hval : digitSum (u ^ 2) + digitSum (2 * u * v) + digitSum (v ^ 2) = s) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.rough_square_from_13` · line 876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_square_from_13 (s Q B : ℕ) (hs : 13 ≤ s) (hm : s % 3 = 1) (hQ : 0 < Q) :
  ∃ x, B < x ∧ x.Coprime Q ∧ digitSum (x ^ 2) = s
```

- `A234429.fixed_factor` · line 895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.fixed_factor (u k : ℕ) (hu : 0 < u) (hk : 0 < k) (h : (10 * u - 1).totient ∣ k) :
  ¬Nat.Prime (u * 10 ^ (k + 1) - 1)
```

- `A234429.finite_templates_miss` · line 925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.finite_templates_miss (U : Finset ℕ) (hu : ∀ u ∈ U, 0 < u) :
  ∃ M, 0 < M ∧ ∀ (t : ℕ), 0 < t → ∀ u ∈ U, ¬Nat.Prime (u * 10 ^ (M * t + 1) - 1)
```

- `A234429.centered_append` · line 943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.centered_append (k n d : ℕ) (hd : d < 10) :
  A234429.centered (k + 1) (n * 10 + d) = A234429.centered k n + (2 * ↑d - 9)
```

- `A234429.sum_decimal_blocks` · line 951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sum_decimal_blocks (f : ℕ → ℤ) (N : ℕ) :
  ∑ x ∈ range (N * 10), f x = ∑ n ∈ range N, ∑ d ∈ range 10, f (n * 10 + d)
```

- `A234429.digit_moment_two` · line 958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_moment_two (x : ℤ) : ∑ d ∈ range 10, (x + (2 * ↑d - 9)) ^ 2 = 10 * x ^ 2 + 330
```

- `A234429.digit_moment_four` · line 963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_moment_four (x : ℤ) : ∑ d ∈ range 10, (x + (2 * ↑d - 9)) ^ 4 = 10 * x ^ 4 + 1980 * x ^ 2 + 19338
```

- `A234429.block_second_moment` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_second_moment (k : ℕ) : ∑ n ∈ range (10 ^ k), A234429.centered k n ^ 2 = 10 ^ k * (33 * ↑k)
```

- `A234429.block_fourth_moment` · line 980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_fourth_moment (k : ℕ) :
  5 * ∑ n ∈ range (10 ^ k), A234429.centered k n ^ 4 = 10 ^ k * (16335 * ↑k ^ 2 - 6666 * ↑k)
```

- `A234429.badBlocks_bound` · line 996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.badBlocks_bound (k t : ℕ) : #(A234429.badBlocks k t) * t ^ 4 ≤ 3267 * k ^ 2 * 10 ^ k
```

- `A234429.size_for_window` · line 1024 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.size_for_window (t : ℕ) : (t + 5) ^ 2 ≤ 10 ^ (t + 2)
```

- `A234429.prime_window_size` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_window_size (t : ℕ) : 10 ^ (t + 5) ≤ 100 * (t + 5) * #(A234429.primeWindow t)
```

- `A234429.same_quotient` · line 1109 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.same_quotient (a b N : ℕ) (hN : 0 < N) (h : a / N = b / N) : b - a < N
```

- `A234429.high_block_inj_le` · line 1116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.high_block_inj_le (p q N : ℕ) (hp : N ≤ 1000 * p) (hN : 0 < N) (hpq : p ≤ q) (hr : p % 1000 = q % 1000)
  (hb : p ^ 2 / N = q ^ 2 / N) : p = q
```

- `A234429.low_block_inj_le` · line 1126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.low_block_inj_le (p q k : ℕ) (hpq : p ≤ q) (hp : p.Coprime 10) (hr : p % 20 = q % 20)
  (hh : 2 * p / 10 ^ k = 2 * q / 10 ^ k) (hb : p ^ 2 % 10 ^ k = q ^ 2 % 10 ^ k) : p = q
```

- `A234429.window_facts` · line 1153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.window_facts {t p : ℕ} (hp : p ∈ A234429.primeWindow t) :
  Nat.Prime p ∧ p < 10 ^ (t + 5) ∧ 10 ^ (t + 5) ≤ 1000 * p ∧ p.Coprime 10
```

- `A234429.high_filter_size` · line 1173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.high_filter_size (t : ℕ) (S : Finset ℕ) : #({p ∈ A234429.primeWindow t | p ^ 2 / 10 ^ (t + 5) ∈ S}) ≤ 1000 * #S
```

- `A234429.low_filter_size` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.low_filter_size (t : ℕ) (S : Finset ℕ) : #({p ∈ A234429.primeWindow t | p ^ 2 % 10 ^ (t + 5) ∈ S}) ≤ 40 * #S
```

- `A234429.good_blocks` · line 1212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.good_blocks (t T : ℕ) (hT : 400000000 * (t + 5) ^ 3 < T ^ 4) :
  ∃ p ∈ A234429.primeWindow t,
    p ^ 2 / 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T ∧ p ^ 2 % 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T
```

- `A234429.nearby_prime_square` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.nearby_prime_square (t T : ℕ) (hT : 400000000 * (t + 5) ^ 3 < T ^ 4) :
  ∃ p, Nat.Prime p ∧ |↑(digitSum (p ^ 2)) - 9 * (↑t + 5)| < ↑T
```

- `A234429.block_sum_real` · line 1279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_sum_real (f : ℕ → ℝ) (N : ℕ) : ∑ x ∈ range (N * 10), f x = ∑ n ∈ range N, ∑ d ∈ range 10, f (n * 10 + d)
```

- `A234429.digit_exp_pair` · line 1286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_exp_pair (u v : ℝ) (hv : v ^ 2 ≤ 81) : rexp (u * v) + rexp (-(u * v)) ≤ 2 * rexp (81 * u ^ 2 / 2)
```

- `A234429.digit_exp_bound` · line 1293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.digit_exp_bound (u : ℝ) : ∑ d ∈ range 10, rexp (u * (2 * ↑d - 9)) ≤ 10 * rexp (81 * u ^ 2 / 2)
```

- `A234429.block_exp_bound` · line 1303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_exp_bound (k : ℕ) (u : ℝ) :
  ∑ n ∈ range (10 ^ k), rexp (u * ↑(A234429.centered k n)) ≤ 10 ^ k * rexp (↑k * (81 * u ^ 2 / 2))
```

- `A234429.abs_exp_le_pair` · line 1328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.abs_exp_le_pair {u : ℝ} (hu : 0 ≤ u) (t : ℕ) (z : ℤ) (hz : t ≤ z.natAbs) :
  rexp (u * ↑t) ≤ rexp (u * ↑z) + rexp (-u * ↑z)
```

- `A234429.block_exp_tail` · line 1340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.block_exp_tail (k T : ℕ) (hk : 0 < k) : ↑(#(A234429.badBlocks k T)) ≤ 2 * 10 ^ k * rexp (-↑T ^ 2 / (162 * ↑k))
```

- `A234429.prime_outside_blocks` · line 1368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_outside_blocks (t : ℕ) (S : Finset ℕ) (hc : 1040 * #S < #(A234429.primeWindow t)) :
  ∃ p ∈ A234429.primeWindow t, p ^ 2 / 10 ^ (t + 5) ∉ S ∧ p ^ 2 % 10 ^ (t + 5) ∉ S
```

- `A234429.gaussian_good_blocks` · line 1387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.gaussian_good_blocks (t T : ℕ) (hT : 162 * (↑t + 5) * Real.log (208000 * (↑t + 5)) < ↑T ^ 2) :
  ∃ p ∈ A234429.primeWindow t,
    p ^ 2 / 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T ∧ p ^ 2 % 10 ^ (t + 5) ∉ A234429.badBlocks (t + 5) T
```

- `A234429.gaussian_nearby_prime_square` · line 1411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.gaussian_nearby_prime_square (t T : ℕ) (hT : 162 * (↑t + 5) * Real.log (208000 * (↑t + 5)) < ↑T ^ 2) :
  ∃ p, Nat.Prime p ∧ |↑(digitSum (p ^ 2)) - 9 * (↑t + 5)| < ↑T
```

- `A234429.moment_sample` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.moment_sample (i : ℕ) :
  ∃ s,
    IsTerm s ∧
      9 * (1000000000 * (i + 1) ^ 4) < s + 1000000000 * (i + 1) ^ 3 ∧
        s < 9 * (1000000000 * (i + 1) ^ 4) + 1000000000 * (i + 1) ^ 3
```

- `A234429.samples_strict` · line 1471 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.samples_strict {f : ℕ → ℕ}
  (h :
    ∀ (i : ℕ),
      9 * (1000000000 * (i + 1) ^ 4) < f i + 1000000000 * (i + 1) ^ 3 ∧
        f i < 9 * (1000000000 * (i + 1) ^ 4) + 1000000000 * (i + 1) ^ 3) :
  StrictMono f
```

- `A234429.term_set_infinite` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.term_set_infinite : (Set.ofPred IsTerm).Infinite
```

- `A234429.quartic_bound` · line 1489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.quartic_bound (i : ℕ) : a (i + 1) ≤ 10000000000 * (i + 1) ^ 4
```

- `A234429.tail_step` · line 1499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.tail_step (k : ℕ) : a (k + 4) + 3 ≤ a (k + 1 + 4)
```

- `A234429.tail_lower_bound` · line 1511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.tail_lower_bound (k : ℕ) : 10 + 3 * k ≤ a (k + 4)
```

- `A234429.excess_monotone` · line 1516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.excess_monotone : Monotone fun k => a (k + 4) - (10 + 3 * k)
```

- `A234429.verified_prefix` · line 1526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.verified_prefix (k : ℕ) (hk : k ≤ 530) : a (k + 4) = 10 + 3 * k
```

- `A234429.verified_recurrence` · line 1529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.verified_recurrence (n : ℕ) (hlo : 5 < n) (hhi : n ≤ 534) : ↑(a n) = 2 * ↑(a (n - 1)) - ↑(a (n - 2))
```

- `A234429.main_iff_arbitrarily_long_prefixes` · line 1539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.main_iff_arbitrarily_long_prefixes :
  (∀ (n : ℕ),
        5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
      ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4) ↔
    ∀ (b : ℕ), ∃ k ≥ b, a (k + 4) = 10 + 3 * k
```

- `A234429.prime_square_suffix` · line 1564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_square_suffix (x j B : ℕ) (hc : x.Coprime 90) (hx : x ^ 2 < 10 ^ j) :
  ∃ p,
    B < p ∧
      Nat.Prime p ∧
        p ^ 2 % 10 ^ j = x ^ 2 ∧ digitSum (x ^ 2) < digitSum (p ^ 2) ∧ digitSum (p ^ 2) ≡ digitSum (x ^ 2) [MOD 9]
```

- `A234429.attainable_suffix` · line 1582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.attainable_suffix (s B : ℕ) (hs : 13 ≤ s) (hm : s % 3 = 1) :
  ∃ p j, B < p ∧ Nat.Prime p ∧ digitSum (p ^ 2 % 10 ^ j) = s ∧ s < digitSum (p ^ 2) ∧ digitSum (p ^ 2) ≡ s [MOD 9]
```

- `A234429.main_of_suffix_descent` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.main_of_suffix_descent
  (h :
    ∀ (p j : ℕ),
      Nat.Prime p →
        13 ≤ digitSum (p ^ 2 % 10 ^ j) →
          digitSum (p ^ 2 % 10 ^ j) % 3 = 1 →
            digitSum (p ^ 2 % 10 ^ j) < digitSum (p ^ 2) →
              digitSum (p ^ 2) ≡ digitSum (p ^ 2 % 10 ^ j) [MOD 9] → IsTerm (digitSum (p ^ 2 % 10 ^ j))) :
  (∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
    ((X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)
```

- `A234429.blockVal_sum` · line 1611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.blockVal_sum (k : ℕ) (l : List ℕ) (hb : ∀ d ∈ l, d < 10 ^ k) :
  digitSum (A234429.blockVal (10 ^ k) l) = (List.map digitSum l).sum
```

- `A234429.blockVal_lt` · line 1619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.blockVal_lt (B : ℕ) (l : List ℕ) (_hB : 0 < B) (hb : ∀ d ∈ l, d < B) : A234429.blockVal B l < B ^ l.length
```

- `A234429.balanced_polynomial_add` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_polynomial_add (B : ℕ) (hB : 2 ≤ B) : A234429.balancedPoly B + (B + 1) = B ^ 4 + B ^ 2
```

- `A234429.balanced_linear_value` · line 1635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_linear_value (B w : ℕ) (hB : 2 ≤ B) (hw : 0 < w) (hwB : w < B) :
  w * A234429.balancedPoly B = A234429.blockVal B [B - w, B - w - 1, w - 1, 0, w]
```

- `A234429.balanced_linear` · line 1642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_linear (k w : ℕ) (hw : 0 < w) (hwB : w < 10 ^ k) :
  digitSum (w * A234429.balancedPoly (10 ^ k)) = 18 * k
```

- `A234429.balanced_square_value` · line 1657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_square_value (B v : ℕ) (hv : 0 < v) (hvB : 2 * v < B) :
  v * A234429.balancedPoly B ^ 2 = A234429.blockVal B (A234429.squareBlockList B v)
```

- `A234429.decimal_pred` · line 1667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.decimal_pred (n : ℕ) (hn : n % 10 ≠ 0) : digitSum n = digitSum (n - 1) + 1
```

- `A234429.balanced_square` · line 1671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_square (k v : ℕ) (hv : 0 < v) (hvB : 2 * v < 10 ^ k) (h1 : v % 10 ≠ 0) (h2 : 2 * v % 10 ≠ 0) :
  digitSum (v * A234429.balancedPoly (10 ^ k) ^ 2) = 36 * k
```

- `A234429.balanced_square_lt` · line 1688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_square_lt (k v : ℕ) (hv : 0 < v) (hvB : 2 * v < 10 ^ k) :
  v * A234429.balancedPoly (10 ^ k) ^ 2 < (10 ^ k) ^ 9
```

- `A234429.progression_digit_sum` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.progression_digit_sum (A t k : ℕ) (hA : 0 < A) (ht : t % 10 = 1) (hq : 2 * t ^ 2 < 10 ^ k)
  (hw : 2 * A * t < 10 ^ k) :
  digitSum ((A * (10 ^ k) ^ 9 + t * A234429.balancedPoly (10 ^ k)) ^ 2) = digitSum (A ^ 2) + 54 * k
```

- `A234429.balanced_mod_ten` · line 1725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.balanced_mod_ten (k : ℕ) (hk : 0 < k) : A234429.balancedPoly (10 ^ k) ≡ 9 [MOD 10]
```

- `A234429.progression_reduced` · line 1736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.progression_reduced (A k : ℕ) (hk : 0 < k) (hA : A ∣ 10 ^ 40) :
  (A * (10 ^ k) ^ 9 + A234429.balancedPoly (10 ^ k)).Coprime (10 * A234429.balancedPoly (10 ^ k))
```

- `A234429.progression_offsets` · line 1752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.progression_offsets (s : ℕ) (hs : 1600 < s) (hm : s % 3 = 1) :
  ∃ A k, 0 < A ∧ A ≤ 10 ^ 12 ∧ A ∣ 10 ^ 40 ∧ 27 ≤ k ∧ digitSum (A ^ 2) ≤ 106 ∧ digitSum (A ^ 2) + 54 * k = s
```

- `A234429.room_for_progression` · line 1829 · verified · axioms `Quot.sound`, `propext`

```lean
A234429.room_for_progression (k : ℕ) (hk : 27 ≤ k) :
  10 ^ 11 ≤ 10 ^ ((k - 4) / 2) ∧ 1000 * (10 ^ ((k - 4) / 2)) ^ 2 ≤ 10 ^ k
```

- `A234429.same_sum_progression` · line 1836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.same_sum_progression (s : ℕ) (hs : 1600 < s) (hm : s % 3 = 1) :
  ∃ a d k,
    27 ≤ k ∧
      54 * k ≤ s ∧
        s ≤ 54 * k + 106 ∧
          a.Coprime d ∧ 0 < d ∧ ∀ i < 10 ^ ((k - 4) / 2), a + d * i < (10 ^ k) ^ 10 ∧ digitSum ((a + d * i) ^ 2) = s
```

- `A234429.residue_rough_index` · line 1884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.residue_rough_index (a d z : ℕ) (hc : a.Coprime d) :
  ∃ i ≤ primorial z, ∀ (p : ℕ), Nat.Prime p → p ≤ z → ¬p ∣ a + d * i
```

- `A234429.bounded_rough_witness` · line 1910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.bounded_rough_witness (s : ℕ) (hs : 1600 < s) (hm : s % 3 = 1) :
  ∃ x < 10 ^ (s / 5), digitSum (x ^ 2) = s ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ x → s ≤ 108 * p + 376
```

- `A234429.affine_residue` · line 1932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.affine_residue (a d m : ℕ) (hm : 0 < m) (hc : d.Coprime m) : ∃ v, ∀ (i : ℕ), m ∣ a + d * i ↔ i ≡ v [MOD m]
```

- `A234429.divisorCount_approx` · line 1955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.divisorCount_approx (a d L m : ℕ) (hm : 0 < m) (hc : d.Coprime m) :
  |↑(A234429.divisorCount a d L m) - ↑L / ↑m| ≤ 1
```

- `A234429.mem_smallSets` · line 1978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.mem_smallSets {S T : Finset ℕ} {r : ℕ} : T ∈ A234429.smallSets S r ↔ T ⊆ S ∧ #T ≤ r
```

- `A234429.slice_sum` · line 1981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.slice_sum (S : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) :
  ∑ T ∈ A234429.smallSets S r, f #T = ∑ j ∈ range (r + 1), ↑((#S).choose j) * f j
```

- `A234429.smallSets_card_bound` · line 1999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.smallSets_card_bound (S : Finset ℕ) (r z : ℕ) (hs : #S ≤ z) (hz : 1 ≤ z) :
  #(A234429.smallSets S r) ≤ (r + 1) * z ^ r
```

- `A234429.rowProduct_dvd` · line 2015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rowProduct_dvd (T : Finset ℕ) (m : ℕ) (hpr : ∀ p ∈ T, Nat.Prime p) : A234429.rowProduct T ∣ m ↔ ∀ p ∈ T, p ∣ m
```

- `A234429.bonferroni_row` · line 2037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.bonferroni_row (S : Finset ℕ) (r m : ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) (hr : Odd r) :
  (∑ T ∈ A234429.smallSets S r, if A234429.rowProduct T ∣ m then (-1) ^ #T else 0) ≤ if ∀ p ∈ S, ¬p ∣ m then 1 else 0
```

- `A234429.euler_products` · line 2080 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.euler_products (z : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ z + 1) :
  1 / (↑z + 1) ≤ ∏ p ∈ S, (1 - (↑p)⁻¹) ∧ ∏ p ∈ S, (1 + 2 * (↑p)⁻¹) ≤ (↑z + 2) ^ 2
```

- `A234429.full_weight` · line 2124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.full_weight (S : Finset ℕ) : ∑ T ∈ S.powerset, A234429.signedWeight T = ∏ p ∈ S, (1 - (↑p)⁻¹)
```

- `A234429.weighted_abs` · line 2131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.weighted_abs (T : Finset ℕ) : |A234429.signedWeight T| = A234429.inverseWeight T
```

- `A234429.scale_weight` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.scale_weight (T : Finset ℕ) : 2 ^ #T * A234429.inverseWeight T = ∏ p ∈ T, 2 * (↑p)⁻¹
```

- `A234429.sieve_tail` · line 2141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sieve_tail (z r : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ z + 1) :
  1 / (↑z + 1) - (↑z + 2) ^ 2 / 2 ^ r ≤ ∑ T ∈ A234429.smallSets S r, A234429.signedWeight T
```

- `A234429.sieve_count_lower` · line 2169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sieve_count_lower (a d L r : ℕ) (S : Finset ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, d.Coprime p)
  (hr : Odd r) (hmiss : ∀ i < L, ∃ p ∈ S, p ∣ a + d * i) :
  ↑L * ∑ T ∈ A234429.smallSets S r, A234429.signedWeight T ≤ ↑(#(A234429.smallSets S r))
```

- `A234429.sieve_survivor` · line 2206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sieve_survivor (a d L z r : ℕ) (hcop : a.Coprime d) (hr : Odd r)
  (h : ↑(r + 1) * (↑z + 1) ^ r < ↑L * (1 / (↑z + 1) - (↑z + 2) ^ 2 / 2 ^ r)) :
  ∃ i < L, ∀ (p : ℕ), Nat.Prime p → p ≤ z + 1 → ¬p ∣ a + d * i
```

- `A234429.brun_power_parameter` · line 2238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.brun_power_parameter (v : ℕ) : (4 * v + 6) * (2 ^ v) ^ (4 * v + 5) * (2 * 2 ^ v) ≤ 2 ^ (10 * (v + 1) ^ 2)
```

- `A234429.rough_progression_index` · line 2246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.rough_progression_index (a d L v : ℕ) (hcop : a.Coprime d) (hL : 2 ^ (10 * (v + 1) ^ 2) < L) :
  ∃ i < L, ∀ (p : ℕ), Nat.Prime p → p ≤ 2 ^ v → ¬p ∣ a + d * i
```

- `A234429.exponential_rough_witness` · line 2280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.exponential_rough_witness (s v : ℕ) (hs : 2000 * (v + 1) ^ 2 ≤ s) (hm : s % 3 = 1) :
  ∃ x < 10 ^ (s / 5), digitSum (x ^ 2) = s ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ x → 2 ^ v < p
```

### [`series.lean`](lean/series.lean)

**verified (not standalone, imports `model.lean`).**

- `A234429.series_criterion` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.series_criterion (f : ℕ → ℤ) :
  (X - 1) ^ 2 * mk f = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4) ↔
    ∀ (n : ℕ),
      (((f n - if 1 ≤ n then f (n - 1) else 0) - if 1 ≤ n then f (n - 1) else 0) + if 2 ≤ n then f (n - 2) else 0) =
        (((((if n = 5 then 1 else 0) + if n = 5 then 1 else 0) - if n = 4 then 1 else 0) - if n = 3 then 1 else 0) -
            if n = 2 then 1 else 0) +
          ((((if n = 1 then 1 else 0) + if n = 1 then 1 else 0) + if n = 1 then 1 else 0) + if n = 1 then 1 else 0)
```

- `A234429.first_five` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.first_five : a 1 = 4 ∧ a 2 = 7 ∧ a 3 = 9 ∧ a 4 = 10 ∧ a 5 = 13
```

- `A234429.of_recurrence` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.of_recurrence
  (hr :
    ∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) :
  (∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
    ((X - 1) ^ 2 * mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)
```

- `A234429.main_of_coverage` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.main_of_coverage (hc : ∀ (s : ℕ), 10 ≤ s → s % 3 = 1 → IsTerm s) :
  (∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
    ((X - 1) ^ 2 * mk fun n => if n = 0 then 0 else ↑(a n)) = X * (2 * X ^ 4 - X ^ 3 - X ^ 2 - X + 4)
```

### [`sieve.lean`](lean/sieve.lean)

**verified (not standalone, imports `progressions.lean`).**

- `A234429.residue_rough_index` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.residue_rough_index (a d z : ℕ) (hc : a.Coprime d) :
  ∃ i ≤ primorial z, ∀ (p : ℕ), Nat.Prime p → p ≤ z → ¬p ∣ a + d * i
```

- `A234429.bounded_rough_witness` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.bounded_rough_witness (s : ℕ) (hs : 1600 < s) (hm : s % 3 = 1) :
  ∃ x < 10 ^ (s / 5), digitSum (x ^ 2) = s ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ x → s ≤ 108 * p + 376
```

### [`sieve_weights.lean`](lean/sieve_weights.lean)

**verified (not standalone, imports `bonferroni.lean`).**

- `A234429.euler_products` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.euler_products (z : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ z + 1) :
  1 / (↑z + 1) ≤ ∏ p ∈ S, (1 - (↑p)⁻¹) ∧ ∏ p ∈ S, (1 + 2 * (↑p)⁻¹) ≤ (↑z + 2) ^ 2
```

- `A234429.full_weight` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.full_weight (S : Finset ℕ) : ∑ T ∈ S.powerset, A234429.signedWeight T = ∏ p ∈ S, (1 - (↑p)⁻¹)
```

- `A234429.weighted_abs` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.weighted_abs (T : Finset ℕ) : |A234429.signedWeight T| = A234429.inverseWeight T
```

- `A234429.scale_weight` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.scale_weight (T : Finset ℕ) : 2 ^ #T * A234429.inverseWeight T = ∏ p ∈ T, 2 * (↑p)⁻¹
```

- `A234429.sieve_tail` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.sieve_tail (z r : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ z + 1) :
  1 / (↑z + 1) - (↑z + 2) ^ 2 / 2 ^ r ≤ ∑ T ∈ A234429.smallSets S r, A234429.signedWeight T
```

### [`square_sieve.lean`](lean/square_sieve.lean)

**verified (not standalone, imports `sieve_weights.lean`).**

- `A234429.separate_large_primes` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.separate_large_primes (x : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ x < p ∧ p ≤ x ^ 2) :
  ∑ p ∈ S, x ^ 2 / p ≤ x ^ 2
```

- `A234429.square_interval_reciprocals` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.square_interval_reciprocals (x : ℕ) (hx : 0 < x) (S : Finset ℕ)
  (hs : ∀ p ∈ S, Nat.Prime p ∧ x < p ∧ p ≤ x ^ 2) : ∑ p ∈ S, (↑p)⁻¹ ≤ 2
```

- `A234429.interval_weight_control` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.interval_weight_control (S : Finset ℕ) (hp : ∀ p ∈ S, 2 ≤ p) (c : ℝ) (hc : ∑ p ∈ S, (↑p)⁻¹ ≤ c) :
  ∏ p ∈ S, (1 + 2 * (↑p)⁻¹) ≤ rexp (2 * c) ∧ (rexp (2 * c))⁻¹ ≤ ∏ p ∈ S, (1 - (↑p)⁻¹)
```

### [`suffix.lean`](lean/suffix.lean)

**verified (not standalone, imports `blocks.lean`, `series.lean`).**

- `A234429.prime_square_suffix` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.prime_square_suffix (x j B : ℕ) (hc : x.Coprime 90) (hx : x ^ 2 < 10 ^ j) :
  ∃ p,
    B < p ∧
      Nat.Prime p ∧
        p ^ 2 % 10 ^ j = x ^ 2 ∧ digitSum (x ^ 2) < digitSum (p ^ 2) ∧ digitSum (p ^ 2) ≡ digitSum (x ^ 2) [MOD 9]
```

- `A234429.attainable_suffix` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.attainable_suffix (s B : ℕ) (hs : 13 ≤ s) (hm : s % 3 = 1) :
  ∃ p j, B < p ∧ Nat.Prime p ∧ digitSum (p ^ 2 % 10 ^ j) = s ∧ s < digitSum (p ^ 2) ∧ digitSum (p ^ 2) ≡ s [MOD 9]
```

- `A234429.main_of_suffix_descent` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A234429.main_of_suffix_descent
  (h :
    ∀ (p j : ℕ),
      Nat.Prime p →
        13 ≤ digitSum (p ^ 2 % 10 ^ j) →
          digitSum (p ^ 2 % 10 ^ j) % 3 = 1 →
            digitSum (p ^ 2 % 10 ^ j) < digitSum (p ^ 2) →
              digitSum (p ^ 2) ≡ digitSum (p ^ 2 % 10 ^ j) [MOD 9] → IsTerm (digitSum (p ^ 2 % 10 ^ j))) :
  (∀ (n : ℕ),
      5 < n → ↑(OMA.S_oeis_a234429.a n) = 2 * ↑(OMA.S_oeis_a234429.a (n - 1)) - ↑(OMA.S_oeis_a234429.a (n - 2))) ∧
    ((PowerSeries.X - 1) ^ 2 * PowerSeries.mk fun n => if n = 0 then 0 else ↑(a n)) =
      PowerSeries.X * (2 * PowerSeries.X ^ 4 - PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - PowerSeries.X + 4)
```

## Beaten and unfiled work

- [`oeis-a234429.lean`](unfiled/oeis-a234429.lean) · unfiled · Proof attempt for A234429: Numbers which are the digital sum of the square of some prime. · `type_of% @OMA.S_oeis_a234429.main` · **rejected · unsolved goals** · axioms unavailable · Unknown (no submission recorded)
