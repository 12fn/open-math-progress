# wp-is-509-203-the-lowest-riesel-number.R1.H1

[Left to Solve](https://lefttosolve.com/p/wp-is-509-203-the-lowest-riesel-number.R1.H1)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T13:08:13Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Lean files.** [`Assemble.lean`](lean/Assemble.lean), [`Base.lean`](lean/Base.lean), [`Bench.lean`](lean/Bench.lean), [`Bigger.lean`](lean/Bigger.lean), [`Chunk0.lean`](lean/Chunk0.lean), [`Chunk69632.lean`](lean/Chunk69632.lean), [`Common.lean`](lean/Common.lean), [`Compact.lean`](lean/Compact.lean), [`Core.lean`](lean/Core.lean), [`Extra.lean`](lean/Extra.lean), [`Finish.lean`](lean/Finish.lean), [`Group69632.lean`](lean/Group69632.lean), [`Part0.lean`](lean/Part0.lean), [`Part1.lean`](lean/Part1.lean), [`Part2.lean`](lean/Part2.lean), [`Part3.lean`](lean/Part3.lean), [`Pending.lean`](lean/unverified/Pending.lean), [`Preliminary.lean`](lean/Preliminary.lean), [`Single.lean`](lean/Single.lean), [`Small.lean`](lean/Small.lean), [`Tables.lean`](lean/Tables.lean), [`TestBig.lean`](lean/TestBig.lean), [`Trial.lean`](lean/Trial.lean), [`check.lean`](lean/unverified/check.lean), [`template.lean`](lean/unverified/template.lean)

## Lemma index

### [`Assemble.lean`](lean/Assemble.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.count_remaining` · line 7 · verified · axioms none

```lean
RieselBatch.count_remaining : remaining.length = 633
```

- `RieselBatch.marks_mem` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.marks_mem (xs : List ℕ) (i : ℕ) (ho : ∀ x ∈ xs, x % 2 = 1) (h : (marks xs).testBit i = true) :
  2 * i + 1 ∈ xs
```

- `RieselBatch.marks_eq` · line 26 · verified · axioms `propext`

```lean
RieselBatch.marks_eq : marks (exceptions ++ remaining) = gaps
```

- `RieselBatch.odd_all` · line 30 · verified · axioms none

```lean
RieselBatch.odd_all : ((exceptions ++ remaining).all fun x => x % 2 == 1) = true
```

- `RieselBatch.admissible` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.admissible : (remaining.all fun x => decide (x < 509203) && decide (x ∉ exceptions)) = true
```

- `RieselBatch.reduced` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.reduced (hc : Covers gaps 0 254601) : H1 ↔ ∀ k ∈ remaining, Success k
```

### [`Base.lean`](lean/Base.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : RieselBatch.v (a * b) x = RieselBatch.v a (RieselBatch.v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) :
  RieselBatch.v a x * RieselBatch.v b x = RieselBatch.v (a + b) x + RieselBatch.v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : RieselBatch.v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : RieselBatch.v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : RieselBatch.v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (RieselBatch.v (a + b) x - 2) * (RieselBatch.v (a - b) x - 2) = (RieselBatch.v a x - RieselBatch.v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0) (ht : 0 < t)
  (he : RieselBatch.v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) :
  ↑(RieselBatch.loop m s j) = RieselBatch.v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : RieselBatch.loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ RieselBatch.wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ RieselBatch.trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (RieselBatch.trial d) = 1) :
  Nat.Prime m
```

- `RieselBatch.cache_eq` · line 202 · verified · axioms `propext`

```lean
RieselBatch.cache_eq (d : ℕ) (h : d ≤ 17) : RieselBatch.cache d = RieselBatch.trial d
```

- `RieselBatch.verify_sound` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.verify_sound (k n u : ℕ) (h : RieselBatch.verify k n u = true) : RieselBatch.Success k
```

- `RieselBatch.scan_ok` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.scan_ok (start rows seeds mask len i : ℕ) (h : RieselBatch.scan start rows seeds mask len = true)
  (hi : i < len) (hm : mask.testBit i = false) : RieselBatch.Success (2 * (start + i) + 1)
```

- `RieselBatch.covers_of_scan` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.covers_of_scan (mask start stop rows seeds : ℕ)
  (h : RieselBatch.scan start rows seeds (mask >>> start % 2 ^ (stop - start)) (stop - start) = true) :
  RieselBatch.Covers mask start stop
```

- `RieselBatch.join` · line 272 · verified · axioms `propext`

```lean
RieselBatch.join {mask a b c : ℕ} (h : RieselBatch.Covers mask a b) (g : RieselBatch.Covers mask b c) :
  RieselBatch.Covers mask a c
```

### [`Bench.lean`](lean/Bench.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : v (a * b) x = v a (v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) : v a x * v b x = v (a + b) x + v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (v (a + b) x - 2) * (v (a - b) x - 2) = (v a x - v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (ht : 0 < t)
  (he : v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) : ↑(loop m s j) = v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (trial d) = 1) : Nat.Prime m
```

- `RieselBatch.cache_eq` · line 183 · verified · axioms `propext`

```lean
RieselBatch.cache_eq (d : ℕ) (_h : d ≤ 17) : cache d = trial d
```

- `RieselBatch.verify_sound` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.verify_sound (k n u : ℕ) (h : verify k n u = true) : Success k
```

- `RieselBatch.scan_ok` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.scan_ok (start rows seeds mask len i : ℕ) (h : scan start rows seeds mask len = true) (hi : i < len)
  (hm : mask.testBit i = false) : Success (2 * (start + i) + 1)
```

- `RieselBatch.covers_of_scan` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.covers_of_scan (mask start stop rows seeds : ℕ)
  (h : scan start rows seeds (mask >>> start % 2 ^ (stop - start)) (stop - start) = true) : Covers mask start stop
```

- `RieselBatch.join` · line 252 · verified · axioms `propext`

```lean
RieselBatch.join {mask a b c : ℕ} (h : Covers mask a b) (g : Covers mask b c) : Covers mask a c
```

- `RieselBatch.cert0` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert0 : Covers gaps 0 256
```

- `RieselBatch.cert256` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert256 : Covers gaps 256 512
```

- `RieselBatch.combined` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : Covers gaps 0 512
```

### [`Bigger.lean`](lean/Bigger.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.sample` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.sample : Success 166483
```

### [`Chunk0.lean`](lean/Chunk0.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.cert0` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert0 : RieselBatch.Covers RieselBatch.gaps 0 256
```

- `RieselBatch.cert256` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert256 : RieselBatch.Covers RieselBatch.gaps 256 512
```

- `RieselBatch.cert512` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert512 : RieselBatch.Covers RieselBatch.gaps 512 768
```

- `RieselBatch.cert768` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert768 : RieselBatch.Covers RieselBatch.gaps 768 1024
```

- `RieselBatch.cert1024` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert1024 : RieselBatch.Covers RieselBatch.gaps 1024 1280
```

- `RieselBatch.cert1280` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert1280 : RieselBatch.Covers RieselBatch.gaps 1280 1536
```

- `RieselBatch.cert1536` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert1536 : RieselBatch.Covers RieselBatch.gaps 1536 1792
```

- `RieselBatch.cert1792` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert1792 : RieselBatch.Covers RieselBatch.gaps 1792 2048
```

- `RieselBatch.cert2048` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert2048 : RieselBatch.Covers RieselBatch.gaps 2048 2304
```

- `RieselBatch.cert2304` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert2304 : RieselBatch.Covers RieselBatch.gaps 2304 2560
```

- `RieselBatch.cert2560` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert2560 : RieselBatch.Covers RieselBatch.gaps 2560 2816
```

- `RieselBatch.cert2816` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert2816 : RieselBatch.Covers RieselBatch.gaps 2816 3072
```

- `RieselBatch.cert3072` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert3072 : RieselBatch.Covers RieselBatch.gaps 3072 3328
```

- `RieselBatch.cert3328` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert3328 : RieselBatch.Covers RieselBatch.gaps 3328 3584
```

- `RieselBatch.cert3584` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert3584 : RieselBatch.Covers RieselBatch.gaps 3584 3840
```

- `RieselBatch.cert3840` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert3840 : RieselBatch.Covers RieselBatch.gaps 3840 4096
```

- `RieselBatch.cert4096` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert4096 : RieselBatch.Covers RieselBatch.gaps 4096 4352
```

- `RieselBatch.cert4352` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert4352 : RieselBatch.Covers RieselBatch.gaps 4352 4608
```

- `RieselBatch.cert4608` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert4608 : RieselBatch.Covers RieselBatch.gaps 4608 4864
```

- `RieselBatch.cert4864` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert4864 : RieselBatch.Covers RieselBatch.gaps 4864 5120
```

- `RieselBatch.cert5120` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert5120 : RieselBatch.Covers RieselBatch.gaps 5120 5376
```

- `RieselBatch.cert5376` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert5376 : RieselBatch.Covers RieselBatch.gaps 5376 5632
```

- `RieselBatch.cert5632` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert5632 : RieselBatch.Covers RieselBatch.gaps 5632 5888
```

- `RieselBatch.cert5888` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert5888 : RieselBatch.Covers RieselBatch.gaps 5888 6144
```

- `RieselBatch.cert6144` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert6144 : RieselBatch.Covers RieselBatch.gaps 6144 6400
```

- `RieselBatch.cert6400` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert6400 : RieselBatch.Covers RieselBatch.gaps 6400 6656
```

- `RieselBatch.cert6656` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert6656 : RieselBatch.Covers RieselBatch.gaps 6656 6912
```

- `RieselBatch.cert6912` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert6912 : RieselBatch.Covers RieselBatch.gaps 6912 7168
```

- `RieselBatch.cert7168` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert7168 : RieselBatch.Covers RieselBatch.gaps 7168 7424
```

- `RieselBatch.cert7424` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert7424 : RieselBatch.Covers RieselBatch.gaps 7424 7680
```

- `RieselBatch.cert7680` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert7680 : RieselBatch.Covers RieselBatch.gaps 7680 7936
```

- `RieselBatch.cert7936` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert7936 : RieselBatch.Covers RieselBatch.gaps 7936 8192
```

- `RieselBatch.cert8192` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert8192 : RieselBatch.Covers RieselBatch.gaps 8192 8448
```

- `RieselBatch.cert8448` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert8448 : RieselBatch.Covers RieselBatch.gaps 8448 8704
```

- `RieselBatch.cert8704` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert8704 : RieselBatch.Covers RieselBatch.gaps 8704 8960
```

- `RieselBatch.cert8960` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert8960 : RieselBatch.Covers RieselBatch.gaps 8960 9216
```

- `RieselBatch.cert9216` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert9216 : RieselBatch.Covers RieselBatch.gaps 9216 9472
```

- `RieselBatch.cert9472` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert9472 : RieselBatch.Covers RieselBatch.gaps 9472 9728
```

- `RieselBatch.cert9728` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert9728 : RieselBatch.Covers RieselBatch.gaps 9728 9984
```

- `RieselBatch.cert9984` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert9984 : RieselBatch.Covers RieselBatch.gaps 9984 10240
```

- `RieselBatch.cert10240` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert10240 : RieselBatch.Covers RieselBatch.gaps 10240 10496
```

- `RieselBatch.cert10496` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert10496 : RieselBatch.Covers RieselBatch.gaps 10496 10752
```

- `RieselBatch.cert10752` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert10752 : RieselBatch.Covers RieselBatch.gaps 10752 11008
```

- `RieselBatch.cert11008` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert11008 : RieselBatch.Covers RieselBatch.gaps 11008 11264
```

- `RieselBatch.cert11264` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert11264 : RieselBatch.Covers RieselBatch.gaps 11264 11520
```

- `RieselBatch.cert11520` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert11520 : RieselBatch.Covers RieselBatch.gaps 11520 11776
```

- `RieselBatch.cert11776` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert11776 : RieselBatch.Covers RieselBatch.gaps 11776 12032
```

- `RieselBatch.cert12032` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert12032 : RieselBatch.Covers RieselBatch.gaps 12032 12288
```

- `RieselBatch.cert12288` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert12288 : RieselBatch.Covers RieselBatch.gaps 12288 12544
```

- `RieselBatch.cert12544` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert12544 : RieselBatch.Covers RieselBatch.gaps 12544 12800
```

- `RieselBatch.cert12800` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert12800 : RieselBatch.Covers RieselBatch.gaps 12800 13056
```

- `RieselBatch.cert13056` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert13056 : RieselBatch.Covers RieselBatch.gaps 13056 13312
```

- `RieselBatch.cert13312` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert13312 : RieselBatch.Covers RieselBatch.gaps 13312 13568
```

- `RieselBatch.cert13568` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert13568 : RieselBatch.Covers RieselBatch.gaps 13568 13824
```

- `RieselBatch.cert13824` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert13824 : RieselBatch.Covers RieselBatch.gaps 13824 14080
```

- `RieselBatch.cert14080` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert14080 : RieselBatch.Covers RieselBatch.gaps 14080 14336
```

- `RieselBatch.cert14336` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert14336 : RieselBatch.Covers RieselBatch.gaps 14336 14592
```

- `RieselBatch.cert14592` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert14592 : RieselBatch.Covers RieselBatch.gaps 14592 14848
```

- `RieselBatch.cert14848` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert14848 : RieselBatch.Covers RieselBatch.gaps 14848 15104
```

- `RieselBatch.cert15104` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert15104 : RieselBatch.Covers RieselBatch.gaps 15104 15360
```

- `RieselBatch.cert15360` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert15360 : RieselBatch.Covers RieselBatch.gaps 15360 15616
```

- `RieselBatch.cert15616` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert15616 : RieselBatch.Covers RieselBatch.gaps 15616 15872
```

- `RieselBatch.cert15872` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert15872 : RieselBatch.Covers RieselBatch.gaps 15872 16128
```

- `RieselBatch.cert16128` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert16128 : RieselBatch.Covers RieselBatch.gaps 16128 16384
```

- `RieselBatch.cert16384` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert16384 : RieselBatch.Covers RieselBatch.gaps 16384 16640
```

- `RieselBatch.cert16640` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert16640 : RieselBatch.Covers RieselBatch.gaps 16640 16896
```

- `RieselBatch.cert16896` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert16896 : RieselBatch.Covers RieselBatch.gaps 16896 17152
```

- `RieselBatch.cert17152` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert17152 : RieselBatch.Covers RieselBatch.gaps 17152 17408
```

- `RieselBatch.cert17408` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert17408 : RieselBatch.Covers RieselBatch.gaps 17408 17664
```

- `RieselBatch.cert17664` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert17664 : RieselBatch.Covers RieselBatch.gaps 17664 17920
```

- `RieselBatch.cert17920` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert17920 : RieselBatch.Covers RieselBatch.gaps 17920 18176
```

- `RieselBatch.cert18176` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert18176 : RieselBatch.Covers RieselBatch.gaps 18176 18432
```

- `RieselBatch.cert18432` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert18432 : RieselBatch.Covers RieselBatch.gaps 18432 18688
```

- `RieselBatch.cert18688` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert18688 : RieselBatch.Covers RieselBatch.gaps 18688 18944
```

- `RieselBatch.cert18944` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert18944 : RieselBatch.Covers RieselBatch.gaps 18944 19200
```

- `RieselBatch.cert19200` · line 232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert19200 : RieselBatch.Covers RieselBatch.gaps 19200 19456
```

- `RieselBatch.cert19456` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert19456 : RieselBatch.Covers RieselBatch.gaps 19456 19712
```

- `RieselBatch.cert19712` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert19712 : RieselBatch.Covers RieselBatch.gaps 19712 19968
```

- `RieselBatch.cert19968` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert19968 : RieselBatch.Covers RieselBatch.gaps 19968 20224
```

- `RieselBatch.cert20224` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert20224 : RieselBatch.Covers RieselBatch.gaps 20224 20480
```

- `RieselBatch.cert20480` · line 247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert20480 : RieselBatch.Covers RieselBatch.gaps 20480 20736
```

- `RieselBatch.cert20736` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert20736 : RieselBatch.Covers RieselBatch.gaps 20736 20992
```

- `RieselBatch.cert20992` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert20992 : RieselBatch.Covers RieselBatch.gaps 20992 21248
```

- `RieselBatch.cert21248` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert21248 : RieselBatch.Covers RieselBatch.gaps 21248 21504
```

- `RieselBatch.cert21504` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert21504 : RieselBatch.Covers RieselBatch.gaps 21504 21760
```

- `RieselBatch.cert21760` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert21760 : RieselBatch.Covers RieselBatch.gaps 21760 22016
```

- `RieselBatch.cert22016` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert22016 : RieselBatch.Covers RieselBatch.gaps 22016 22272
```

- `RieselBatch.cert22272` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert22272 : RieselBatch.Covers RieselBatch.gaps 22272 22528
```

- `RieselBatch.cert22528` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert22528 : RieselBatch.Covers RieselBatch.gaps 22528 22784
```

- `RieselBatch.cert22784` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert22784 : RieselBatch.Covers RieselBatch.gaps 22784 23040
```

- `RieselBatch.cert23040` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert23040 : RieselBatch.Covers RieselBatch.gaps 23040 23296
```

- `RieselBatch.cert23296` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert23296 : RieselBatch.Covers RieselBatch.gaps 23296 23552
```

- `RieselBatch.cert23552` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert23552 : RieselBatch.Covers RieselBatch.gaps 23552 23808
```

- `RieselBatch.cert23808` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert23808 : RieselBatch.Covers RieselBatch.gaps 23808 24064
```

- `RieselBatch.cert24064` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert24064 : RieselBatch.Covers RieselBatch.gaps 24064 24320
```

- `RieselBatch.cert24320` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert24320 : RieselBatch.Covers RieselBatch.gaps 24320 24576
```

- `RieselBatch.cert24576` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert24576 : RieselBatch.Covers RieselBatch.gaps 24576 24832
```

- `RieselBatch.cert24832` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert24832 : RieselBatch.Covers RieselBatch.gaps 24832 25088
```

- `RieselBatch.cert25088` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert25088 : RieselBatch.Covers RieselBatch.gaps 25088 25344
```

- `RieselBatch.cert25344` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert25344 : RieselBatch.Covers RieselBatch.gaps 25344 25600
```

- `RieselBatch.cert25600` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert25600 : RieselBatch.Covers RieselBatch.gaps 25600 25856
```

- `RieselBatch.cert25856` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert25856 : RieselBatch.Covers RieselBatch.gaps 25856 26112
```

- `RieselBatch.cert26112` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert26112 : RieselBatch.Covers RieselBatch.gaps 26112 26368
```

- `RieselBatch.cert26368` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert26368 : RieselBatch.Covers RieselBatch.gaps 26368 26624
```

- `RieselBatch.cert26624` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert26624 : RieselBatch.Covers RieselBatch.gaps 26624 26880
```

- `RieselBatch.cert26880` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert26880 : RieselBatch.Covers RieselBatch.gaps 26880 27136
```

- `RieselBatch.cert27136` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert27136 : RieselBatch.Covers RieselBatch.gaps 27136 27392
```

- `RieselBatch.cert27392` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert27392 : RieselBatch.Covers RieselBatch.gaps 27392 27648
```

- `RieselBatch.cert27648` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert27648 : RieselBatch.Covers RieselBatch.gaps 27648 27904
```

- `RieselBatch.cert27904` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert27904 : RieselBatch.Covers RieselBatch.gaps 27904 28160
```

- `RieselBatch.cert28160` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert28160 : RieselBatch.Covers RieselBatch.gaps 28160 28416
```

- `RieselBatch.cert28416` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert28416 : RieselBatch.Covers RieselBatch.gaps 28416 28672
```

- `RieselBatch.cert28672` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert28672 : RieselBatch.Covers RieselBatch.gaps 28672 28928
```

- `RieselBatch.cert28928` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert28928 : RieselBatch.Covers RieselBatch.gaps 28928 29184
```

- `RieselBatch.cert29184` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert29184 : RieselBatch.Covers RieselBatch.gaps 29184 29440
```

- `RieselBatch.cert29440` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert29440 : RieselBatch.Covers RieselBatch.gaps 29440 29696
```

- `RieselBatch.cert29696` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert29696 : RieselBatch.Covers RieselBatch.gaps 29696 29952
```

- `RieselBatch.cert29952` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert29952 : RieselBatch.Covers RieselBatch.gaps 29952 30208
```

- `RieselBatch.cert30208` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert30208 : RieselBatch.Covers RieselBatch.gaps 30208 30464
```

- `RieselBatch.cert30464` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert30464 : RieselBatch.Covers RieselBatch.gaps 30464 30720
```

- `RieselBatch.cert30720` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert30720 : RieselBatch.Covers RieselBatch.gaps 30720 30976
```

- `RieselBatch.cert30976` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert30976 : RieselBatch.Covers RieselBatch.gaps 30976 31232
```

- `RieselBatch.cert31232` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert31232 : RieselBatch.Covers RieselBatch.gaps 31232 31488
```

- `RieselBatch.cert31488` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert31488 : RieselBatch.Covers RieselBatch.gaps 31488 31744
```

- `RieselBatch.cert31744` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert31744 : RieselBatch.Covers RieselBatch.gaps 31744 32000
```

- `RieselBatch.cert32000` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert32000 : RieselBatch.Covers RieselBatch.gaps 32000 32256
```

- `RieselBatch.cert32256` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert32256 : RieselBatch.Covers RieselBatch.gaps 32256 32512
```

- `RieselBatch.cert32512` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert32512 : RieselBatch.Covers RieselBatch.gaps 32512 32768
```

- `RieselBatch.cert32768` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert32768 : RieselBatch.Covers RieselBatch.gaps 32768 33024
```

- `RieselBatch.cert33024` · line 394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert33024 : RieselBatch.Covers RieselBatch.gaps 33024 33280
```

- `RieselBatch.cert33280` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert33280 : RieselBatch.Covers RieselBatch.gaps 33280 33536
```

- `RieselBatch.cert33536` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert33536 : RieselBatch.Covers RieselBatch.gaps 33536 33792
```

- `RieselBatch.cert33792` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert33792 : RieselBatch.Covers RieselBatch.gaps 33792 34048
```

- `RieselBatch.cert34048` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert34048 : RieselBatch.Covers RieselBatch.gaps 34048 34304
```

- `RieselBatch.cert34304` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert34304 : RieselBatch.Covers RieselBatch.gaps 34304 34560
```

- `RieselBatch.cert34560` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert34560 : RieselBatch.Covers RieselBatch.gaps 34560 34816
```

- `RieselBatch.cert34816` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert34816 : RieselBatch.Covers RieselBatch.gaps 34816 35072
```

- `RieselBatch.cert35072` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert35072 : RieselBatch.Covers RieselBatch.gaps 35072 35328
```

- `RieselBatch.cert35328` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert35328 : RieselBatch.Covers RieselBatch.gaps 35328 35584
```

- `RieselBatch.cert35584` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert35584 : RieselBatch.Covers RieselBatch.gaps 35584 35840
```

- `RieselBatch.cert35840` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert35840 : RieselBatch.Covers RieselBatch.gaps 35840 36096
```

- `RieselBatch.cert36096` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert36096 : RieselBatch.Covers RieselBatch.gaps 36096 36352
```

- `RieselBatch.cert36352` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert36352 : RieselBatch.Covers RieselBatch.gaps 36352 36608
```

- `RieselBatch.cert36608` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert36608 : RieselBatch.Covers RieselBatch.gaps 36608 36864
```

- `RieselBatch.cert36864` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert36864 : RieselBatch.Covers RieselBatch.gaps 36864 37120
```

- `RieselBatch.cert37120` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert37120 : RieselBatch.Covers RieselBatch.gaps 37120 37376
```

- `RieselBatch.cert37376` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert37376 : RieselBatch.Covers RieselBatch.gaps 37376 37632
```

- `RieselBatch.cert37632` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert37632 : RieselBatch.Covers RieselBatch.gaps 37632 37888
```

- `RieselBatch.cert37888` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert37888 : RieselBatch.Covers RieselBatch.gaps 37888 38144
```

- `RieselBatch.cert38144` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert38144 : RieselBatch.Covers RieselBatch.gaps 38144 38400
```

- `RieselBatch.cert38400` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert38400 : RieselBatch.Covers RieselBatch.gaps 38400 38656
```

- `RieselBatch.cert38656` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert38656 : RieselBatch.Covers RieselBatch.gaps 38656 38912
```

- `RieselBatch.cert38912` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert38912 : RieselBatch.Covers RieselBatch.gaps 38912 39168
```

- `RieselBatch.cert39168` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert39168 : RieselBatch.Covers RieselBatch.gaps 39168 39424
```

- `RieselBatch.cert39424` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert39424 : RieselBatch.Covers RieselBatch.gaps 39424 39680
```

- `RieselBatch.cert39680` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert39680 : RieselBatch.Covers RieselBatch.gaps 39680 39936
```

- `RieselBatch.cert39936` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert39936 : RieselBatch.Covers RieselBatch.gaps 39936 40192
```

- `RieselBatch.cert40192` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert40192 : RieselBatch.Covers RieselBatch.gaps 40192 40448
```

- `RieselBatch.cert40448` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert40448 : RieselBatch.Covers RieselBatch.gaps 40448 40704
```

- `RieselBatch.cert40704` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert40704 : RieselBatch.Covers RieselBatch.gaps 40704 40960
```

- `RieselBatch.cert40960` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert40960 : RieselBatch.Covers RieselBatch.gaps 40960 41216
```

- `RieselBatch.cert41216` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert41216 : RieselBatch.Covers RieselBatch.gaps 41216 41472
```

- `RieselBatch.cert41472` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert41472 : RieselBatch.Covers RieselBatch.gaps 41472 41728
```

- `RieselBatch.cert41728` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert41728 : RieselBatch.Covers RieselBatch.gaps 41728 41984
```

- `RieselBatch.cert41984` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert41984 : RieselBatch.Covers RieselBatch.gaps 41984 42240
```

- `RieselBatch.cert42240` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert42240 : RieselBatch.Covers RieselBatch.gaps 42240 42496
```

- `RieselBatch.cert42496` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert42496 : RieselBatch.Covers RieselBatch.gaps 42496 42752
```

- `RieselBatch.cert42752` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert42752 : RieselBatch.Covers RieselBatch.gaps 42752 43008
```

- `RieselBatch.cert43008` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert43008 : RieselBatch.Covers RieselBatch.gaps 43008 43264
```

- `RieselBatch.cert43264` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert43264 : RieselBatch.Covers RieselBatch.gaps 43264 43520
```

- `RieselBatch.cert43520` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert43520 : RieselBatch.Covers RieselBatch.gaps 43520 43776
```

- `RieselBatch.cert43776` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert43776 : RieselBatch.Covers RieselBatch.gaps 43776 44032
```

- `RieselBatch.cert44032` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert44032 : RieselBatch.Covers RieselBatch.gaps 44032 44288
```

- `RieselBatch.cert44288` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert44288 : RieselBatch.Covers RieselBatch.gaps 44288 44544
```

- `RieselBatch.cert44544` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert44544 : RieselBatch.Covers RieselBatch.gaps 44544 44800
```

- `RieselBatch.cert44800` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert44800 : RieselBatch.Covers RieselBatch.gaps 44800 45056
```

- `RieselBatch.cert45056` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert45056 : RieselBatch.Covers RieselBatch.gaps 45056 45312
```

- `RieselBatch.cert45312` · line 538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert45312 : RieselBatch.Covers RieselBatch.gaps 45312 45568
```

- `RieselBatch.cert45568` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert45568 : RieselBatch.Covers RieselBatch.gaps 45568 45824
```

- `RieselBatch.cert45824` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert45824 : RieselBatch.Covers RieselBatch.gaps 45824 46080
```

- `RieselBatch.cert46080` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert46080 : RieselBatch.Covers RieselBatch.gaps 46080 46336
```

- `RieselBatch.cert46336` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert46336 : RieselBatch.Covers RieselBatch.gaps 46336 46592
```

- `RieselBatch.cert46592` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert46592 : RieselBatch.Covers RieselBatch.gaps 46592 46848
```

- `RieselBatch.cert46848` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert46848 : RieselBatch.Covers RieselBatch.gaps 46848 47104
```

- `RieselBatch.cert47104` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert47104 : RieselBatch.Covers RieselBatch.gaps 47104 47360
```

- `RieselBatch.cert47360` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert47360 : RieselBatch.Covers RieselBatch.gaps 47360 47616
```

- `RieselBatch.cert47616` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert47616 : RieselBatch.Covers RieselBatch.gaps 47616 47872
```

- `RieselBatch.cert47872` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert47872 : RieselBatch.Covers RieselBatch.gaps 47872 48128
```

- `RieselBatch.cert48128` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert48128 : RieselBatch.Covers RieselBatch.gaps 48128 48384
```

- `RieselBatch.cert48384` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert48384 : RieselBatch.Covers RieselBatch.gaps 48384 48640
```

- `RieselBatch.cert48640` · line 577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert48640 : RieselBatch.Covers RieselBatch.gaps 48640 48896
```

- `RieselBatch.cert48896` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert48896 : RieselBatch.Covers RieselBatch.gaps 48896 49152
```

- `RieselBatch.cert49152` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert49152 : RieselBatch.Covers RieselBatch.gaps 49152 49408
```

- `RieselBatch.cert49408` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert49408 : RieselBatch.Covers RieselBatch.gaps 49408 49664
```

- `RieselBatch.cert49664` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert49664 : RieselBatch.Covers RieselBatch.gaps 49664 49920
```

- `RieselBatch.cert49920` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert49920 : RieselBatch.Covers RieselBatch.gaps 49920 50176
```

- `RieselBatch.cert50176` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert50176 : RieselBatch.Covers RieselBatch.gaps 50176 50432
```

- `RieselBatch.cert50432` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert50432 : RieselBatch.Covers RieselBatch.gaps 50432 50688
```

- `RieselBatch.cert50688` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert50688 : RieselBatch.Covers RieselBatch.gaps 50688 50944
```

- `RieselBatch.cert50944` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert50944 : RieselBatch.Covers RieselBatch.gaps 50944 51200
```

- `RieselBatch.cert51200` · line 607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert51200 : RieselBatch.Covers RieselBatch.gaps 51200 51456
```

- `RieselBatch.cert51456` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert51456 : RieselBatch.Covers RieselBatch.gaps 51456 51712
```

- `RieselBatch.cert51712` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert51712 : RieselBatch.Covers RieselBatch.gaps 51712 51968
```

- `RieselBatch.cert51968` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert51968 : RieselBatch.Covers RieselBatch.gaps 51968 52224
```

- `RieselBatch.cert52224` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert52224 : RieselBatch.Covers RieselBatch.gaps 52224 52480
```

- `RieselBatch.cert52480` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert52480 : RieselBatch.Covers RieselBatch.gaps 52480 52736
```

- `RieselBatch.cert52736` · line 625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert52736 : RieselBatch.Covers RieselBatch.gaps 52736 52992
```

- `RieselBatch.cert52992` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert52992 : RieselBatch.Covers RieselBatch.gaps 52992 53248
```

- `RieselBatch.cert53248` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert53248 : RieselBatch.Covers RieselBatch.gaps 53248 53504
```

- `RieselBatch.cert53504` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert53504 : RieselBatch.Covers RieselBatch.gaps 53504 53760
```

- `RieselBatch.cert53760` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert53760 : RieselBatch.Covers RieselBatch.gaps 53760 54016
```

- `RieselBatch.cert54016` · line 640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert54016 : RieselBatch.Covers RieselBatch.gaps 54016 54272
```

- `RieselBatch.cert54272` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert54272 : RieselBatch.Covers RieselBatch.gaps 54272 54528
```

- `RieselBatch.cert54528` · line 646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert54528 : RieselBatch.Covers RieselBatch.gaps 54528 54784
```

- `RieselBatch.cert54784` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert54784 : RieselBatch.Covers RieselBatch.gaps 54784 55040
```

- `RieselBatch.cert55040` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert55040 : RieselBatch.Covers RieselBatch.gaps 55040 55296
```

- `RieselBatch.cert55296` · line 655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert55296 : RieselBatch.Covers RieselBatch.gaps 55296 55552
```

- `RieselBatch.cert55552` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert55552 : RieselBatch.Covers RieselBatch.gaps 55552 55808
```

- `RieselBatch.cert55808` · line 661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert55808 : RieselBatch.Covers RieselBatch.gaps 55808 56064
```

- `RieselBatch.cert56064` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert56064 : RieselBatch.Covers RieselBatch.gaps 56064 56320
```

- `RieselBatch.cert56320` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert56320 : RieselBatch.Covers RieselBatch.gaps 56320 56576
```

- `RieselBatch.cert56576` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert56576 : RieselBatch.Covers RieselBatch.gaps 56576 56832
```

- `RieselBatch.cert56832` · line 673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert56832 : RieselBatch.Covers RieselBatch.gaps 56832 57088
```

- `RieselBatch.cert57088` · line 676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert57088 : RieselBatch.Covers RieselBatch.gaps 57088 57344
```

- `RieselBatch.cert57344` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert57344 : RieselBatch.Covers RieselBatch.gaps 57344 57600
```

- `RieselBatch.cert57600` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert57600 : RieselBatch.Covers RieselBatch.gaps 57600 57856
```

- `RieselBatch.cert57856` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert57856 : RieselBatch.Covers RieselBatch.gaps 57856 58112
```

- `RieselBatch.cert58112` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert58112 : RieselBatch.Covers RieselBatch.gaps 58112 58368
```

- `RieselBatch.cert58368` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert58368 : RieselBatch.Covers RieselBatch.gaps 58368 58624
```

- `RieselBatch.cert58624` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert58624 : RieselBatch.Covers RieselBatch.gaps 58624 58880
```

- `RieselBatch.cert58880` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert58880 : RieselBatch.Covers RieselBatch.gaps 58880 59136
```

- `RieselBatch.cert59136` · line 700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert59136 : RieselBatch.Covers RieselBatch.gaps 59136 59392
```

- `RieselBatch.cert59392` · line 703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert59392 : RieselBatch.Covers RieselBatch.gaps 59392 59648
```

- `RieselBatch.cert59648` · line 706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert59648 : RieselBatch.Covers RieselBatch.gaps 59648 59904
```

- `RieselBatch.cert59904` · line 709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert59904 : RieselBatch.Covers RieselBatch.gaps 59904 60160
```

- `RieselBatch.cert60160` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert60160 : RieselBatch.Covers RieselBatch.gaps 60160 60416
```

- `RieselBatch.cert60416` · line 715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert60416 : RieselBatch.Covers RieselBatch.gaps 60416 60672
```

- `RieselBatch.cert60672` · line 718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert60672 : RieselBatch.Covers RieselBatch.gaps 60672 60928
```

- `RieselBatch.cert60928` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert60928 : RieselBatch.Covers RieselBatch.gaps 60928 61184
```

- `RieselBatch.cert61184` · line 724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert61184 : RieselBatch.Covers RieselBatch.gaps 61184 61440
```

- `RieselBatch.cert61440` · line 727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert61440 : RieselBatch.Covers RieselBatch.gaps 61440 61696
```

- `RieselBatch.cert61696` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert61696 : RieselBatch.Covers RieselBatch.gaps 61696 61952
```

- `RieselBatch.cert61952` · line 733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert61952 : RieselBatch.Covers RieselBatch.gaps 61952 62208
```

- `RieselBatch.cert62208` · line 736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert62208 : RieselBatch.Covers RieselBatch.gaps 62208 62464
```

- `RieselBatch.cert62464` · line 739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert62464 : RieselBatch.Covers RieselBatch.gaps 62464 62720
```

- `RieselBatch.cert62720` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert62720 : RieselBatch.Covers RieselBatch.gaps 62720 62976
```

- `RieselBatch.cert62976` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert62976 : RieselBatch.Covers RieselBatch.gaps 62976 63232
```

- `RieselBatch.cert63232` · line 748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert63232 : RieselBatch.Covers RieselBatch.gaps 63232 63488
```

- `RieselBatch.cert63488` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert63488 : RieselBatch.Covers RieselBatch.gaps 63488 63744
```

- `RieselBatch.cert63744` · line 754 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert63744 : RieselBatch.Covers RieselBatch.gaps 63744 64000
```

- `RieselBatch.cert64000` · line 757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert64000 : RieselBatch.Covers RieselBatch.gaps 64000 64256
```

- `RieselBatch.cert64256` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert64256 : RieselBatch.Covers RieselBatch.gaps 64256 64512
```

- `RieselBatch.cert64512` · line 763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert64512 : RieselBatch.Covers RieselBatch.gaps 64512 64768
```

- `RieselBatch.cert64768` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert64768 : RieselBatch.Covers RieselBatch.gaps 64768 65024
```

- `RieselBatch.cert65024` · line 769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert65024 : RieselBatch.Covers RieselBatch.gaps 65024 65280
```

- `RieselBatch.cert65280` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert65280 : RieselBatch.Covers RieselBatch.gaps 65280 65536
```

- `RieselBatch.cert65536` · line 775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert65536 : RieselBatch.Covers RieselBatch.gaps 65536 65792
```

- `RieselBatch.cert65792` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert65792 : RieselBatch.Covers RieselBatch.gaps 65792 66048
```

- `RieselBatch.cert66048` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert66048 : RieselBatch.Covers RieselBatch.gaps 66048 66304
```

- `RieselBatch.cert66304` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert66304 : RieselBatch.Covers RieselBatch.gaps 66304 66560
```

- `RieselBatch.cert66560` · line 787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert66560 : RieselBatch.Covers RieselBatch.gaps 66560 66816
```

- `RieselBatch.cert66816` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert66816 : RieselBatch.Covers RieselBatch.gaps 66816 67072
```

- `RieselBatch.cert67072` · line 793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert67072 : RieselBatch.Covers RieselBatch.gaps 67072 67328
```

- `RieselBatch.cert67328` · line 796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert67328 : RieselBatch.Covers RieselBatch.gaps 67328 67584
```

- `RieselBatch.cert67584` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert67584 : RieselBatch.Covers RieselBatch.gaps 67584 67840
```

- `RieselBatch.cert67840` · line 802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert67840 : RieselBatch.Covers RieselBatch.gaps 67840 68096
```

- `RieselBatch.cert68096` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert68096 : RieselBatch.Covers RieselBatch.gaps 68096 68352
```

- `RieselBatch.cert68352` · line 808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert68352 : RieselBatch.Covers RieselBatch.gaps 68352 68608
```

- `RieselBatch.cert68608` · line 811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert68608 : RieselBatch.Covers RieselBatch.gaps 68608 68864
```

- `RieselBatch.cert68864` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert68864 : RieselBatch.Covers RieselBatch.gaps 68864 69120
```

- `RieselBatch.cert69120` · line 817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69120 : RieselBatch.Covers RieselBatch.gaps 69120 69376
```

- `RieselBatch.cert69376` · line 820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69376 : RieselBatch.Covers RieselBatch.gaps 69376 69632
```

- `RieselBatch.cert69632` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69632 : RieselBatch.Covers RieselBatch.gaps 69632 69888
```

- `RieselBatch.cert69888` · line 826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69888 : RieselBatch.Covers RieselBatch.gaps 69888 70144
```

- `RieselBatch.cert70144` · line 829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70144 : RieselBatch.Covers RieselBatch.gaps 70144 70400
```

- `RieselBatch.cert70400` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70400 : RieselBatch.Covers RieselBatch.gaps 70400 70656
```

- `RieselBatch.cert70656` · line 835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70656 : RieselBatch.Covers RieselBatch.gaps 70656 70912
```

- `RieselBatch.cert70912` · line 838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70912 : RieselBatch.Covers RieselBatch.gaps 70912 71168
```

- `RieselBatch.cert71168` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71168 : RieselBatch.Covers RieselBatch.gaps 71168 71424
```

- `RieselBatch.cert71424` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71424 : RieselBatch.Covers RieselBatch.gaps 71424 71680
```

- `RieselBatch.cert71680` · line 847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71680 : RieselBatch.Covers RieselBatch.gaps 71680 71936
```

- `RieselBatch.cert71936` · line 850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71936 : RieselBatch.Covers RieselBatch.gaps 71936 72192
```

- `RieselBatch.cert72192` · line 853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72192 : RieselBatch.Covers RieselBatch.gaps 72192 72448
```

- `RieselBatch.cert72448` · line 856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72448 : RieselBatch.Covers RieselBatch.gaps 72448 72704
```

- `RieselBatch.cert72704` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72704 : RieselBatch.Covers RieselBatch.gaps 72704 72960
```

- `RieselBatch.cert72960` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72960 : RieselBatch.Covers RieselBatch.gaps 72960 73216
```

- `RieselBatch.cert73216` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert73216 : RieselBatch.Covers RieselBatch.gaps 73216 73472
```

- `RieselBatch.cert73472` · line 868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert73472 : RieselBatch.Covers RieselBatch.gaps 73472 73728
```

- `RieselBatch.cert73728` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert73728 : RieselBatch.Covers RieselBatch.gaps 73728 73984
```

- `RieselBatch.cert73984` · line 874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert73984 : RieselBatch.Covers RieselBatch.gaps 73984 74240
```

- `RieselBatch.cert74240` · line 877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert74240 : RieselBatch.Covers RieselBatch.gaps 74240 74496
```

- `RieselBatch.cert74496` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert74496 : RieselBatch.Covers RieselBatch.gaps 74496 74752
```

- `RieselBatch.cert74752` · line 883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert74752 : RieselBatch.Covers RieselBatch.gaps 74752 75008
```

- `RieselBatch.cert75008` · line 886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert75008 : RieselBatch.Covers RieselBatch.gaps 75008 75264
```

- `RieselBatch.cert75264` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert75264 : RieselBatch.Covers RieselBatch.gaps 75264 75520
```

- `RieselBatch.cert75520` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert75520 : RieselBatch.Covers RieselBatch.gaps 75520 75776
```

- `RieselBatch.cert75776` · line 895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert75776 : RieselBatch.Covers RieselBatch.gaps 75776 76032
```

- `RieselBatch.cert76032` · line 898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert76032 : RieselBatch.Covers RieselBatch.gaps 76032 76288
```

- `RieselBatch.cert76288` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert76288 : RieselBatch.Covers RieselBatch.gaps 76288 76544
```

- `RieselBatch.cert76544` · line 904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert76544 : RieselBatch.Covers RieselBatch.gaps 76544 76800
```

- `RieselBatch.cert76800` · line 907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert76800 : RieselBatch.Covers RieselBatch.gaps 76800 77056
```

- `RieselBatch.cert77056` · line 910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert77056 : RieselBatch.Covers RieselBatch.gaps 77056 77312
```

- `RieselBatch.cert77312` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert77312 : RieselBatch.Covers RieselBatch.gaps 77312 77568
```

- `RieselBatch.cert77568` · line 916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert77568 : RieselBatch.Covers RieselBatch.gaps 77568 77824
```

- `RieselBatch.cert77824` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert77824 : RieselBatch.Covers RieselBatch.gaps 77824 78080
```

- `RieselBatch.cert78080` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert78080 : RieselBatch.Covers RieselBatch.gaps 78080 78336
```

- `RieselBatch.cert78336` · line 925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert78336 : RieselBatch.Covers RieselBatch.gaps 78336 78592
```

- `RieselBatch.cert78592` · line 928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert78592 : RieselBatch.Covers RieselBatch.gaps 78592 78848
```

- `RieselBatch.cert78848` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert78848 : RieselBatch.Covers RieselBatch.gaps 78848 79104
```

- `RieselBatch.cert79104` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert79104 : RieselBatch.Covers RieselBatch.gaps 79104 79360
```

- `RieselBatch.cert79360` · line 937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert79360 : RieselBatch.Covers RieselBatch.gaps 79360 79616
```

- `RieselBatch.cert79616` · line 940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert79616 : RieselBatch.Covers RieselBatch.gaps 79616 79872
```

- `RieselBatch.cert79872` · line 943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert79872 : RieselBatch.Covers RieselBatch.gaps 79872 80128
```

- `RieselBatch.cert80128` · line 946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert80128 : RieselBatch.Covers RieselBatch.gaps 80128 80384
```

- `RieselBatch.cert80384` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert80384 : RieselBatch.Covers RieselBatch.gaps 80384 80640
```

- `RieselBatch.cert80640` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert80640 : RieselBatch.Covers RieselBatch.gaps 80640 80896
```

- `RieselBatch.cert80896` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert80896 : RieselBatch.Covers RieselBatch.gaps 80896 81152
```

- `RieselBatch.cert81152` · line 958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert81152 : RieselBatch.Covers RieselBatch.gaps 81152 81408
```

- `RieselBatch.cert81408` · line 961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert81408 : RieselBatch.Covers RieselBatch.gaps 81408 81664
```

- `RieselBatch.cert81664` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert81664 : RieselBatch.Covers RieselBatch.gaps 81664 81920
```

- `RieselBatch.cert81920` · line 967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert81920 : RieselBatch.Covers RieselBatch.gaps 81920 82176
```

- `RieselBatch.cert82176` · line 970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert82176 : RieselBatch.Covers RieselBatch.gaps 82176 82432
```

- `RieselBatch.cert82432` · line 973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert82432 : RieselBatch.Covers RieselBatch.gaps 82432 82688
```

- `RieselBatch.cert82688` · line 976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert82688 : RieselBatch.Covers RieselBatch.gaps 82688 82944
```

- `RieselBatch.cert82944` · line 979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert82944 : RieselBatch.Covers RieselBatch.gaps 82944 83200
```

- `RieselBatch.cert83200` · line 982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert83200 : RieselBatch.Covers RieselBatch.gaps 83200 83456
```

- `RieselBatch.cert83456` · line 985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert83456 : RieselBatch.Covers RieselBatch.gaps 83456 83712
```

- `RieselBatch.cert83712` · line 988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert83712 : RieselBatch.Covers RieselBatch.gaps 83712 83968
```

- `RieselBatch.cert83968` · line 991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert83968 : RieselBatch.Covers RieselBatch.gaps 83968 84224
```

- `RieselBatch.cert84224` · line 994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert84224 : RieselBatch.Covers RieselBatch.gaps 84224 84480
```

- `RieselBatch.cert84480` · line 997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert84480 : RieselBatch.Covers RieselBatch.gaps 84480 84736
```

- `RieselBatch.cert84736` · line 1000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert84736 : RieselBatch.Covers RieselBatch.gaps 84736 84992
```

- `RieselBatch.cert84992` · line 1003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert84992 : RieselBatch.Covers RieselBatch.gaps 84992 85248
```

- `RieselBatch.cert85248` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert85248 : RieselBatch.Covers RieselBatch.gaps 85248 85504
```

- `RieselBatch.cert85504` · line 1009 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert85504 : RieselBatch.Covers RieselBatch.gaps 85504 85760
```

- `RieselBatch.cert85760` · line 1012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert85760 : RieselBatch.Covers RieselBatch.gaps 85760 86016
```

- `RieselBatch.cert86016` · line 1015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert86016 : RieselBatch.Covers RieselBatch.gaps 86016 86272
```

- `RieselBatch.cert86272` · line 1018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert86272 : RieselBatch.Covers RieselBatch.gaps 86272 86528
```

- `RieselBatch.cert86528` · line 1021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert86528 : RieselBatch.Covers RieselBatch.gaps 86528 86784
```

- `RieselBatch.cert86784` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert86784 : RieselBatch.Covers RieselBatch.gaps 86784 87040
```

- `RieselBatch.cert87040` · line 1027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert87040 : RieselBatch.Covers RieselBatch.gaps 87040 87296
```

- `RieselBatch.cert87296` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert87296 : RieselBatch.Covers RieselBatch.gaps 87296 87552
```

- `RieselBatch.cert87552` · line 1033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert87552 : RieselBatch.Covers RieselBatch.gaps 87552 87808
```

- `RieselBatch.cert87808` · line 1036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert87808 : RieselBatch.Covers RieselBatch.gaps 87808 88064
```

- `RieselBatch.cert88064` · line 1039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert88064 : RieselBatch.Covers RieselBatch.gaps 88064 88320
```

- `RieselBatch.cert88320` · line 1042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert88320 : RieselBatch.Covers RieselBatch.gaps 88320 88576
```

- `RieselBatch.cert88576` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert88576 : RieselBatch.Covers RieselBatch.gaps 88576 88832
```

- `RieselBatch.cert88832` · line 1048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert88832 : RieselBatch.Covers RieselBatch.gaps 88832 89088
```

- `RieselBatch.cert89088` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert89088 : RieselBatch.Covers RieselBatch.gaps 89088 89344
```

- `RieselBatch.cert89344` · line 1054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert89344 : RieselBatch.Covers RieselBatch.gaps 89344 89600
```

- `RieselBatch.cert89600` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert89600 : RieselBatch.Covers RieselBatch.gaps 89600 89856
```

- `RieselBatch.cert89856` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert89856 : RieselBatch.Covers RieselBatch.gaps 89856 90112
```

- `RieselBatch.cert90112` · line 1063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert90112 : RieselBatch.Covers RieselBatch.gaps 90112 90368
```

- `RieselBatch.cert90368` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert90368 : RieselBatch.Covers RieselBatch.gaps 90368 90624
```

- `RieselBatch.cert90624` · line 1069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert90624 : RieselBatch.Covers RieselBatch.gaps 90624 90880
```

- `RieselBatch.cert90880` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert90880 : RieselBatch.Covers RieselBatch.gaps 90880 91136
```

- `RieselBatch.cert91136` · line 1075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert91136 : RieselBatch.Covers RieselBatch.gaps 91136 91392
```

- `RieselBatch.cert91392` · line 1078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert91392 : RieselBatch.Covers RieselBatch.gaps 91392 91648
```

- `RieselBatch.cert91648` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert91648 : RieselBatch.Covers RieselBatch.gaps 91648 91904
```

- `RieselBatch.cert91904` · line 1084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert91904 : RieselBatch.Covers RieselBatch.gaps 91904 92160
```

- `RieselBatch.cert92160` · line 1087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert92160 : RieselBatch.Covers RieselBatch.gaps 92160 92416
```

- `RieselBatch.cert92416` · line 1090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert92416 : RieselBatch.Covers RieselBatch.gaps 92416 92672
```

- `RieselBatch.cert92672` · line 1093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert92672 : RieselBatch.Covers RieselBatch.gaps 92672 92928
```

- `RieselBatch.cert92928` · line 1096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert92928 : RieselBatch.Covers RieselBatch.gaps 92928 93184
```

- `RieselBatch.cert93184` · line 1099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert93184 : RieselBatch.Covers RieselBatch.gaps 93184 93440
```

- `RieselBatch.cert93440` · line 1102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert93440 : RieselBatch.Covers RieselBatch.gaps 93440 93696
```

- `RieselBatch.cert93696` · line 1105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert93696 : RieselBatch.Covers RieselBatch.gaps 93696 93952
```

- `RieselBatch.cert93952` · line 1108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert93952 : RieselBatch.Covers RieselBatch.gaps 93952 94208
```

- `RieselBatch.cert94208` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert94208 : RieselBatch.Covers RieselBatch.gaps 94208 94464
```

- `RieselBatch.cert94464` · line 1114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert94464 : RieselBatch.Covers RieselBatch.gaps 94464 94720
```

- `RieselBatch.cert94720` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert94720 : RieselBatch.Covers RieselBatch.gaps 94720 94976
```

- `RieselBatch.cert94976` · line 1120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert94976 : RieselBatch.Covers RieselBatch.gaps 94976 95232
```

- `RieselBatch.cert95232` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert95232 : RieselBatch.Covers RieselBatch.gaps 95232 95488
```

- `RieselBatch.cert95488` · line 1126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert95488 : RieselBatch.Covers RieselBatch.gaps 95488 95744
```

- `RieselBatch.cert95744` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert95744 : RieselBatch.Covers RieselBatch.gaps 95744 96000
```

- `RieselBatch.cert96000` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert96000 : RieselBatch.Covers RieselBatch.gaps 96000 96256
```

- `RieselBatch.cert96256` · line 1135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert96256 : RieselBatch.Covers RieselBatch.gaps 96256 96512
```

- `RieselBatch.cert96512` · line 1138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert96512 : RieselBatch.Covers RieselBatch.gaps 96512 96768
```

- `RieselBatch.cert96768` · line 1141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert96768 : RieselBatch.Covers RieselBatch.gaps 96768 97024
```

- `RieselBatch.cert97024` · line 1144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert97024 : RieselBatch.Covers RieselBatch.gaps 97024 97280
```

- `RieselBatch.cert97280` · line 1147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert97280 : RieselBatch.Covers RieselBatch.gaps 97280 97536
```

- `RieselBatch.cert97536` · line 1150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert97536 : RieselBatch.Covers RieselBatch.gaps 97536 97792
```

- `RieselBatch.cert97792` · line 1153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert97792 : RieselBatch.Covers RieselBatch.gaps 97792 98048
```

- `RieselBatch.cert98048` · line 1156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert98048 : RieselBatch.Covers RieselBatch.gaps 98048 98304
```

- `RieselBatch.cert98304` · line 1159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert98304 : RieselBatch.Covers RieselBatch.gaps 98304 98560
```

- `RieselBatch.cert98560` · line 1162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert98560 : RieselBatch.Covers RieselBatch.gaps 98560 98816
```

- `RieselBatch.cert98816` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert98816 : RieselBatch.Covers RieselBatch.gaps 98816 99072
```

- `RieselBatch.cert99072` · line 1168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert99072 : RieselBatch.Covers RieselBatch.gaps 99072 99328
```

- `RieselBatch.cert99328` · line 1171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert99328 : RieselBatch.Covers RieselBatch.gaps 99328 99584
```

- `RieselBatch.cert99584` · line 1174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert99584 : RieselBatch.Covers RieselBatch.gaps 99584 99840
```

- `RieselBatch.cert99840` · line 1177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert99840 : RieselBatch.Covers RieselBatch.gaps 99840 100096
```

- `RieselBatch.cert100096` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert100096 : RieselBatch.Covers RieselBatch.gaps 100096 100352
```

- `RieselBatch.cert100352` · line 1183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert100352 : RieselBatch.Covers RieselBatch.gaps 100352 100608
```

- `RieselBatch.cert100608` · line 1186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert100608 : RieselBatch.Covers RieselBatch.gaps 100608 100864
```

- `RieselBatch.cert100864` · line 1189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert100864 : RieselBatch.Covers RieselBatch.gaps 100864 101120
```

- `RieselBatch.cert101120` · line 1192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert101120 : RieselBatch.Covers RieselBatch.gaps 101120 101376
```

- `RieselBatch.cert101376` · line 1195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert101376 : RieselBatch.Covers RieselBatch.gaps 101376 101632
```

- `RieselBatch.cert101632` · line 1198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert101632 : RieselBatch.Covers RieselBatch.gaps 101632 101888
```

- `RieselBatch.cert101888` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert101888 : RieselBatch.Covers RieselBatch.gaps 101888 102144
```

- `RieselBatch.cert102144` · line 1204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert102144 : RieselBatch.Covers RieselBatch.gaps 102144 102400
```

- `RieselBatch.cert102400` · line 1207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert102400 : RieselBatch.Covers RieselBatch.gaps 102400 102656
```

- `RieselBatch.cert102656` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert102656 : RieselBatch.Covers RieselBatch.gaps 102656 102912
```

- `RieselBatch.cert102912` · line 1213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert102912 : RieselBatch.Covers RieselBatch.gaps 102912 103168
```

- `RieselBatch.cert103168` · line 1216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert103168 : RieselBatch.Covers RieselBatch.gaps 103168 103424
```

- `RieselBatch.cert103424` · line 1219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert103424 : RieselBatch.Covers RieselBatch.gaps 103424 103680
```

- `RieselBatch.cert103680` · line 1222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert103680 : RieselBatch.Covers RieselBatch.gaps 103680 103936
```

- `RieselBatch.cert103936` · line 1225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert103936 : RieselBatch.Covers RieselBatch.gaps 103936 104192
```

- `RieselBatch.cert104192` · line 1228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert104192 : RieselBatch.Covers RieselBatch.gaps 104192 104448
```

- `RieselBatch.cert104448` · line 1231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert104448 : RieselBatch.Covers RieselBatch.gaps 104448 104704
```

- `RieselBatch.cert104704` · line 1234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert104704 : RieselBatch.Covers RieselBatch.gaps 104704 104960
```

- `RieselBatch.cert104960` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert104960 : RieselBatch.Covers RieselBatch.gaps 104960 105216
```

- `RieselBatch.cert105216` · line 1240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert105216 : RieselBatch.Covers RieselBatch.gaps 105216 105472
```

- `RieselBatch.cert105472` · line 1243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert105472 : RieselBatch.Covers RieselBatch.gaps 105472 105728
```

- `RieselBatch.cert105728` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert105728 : RieselBatch.Covers RieselBatch.gaps 105728 105984
```

- `RieselBatch.cert105984` · line 1249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert105984 : RieselBatch.Covers RieselBatch.gaps 105984 106240
```

- `RieselBatch.cert106240` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert106240 : RieselBatch.Covers RieselBatch.gaps 106240 106496
```

- `RieselBatch.cert106496` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert106496 : RieselBatch.Covers RieselBatch.gaps 106496 106752
```

- `RieselBatch.cert106752` · line 1258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert106752 : RieselBatch.Covers RieselBatch.gaps 106752 107008
```

- `RieselBatch.cert107008` · line 1261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert107008 : RieselBatch.Covers RieselBatch.gaps 107008 107264
```

- `RieselBatch.cert107264` · line 1264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert107264 : RieselBatch.Covers RieselBatch.gaps 107264 107520
```

- `RieselBatch.cert107520` · line 1267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert107520 : RieselBatch.Covers RieselBatch.gaps 107520 107776
```

- `RieselBatch.cert107776` · line 1270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert107776 : RieselBatch.Covers RieselBatch.gaps 107776 108032
```

- `RieselBatch.cert108032` · line 1273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert108032 : RieselBatch.Covers RieselBatch.gaps 108032 108288
```

- `RieselBatch.cert108288` · line 1276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert108288 : RieselBatch.Covers RieselBatch.gaps 108288 108544
```

- `RieselBatch.cert108544` · line 1279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert108544 : RieselBatch.Covers RieselBatch.gaps 108544 108800
```

- `RieselBatch.cert108800` · line 1282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert108800 : RieselBatch.Covers RieselBatch.gaps 108800 109056
```

- `RieselBatch.cert109056` · line 1285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert109056 : RieselBatch.Covers RieselBatch.gaps 109056 109312
```

- `RieselBatch.cert109312` · line 1288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert109312 : RieselBatch.Covers RieselBatch.gaps 109312 109568
```

- `RieselBatch.cert109568` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert109568 : RieselBatch.Covers RieselBatch.gaps 109568 109824
```

- `RieselBatch.cert109824` · line 1294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert109824 : RieselBatch.Covers RieselBatch.gaps 109824 110080
```

- `RieselBatch.cert110080` · line 1297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert110080 : RieselBatch.Covers RieselBatch.gaps 110080 110336
```

- `RieselBatch.cert110336` · line 1300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert110336 : RieselBatch.Covers RieselBatch.gaps 110336 110592
```

- `RieselBatch.cert110592` · line 1303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert110592 : RieselBatch.Covers RieselBatch.gaps 110592 110848
```

- `RieselBatch.cert110848` · line 1306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert110848 : RieselBatch.Covers RieselBatch.gaps 110848 111104
```

- `RieselBatch.cert111104` · line 1309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert111104 : RieselBatch.Covers RieselBatch.gaps 111104 111360
```

- `RieselBatch.cert111360` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert111360 : RieselBatch.Covers RieselBatch.gaps 111360 111616
```

- `RieselBatch.cert111616` · line 1315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert111616 : RieselBatch.Covers RieselBatch.gaps 111616 111872
```

- `RieselBatch.cert111872` · line 1318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert111872 : RieselBatch.Covers RieselBatch.gaps 111872 112128
```

- `RieselBatch.cert112128` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert112128 : RieselBatch.Covers RieselBatch.gaps 112128 112384
```

- `RieselBatch.cert112384` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert112384 : RieselBatch.Covers RieselBatch.gaps 112384 112640
```

- `RieselBatch.cert112640` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert112640 : RieselBatch.Covers RieselBatch.gaps 112640 112896
```

- `RieselBatch.cert112896` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert112896 : RieselBatch.Covers RieselBatch.gaps 112896 113152
```

- `RieselBatch.cert113152` · line 1333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert113152 : RieselBatch.Covers RieselBatch.gaps 113152 113408
```

- `RieselBatch.cert113408` · line 1336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert113408 : RieselBatch.Covers RieselBatch.gaps 113408 113664
```

- `RieselBatch.cert113664` · line 1339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert113664 : RieselBatch.Covers RieselBatch.gaps 113664 113920
```

- `RieselBatch.cert113920` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert113920 : RieselBatch.Covers RieselBatch.gaps 113920 114176
```

- `RieselBatch.cert114176` · line 1345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert114176 : RieselBatch.Covers RieselBatch.gaps 114176 114432
```

- `RieselBatch.cert114432` · line 1348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert114432 : RieselBatch.Covers RieselBatch.gaps 114432 114688
```

- `RieselBatch.cert114688` · line 1351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert114688 : RieselBatch.Covers RieselBatch.gaps 114688 114944
```

- `RieselBatch.cert114944` · line 1354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert114944 : RieselBatch.Covers RieselBatch.gaps 114944 115200
```

- `RieselBatch.cert115200` · line 1357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert115200 : RieselBatch.Covers RieselBatch.gaps 115200 115456
```

- `RieselBatch.cert115456` · line 1360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert115456 : RieselBatch.Covers RieselBatch.gaps 115456 115712
```

- `RieselBatch.cert115712` · line 1363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert115712 : RieselBatch.Covers RieselBatch.gaps 115712 115968
```

- `RieselBatch.cert115968` · line 1366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert115968 : RieselBatch.Covers RieselBatch.gaps 115968 116224
```

- `RieselBatch.cert116224` · line 1369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert116224 : RieselBatch.Covers RieselBatch.gaps 116224 116480
```

- `RieselBatch.cert116480` · line 1372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert116480 : RieselBatch.Covers RieselBatch.gaps 116480 116736
```

- `RieselBatch.cert116736` · line 1375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert116736 : RieselBatch.Covers RieselBatch.gaps 116736 116992
```

- `RieselBatch.cert116992` · line 1378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert116992 : RieselBatch.Covers RieselBatch.gaps 116992 117248
```

- `RieselBatch.cert117248` · line 1381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert117248 : RieselBatch.Covers RieselBatch.gaps 117248 117504
```

- `RieselBatch.cert117504` · line 1384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert117504 : RieselBatch.Covers RieselBatch.gaps 117504 117760
```

- `RieselBatch.cert117760` · line 1387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert117760 : RieselBatch.Covers RieselBatch.gaps 117760 118016
```

- `RieselBatch.cert118016` · line 1390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert118016 : RieselBatch.Covers RieselBatch.gaps 118016 118272
```

- `RieselBatch.cert118272` · line 1393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert118272 : RieselBatch.Covers RieselBatch.gaps 118272 118528
```

- `RieselBatch.cert118528` · line 1396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert118528 : RieselBatch.Covers RieselBatch.gaps 118528 118784
```

- `RieselBatch.cert118784` · line 1399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert118784 : RieselBatch.Covers RieselBatch.gaps 118784 119040
```

- `RieselBatch.cert119040` · line 1402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert119040 : RieselBatch.Covers RieselBatch.gaps 119040 119296
```

- `RieselBatch.cert119296` · line 1405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert119296 : RieselBatch.Covers RieselBatch.gaps 119296 119552
```

- `RieselBatch.cert119552` · line 1408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert119552 : RieselBatch.Covers RieselBatch.gaps 119552 119808
```

- `RieselBatch.cert119808` · line 1411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert119808 : RieselBatch.Covers RieselBatch.gaps 119808 120064
```

- `RieselBatch.cert120064` · line 1414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert120064 : RieselBatch.Covers RieselBatch.gaps 120064 120320
```

- `RieselBatch.cert120320` · line 1417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert120320 : RieselBatch.Covers RieselBatch.gaps 120320 120576
```

- `RieselBatch.cert120576` · line 1420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert120576 : RieselBatch.Covers RieselBatch.gaps 120576 120832
```

- `RieselBatch.cert120832` · line 1423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert120832 : RieselBatch.Covers RieselBatch.gaps 120832 121088
```

- `RieselBatch.cert121088` · line 1426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert121088 : RieselBatch.Covers RieselBatch.gaps 121088 121344
```

- `RieselBatch.cert121344` · line 1429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert121344 : RieselBatch.Covers RieselBatch.gaps 121344 121600
```

- `RieselBatch.cert121600` · line 1432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert121600 : RieselBatch.Covers RieselBatch.gaps 121600 121856
```

- `RieselBatch.cert121856` · line 1435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert121856 : RieselBatch.Covers RieselBatch.gaps 121856 122112
```

- `RieselBatch.cert122112` · line 1438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert122112 : RieselBatch.Covers RieselBatch.gaps 122112 122368
```

- `RieselBatch.cert122368` · line 1441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert122368 : RieselBatch.Covers RieselBatch.gaps 122368 122624
```

- `RieselBatch.cert122624` · line 1444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert122624 : RieselBatch.Covers RieselBatch.gaps 122624 122880
```

- `RieselBatch.cert122880` · line 1447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert122880 : RieselBatch.Covers RieselBatch.gaps 122880 123136
```

- `RieselBatch.cert123136` · line 1450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert123136 : RieselBatch.Covers RieselBatch.gaps 123136 123392
```

- `RieselBatch.cert123392` · line 1453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert123392 : RieselBatch.Covers RieselBatch.gaps 123392 123648
```

- `RieselBatch.cert123648` · line 1456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert123648 : RieselBatch.Covers RieselBatch.gaps 123648 123904
```

- `RieselBatch.cert123904` · line 1459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert123904 : RieselBatch.Covers RieselBatch.gaps 123904 124160
```

- `RieselBatch.cert124160` · line 1462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert124160 : RieselBatch.Covers RieselBatch.gaps 124160 124416
```

- `RieselBatch.cert124416` · line 1465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert124416 : RieselBatch.Covers RieselBatch.gaps 124416 124672
```

- `RieselBatch.cert124672` · line 1468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert124672 : RieselBatch.Covers RieselBatch.gaps 124672 124928
```

- `RieselBatch.cert124928` · line 1471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert124928 : RieselBatch.Covers RieselBatch.gaps 124928 125184
```

- `RieselBatch.cert125184` · line 1474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert125184 : RieselBatch.Covers RieselBatch.gaps 125184 125440
```

- `RieselBatch.cert125440` · line 1477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert125440 : RieselBatch.Covers RieselBatch.gaps 125440 125696
```

- `RieselBatch.cert125696` · line 1480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert125696 : RieselBatch.Covers RieselBatch.gaps 125696 125952
```

- `RieselBatch.cert125952` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert125952 : RieselBatch.Covers RieselBatch.gaps 125952 126208
```

- `RieselBatch.cert126208` · line 1486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert126208 : RieselBatch.Covers RieselBatch.gaps 126208 126464
```

- `RieselBatch.cert126464` · line 1489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert126464 : RieselBatch.Covers RieselBatch.gaps 126464 126720
```

- `RieselBatch.cert126720` · line 1492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert126720 : RieselBatch.Covers RieselBatch.gaps 126720 126976
```

- `RieselBatch.cert126976` · line 1495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert126976 : RieselBatch.Covers RieselBatch.gaps 126976 127232
```

- `RieselBatch.cert127232` · line 1498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert127232 : RieselBatch.Covers RieselBatch.gaps 127232 127488
```

- `RieselBatch.cert127488` · line 1501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert127488 : RieselBatch.Covers RieselBatch.gaps 127488 127744
```

- `RieselBatch.cert127744` · line 1504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert127744 : RieselBatch.Covers RieselBatch.gaps 127744 128000
```

- `RieselBatch.cert128000` · line 1507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert128000 : RieselBatch.Covers RieselBatch.gaps 128000 128256
```

- `RieselBatch.cert128256` · line 1510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert128256 : RieselBatch.Covers RieselBatch.gaps 128256 128512
```

- `RieselBatch.cert128512` · line 1513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert128512 : RieselBatch.Covers RieselBatch.gaps 128512 128768
```

- `RieselBatch.cert128768` · line 1516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert128768 : RieselBatch.Covers RieselBatch.gaps 128768 129024
```

- `RieselBatch.cert129024` · line 1519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert129024 : RieselBatch.Covers RieselBatch.gaps 129024 129280
```

- `RieselBatch.cert129280` · line 1522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert129280 : RieselBatch.Covers RieselBatch.gaps 129280 129536
```

- `RieselBatch.cert129536` · line 1525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert129536 : RieselBatch.Covers RieselBatch.gaps 129536 129792
```

- `RieselBatch.cert129792` · line 1528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert129792 : RieselBatch.Covers RieselBatch.gaps 129792 130048
```

- `RieselBatch.cert130048` · line 1531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert130048 : RieselBatch.Covers RieselBatch.gaps 130048 130304
```

- `RieselBatch.cert130304` · line 1534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert130304 : RieselBatch.Covers RieselBatch.gaps 130304 130560
```

- `RieselBatch.cert130560` · line 1537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert130560 : RieselBatch.Covers RieselBatch.gaps 130560 130816
```

- `RieselBatch.cert130816` · line 1540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert130816 : RieselBatch.Covers RieselBatch.gaps 130816 131072
```

- `RieselBatch.cert131072` · line 1543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert131072 : RieselBatch.Covers RieselBatch.gaps 131072 131328
```

- `RieselBatch.cert131328` · line 1546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert131328 : RieselBatch.Covers RieselBatch.gaps 131328 131584
```

- `RieselBatch.cert131584` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert131584 : RieselBatch.Covers RieselBatch.gaps 131584 131840
```

- `RieselBatch.cert131840` · line 1552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert131840 : RieselBatch.Covers RieselBatch.gaps 131840 132096
```

- `RieselBatch.cert132096` · line 1555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert132096 : RieselBatch.Covers RieselBatch.gaps 132096 132352
```

- `RieselBatch.cert132352` · line 1558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert132352 : RieselBatch.Covers RieselBatch.gaps 132352 132608
```

- `RieselBatch.cert132608` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert132608 : RieselBatch.Covers RieselBatch.gaps 132608 132864
```

- `RieselBatch.cert132864` · line 1564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert132864 : RieselBatch.Covers RieselBatch.gaps 132864 133120
```

- `RieselBatch.cert133120` · line 1567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert133120 : RieselBatch.Covers RieselBatch.gaps 133120 133376
```

- `RieselBatch.cert133376` · line 1570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert133376 : RieselBatch.Covers RieselBatch.gaps 133376 133632
```

- `RieselBatch.cert133632` · line 1573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert133632 : RieselBatch.Covers RieselBatch.gaps 133632 133888
```

- `RieselBatch.cert133888` · line 1576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert133888 : RieselBatch.Covers RieselBatch.gaps 133888 134144
```

- `RieselBatch.cert134144` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert134144 : RieselBatch.Covers RieselBatch.gaps 134144 134400
```

- `RieselBatch.cert134400` · line 1582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert134400 : RieselBatch.Covers RieselBatch.gaps 134400 134656
```

- `RieselBatch.cert134656` · line 1585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert134656 : RieselBatch.Covers RieselBatch.gaps 134656 134912
```

- `RieselBatch.cert134912` · line 1588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert134912 : RieselBatch.Covers RieselBatch.gaps 134912 135168
```

- `RieselBatch.cert135168` · line 1591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert135168 : RieselBatch.Covers RieselBatch.gaps 135168 135424
```

- `RieselBatch.cert135424` · line 1594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert135424 : RieselBatch.Covers RieselBatch.gaps 135424 135680
```

- `RieselBatch.cert135680` · line 1597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert135680 : RieselBatch.Covers RieselBatch.gaps 135680 135936
```

- `RieselBatch.cert135936` · line 1600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert135936 : RieselBatch.Covers RieselBatch.gaps 135936 136192
```

- `RieselBatch.cert136192` · line 1603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert136192 : RieselBatch.Covers RieselBatch.gaps 136192 136448
```

- `RieselBatch.cert136448` · line 1606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert136448 : RieselBatch.Covers RieselBatch.gaps 136448 136704
```

- `RieselBatch.cert136704` · line 1609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert136704 : RieselBatch.Covers RieselBatch.gaps 136704 136960
```

- `RieselBatch.cert136960` · line 1612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert136960 : RieselBatch.Covers RieselBatch.gaps 136960 137216
```

- `RieselBatch.cert137216` · line 1615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert137216 : RieselBatch.Covers RieselBatch.gaps 137216 137472
```

- `RieselBatch.cert137472` · line 1618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert137472 : RieselBatch.Covers RieselBatch.gaps 137472 137728
```

- `RieselBatch.cert137728` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert137728 : RieselBatch.Covers RieselBatch.gaps 137728 137984
```

- `RieselBatch.cert137984` · line 1624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert137984 : RieselBatch.Covers RieselBatch.gaps 137984 138240
```

- `RieselBatch.cert138240` · line 1627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert138240 : RieselBatch.Covers RieselBatch.gaps 138240 138496
```

- `RieselBatch.cert138496` · line 1630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert138496 : RieselBatch.Covers RieselBatch.gaps 138496 138752
```

- `RieselBatch.cert138752` · line 1633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert138752 : RieselBatch.Covers RieselBatch.gaps 138752 139008
```

- `RieselBatch.cert139008` · line 1636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert139008 : RieselBatch.Covers RieselBatch.gaps 139008 139264
```

- `RieselBatch.cert139264` · line 1639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert139264 : RieselBatch.Covers RieselBatch.gaps 139264 139520
```

- `RieselBatch.cert139520` · line 1642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert139520 : RieselBatch.Covers RieselBatch.gaps 139520 139776
```

- `RieselBatch.cert139776` · line 1645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert139776 : RieselBatch.Covers RieselBatch.gaps 139776 140032
```

- `RieselBatch.cert140032` · line 1648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert140032 : RieselBatch.Covers RieselBatch.gaps 140032 140288
```

- `RieselBatch.cert140288` · line 1651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert140288 : RieselBatch.Covers RieselBatch.gaps 140288 140544
```

- `RieselBatch.cert140544` · line 1654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert140544 : RieselBatch.Covers RieselBatch.gaps 140544 140800
```

- `RieselBatch.cert140800` · line 1657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert140800 : RieselBatch.Covers RieselBatch.gaps 140800 141056
```

- `RieselBatch.cert141056` · line 1660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert141056 : RieselBatch.Covers RieselBatch.gaps 141056 141312
```

- `RieselBatch.cert141312` · line 1663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert141312 : RieselBatch.Covers RieselBatch.gaps 141312 141568
```

- `RieselBatch.cert141568` · line 1666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert141568 : RieselBatch.Covers RieselBatch.gaps 141568 141824
```

- `RieselBatch.cert141824` · line 1669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert141824 : RieselBatch.Covers RieselBatch.gaps 141824 142080
```

- `RieselBatch.cert142080` · line 1672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert142080 : RieselBatch.Covers RieselBatch.gaps 142080 142336
```

- `RieselBatch.cert142336` · line 1675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert142336 : RieselBatch.Covers RieselBatch.gaps 142336 142592
```

- `RieselBatch.cert142592` · line 1678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert142592 : RieselBatch.Covers RieselBatch.gaps 142592 142848
```

- `RieselBatch.cert142848` · line 1681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert142848 : RieselBatch.Covers RieselBatch.gaps 142848 143104
```

- `RieselBatch.cert143104` · line 1684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert143104 : RieselBatch.Covers RieselBatch.gaps 143104 143360
```

- `RieselBatch.cert143360` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert143360 : RieselBatch.Covers RieselBatch.gaps 143360 143616
```

- `RieselBatch.cert143616` · line 1690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert143616 : RieselBatch.Covers RieselBatch.gaps 143616 143872
```

- `RieselBatch.cert143872` · line 1693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert143872 : RieselBatch.Covers RieselBatch.gaps 143872 144128
```

- `RieselBatch.cert144128` · line 1696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert144128 : RieselBatch.Covers RieselBatch.gaps 144128 144384
```

- `RieselBatch.cert144384` · line 1699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert144384 : RieselBatch.Covers RieselBatch.gaps 144384 144640
```

- `RieselBatch.cert144640` · line 1702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert144640 : RieselBatch.Covers RieselBatch.gaps 144640 144896
```

- `RieselBatch.cert144896` · line 1705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert144896 : RieselBatch.Covers RieselBatch.gaps 144896 145152
```

- `RieselBatch.cert145152` · line 1708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert145152 : RieselBatch.Covers RieselBatch.gaps 145152 145408
```

- `RieselBatch.cert145408` · line 1711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert145408 : RieselBatch.Covers RieselBatch.gaps 145408 145664
```

- `RieselBatch.cert145664` · line 1714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert145664 : RieselBatch.Covers RieselBatch.gaps 145664 145920
```

- `RieselBatch.cert145920` · line 1717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert145920 : RieselBatch.Covers RieselBatch.gaps 145920 146176
```

- `RieselBatch.cert146176` · line 1720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert146176 : RieselBatch.Covers RieselBatch.gaps 146176 146432
```

- `RieselBatch.cert146432` · line 1723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert146432 : RieselBatch.Covers RieselBatch.gaps 146432 146688
```

- `RieselBatch.cert146688` · line 1726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert146688 : RieselBatch.Covers RieselBatch.gaps 146688 146944
```

- `RieselBatch.cert146944` · line 1729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert146944 : RieselBatch.Covers RieselBatch.gaps 146944 147200
```

- `RieselBatch.cert147200` · line 1732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert147200 : RieselBatch.Covers RieselBatch.gaps 147200 147456
```

- `RieselBatch.cert147456` · line 1735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert147456 : RieselBatch.Covers RieselBatch.gaps 147456 147712
```

- `RieselBatch.cert147712` · line 1738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert147712 : RieselBatch.Covers RieselBatch.gaps 147712 147968
```

- `RieselBatch.cert147968` · line 1741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert147968 : RieselBatch.Covers RieselBatch.gaps 147968 148224
```

- `RieselBatch.cert148224` · line 1744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert148224 : RieselBatch.Covers RieselBatch.gaps 148224 148480
```

- `RieselBatch.cert148480` · line 1747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert148480 : RieselBatch.Covers RieselBatch.gaps 148480 148736
```

- `RieselBatch.cert148736` · line 1750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert148736 : RieselBatch.Covers RieselBatch.gaps 148736 148992
```

- `RieselBatch.cert148992` · line 1753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert148992 : RieselBatch.Covers RieselBatch.gaps 148992 149248
```

- `RieselBatch.cert149248` · line 1756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert149248 : RieselBatch.Covers RieselBatch.gaps 149248 149504
```

- `RieselBatch.cert149504` · line 1759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert149504 : RieselBatch.Covers RieselBatch.gaps 149504 149760
```

- `RieselBatch.cert149760` · line 1762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert149760 : RieselBatch.Covers RieselBatch.gaps 149760 150016
```

- `RieselBatch.cert150016` · line 1765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert150016 : RieselBatch.Covers RieselBatch.gaps 150016 150272
```

- `RieselBatch.cert150272` · line 1768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert150272 : RieselBatch.Covers RieselBatch.gaps 150272 150528
```

- `RieselBatch.cert150528` · line 1771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert150528 : RieselBatch.Covers RieselBatch.gaps 150528 150784
```

- `RieselBatch.cert150784` · line 1774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert150784 : RieselBatch.Covers RieselBatch.gaps 150784 151040
```

- `RieselBatch.cert151040` · line 1777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert151040 : RieselBatch.Covers RieselBatch.gaps 151040 151296
```

- `RieselBatch.cert151296` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert151296 : RieselBatch.Covers RieselBatch.gaps 151296 151552
```

- `RieselBatch.cert151552` · line 1783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert151552 : RieselBatch.Covers RieselBatch.gaps 151552 151808
```

- `RieselBatch.cert151808` · line 1786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert151808 : RieselBatch.Covers RieselBatch.gaps 151808 152064
```

- `RieselBatch.cert152064` · line 1789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert152064 : RieselBatch.Covers RieselBatch.gaps 152064 152320
```

- `RieselBatch.cert152320` · line 1792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert152320 : RieselBatch.Covers RieselBatch.gaps 152320 152576
```

- `RieselBatch.cert152576` · line 1795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert152576 : RieselBatch.Covers RieselBatch.gaps 152576 152832
```

- `RieselBatch.cert152832` · line 1798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert152832 : RieselBatch.Covers RieselBatch.gaps 152832 153088
```

- `RieselBatch.cert153088` · line 1801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert153088 : RieselBatch.Covers RieselBatch.gaps 153088 153344
```

- `RieselBatch.cert153344` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert153344 : RieselBatch.Covers RieselBatch.gaps 153344 153600
```

- `RieselBatch.cert153600` · line 1807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert153600 : RieselBatch.Covers RieselBatch.gaps 153600 153856
```

- `RieselBatch.cert153856` · line 1810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert153856 : RieselBatch.Covers RieselBatch.gaps 153856 154112
```

- `RieselBatch.cert154112` · line 1813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert154112 : RieselBatch.Covers RieselBatch.gaps 154112 154368
```

- `RieselBatch.cert154368` · line 1816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert154368 : RieselBatch.Covers RieselBatch.gaps 154368 154624
```

- `RieselBatch.cert154624` · line 1819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert154624 : RieselBatch.Covers RieselBatch.gaps 154624 154880
```

- `RieselBatch.cert154880` · line 1822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert154880 : RieselBatch.Covers RieselBatch.gaps 154880 155136
```

- `RieselBatch.cert155136` · line 1825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert155136 : RieselBatch.Covers RieselBatch.gaps 155136 155392
```

- `RieselBatch.cert155392` · line 1828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert155392 : RieselBatch.Covers RieselBatch.gaps 155392 155648
```

- `RieselBatch.cert155648` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert155648 : RieselBatch.Covers RieselBatch.gaps 155648 155904
```

- `RieselBatch.cert155904` · line 1834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert155904 : RieselBatch.Covers RieselBatch.gaps 155904 156160
```

- `RieselBatch.cert156160` · line 1837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert156160 : RieselBatch.Covers RieselBatch.gaps 156160 156416
```

- `RieselBatch.cert156416` · line 1840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert156416 : RieselBatch.Covers RieselBatch.gaps 156416 156672
```

- `RieselBatch.cert156672` · line 1843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert156672 : RieselBatch.Covers RieselBatch.gaps 156672 156928
```

- `RieselBatch.cert156928` · line 1846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert156928 : RieselBatch.Covers RieselBatch.gaps 156928 157184
```

- `RieselBatch.cert157184` · line 1849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert157184 : RieselBatch.Covers RieselBatch.gaps 157184 157440
```

- `RieselBatch.cert157440` · line 1852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert157440 : RieselBatch.Covers RieselBatch.gaps 157440 157696
```

- `RieselBatch.cert157696` · line 1855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert157696 : RieselBatch.Covers RieselBatch.gaps 157696 157952
```

- `RieselBatch.cert157952` · line 1858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert157952 : RieselBatch.Covers RieselBatch.gaps 157952 158208
```

- `RieselBatch.cert158208` · line 1861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert158208 : RieselBatch.Covers RieselBatch.gaps 158208 158464
```

- `RieselBatch.cert158464` · line 1864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert158464 : RieselBatch.Covers RieselBatch.gaps 158464 158720
```

- `RieselBatch.cert158720` · line 1867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert158720 : RieselBatch.Covers RieselBatch.gaps 158720 158976
```

- `RieselBatch.cert158976` · line 1870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert158976 : RieselBatch.Covers RieselBatch.gaps 158976 159232
```

- `RieselBatch.cert159232` · line 1873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert159232 : RieselBatch.Covers RieselBatch.gaps 159232 159488
```

- `RieselBatch.cert159488` · line 1876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert159488 : RieselBatch.Covers RieselBatch.gaps 159488 159744
```

- `RieselBatch.cert159744` · line 1879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert159744 : RieselBatch.Covers RieselBatch.gaps 159744 160000
```

- `RieselBatch.cert160000` · line 1882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert160000 : RieselBatch.Covers RieselBatch.gaps 160000 160256
```

- `RieselBatch.cert160256` · line 1885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert160256 : RieselBatch.Covers RieselBatch.gaps 160256 160512
```

- `RieselBatch.cert160512` · line 1888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert160512 : RieselBatch.Covers RieselBatch.gaps 160512 160768
```

- `RieselBatch.cert160768` · line 1891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert160768 : RieselBatch.Covers RieselBatch.gaps 160768 161024
```

- `RieselBatch.cert161024` · line 1894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert161024 : RieselBatch.Covers RieselBatch.gaps 161024 161280
```

- `RieselBatch.cert161280` · line 1897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert161280 : RieselBatch.Covers RieselBatch.gaps 161280 161536
```

- `RieselBatch.cert161536` · line 1900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert161536 : RieselBatch.Covers RieselBatch.gaps 161536 161792
```

- `RieselBatch.cert161792` · line 1903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert161792 : RieselBatch.Covers RieselBatch.gaps 161792 162048
```

- `RieselBatch.cert162048` · line 1906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert162048 : RieselBatch.Covers RieselBatch.gaps 162048 162304
```

- `RieselBatch.cert162304` · line 1909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert162304 : RieselBatch.Covers RieselBatch.gaps 162304 162560
```

- `RieselBatch.cert162560` · line 1912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert162560 : RieselBatch.Covers RieselBatch.gaps 162560 162816
```

- `RieselBatch.cert162816` · line 1915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert162816 : RieselBatch.Covers RieselBatch.gaps 162816 163072
```

- `RieselBatch.cert163072` · line 1918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert163072 : RieselBatch.Covers RieselBatch.gaps 163072 163328
```

- `RieselBatch.cert163328` · line 1921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert163328 : RieselBatch.Covers RieselBatch.gaps 163328 163584
```

- `RieselBatch.cert163584` · line 1924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert163584 : RieselBatch.Covers RieselBatch.gaps 163584 163840
```

- `RieselBatch.cert163840` · line 1927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert163840 : RieselBatch.Covers RieselBatch.gaps 163840 164096
```

- `RieselBatch.cert164096` · line 1930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert164096 : RieselBatch.Covers RieselBatch.gaps 164096 164352
```

- `RieselBatch.cert164352` · line 1933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert164352 : RieselBatch.Covers RieselBatch.gaps 164352 164608
```

- `RieselBatch.cert164608` · line 1936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert164608 : RieselBatch.Covers RieselBatch.gaps 164608 164864
```

- `RieselBatch.cert164864` · line 1939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert164864 : RieselBatch.Covers RieselBatch.gaps 164864 165120
```

- `RieselBatch.cert165120` · line 1942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert165120 : RieselBatch.Covers RieselBatch.gaps 165120 165376
```

- `RieselBatch.cert165376` · line 1945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert165376 : RieselBatch.Covers RieselBatch.gaps 165376 165632
```

- `RieselBatch.cert165632` · line 1948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert165632 : RieselBatch.Covers RieselBatch.gaps 165632 165888
```

- `RieselBatch.cert165888` · line 1951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert165888 : RieselBatch.Covers RieselBatch.gaps 165888 166144
```

- `RieselBatch.cert166144` · line 1954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert166144 : RieselBatch.Covers RieselBatch.gaps 166144 166400
```

- `RieselBatch.cert166400` · line 1957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert166400 : RieselBatch.Covers RieselBatch.gaps 166400 166656
```

- `RieselBatch.cert166656` · line 1960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert166656 : RieselBatch.Covers RieselBatch.gaps 166656 166912
```

- `RieselBatch.cert166912` · line 1963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert166912 : RieselBatch.Covers RieselBatch.gaps 166912 167168
```

- `RieselBatch.cert167168` · line 1966 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert167168 : RieselBatch.Covers RieselBatch.gaps 167168 167424
```

- `RieselBatch.cert167424` · line 1969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert167424 : RieselBatch.Covers RieselBatch.gaps 167424 167680
```

- `RieselBatch.cert167680` · line 1972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert167680 : RieselBatch.Covers RieselBatch.gaps 167680 167936
```

- `RieselBatch.cert167936` · line 1975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert167936 : RieselBatch.Covers RieselBatch.gaps 167936 168192
```

- `RieselBatch.cert168192` · line 1978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert168192 : RieselBatch.Covers RieselBatch.gaps 168192 168448
```

- `RieselBatch.cert168448` · line 1981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert168448 : RieselBatch.Covers RieselBatch.gaps 168448 168704
```

- `RieselBatch.cert168704` · line 1984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert168704 : RieselBatch.Covers RieselBatch.gaps 168704 168960
```

- `RieselBatch.cert168960` · line 1987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert168960 : RieselBatch.Covers RieselBatch.gaps 168960 169216
```

- `RieselBatch.cert169216` · line 1990 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert169216 : RieselBatch.Covers RieselBatch.gaps 169216 169472
```

- `RieselBatch.cert169472` · line 1993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert169472 : RieselBatch.Covers RieselBatch.gaps 169472 169728
```

- `RieselBatch.cert169728` · line 1996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert169728 : RieselBatch.Covers RieselBatch.gaps 169728 169984
```

- `RieselBatch.cert169984` · line 1999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert169984 : RieselBatch.Covers RieselBatch.gaps 169984 170240
```

- `RieselBatch.cert170240` · line 2002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert170240 : RieselBatch.Covers RieselBatch.gaps 170240 170496
```

- `RieselBatch.cert170496` · line 2005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert170496 : RieselBatch.Covers RieselBatch.gaps 170496 170752
```

- `RieselBatch.cert170752` · line 2008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert170752 : RieselBatch.Covers RieselBatch.gaps 170752 171008
```

- `RieselBatch.cert171008` · line 2011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert171008 : RieselBatch.Covers RieselBatch.gaps 171008 171264
```

- `RieselBatch.cert171264` · line 2014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert171264 : RieselBatch.Covers RieselBatch.gaps 171264 171520
```

- `RieselBatch.cert171520` · line 2017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert171520 : RieselBatch.Covers RieselBatch.gaps 171520 171776
```

- `RieselBatch.cert171776` · line 2020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert171776 : RieselBatch.Covers RieselBatch.gaps 171776 172032
```

- `RieselBatch.cert172032` · line 2023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert172032 : RieselBatch.Covers RieselBatch.gaps 172032 172288
```

- `RieselBatch.cert172288` · line 2026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert172288 : RieselBatch.Covers RieselBatch.gaps 172288 172544
```

- `RieselBatch.cert172544` · line 2029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert172544 : RieselBatch.Covers RieselBatch.gaps 172544 172800
```

- `RieselBatch.cert172800` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert172800 : RieselBatch.Covers RieselBatch.gaps 172800 173056
```

- `RieselBatch.cert173056` · line 2035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert173056 : RieselBatch.Covers RieselBatch.gaps 173056 173312
```

- `RieselBatch.cert173312` · line 2038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert173312 : RieselBatch.Covers RieselBatch.gaps 173312 173568
```

- `RieselBatch.cert173568` · line 2041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert173568 : RieselBatch.Covers RieselBatch.gaps 173568 173824
```

- `RieselBatch.cert173824` · line 2044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert173824 : RieselBatch.Covers RieselBatch.gaps 173824 174080
```

- `RieselBatch.cert174080` · line 2047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert174080 : RieselBatch.Covers RieselBatch.gaps 174080 174336
```

- `RieselBatch.cert174336` · line 2050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert174336 : RieselBatch.Covers RieselBatch.gaps 174336 174592
```

- `RieselBatch.cert174592` · line 2053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert174592 : RieselBatch.Covers RieselBatch.gaps 174592 174848
```

- `RieselBatch.cert174848` · line 2056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert174848 : RieselBatch.Covers RieselBatch.gaps 174848 175104
```

- `RieselBatch.cert175104` · line 2059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert175104 : RieselBatch.Covers RieselBatch.gaps 175104 175360
```

- `RieselBatch.cert175360` · line 2062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert175360 : RieselBatch.Covers RieselBatch.gaps 175360 175616
```

- `RieselBatch.cert175616` · line 2065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert175616 : RieselBatch.Covers RieselBatch.gaps 175616 175872
```

- `RieselBatch.cert175872` · line 2068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert175872 : RieselBatch.Covers RieselBatch.gaps 175872 176128
```

- `RieselBatch.cert176128` · line 2071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert176128 : RieselBatch.Covers RieselBatch.gaps 176128 176384
```

- `RieselBatch.cert176384` · line 2074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert176384 : RieselBatch.Covers RieselBatch.gaps 176384 176640
```

- `RieselBatch.cert176640` · line 2077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert176640 : RieselBatch.Covers RieselBatch.gaps 176640 176896
```

- `RieselBatch.cert176896` · line 2080 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert176896 : RieselBatch.Covers RieselBatch.gaps 176896 177152
```

- `RieselBatch.cert177152` · line 2083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert177152 : RieselBatch.Covers RieselBatch.gaps 177152 177408
```

- `RieselBatch.cert177408` · line 2086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert177408 : RieselBatch.Covers RieselBatch.gaps 177408 177664
```

- `RieselBatch.cert177664` · line 2089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert177664 : RieselBatch.Covers RieselBatch.gaps 177664 177920
```

- `RieselBatch.cert177920` · line 2092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert177920 : RieselBatch.Covers RieselBatch.gaps 177920 178176
```

- `RieselBatch.cert178176` · line 2095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert178176 : RieselBatch.Covers RieselBatch.gaps 178176 178432
```

- `RieselBatch.cert178432` · line 2098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert178432 : RieselBatch.Covers RieselBatch.gaps 178432 178688
```

- `RieselBatch.cert178688` · line 2101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert178688 : RieselBatch.Covers RieselBatch.gaps 178688 178944
```

- `RieselBatch.cert178944` · line 2104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert178944 : RieselBatch.Covers RieselBatch.gaps 178944 179200
```

- `RieselBatch.cert179200` · line 2107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert179200 : RieselBatch.Covers RieselBatch.gaps 179200 179456
```

- `RieselBatch.cert179456` · line 2110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert179456 : RieselBatch.Covers RieselBatch.gaps 179456 179712
```

- `RieselBatch.cert179712` · line 2113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert179712 : RieselBatch.Covers RieselBatch.gaps 179712 179968
```

- `RieselBatch.cert179968` · line 2116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert179968 : RieselBatch.Covers RieselBatch.gaps 179968 180224
```

- `RieselBatch.cert180224` · line 2119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert180224 : RieselBatch.Covers RieselBatch.gaps 180224 180480
```

- `RieselBatch.cert180480` · line 2122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert180480 : RieselBatch.Covers RieselBatch.gaps 180480 180736
```

- `RieselBatch.cert180736` · line 2125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert180736 : RieselBatch.Covers RieselBatch.gaps 180736 180992
```

- `RieselBatch.cert180992` · line 2128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert180992 : RieselBatch.Covers RieselBatch.gaps 180992 181248
```

- `RieselBatch.cert181248` · line 2131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert181248 : RieselBatch.Covers RieselBatch.gaps 181248 181504
```

- `RieselBatch.cert181504` · line 2134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert181504 : RieselBatch.Covers RieselBatch.gaps 181504 181760
```

- `RieselBatch.cert181760` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert181760 : RieselBatch.Covers RieselBatch.gaps 181760 182016
```

- `RieselBatch.cert182016` · line 2140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert182016 : RieselBatch.Covers RieselBatch.gaps 182016 182272
```

- `RieselBatch.cert182272` · line 2143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert182272 : RieselBatch.Covers RieselBatch.gaps 182272 182528
```

- `RieselBatch.cert182528` · line 2146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert182528 : RieselBatch.Covers RieselBatch.gaps 182528 182784
```

- `RieselBatch.cert182784` · line 2149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert182784 : RieselBatch.Covers RieselBatch.gaps 182784 183040
```

- `RieselBatch.cert183040` · line 2152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert183040 : RieselBatch.Covers RieselBatch.gaps 183040 183296
```

- `RieselBatch.cert183296` · line 2155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert183296 : RieselBatch.Covers RieselBatch.gaps 183296 183552
```

- `RieselBatch.cert183552` · line 2158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert183552 : RieselBatch.Covers RieselBatch.gaps 183552 183808
```

- `RieselBatch.cert183808` · line 2161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert183808 : RieselBatch.Covers RieselBatch.gaps 183808 184064
```

- `RieselBatch.cert184064` · line 2164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert184064 : RieselBatch.Covers RieselBatch.gaps 184064 184320
```

- `RieselBatch.cert184320` · line 2167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert184320 : RieselBatch.Covers RieselBatch.gaps 184320 184576
```

- `RieselBatch.cert184576` · line 2170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert184576 : RieselBatch.Covers RieselBatch.gaps 184576 184832
```

- `RieselBatch.cert184832` · line 2173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert184832 : RieselBatch.Covers RieselBatch.gaps 184832 185088
```

- `RieselBatch.cert185088` · line 2176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert185088 : RieselBatch.Covers RieselBatch.gaps 185088 185344
```

- `RieselBatch.cert185344` · line 2179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert185344 : RieselBatch.Covers RieselBatch.gaps 185344 185600
```

- `RieselBatch.cert185600` · line 2182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert185600 : RieselBatch.Covers RieselBatch.gaps 185600 185856
```

- `RieselBatch.cert185856` · line 2185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert185856 : RieselBatch.Covers RieselBatch.gaps 185856 186112
```

- `RieselBatch.cert186112` · line 2188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert186112 : RieselBatch.Covers RieselBatch.gaps 186112 186368
```

- `RieselBatch.cert186368` · line 2191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert186368 : RieselBatch.Covers RieselBatch.gaps 186368 186624
```

- `RieselBatch.cert186624` · line 2194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert186624 : RieselBatch.Covers RieselBatch.gaps 186624 186880
```

- `RieselBatch.cert186880` · line 2197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert186880 : RieselBatch.Covers RieselBatch.gaps 186880 187136
```

- `RieselBatch.cert187136` · line 2200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert187136 : RieselBatch.Covers RieselBatch.gaps 187136 187392
```

- `RieselBatch.cert187392` · line 2203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert187392 : RieselBatch.Covers RieselBatch.gaps 187392 187648
```

- `RieselBatch.cert187648` · line 2206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert187648 : RieselBatch.Covers RieselBatch.gaps 187648 187904
```

- `RieselBatch.cert187904` · line 2209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert187904 : RieselBatch.Covers RieselBatch.gaps 187904 188160
```

- `RieselBatch.cert188160` · line 2212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert188160 : RieselBatch.Covers RieselBatch.gaps 188160 188416
```

- `RieselBatch.cert188416` · line 2215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert188416 : RieselBatch.Covers RieselBatch.gaps 188416 188672
```

- `RieselBatch.cert188672` · line 2218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert188672 : RieselBatch.Covers RieselBatch.gaps 188672 188928
```

- `RieselBatch.cert188928` · line 2221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert188928 : RieselBatch.Covers RieselBatch.gaps 188928 189184
```

- `RieselBatch.cert189184` · line 2224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert189184 : RieselBatch.Covers RieselBatch.gaps 189184 189440
```

- `RieselBatch.cert189440` · line 2227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert189440 : RieselBatch.Covers RieselBatch.gaps 189440 189696
```

- `RieselBatch.cert189696` · line 2230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert189696 : RieselBatch.Covers RieselBatch.gaps 189696 189952
```

- `RieselBatch.cert189952` · line 2233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert189952 : RieselBatch.Covers RieselBatch.gaps 189952 190208
```

- `RieselBatch.cert190208` · line 2236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert190208 : RieselBatch.Covers RieselBatch.gaps 190208 190464
```

- `RieselBatch.cert190464` · line 2239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert190464 : RieselBatch.Covers RieselBatch.gaps 190464 190720
```

- `RieselBatch.cert190720` · line 2242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert190720 : RieselBatch.Covers RieselBatch.gaps 190720 190976
```

- `RieselBatch.cert190976` · line 2245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert190976 : RieselBatch.Covers RieselBatch.gaps 190976 191232
```

- `RieselBatch.cert191232` · line 2248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert191232 : RieselBatch.Covers RieselBatch.gaps 191232 191488
```

- `RieselBatch.cert191488` · line 2251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert191488 : RieselBatch.Covers RieselBatch.gaps 191488 191744
```

- `RieselBatch.cert191744` · line 2254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert191744 : RieselBatch.Covers RieselBatch.gaps 191744 192000
```

- `RieselBatch.cert192000` · line 2257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert192000 : RieselBatch.Covers RieselBatch.gaps 192000 192256
```

- `RieselBatch.cert192256` · line 2260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert192256 : RieselBatch.Covers RieselBatch.gaps 192256 192512
```

- `RieselBatch.cert192512` · line 2263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert192512 : RieselBatch.Covers RieselBatch.gaps 192512 192768
```

- `RieselBatch.cert192768` · line 2266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert192768 : RieselBatch.Covers RieselBatch.gaps 192768 193024
```

- `RieselBatch.cert193024` · line 2269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert193024 : RieselBatch.Covers RieselBatch.gaps 193024 193280
```

- `RieselBatch.cert193280` · line 2272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert193280 : RieselBatch.Covers RieselBatch.gaps 193280 193536
```

- `RieselBatch.cert193536` · line 2275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert193536 : RieselBatch.Covers RieselBatch.gaps 193536 193792
```

- `RieselBatch.cert193792` · line 2278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert193792 : RieselBatch.Covers RieselBatch.gaps 193792 194048
```

- `RieselBatch.cert194048` · line 2281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert194048 : RieselBatch.Covers RieselBatch.gaps 194048 194304
```

- `RieselBatch.cert194304` · line 2284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert194304 : RieselBatch.Covers RieselBatch.gaps 194304 194560
```

- `RieselBatch.cert194560` · line 2287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert194560 : RieselBatch.Covers RieselBatch.gaps 194560 194816
```

- `RieselBatch.cert194816` · line 2290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert194816 : RieselBatch.Covers RieselBatch.gaps 194816 195072
```

- `RieselBatch.cert195072` · line 2293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert195072 : RieselBatch.Covers RieselBatch.gaps 195072 195328
```

- `RieselBatch.cert195328` · line 2296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert195328 : RieselBatch.Covers RieselBatch.gaps 195328 195584
```

- `RieselBatch.cert195584` · line 2299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert195584 : RieselBatch.Covers RieselBatch.gaps 195584 195840
```

- `RieselBatch.cert195840` · line 2302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert195840 : RieselBatch.Covers RieselBatch.gaps 195840 196096
```

- `RieselBatch.cert196096` · line 2305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert196096 : RieselBatch.Covers RieselBatch.gaps 196096 196352
```

- `RieselBatch.cert196352` · line 2308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert196352 : RieselBatch.Covers RieselBatch.gaps 196352 196608
```

- `RieselBatch.cert196608` · line 2311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert196608 : RieselBatch.Covers RieselBatch.gaps 196608 196864
```

- `RieselBatch.cert196864` · line 2314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert196864 : RieselBatch.Covers RieselBatch.gaps 196864 197120
```

- `RieselBatch.cert197120` · line 2317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert197120 : RieselBatch.Covers RieselBatch.gaps 197120 197376
```

- `RieselBatch.cert197376` · line 2320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert197376 : RieselBatch.Covers RieselBatch.gaps 197376 197632
```

- `RieselBatch.cert197632` · line 2323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert197632 : RieselBatch.Covers RieselBatch.gaps 197632 197888
```

- `RieselBatch.cert197888` · line 2326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert197888 : RieselBatch.Covers RieselBatch.gaps 197888 198144
```

- `RieselBatch.cert198144` · line 2329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert198144 : RieselBatch.Covers RieselBatch.gaps 198144 198400
```

- `RieselBatch.cert198400` · line 2332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert198400 : RieselBatch.Covers RieselBatch.gaps 198400 198656
```

- `RieselBatch.cert198656` · line 2335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert198656 : RieselBatch.Covers RieselBatch.gaps 198656 198912
```

- `RieselBatch.cert198912` · line 2338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert198912 : RieselBatch.Covers RieselBatch.gaps 198912 199168
```

- `RieselBatch.cert199168` · line 2341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert199168 : RieselBatch.Covers RieselBatch.gaps 199168 199424
```

- `RieselBatch.cert199424` · line 2344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert199424 : RieselBatch.Covers RieselBatch.gaps 199424 199680
```

- `RieselBatch.cert199680` · line 2347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert199680 : RieselBatch.Covers RieselBatch.gaps 199680 199936
```

- `RieselBatch.cert199936` · line 2350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert199936 : RieselBatch.Covers RieselBatch.gaps 199936 200192
```

- `RieselBatch.cert200192` · line 2353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert200192 : RieselBatch.Covers RieselBatch.gaps 200192 200448
```

- `RieselBatch.cert200448` · line 2356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert200448 : RieselBatch.Covers RieselBatch.gaps 200448 200704
```

- `RieselBatch.cert200704` · line 2359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert200704 : RieselBatch.Covers RieselBatch.gaps 200704 200960
```

- `RieselBatch.cert200960` · line 2362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert200960 : RieselBatch.Covers RieselBatch.gaps 200960 201216
```

- `RieselBatch.cert201216` · line 2365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert201216 : RieselBatch.Covers RieselBatch.gaps 201216 201472
```

- `RieselBatch.cert201472` · line 2368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert201472 : RieselBatch.Covers RieselBatch.gaps 201472 201728
```

- `RieselBatch.cert201728` · line 2371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert201728 : RieselBatch.Covers RieselBatch.gaps 201728 201984
```

- `RieselBatch.cert201984` · line 2374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert201984 : RieselBatch.Covers RieselBatch.gaps 201984 202240
```

- `RieselBatch.cert202240` · line 2377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert202240 : RieselBatch.Covers RieselBatch.gaps 202240 202496
```

- `RieselBatch.cert202496` · line 2380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert202496 : RieselBatch.Covers RieselBatch.gaps 202496 202752
```

- `RieselBatch.cert202752` · line 2383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert202752 : RieselBatch.Covers RieselBatch.gaps 202752 203008
```

- `RieselBatch.cert203008` · line 2386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert203008 : RieselBatch.Covers RieselBatch.gaps 203008 203264
```

- `RieselBatch.cert203264` · line 2389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert203264 : RieselBatch.Covers RieselBatch.gaps 203264 203520
```

- `RieselBatch.cert203520` · line 2392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert203520 : RieselBatch.Covers RieselBatch.gaps 203520 203776
```

- `RieselBatch.cert203776` · line 2395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert203776 : RieselBatch.Covers RieselBatch.gaps 203776 204032
```

- `RieselBatch.cert204032` · line 2398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert204032 : RieselBatch.Covers RieselBatch.gaps 204032 204288
```

- `RieselBatch.cert204288` · line 2401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert204288 : RieselBatch.Covers RieselBatch.gaps 204288 204544
```

- `RieselBatch.cert204544` · line 2404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert204544 : RieselBatch.Covers RieselBatch.gaps 204544 204800
```

- `RieselBatch.cert204800` · line 2407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert204800 : RieselBatch.Covers RieselBatch.gaps 204800 205056
```

- `RieselBatch.cert205056` · line 2410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert205056 : RieselBatch.Covers RieselBatch.gaps 205056 205312
```

- `RieselBatch.cert205312` · line 2413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert205312 : RieselBatch.Covers RieselBatch.gaps 205312 205568
```

- `RieselBatch.cert205568` · line 2416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert205568 : RieselBatch.Covers RieselBatch.gaps 205568 205824
```

- `RieselBatch.cert205824` · line 2419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert205824 : RieselBatch.Covers RieselBatch.gaps 205824 206080
```

- `RieselBatch.cert206080` · line 2422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert206080 : RieselBatch.Covers RieselBatch.gaps 206080 206336
```

- `RieselBatch.cert206336` · line 2425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert206336 : RieselBatch.Covers RieselBatch.gaps 206336 206592
```

- `RieselBatch.cert206592` · line 2428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert206592 : RieselBatch.Covers RieselBatch.gaps 206592 206848
```

- `RieselBatch.cert206848` · line 2431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert206848 : RieselBatch.Covers RieselBatch.gaps 206848 207104
```

- `RieselBatch.cert207104` · line 2434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert207104 : RieselBatch.Covers RieselBatch.gaps 207104 207360
```

- `RieselBatch.cert207360` · line 2437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert207360 : RieselBatch.Covers RieselBatch.gaps 207360 207616
```

- `RieselBatch.cert207616` · line 2440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert207616 : RieselBatch.Covers RieselBatch.gaps 207616 207872
```

- `RieselBatch.cert207872` · line 2443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert207872 : RieselBatch.Covers RieselBatch.gaps 207872 208128
```

- `RieselBatch.cert208128` · line 2446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert208128 : RieselBatch.Covers RieselBatch.gaps 208128 208384
```

- `RieselBatch.cert208384` · line 2449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert208384 : RieselBatch.Covers RieselBatch.gaps 208384 208640
```

- `RieselBatch.cert208640` · line 2452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert208640 : RieselBatch.Covers RieselBatch.gaps 208640 208896
```

- `RieselBatch.cert208896` · line 2455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert208896 : RieselBatch.Covers RieselBatch.gaps 208896 209152
```

- `RieselBatch.cert209152` · line 2458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert209152 : RieselBatch.Covers RieselBatch.gaps 209152 209408
```

- `RieselBatch.cert209408` · line 2461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert209408 : RieselBatch.Covers RieselBatch.gaps 209408 209664
```

- `RieselBatch.cert209664` · line 2464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert209664 : RieselBatch.Covers RieselBatch.gaps 209664 209920
```

- `RieselBatch.cert209920` · line 2467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert209920 : RieselBatch.Covers RieselBatch.gaps 209920 210176
```

- `RieselBatch.cert210176` · line 2470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert210176 : RieselBatch.Covers RieselBatch.gaps 210176 210432
```

- `RieselBatch.cert210432` · line 2473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert210432 : RieselBatch.Covers RieselBatch.gaps 210432 210688
```

- `RieselBatch.cert210688` · line 2476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert210688 : RieselBatch.Covers RieselBatch.gaps 210688 210944
```

- `RieselBatch.cert210944` · line 2479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert210944 : RieselBatch.Covers RieselBatch.gaps 210944 211200
```

- `RieselBatch.cert211200` · line 2482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert211200 : RieselBatch.Covers RieselBatch.gaps 211200 211456
```

- `RieselBatch.cert211456` · line 2485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert211456 : RieselBatch.Covers RieselBatch.gaps 211456 211712
```

- `RieselBatch.cert211712` · line 2488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert211712 : RieselBatch.Covers RieselBatch.gaps 211712 211968
```

- `RieselBatch.cert211968` · line 2491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert211968 : RieselBatch.Covers RieselBatch.gaps 211968 212224
```

- `RieselBatch.cert212224` · line 2494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert212224 : RieselBatch.Covers RieselBatch.gaps 212224 212480
```

- `RieselBatch.cert212480` · line 2497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert212480 : RieselBatch.Covers RieselBatch.gaps 212480 212736
```

- `RieselBatch.cert212736` · line 2500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert212736 : RieselBatch.Covers RieselBatch.gaps 212736 212992
```

- `RieselBatch.cert212992` · line 2503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert212992 : RieselBatch.Covers RieselBatch.gaps 212992 213248
```

- `RieselBatch.cert213248` · line 2506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert213248 : RieselBatch.Covers RieselBatch.gaps 213248 213504
```

- `RieselBatch.cert213504` · line 2509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert213504 : RieselBatch.Covers RieselBatch.gaps 213504 213760
```

- `RieselBatch.cert213760` · line 2512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert213760 : RieselBatch.Covers RieselBatch.gaps 213760 214016
```

- `RieselBatch.cert214016` · line 2515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert214016 : RieselBatch.Covers RieselBatch.gaps 214016 214272
```

- `RieselBatch.cert214272` · line 2518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert214272 : RieselBatch.Covers RieselBatch.gaps 214272 214528
```

- `RieselBatch.cert214528` · line 2521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert214528 : RieselBatch.Covers RieselBatch.gaps 214528 214784
```

- `RieselBatch.cert214784` · line 2524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert214784 : RieselBatch.Covers RieselBatch.gaps 214784 215040
```

- `RieselBatch.cert215040` · line 2527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert215040 : RieselBatch.Covers RieselBatch.gaps 215040 215296
```

- `RieselBatch.cert215296` · line 2530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert215296 : RieselBatch.Covers RieselBatch.gaps 215296 215552
```

- `RieselBatch.cert215552` · line 2533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert215552 : RieselBatch.Covers RieselBatch.gaps 215552 215808
```

- `RieselBatch.cert215808` · line 2536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert215808 : RieselBatch.Covers RieselBatch.gaps 215808 216064
```

- `RieselBatch.cert216064` · line 2539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert216064 : RieselBatch.Covers RieselBatch.gaps 216064 216320
```

- `RieselBatch.cert216320` · line 2542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert216320 : RieselBatch.Covers RieselBatch.gaps 216320 216576
```

- `RieselBatch.cert216576` · line 2545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert216576 : RieselBatch.Covers RieselBatch.gaps 216576 216832
```

- `RieselBatch.cert216832` · line 2548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert216832 : RieselBatch.Covers RieselBatch.gaps 216832 217088
```

- `RieselBatch.cert217088` · line 2551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert217088 : RieselBatch.Covers RieselBatch.gaps 217088 217344
```

- `RieselBatch.cert217344` · line 2554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert217344 : RieselBatch.Covers RieselBatch.gaps 217344 217600
```

- `RieselBatch.cert217600` · line 2557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert217600 : RieselBatch.Covers RieselBatch.gaps 217600 217856
```

- `RieselBatch.cert217856` · line 2560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert217856 : RieselBatch.Covers RieselBatch.gaps 217856 218112
```

- `RieselBatch.cert218112` · line 2563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert218112 : RieselBatch.Covers RieselBatch.gaps 218112 218368
```

- `RieselBatch.cert218368` · line 2566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert218368 : RieselBatch.Covers RieselBatch.gaps 218368 218624
```

- `RieselBatch.cert218624` · line 2569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert218624 : RieselBatch.Covers RieselBatch.gaps 218624 218880
```

- `RieselBatch.cert218880` · line 2572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert218880 : RieselBatch.Covers RieselBatch.gaps 218880 219136
```

- `RieselBatch.cert219136` · line 2575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert219136 : RieselBatch.Covers RieselBatch.gaps 219136 219392
```

- `RieselBatch.cert219392` · line 2578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert219392 : RieselBatch.Covers RieselBatch.gaps 219392 219648
```

- `RieselBatch.cert219648` · line 2581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert219648 : RieselBatch.Covers RieselBatch.gaps 219648 219904
```

- `RieselBatch.cert219904` · line 2584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert219904 : RieselBatch.Covers RieselBatch.gaps 219904 220160
```

- `RieselBatch.cert220160` · line 2587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert220160 : RieselBatch.Covers RieselBatch.gaps 220160 220416
```

- `RieselBatch.cert220416` · line 2590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert220416 : RieselBatch.Covers RieselBatch.gaps 220416 220672
```

- `RieselBatch.cert220672` · line 2593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert220672 : RieselBatch.Covers RieselBatch.gaps 220672 220928
```

- `RieselBatch.cert220928` · line 2596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert220928 : RieselBatch.Covers RieselBatch.gaps 220928 221184
```

- `RieselBatch.cert221184` · line 2599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert221184 : RieselBatch.Covers RieselBatch.gaps 221184 221440
```

- `RieselBatch.cert221440` · line 2602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert221440 : RieselBatch.Covers RieselBatch.gaps 221440 221696
```

- `RieselBatch.cert221696` · line 2605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert221696 : RieselBatch.Covers RieselBatch.gaps 221696 221952
```

- `RieselBatch.cert221952` · line 2608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert221952 : RieselBatch.Covers RieselBatch.gaps 221952 222208
```

- `RieselBatch.cert222208` · line 2611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert222208 : RieselBatch.Covers RieselBatch.gaps 222208 222464
```

- `RieselBatch.cert222464` · line 2614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert222464 : RieselBatch.Covers RieselBatch.gaps 222464 222720
```

- `RieselBatch.cert222720` · line 2617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert222720 : RieselBatch.Covers RieselBatch.gaps 222720 222976
```

- `RieselBatch.cert222976` · line 2620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert222976 : RieselBatch.Covers RieselBatch.gaps 222976 223232
```

- `RieselBatch.cert223232` · line 2623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert223232 : RieselBatch.Covers RieselBatch.gaps 223232 223488
```

- `RieselBatch.cert223488` · line 2626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert223488 : RieselBatch.Covers RieselBatch.gaps 223488 223744
```

- `RieselBatch.cert223744` · line 2629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert223744 : RieselBatch.Covers RieselBatch.gaps 223744 224000
```

- `RieselBatch.cert224000` · line 2632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert224000 : RieselBatch.Covers RieselBatch.gaps 224000 224256
```

- `RieselBatch.cert224256` · line 2635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert224256 : RieselBatch.Covers RieselBatch.gaps 224256 224512
```

- `RieselBatch.cert224512` · line 2638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert224512 : RieselBatch.Covers RieselBatch.gaps 224512 224768
```

- `RieselBatch.cert224768` · line 2641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert224768 : RieselBatch.Covers RieselBatch.gaps 224768 225024
```

- `RieselBatch.cert225024` · line 2644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert225024 : RieselBatch.Covers RieselBatch.gaps 225024 225280
```

- `RieselBatch.cert225280` · line 2647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert225280 : RieselBatch.Covers RieselBatch.gaps 225280 225536
```

- `RieselBatch.cert225536` · line 2650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert225536 : RieselBatch.Covers RieselBatch.gaps 225536 225792
```

- `RieselBatch.cert225792` · line 2653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert225792 : RieselBatch.Covers RieselBatch.gaps 225792 226048
```

- `RieselBatch.cert226048` · line 2656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert226048 : RieselBatch.Covers RieselBatch.gaps 226048 226304
```

- `RieselBatch.cert226304` · line 2659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert226304 : RieselBatch.Covers RieselBatch.gaps 226304 226560
```

- `RieselBatch.cert226560` · line 2662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert226560 : RieselBatch.Covers RieselBatch.gaps 226560 226816
```

- `RieselBatch.cert226816` · line 2665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert226816 : RieselBatch.Covers RieselBatch.gaps 226816 227072
```

- `RieselBatch.cert227072` · line 2668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert227072 : RieselBatch.Covers RieselBatch.gaps 227072 227328
```

- `RieselBatch.cert227328` · line 2671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert227328 : RieselBatch.Covers RieselBatch.gaps 227328 227584
```

- `RieselBatch.cert227584` · line 2674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert227584 : RieselBatch.Covers RieselBatch.gaps 227584 227840
```

- `RieselBatch.cert227840` · line 2677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert227840 : RieselBatch.Covers RieselBatch.gaps 227840 228096
```

- `RieselBatch.cert228096` · line 2680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert228096 : RieselBatch.Covers RieselBatch.gaps 228096 228352
```

- `RieselBatch.cert228352` · line 2683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert228352 : RieselBatch.Covers RieselBatch.gaps 228352 228608
```

- `RieselBatch.cert228608` · line 2686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert228608 : RieselBatch.Covers RieselBatch.gaps 228608 228864
```

- `RieselBatch.cert228864` · line 2689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert228864 : RieselBatch.Covers RieselBatch.gaps 228864 229120
```

- `RieselBatch.cert229120` · line 2692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert229120 : RieselBatch.Covers RieselBatch.gaps 229120 229376
```

- `RieselBatch.cert229376` · line 2695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert229376 : RieselBatch.Covers RieselBatch.gaps 229376 229632
```

- `RieselBatch.cert229632` · line 2698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert229632 : RieselBatch.Covers RieselBatch.gaps 229632 229888
```

- `RieselBatch.cert229888` · line 2701 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert229888 : RieselBatch.Covers RieselBatch.gaps 229888 230144
```

- `RieselBatch.cert230144` · line 2704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert230144 : RieselBatch.Covers RieselBatch.gaps 230144 230400
```

- `RieselBatch.cert230400` · line 2707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert230400 : RieselBatch.Covers RieselBatch.gaps 230400 230656
```

- `RieselBatch.cert230656` · line 2710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert230656 : RieselBatch.Covers RieselBatch.gaps 230656 230912
```

- `RieselBatch.cert230912` · line 2713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert230912 : RieselBatch.Covers RieselBatch.gaps 230912 231168
```

- `RieselBatch.cert231168` · line 2716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert231168 : RieselBatch.Covers RieselBatch.gaps 231168 231424
```

- `RieselBatch.cert231424` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert231424 : RieselBatch.Covers RieselBatch.gaps 231424 231680
```

- `RieselBatch.cert231680` · line 2722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert231680 : RieselBatch.Covers RieselBatch.gaps 231680 231936
```

- `RieselBatch.cert231936` · line 2725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert231936 : RieselBatch.Covers RieselBatch.gaps 231936 232192
```

- `RieselBatch.cert232192` · line 2728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert232192 : RieselBatch.Covers RieselBatch.gaps 232192 232448
```

- `RieselBatch.cert232448` · line 2731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert232448 : RieselBatch.Covers RieselBatch.gaps 232448 232704
```

- `RieselBatch.cert232704` · line 2734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert232704 : RieselBatch.Covers RieselBatch.gaps 232704 232960
```

- `RieselBatch.cert232960` · line 2737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert232960 : RieselBatch.Covers RieselBatch.gaps 232960 233216
```

- `RieselBatch.cert233216` · line 2740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert233216 : RieselBatch.Covers RieselBatch.gaps 233216 233472
```

- `RieselBatch.cert233472` · line 2743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert233472 : RieselBatch.Covers RieselBatch.gaps 233472 233728
```

- `RieselBatch.cert233728` · line 2746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert233728 : RieselBatch.Covers RieselBatch.gaps 233728 233984
```

- `RieselBatch.cert233984` · line 2749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert233984 : RieselBatch.Covers RieselBatch.gaps 233984 234240
```

- `RieselBatch.cert234240` · line 2752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert234240 : RieselBatch.Covers RieselBatch.gaps 234240 234496
```

- `RieselBatch.cert234496` · line 2755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert234496 : RieselBatch.Covers RieselBatch.gaps 234496 234752
```

- `RieselBatch.cert234752` · line 2758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert234752 : RieselBatch.Covers RieselBatch.gaps 234752 235008
```

- `RieselBatch.cert235008` · line 2761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert235008 : RieselBatch.Covers RieselBatch.gaps 235008 235264
```

- `RieselBatch.cert235264` · line 2764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert235264 : RieselBatch.Covers RieselBatch.gaps 235264 235520
```

- `RieselBatch.cert235520` · line 2767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert235520 : RieselBatch.Covers RieselBatch.gaps 235520 235776
```

- `RieselBatch.cert235776` · line 2770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert235776 : RieselBatch.Covers RieselBatch.gaps 235776 236032
```

- `RieselBatch.cert236032` · line 2773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert236032 : RieselBatch.Covers RieselBatch.gaps 236032 236288
```

- `RieselBatch.cert236288` · line 2776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert236288 : RieselBatch.Covers RieselBatch.gaps 236288 236544
```

- `RieselBatch.cert236544` · line 2779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert236544 : RieselBatch.Covers RieselBatch.gaps 236544 236800
```

- `RieselBatch.cert236800` · line 2782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert236800 : RieselBatch.Covers RieselBatch.gaps 236800 237056
```

- `RieselBatch.cert237056` · line 2785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert237056 : RieselBatch.Covers RieselBatch.gaps 237056 237312
```

- `RieselBatch.cert237312` · line 2788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert237312 : RieselBatch.Covers RieselBatch.gaps 237312 237568
```

- `RieselBatch.cert237568` · line 2791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert237568 : RieselBatch.Covers RieselBatch.gaps 237568 237824
```

- `RieselBatch.cert237824` · line 2794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert237824 : RieselBatch.Covers RieselBatch.gaps 237824 238080
```

- `RieselBatch.cert238080` · line 2797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert238080 : RieselBatch.Covers RieselBatch.gaps 238080 238336
```

- `RieselBatch.cert238336` · line 2800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert238336 : RieselBatch.Covers RieselBatch.gaps 238336 238592
```

- `RieselBatch.cert238592` · line 2803 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert238592 : RieselBatch.Covers RieselBatch.gaps 238592 238848
```

- `RieselBatch.cert238848` · line 2806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert238848 : RieselBatch.Covers RieselBatch.gaps 238848 239104
```

- `RieselBatch.cert239104` · line 2809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert239104 : RieselBatch.Covers RieselBatch.gaps 239104 239360
```

- `RieselBatch.cert239360` · line 2812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert239360 : RieselBatch.Covers RieselBatch.gaps 239360 239616
```

- `RieselBatch.cert239616` · line 2815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert239616 : RieselBatch.Covers RieselBatch.gaps 239616 239872
```

- `RieselBatch.cert239872` · line 2818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert239872 : RieselBatch.Covers RieselBatch.gaps 239872 240128
```

- `RieselBatch.cert240128` · line 2821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert240128 : RieselBatch.Covers RieselBatch.gaps 240128 240384
```

- `RieselBatch.cert240384` · line 2824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert240384 : RieselBatch.Covers RieselBatch.gaps 240384 240640
```

- `RieselBatch.cert240640` · line 2827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert240640 : RieselBatch.Covers RieselBatch.gaps 240640 240896
```

- `RieselBatch.cert240896` · line 2830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert240896 : RieselBatch.Covers RieselBatch.gaps 240896 241152
```

- `RieselBatch.cert241152` · line 2833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert241152 : RieselBatch.Covers RieselBatch.gaps 241152 241408
```

- `RieselBatch.cert241408` · line 2836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert241408 : RieselBatch.Covers RieselBatch.gaps 241408 241664
```

- `RieselBatch.cert241664` · line 2839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert241664 : RieselBatch.Covers RieselBatch.gaps 241664 241920
```

- `RieselBatch.cert241920` · line 2842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert241920 : RieselBatch.Covers RieselBatch.gaps 241920 242176
```

- `RieselBatch.cert242176` · line 2845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert242176 : RieselBatch.Covers RieselBatch.gaps 242176 242432
```

- `RieselBatch.cert242432` · line 2848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert242432 : RieselBatch.Covers RieselBatch.gaps 242432 242688
```

- `RieselBatch.cert242688` · line 2851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert242688 : RieselBatch.Covers RieselBatch.gaps 242688 242944
```

- `RieselBatch.cert242944` · line 2854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert242944 : RieselBatch.Covers RieselBatch.gaps 242944 243200
```

- `RieselBatch.cert243200` · line 2857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert243200 : RieselBatch.Covers RieselBatch.gaps 243200 243456
```

- `RieselBatch.cert243456` · line 2860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert243456 : RieselBatch.Covers RieselBatch.gaps 243456 243712
```

- `RieselBatch.cert243712` · line 2863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert243712 : RieselBatch.Covers RieselBatch.gaps 243712 243968
```

- `RieselBatch.cert243968` · line 2866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert243968 : RieselBatch.Covers RieselBatch.gaps 243968 244224
```

- `RieselBatch.cert244224` · line 2869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert244224 : RieselBatch.Covers RieselBatch.gaps 244224 244480
```

- `RieselBatch.cert244480` · line 2872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert244480 : RieselBatch.Covers RieselBatch.gaps 244480 244736
```

- `RieselBatch.cert244736` · line 2875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert244736 : RieselBatch.Covers RieselBatch.gaps 244736 244992
```

- `RieselBatch.cert244992` · line 2878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert244992 : RieselBatch.Covers RieselBatch.gaps 244992 245248
```

- `RieselBatch.cert245248` · line 2881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert245248 : RieselBatch.Covers RieselBatch.gaps 245248 245504
```

- `RieselBatch.cert245504` · line 2884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert245504 : RieselBatch.Covers RieselBatch.gaps 245504 245760
```

- `RieselBatch.cert245760` · line 2887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert245760 : RieselBatch.Covers RieselBatch.gaps 245760 246016
```

- `RieselBatch.cert246016` · line 2890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert246016 : RieselBatch.Covers RieselBatch.gaps 246016 246272
```

- `RieselBatch.cert246272` · line 2893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert246272 : RieselBatch.Covers RieselBatch.gaps 246272 246528
```

- `RieselBatch.cert246528` · line 2896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert246528 : RieselBatch.Covers RieselBatch.gaps 246528 246784
```

- `RieselBatch.cert246784` · line 2899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert246784 : RieselBatch.Covers RieselBatch.gaps 246784 247040
```

- `RieselBatch.cert247040` · line 2902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert247040 : RieselBatch.Covers RieselBatch.gaps 247040 247296
```

- `RieselBatch.cert247296` · line 2905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert247296 : RieselBatch.Covers RieselBatch.gaps 247296 247552
```

- `RieselBatch.cert247552` · line 2908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert247552 : RieselBatch.Covers RieselBatch.gaps 247552 247808
```

- `RieselBatch.cert247808` · line 2911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert247808 : RieselBatch.Covers RieselBatch.gaps 247808 248064
```

- `RieselBatch.cert248064` · line 2914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert248064 : RieselBatch.Covers RieselBatch.gaps 248064 248320
```

- `RieselBatch.cert248320` · line 2917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert248320 : RieselBatch.Covers RieselBatch.gaps 248320 248576
```

- `RieselBatch.cert248576` · line 2920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert248576 : RieselBatch.Covers RieselBatch.gaps 248576 248832
```

- `RieselBatch.cert248832` · line 2923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert248832 : RieselBatch.Covers RieselBatch.gaps 248832 249088
```

- `RieselBatch.cert249088` · line 2926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert249088 : RieselBatch.Covers RieselBatch.gaps 249088 249344
```

- `RieselBatch.cert249344` · line 2929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert249344 : RieselBatch.Covers RieselBatch.gaps 249344 249600
```

- `RieselBatch.cert249600` · line 2932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert249600 : RieselBatch.Covers RieselBatch.gaps 249600 249856
```

- `RieselBatch.cert249856` · line 2935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert249856 : RieselBatch.Covers RieselBatch.gaps 249856 250112
```

- `RieselBatch.cert250112` · line 2938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert250112 : RieselBatch.Covers RieselBatch.gaps 250112 250368
```

- `RieselBatch.cert250368` · line 2941 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert250368 : RieselBatch.Covers RieselBatch.gaps 250368 250624
```

- `RieselBatch.cert250624` · line 2944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert250624 : RieselBatch.Covers RieselBatch.gaps 250624 250880
```

- `RieselBatch.cert250880` · line 2947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert250880 : RieselBatch.Covers RieselBatch.gaps 250880 251136
```

- `RieselBatch.cert251136` · line 2950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert251136 : RieselBatch.Covers RieselBatch.gaps 251136 251392
```

- `RieselBatch.cert251392` · line 2953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert251392 : RieselBatch.Covers RieselBatch.gaps 251392 251648
```

- `RieselBatch.cert251648` · line 2956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert251648 : RieselBatch.Covers RieselBatch.gaps 251648 251904
```

- `RieselBatch.cert251904` · line 2959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert251904 : RieselBatch.Covers RieselBatch.gaps 251904 252160
```

- `RieselBatch.cert252160` · line 2962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert252160 : RieselBatch.Covers RieselBatch.gaps 252160 252416
```

- `RieselBatch.cert252416` · line 2965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert252416 : RieselBatch.Covers RieselBatch.gaps 252416 252672
```

- `RieselBatch.cert252672` · line 2968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert252672 : RieselBatch.Covers RieselBatch.gaps 252672 252928
```

- `RieselBatch.cert252928` · line 2971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert252928 : RieselBatch.Covers RieselBatch.gaps 252928 253184
```

- `RieselBatch.cert253184` · line 2974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert253184 : RieselBatch.Covers RieselBatch.gaps 253184 253440
```

- `RieselBatch.cert253440` · line 2977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert253440 : RieselBatch.Covers RieselBatch.gaps 253440 253696
```

- `RieselBatch.cert253696` · line 2980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert253696 : RieselBatch.Covers RieselBatch.gaps 253696 253952
```

- `RieselBatch.cert253952` · line 2983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert253952 : RieselBatch.Covers RieselBatch.gaps 253952 254208
```

- `RieselBatch.cert254208` · line 2986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert254208 : RieselBatch.Covers RieselBatch.gaps 254208 254464
```

- `RieselBatch.cert254464` · line 2989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert254464 : RieselBatch.Covers RieselBatch.gaps 254464 254601
```

- `RieselBatch.combined` · line 2992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : RieselBatch.Covers RieselBatch.gaps 0 254601
```

### [`Chunk69632.lean`](lean/Chunk69632.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.cert69632` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69632 : RieselBatch.Covers RieselBatch.gaps 69632 69888
```

- `RieselBatch.cert69888` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69888 : RieselBatch.Covers RieselBatch.gaps 69888 70144
```

- `RieselBatch.cert70144` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70144 : RieselBatch.Covers RieselBatch.gaps 70144 70400
```

- `RieselBatch.cert70400` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70400 : RieselBatch.Covers RieselBatch.gaps 70400 70656
```

- `RieselBatch.cert70656` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70656 : RieselBatch.Covers RieselBatch.gaps 70656 70912
```

- `RieselBatch.cert70912` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert70912 : RieselBatch.Covers RieselBatch.gaps 70912 71168
```

- `RieselBatch.cert71168` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71168 : RieselBatch.Covers RieselBatch.gaps 71168 71424
```

- `RieselBatch.cert71424` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71424 : RieselBatch.Covers RieselBatch.gaps 71424 71680
```

- `RieselBatch.cert71680` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71680 : RieselBatch.Covers RieselBatch.gaps 71680 71936
```

- `RieselBatch.cert71936` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert71936 : RieselBatch.Covers RieselBatch.gaps 71936 72192
```

- `RieselBatch.cert72192` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72192 : RieselBatch.Covers RieselBatch.gaps 72192 72448
```

- `RieselBatch.cert72448` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72448 : RieselBatch.Covers RieselBatch.gaps 72448 72704
```

- `RieselBatch.cert72704` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72704 : RieselBatch.Covers RieselBatch.gaps 72704 72960
```

- `RieselBatch.cert72960` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert72960 : RieselBatch.Covers RieselBatch.gaps 72960 73216
```

- `RieselBatch.cert73216` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert73216 : RieselBatch.Covers RieselBatch.gaps 73216 73472
```

- `RieselBatch.cert73472` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert73472 : RieselBatch.Covers RieselBatch.gaps 73472 73728
```

- `RieselBatch.combined` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : RieselBatch.Covers RieselBatch.gaps 69632 73728
```

### [`Common.lean`](lean/Common.lean)

**verified.**

- `RieselBatch.v_mul` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : RieselBatch.v (a * b) x = RieselBatch.v a (RieselBatch.v b x)
```

- `RieselBatch.v_prod` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) :
  RieselBatch.v a x * RieselBatch.v b x = RieselBatch.v (a + b) x + RieselBatch.v (a - b) x
```

- `RieselBatch.v_zero` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : RieselBatch.v 0 x = 2
```

- `RieselBatch.v_two` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : RieselBatch.v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : RieselBatch.v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (RieselBatch.v (a + b) x - 2) * (RieselBatch.v (a - b) x - 2) = (RieselBatch.v a x - RieselBatch.v b x) ^ 2
```

- `RieselBatch.v_bound` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0) (ht : 0 < t)
  (he : RieselBatch.v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) :
  ↑(RieselBatch.loop m s j) = RieselBatch.v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : RieselBatch.loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ RieselBatch.wheel d a
```

- `RieselBatch.trial_dvd` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ RieselBatch.trial d
```

- `RieselBatch.trial_prime` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (RieselBatch.trial d) = 1) :
  Nat.Prime m
```

- `RieselBatch.v_dvd` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_dvd {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0)
  (he : RieselBatch.v (↑t) x = 2) : 2 ^ (j + 2) ∣ t
```

- `RieselBatch.v_sum` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_sum {F : Type} [Field F] (a b : F) (hab : a * b = 1) (n : ℕ) : RieselBatch.v (↑n) (a + b) = a ^ n + b ^ n
```

- `RieselBatch.v_frob` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_frob (p : ℕ) [Fact (Nat.Prime p)] (z : ZMod p) : RieselBatch.v (↑p) z = z
```

- `RieselBatch.factors_dvd` · line 253 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim) (he : q * a = p + 1 ∨ q * a = p - 1) (hp : 1 < p) :
  p ∣ RieselBatch.factors q lim
```

- `RieselBatch.small_loop_prime` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 2) * lim) ^ 2)
  (ht : RieselBatch.loop m s j = 0) (hg : m.gcd (RieselBatch.factors (2 ^ (j + 2)) lim) = 1) : Nat.Prime m
```

- `RieselBatch.limited_eq` · line 323 · verified · axioms `propext`

```lean
RieselBatch.limited_eq (m : ℕ) : RieselBatch.limited (RieselBatch.band m) = RieselBatch.trial (RieselBatch.band m)
```

- `RieselBatch.test_ok` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.test_ok (k n t : ℕ) (h : RieselBatch.test k n t = true) : RieselBatch.Success k
```

- `RieselBatch.run_ok` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.run_ok (len k mask r i : ℕ) (h : RieselBatch.run len k mask r = true) (hi : i < len)
  (hm : mask.testBit i = false) : RieselBatch.Success (k + 2 * i)
```

- `RieselBatch.fromRun` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.fromRun (mask start stop r : ℕ)
  (h : RieselBatch.run (stop - start) (2 * start + 1) (mask >>> start % 2 ^ (stop - start)) r = true) :
  RieselBatch.Covers mask start stop
```

- `RieselBatch.join` · line 414 · verified · axioms `propext`

```lean
RieselBatch.join {mask a b c : ℕ} (h : RieselBatch.Covers mask a b) (g : RieselBatch.Covers mask b c) :
  RieselBatch.Covers mask a c
```

- `RieselBatch.count_remaining` · line 424 · verified · axioms none

```lean
RieselBatch.count_remaining : RieselBatch.remaining.length = 442
```

- `RieselBatch.marks_mem` · line 429 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.marks_mem (xs : List ℕ) (i : ℕ) (ho : ∀ x ∈ xs, x % 2 = 1) (h : (RieselBatch.marks xs).testBit i = true) :
  2 * i + 1 ∈ xs
```

- `RieselBatch.marks_eq` · line 443 · verified · axioms `propext`

```lean
RieselBatch.marks_eq : RieselBatch.marks (RieselBatch.exceptions ++ RieselBatch.remaining) = RieselBatch.gaps
```

- `RieselBatch.odd_all` · line 447 · verified · axioms none

```lean
RieselBatch.odd_all : ((RieselBatch.exceptions ++ RieselBatch.remaining).all fun x => x % 2 == 1) = true
```

- `RieselBatch.admissible` · line 452 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.admissible :
  (RieselBatch.remaining.all fun x => decide (x < 509203) && decide (x ∉ RieselBatch.exceptions)) = true
```

- `RieselBatch.reduced` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.reduced (hc : RieselBatch.Covers RieselBatch.gaps 0 254601) :
  H1 ↔ ∀ k ∈ RieselBatch.remaining, RieselBatch.Success k
```

### [`Compact.lean`](lean/Compact.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : v (a * b) x = v a (v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) : v a x * v b x = v (a + b) x + v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (v (a + b) x - 2) * (v (a - b) x - 2) = (v a x - v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (ht : 0 < t)
  (he : v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) : ↑(loop m s j) = v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (trial d) = 1) : Nat.Prime m
```

- `RieselBatch.v_dvd` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_dvd {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (he : v (↑t) x = 2) :
  2 ^ (j + 2) ∣ t
```

- `RieselBatch.v_sum` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_sum {F : Type} [Field F] (a b : F) (hab : a * b = 1) (n : ℕ) : v (↑n) (a + b) = a ^ n + b ^ n
```

- `RieselBatch.v_frob` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_frob (p : ℕ) [Fact (Nat.Prime p)] (z : ZMod p) : v (↑p) z = z
```

- `RieselBatch.factors_dvd` · line 243 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim) (he : q * a = p + 1 ∨ q * a = p - 1) (hp : 1 < p) :
  p ∣ factors q lim
```

- `RieselBatch.small_loop_prime` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 2) * lim) ^ 2)
  (ht : loop m s j = 0) (hg : m.gcd (factors (2 ^ (j + 2)) lim) = 1) : Nat.Prime m
```

- `RieselBatch.limited_eq` · line 313 · verified · axioms `propext`

```lean
RieselBatch.limited_eq (m : ℕ) : limited (band m) = trial (band m)
```

- `RieselBatch.test_ok` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.test_ok (k n t : ℕ) (h : test k n t = true) : Success k
```

- `RieselBatch.run_ok` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.run_ok (len k mask r i : ℕ) (h : run len k mask r = true) (hi : i < len) (hm : mask.testBit i = false) :
  Success (k + 2 * i)
```

- `RieselBatch.fromRun` · line 394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.fromRun (mask start stop r : ℕ)
  (h : run (stop - start) (2 * start + 1) (mask >>> start % 2 ^ (stop - start)) r = true) : Covers mask start stop
```

- `RieselBatch.join` · line 404 · verified · axioms `propext`

```lean
RieselBatch.join {mask a b c : ℕ} (h : Covers mask a b) (g : Covers mask b c) : Covers mask a c
```

- `RieselBatch.block69632` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block69632 : Covers gaps 69632 73728
```

- `RieselBatch.combined` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : Covers gaps 69632 73728
```

### [`Core.lean`](lean/Core.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : v (a * b) x = v a (v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) : v a x * v b x = v (a + b) x + v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (v (a + b) x - 2) * (v (a - b) x - 2) = (v a x - v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (ht : 0 < t)
  (he : v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) : ↑(loop m s j) = v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (trial d) = 1) : Nat.Prime m
```

### [`Extra.lean`](lean/Extra.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.v_dvd` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_dvd {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (he : v (↑t) x = 2) :
  2 ^ (j + 2) ∣ t
```

- `RieselBatch.v_sum` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_sum {F : Type} [Field F] (a b : F) (hab : a * b = 1) (n : ℕ) : v (↑n) (a + b) = a ^ n + b ^ n
```

- `RieselBatch.v_frob` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_frob (p : ℕ) [Fact (Nat.Prime p)] (z : ZMod p) : v (↑p) z = z
```

- `RieselBatch.factors_dvd` · line 69 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim) (he : q * a = p + 1 ∨ q * a = p - 1) (hp : 1 < p) :
  p ∣ factors q lim
```

- `RieselBatch.small_loop_prime` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 2) * lim) ^ 2)
  (ht : loop m s j = 0) (hg : m.gcd (factors (2 ^ (j + 2)) lim) = 1) : Nat.Prime m
```

### [`Finish.lean`](lean/Finish.lean)

**verified (not standalone, imports `Part0.lean`, `Part1.lean`, `Part2.lean`, `Part3.lean`).**

- `RieselBatch.combined` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : RieselBatch.Covers RieselBatch.gaps 0 254601
```

- `RieselBatch.table_equivalence` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.table_equivalence : H1 ↔ ∀ k ∈ RieselBatch.remaining, RieselBatch.Success k
```

### [`Group69632.lean`](lean/Group69632.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.cert69632` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.cert69632 : RieselBatch.Covers RieselBatch.gaps 69632 73728
```

- `RieselBatch.combined` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : RieselBatch.Covers RieselBatch.gaps 69632 73728
```

### [`Part0.lean`](lean/Part0.lean)

**verified (not standalone, imports `Common.lean`).**

- `RieselBatch.block0` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block0 : RieselBatch.Covers RieselBatch.gaps 0 16384
```

- `RieselBatch.block65536` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block65536 : RieselBatch.Covers RieselBatch.gaps 65536 81920
```

- `RieselBatch.block131072` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block131072 : RieselBatch.Covers RieselBatch.gaps 131072 147456
```

- `RieselBatch.block196608` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block196608 : RieselBatch.Covers RieselBatch.gaps 196608 212992
```

### [`Part1.lean`](lean/Part1.lean)

**verified (not standalone, imports `Common.lean`).**

- `RieselBatch.block16384` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block16384 : RieselBatch.Covers RieselBatch.gaps 16384 32768
```

- `RieselBatch.block81920` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block81920 : RieselBatch.Covers RieselBatch.gaps 81920 98304
```

- `RieselBatch.block147456` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block147456 : RieselBatch.Covers RieselBatch.gaps 147456 163840
```

- `RieselBatch.block212992` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block212992 : RieselBatch.Covers RieselBatch.gaps 212992 229376
```

### [`Part2.lean`](lean/Part2.lean)

**verified (not standalone, imports `Common.lean`).**

- `RieselBatch.block32768` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block32768 : RieselBatch.Covers RieselBatch.gaps 32768 49152
```

- `RieselBatch.block98304` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block98304 : RieselBatch.Covers RieselBatch.gaps 98304 114688
```

- `RieselBatch.block163840` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block163840 : RieselBatch.Covers RieselBatch.gaps 163840 180224
```

- `RieselBatch.block229376` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block229376 : RieselBatch.Covers RieselBatch.gaps 229376 245760
```

### [`Part3.lean`](lean/Part3.lean)

**verified (not standalone, imports `Common.lean`).**

- `RieselBatch.block49152` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block49152 : RieselBatch.Covers RieselBatch.gaps 49152 65536
```

- `RieselBatch.block114688` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block114688 : RieselBatch.Covers RieselBatch.gaps 114688 131072
```

- `RieselBatch.block180224` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block180224 : RieselBatch.Covers RieselBatch.gaps 180224 196608
```

- `RieselBatch.block245760` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block245760 : RieselBatch.Covers RieselBatch.gaps 245760 254601
```

### [`Pending.lean`](lean/unverified/Pending.lean)

**unverified — fails.**

First error

> unsolved goals
> ⊢ ∀ k ∈ RieselBatch.remaining, RieselBatch.Success k

- `v_mul` · line 21 · unverified · axioms unavailable

```lean
theorem v_mul (a b : ℤ) (x : F) : v (a*b) x = v a (v b x)
```

- `v_prod` · line 25 · unverified · axioms unavailable

```lean
theorem v_prod (a b : ℤ) (x : F) :
    v a x * v b x = v (a+b) x + v (a-b) x
```

- `v_zero` · line 30 · unverified · axioms unavailable

```lean
@[simp] theorem v_zero (x : F) : v 0 x = 2
```

- `v_two` · line 31 · unverified · axioms unavailable

```lean
@[simp] theorem v_two (x : F) : v 2 x = x^2-2
```

- `v_odd` · line 33 · unverified · axioms unavailable

```lean
theorem v_odd (a : ℕ) : v (2 * (a : ℤ) + 1) (0 : F) = 0
```

- `v_separate` · line 41 · unverified · axioms unavailable

```lean
theorem v_separate (a b : ℤ) (x : F) :
    (v (a+b) x - 2) * (v (a-b) x - 2) = (v a x - v b x)^2
```

- `v_bound` · line 50 · unverified · axioms unavailable

```lean
theorem v_bound (h2 : (2 : F) ≠ 0) (j t : ℕ) (x : F)
    (hx : v (2^j) x = 0) (ht : 0 < t) (he : v t x = 2) : 2^(j+2) ≤ t
```

- `v_card` · line 78 · unverified · axioms unavailable

```lean
theorem v_card [Fintype F] (h2 : (2 : F) ≠ 0) (j : ℕ) (x : F)
    (hx : v (2^j) x = 0) : 2^(j+1)+1 ≤ Fintype.card F
```

- `loop_mod` · line 113 · unverified · axioms unavailable

```lean
theorem loop_mod (m s j p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (hd : p ∣ m) :
    (loop m s j : ZMod p) = v (2^j) (s : ZMod p)
```

- `loop_prime` · line 124 · unverified · axioms unavailable

```lean
theorem loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hb : m < (2^(j+1)+1)^2) (ht : loop m s j = 0) : m.Prime
```

- `wheel_dvd` · line 149 · unverified · axioms unavailable

```lean
theorem wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a+2^d) :
    (6*i+1) * (6*i+5) ∣ wheel d a
```

- `trial_dvd` · line 164 · unverified · axioms unavailable

```lean
theorem trial_dvd (p d : ℕ) (hp : p.Prime) (hb : p < 6*2^d) : p ∣ trial d
```

- `trial_prime` · line 179 · unverified · axioms unavailable

```lean
theorem trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6*2^d)^2)
    (ht : Nat.gcd m (trial d) = 1) : m.Prime
```

- `v_dvd` · line 191 · unverified · axioms unavailable

```lean
theorem v_dvd (h2 : (2 : F) ≠ 0) (j t : ℕ) (x : F)
    (hx : v (2^j) x = 0) (he : v t x = 2) : 2^(j+2) ∣ t
```

- `v_sum` · line 218 · unverified · axioms unavailable

```lean
theorem v_sum (a b : F) (hab : a*b = 1) (n : ℕ) : v n (a+b) = a^n+b^n
```

- `v_frob` · line 229 · unverified · axioms unavailable

```lean
theorem v_frob (p : ℕ) [Fact p.Prime] (z : ZMod p) : v p z = z
```

- `factors_dvd` · line 253 · unverified · axioms unavailable

```lean
theorem factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim)
    (he : q*a = p+1 ∨ q*a = p-1) (hp : 1 < p) : p ∣ factors q lim
```

- `small_loop_prime` · line 267 · unverified · axioms unavailable

```lean
theorem small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hb : m < (2^(j+2)*lim)^2) (ht : loop m s j = 0)
    (hg : Nat.gcd m (factors (2^(j+2)) lim) = 1) : m.Prime
```

- `limited_eq` · line 323 · unverified · axioms unavailable

```lean
theorem limited_eq (m : ℕ) : limited (band m) = trial (band m)
```

- `test_ok` · line 351 · unverified · axioms unavailable

```lean
theorem test_ok (k n t : ℕ) (h : test k n t = true) : Success k
```

- `run_ok` · line 384 · unverified · axioms unavailable

```lean
theorem run_ok (len k mask r i : ℕ) (h : run len k mask r = true)
    (hi : i < len) (hm : mask.testBit i = false) : Success (k+2*i)
```

- `fromRun` · line 404 · unverified · axioms unavailable

```lean
theorem fromRun (mask start stop r : ℕ)
    (h : run (stop-start) (2*start+1) ((mask >>> start) % 2^(stop-start)) r = true) :
    Covers mask start stop
```

- `join` · line 414 · unverified · axioms unavailable

```lean
theorem join {mask a b c : ℕ} (h : Covers mask a b) (g : Covers mask b c) :
    Covers mask a c
```

- `count_remaining` · line 424 · unverified · axioms unavailable

```lean
theorem count_remaining : remaining.length = 442
```

- `marks_mem` · line 429 · unverified · axioms unavailable

```lean
theorem marks_mem (xs : List ℕ) (i : ℕ) (ho : ∀ x ∈ xs, x % 2 = 1)
    (h : (marks xs).testBit i = true) : 2*i+1 ∈ xs
```

- `marks_eq` · line 443 · unverified · axioms unavailable

```lean
theorem marks_eq : marks (exceptions ++ remaining) = gaps
```

- `odd_all` · line 447 · unverified · axioms unavailable

```lean
theorem odd_all : (exceptions ++ remaining).all (fun x => x % 2 == 1) = true
```

- `admissible` · line 452 · unverified · axioms unavailable

```lean
theorem admissible : remaining.all (fun x => decide (x < 509203) && decide (x ∉ exceptions)) = true
```

- `reduced` · line 455 · unverified · axioms unavailable

```lean
theorem reduced (hc : Covers gaps 0 254601) :
    H1 ↔ ∀ k ∈ remaining, Success k
```

- `block0` · line 484 · unverified · axioms unavailable

```lean
theorem block0 : Covers gaps 0 16384
```

- `block16384` · line 520 · unverified · axioms unavailable

```lean
theorem block16384 : Covers gaps 16384 32768
```

- `block32768` · line 556 · unverified · axioms unavailable

```lean
theorem block32768 : Covers gaps 32768 49152
```

- `block49152` · line 592 · unverified · axioms unavailable

```lean
theorem block49152 : Covers gaps 49152 65536
```

- `block65536` · line 628 · unverified · axioms unavailable

```lean
theorem block65536 : Covers gaps 65536 81920
```

- `block81920` · line 664 · unverified · axioms unavailable

```lean
theorem block81920 : Covers gaps 81920 98304
```

- `block98304` · line 700 · unverified · axioms unavailable

```lean
theorem block98304 : Covers gaps 98304 114688
```

- `block114688` · line 736 · unverified · axioms unavailable

```lean
theorem block114688 : Covers gaps 114688 131072
```

- `block131072` · line 772 · unverified · axioms unavailable

```lean
theorem block131072 : Covers gaps 131072 147456
```

- `block147456` · line 808 · unverified · axioms unavailable

```lean
theorem block147456 : Covers gaps 147456 163840
```

- `block163840` · line 844 · unverified · axioms unavailable

```lean
theorem block163840 : Covers gaps 163840 180224
```

- `block180224` · line 880 · unverified · axioms unavailable

```lean
theorem block180224 : Covers gaps 180224 196608
```

- `block196608` · line 916 · unverified · axioms unavailable

```lean
theorem block196608 : Covers gaps 196608 212992
```

- `block212992` · line 952 · unverified · axioms unavailable

```lean
theorem block212992 : Covers gaps 212992 229376
```

- `block229376` · line 988 · unverified · axioms unavailable

```lean
theorem block229376 : Covers gaps 229376 245760
```

- `block245760` · line 1024 · unverified · axioms unavailable

```lean
theorem block245760 : Covers gaps 245760 254601
```

- `combined` · line 1046 · unverified · axioms unavailable

```lean
theorem combined : Covers gaps 0 254601
```

- `table_equivalence` · line 1048 · unverified · axioms unavailable

```lean
theorem table_equivalence : H1 ↔ ∀ k ∈ remaining, Success k
```

- `OMA.solution` · line 1051 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1
```

### [`Preliminary.lean`](lean/Preliminary.lean)

**verified.**

- `RieselBatch.v_mul` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : RieselBatch.v (a * b) x = RieselBatch.v a (RieselBatch.v b x)
```

- `RieselBatch.v_prod` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) :
  RieselBatch.v a x * RieselBatch.v b x = RieselBatch.v (a + b) x + RieselBatch.v (a - b) x
```

- `RieselBatch.v_zero` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : RieselBatch.v 0 x = 2
```

- `RieselBatch.v_two` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : RieselBatch.v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : RieselBatch.v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (RieselBatch.v (a + b) x - 2) * (RieselBatch.v (a - b) x - 2) = (RieselBatch.v a x - RieselBatch.v b x) ^ 2
```

- `RieselBatch.v_bound` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0) (ht : 0 < t)
  (he : RieselBatch.v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) :
  ↑(RieselBatch.loop m s j) = RieselBatch.v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : RieselBatch.loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ RieselBatch.wheel d a
```

- `RieselBatch.trial_dvd` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ RieselBatch.trial d
```

- `RieselBatch.trial_prime` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (RieselBatch.trial d) = 1) :
  Nat.Prime m
```

- `RieselBatch.v_dvd` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_dvd {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : RieselBatch.v (2 ^ j) x = 0)
  (he : RieselBatch.v (↑t) x = 2) : 2 ^ (j + 2) ∣ t
```

- `RieselBatch.v_sum` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_sum {F : Type} [Field F] (a b : F) (hab : a * b = 1) (n : ℕ) : RieselBatch.v (↑n) (a + b) = a ^ n + b ^ n
```

- `RieselBatch.v_frob` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_frob (p : ℕ) [Fact (Nat.Prime p)] (z : ZMod p) : RieselBatch.v (↑p) z = z
```

- `RieselBatch.factors_dvd` · line 253 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim) (he : q * a = p + 1 ∨ q * a = p - 1) (hp : 1 < p) :
  p ∣ RieselBatch.factors q lim
```

- `RieselBatch.small_loop_prime` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 2) * lim) ^ 2)
  (ht : RieselBatch.loop m s j = 0) (hg : m.gcd (RieselBatch.factors (2 ^ (j + 2)) lim) = 1) : Nat.Prime m
```

- `RieselBatch.limited_eq` · line 323 · verified · axioms `propext`

```lean
RieselBatch.limited_eq (m : ℕ) : RieselBatch.limited (RieselBatch.band m) = RieselBatch.trial (RieselBatch.band m)
```

- `RieselBatch.test_ok` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.test_ok (k n t : ℕ) (h : RieselBatch.test k n t = true) : RieselBatch.Success k
```

- `RieselBatch.run_ok` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.run_ok (len k mask r i : ℕ) (h : RieselBatch.run len k mask r = true) (hi : i < len)
  (hm : mask.testBit i = false) : RieselBatch.Success (k + 2 * i)
```

- `RieselBatch.fromRun` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.fromRun (mask start stop r : ℕ)
  (h : RieselBatch.run (stop - start) (2 * start + 1) (mask >>> start % 2 ^ (stop - start)) r = true) :
  RieselBatch.Covers mask start stop
```

- `RieselBatch.join` · line 414 · verified · axioms `propext`

```lean
RieselBatch.join {mask a b c : ℕ} (h : RieselBatch.Covers mask a b) (g : RieselBatch.Covers mask b c) :
  RieselBatch.Covers mask a c
```

- `RieselBatch.count_remaining` · line 424 · verified · axioms none

```lean
RieselBatch.count_remaining : RieselBatch.remaining.length = 442
```

- `RieselBatch.marks_mem` · line 429 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.marks_mem (xs : List ℕ) (i : ℕ) (ho : ∀ x ∈ xs, x % 2 = 1) (h : (RieselBatch.marks xs).testBit i = true) :
  2 * i + 1 ∈ xs
```

- `RieselBatch.marks_eq` · line 443 · verified · axioms `propext`

```lean
RieselBatch.marks_eq : RieselBatch.marks (RieselBatch.exceptions ++ RieselBatch.remaining) = RieselBatch.gaps
```

- `RieselBatch.odd_all` · line 447 · verified · axioms none

```lean
RieselBatch.odd_all : ((RieselBatch.exceptions ++ RieselBatch.remaining).all fun x => x % 2 == 1) = true
```

- `RieselBatch.admissible` · line 452 · verified · axioms `Quot.sound`, `propext`

```lean
RieselBatch.admissible :
  (RieselBatch.remaining.all fun x => decide (x < 509203) && decide (x ∉ RieselBatch.exceptions)) = true
```

- `RieselBatch.reduced` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.reduced (hc : RieselBatch.Covers RieselBatch.gaps 0 254601) :
  H1 ↔ ∀ k ∈ RieselBatch.remaining, RieselBatch.Success k
```

- `RieselBatch.block0` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block0 : RieselBatch.Covers RieselBatch.gaps 0 16384
```

- `RieselBatch.block16384` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block16384 : RieselBatch.Covers RieselBatch.gaps 16384 32768
```

- `RieselBatch.block32768` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block32768 : RieselBatch.Covers RieselBatch.gaps 32768 49152
```

- `RieselBatch.block49152` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block49152 : RieselBatch.Covers RieselBatch.gaps 49152 65536
```

- `RieselBatch.block65536` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block65536 : RieselBatch.Covers RieselBatch.gaps 65536 81920
```

- `RieselBatch.block81920` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block81920 : RieselBatch.Covers RieselBatch.gaps 81920 98304
```

- `RieselBatch.block98304` · line 700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block98304 : RieselBatch.Covers RieselBatch.gaps 98304 114688
```

- `RieselBatch.block114688` · line 736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block114688 : RieselBatch.Covers RieselBatch.gaps 114688 131072
```

- `RieselBatch.block131072` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block131072 : RieselBatch.Covers RieselBatch.gaps 131072 147456
```

- `RieselBatch.block147456` · line 808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block147456 : RieselBatch.Covers RieselBatch.gaps 147456 163840
```

- `RieselBatch.block163840` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block163840 : RieselBatch.Covers RieselBatch.gaps 163840 180224
```

- `RieselBatch.block180224` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block180224 : RieselBatch.Covers RieselBatch.gaps 180224 196608
```

- `RieselBatch.block196608` · line 916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block196608 : RieselBatch.Covers RieselBatch.gaps 196608 212992
```

- `RieselBatch.block212992` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block212992 : RieselBatch.Covers RieselBatch.gaps 212992 229376
```

- `RieselBatch.block229376` · line 988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block229376 : RieselBatch.Covers RieselBatch.gaps 229376 245760
```

- `RieselBatch.block245760` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.block245760 : RieselBatch.Covers RieselBatch.gaps 245760 254601
```

- `RieselBatch.combined` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.combined : RieselBatch.Covers RieselBatch.gaps 0 254601
```

- `RieselBatch.table_equivalence` · line 1048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.table_equivalence : H1 ↔ ∀ k ∈ RieselBatch.remaining, RieselBatch.Success k
```

### [`Single.lean`](lean/Single.lean)

**verified (not standalone, imports `Common.lean`).**

- `extra1211` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
extra1211 : Success 1211
```

### [`Small.lean`](lean/Small.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : v (a * b) x = v a (v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) : v a x * v b x = v (a + b) x + v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (v (a + b) x - 2) * (v (a - b) x - 2) = (v a x - v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (ht : 0 < t)
  (he : v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) : ↑(loop m s j) = v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (trial d) = 1) : Nat.Prime m
```

- `RieselBatch.cache_eq` · line 181 · verified · axioms `propext`

```lean
RieselBatch.cache_eq (d : ℕ) (_h : d ≤ 17) : cache d = trial d
```

- `RieselBatch.verify_sound` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.verify_sound (k n u : ℕ) (h : verify k n u = true) : Success k
```

- `RieselBatch.scan_ok` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.scan_ok (start rows seeds mask len i : ℕ) (h : scan start rows seeds mask len = true) (hi : i < len)
  (hm : mask.testBit i = false) : Success (2 * (start + i) + 1)
```

- `RieselBatch.covers_of_scan` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.covers_of_scan (mask start stop rows seeds : ℕ)
  (h : scan start rows seeds (mask >>> start % 2 ^ (stop - start)) (stop - start) = true) : Covers mask start stop
```

- `RieselBatch.join` · line 250 · verified · axioms `propext`

```lean
RieselBatch.join {mask a b c : ℕ} (h : Covers mask a b) (g : Covers mask b c) : Covers mask a c
```

### [`Tables.lean`](lean/Tables.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : v (a * b) x = v a (v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) : v a x * v b x = v (a + b) x + v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (v (a + b) x - 2) * (v (a - b) x - 2) = (v a x - v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (ht : 0 < t)
  (he : v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) : ↑(loop m s j) = v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (trial d) = 1) : Nat.Prime m
```

- `RieselBatch.cache_eq` · line 202 · verified · axioms `propext`

```lean
RieselBatch.cache_eq (d : ℕ) (h : d ≤ 17) : cache d = trial d
```

### [`TestBig.lean`](lean/TestBig.lean)

**verified (not standalone, imports `Base.lean`).**

- `RieselBatch.sample` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.sample : Success 234613
```

### [`Trial.lean`](lean/Trial.lean)

**verified.**

- `RieselBatch.v_mul` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_mul {F : Type} [Field F] (a b : ℤ) (x : F) : v (a * b) x = v a (v b x)
```

- `RieselBatch.v_prod` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_prod {F : Type} [Field F] (a b : ℤ) (x : F) : v a x * v b x = v (a + b) x + v (a - b) x
```

- `RieselBatch.v_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_zero {F : Type} [Field F] (x : F) : v 0 x = 2
```

- `RieselBatch.v_two` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_two {F : Type} [Field F] (x : F) : v 2 x = x ^ 2 - 2
```

- `RieselBatch.v_odd` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_odd {F : Type} [Field F] (a : ℕ) : v (2 * ↑a + 1) 0 = 0
```

- `RieselBatch.v_separate` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_separate {F : Type} [Field F] (a b : ℤ) (x : F) :
  (v (a + b) x - 2) * (v (a - b) x - 2) = (v a x - v b x) ^ 2
```

- `RieselBatch.v_bound` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_bound {F : Type} [Field F] (h2 : 2 ≠ 0) (j t : ℕ) (x : F) (hx : v (2 ^ j) x = 0) (ht : 0 < t)
  (he : v (↑t) x = 2) : 2 ^ (j + 2) ≤ t
```

- `RieselBatch.v_card` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.v_card {F : Type} [Field F] [Fintype F] (h2 : 2 ≠ 0) (j : ℕ) (x : F) (hx : v (2 ^ j) x = 0) :
  2 ^ (j + 1) + 1 ≤ Fintype.card F
```

- `RieselBatch.loop_mod` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_mod (m s j p : ℕ) [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hd : p ∣ m) : ↑(loop m s j) = v (2 ^ j) ↑s
```

- `RieselBatch.loop_prime` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.loop_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1) (hb : m < (2 ^ (j + 1) + 1) ^ 2)
  (ht : loop m s j = 0) : Nat.Prime m
```

- `RieselBatch.wheel_dvd` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.wheel_dvd (d a i : ℕ) (ha : a ≤ i) (hi : i < a + 2 ^ d) : (6 * i + 1) * (6 * i + 5) ∣ wheel d a
```

- `RieselBatch.trial_dvd` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_dvd (p d : ℕ) (hp : Nat.Prime p) (hb : p < 6 * 2 ^ d) : p ∣ trial d
```

- `RieselBatch.trial_prime` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
RieselBatch.trial_prime (m d : ℕ) (hm : 2 ≤ m) (hb : m < (6 * 2 ^ d) ^ 2) (ht : m.gcd (trial d) = 1) : Nat.Prime m
```

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.testBit_mul_pow_two_add`

No named theorems or lemmas found.

### [`template.lean`](lean/unverified/template.lean)

**unverified — contains sorry/admit, axioms outside the allowed set.**

- `OMA.solution` · line 7 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`, `sorryAx`

```lean
OMA.solution : OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1
```

## Beaten and unfiled work

- [`wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`23884ca03026-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/23884ca03026-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`26169e501b62-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/26169e501b62-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`432aa6d8b925-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/432aa6d8b925-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`4c01fbcfa832-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/4c01fbcfa832-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · requires `StageC.lean` · **rejected · unsolved goals** · axioms unavailable · Unknown (no submission recorded)
- [`4c1e6f5fff16-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/4c1e6f5fff16-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`5b3129bfc4a3-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/5b3129bfc4a3-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`5ff8187c67b7-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/5ff8187c67b7-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`7b44697e3176-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/other/wp-is-509-203-the-lowest-riesel-number/R1.H1/unfiled/7b44697e3176-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`7b855f13ae2c-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/7b855f13ae2c-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`84d2f84f8a2f-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/84d2f84f8a2f-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · requires `StageN.lean` · **rejected · StageN.lean — 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`8cf22382eecd-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/8cf22382eecd-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`94c370283876-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/94c370283876-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`983f0f942b10-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/983f0f942b10-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`9e56aa80e6b6-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/9e56aa80e6b6-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`b62bf529a980-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/b62bf529a980-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`c355f673fcd9-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/c355f673fcd9-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`cbbfca502828-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/cbbfca502828-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`e8b19299c936-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/e8b19299c936-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)
- [`e9fe47fa17e0-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean`](unfiled/e9fe47fa17e0-wp-is-509-203-the-lowest-riesel-number.R1.H1.lean) · unfiled · Proof attempt for wp-is-509-203-the-lowest-riesel-number.R1.H1 · `OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1` · **rejected · 20-minute limit reached** · axioms unavailable · Unknown (no submission recorded)

[Local imports for 84d2f84f8a2f](dependencies/84d2f84f8a2f/README.md)

[Local imports for 4c01fbcfa832](dependencies/4c01fbcfa832/README.md)
