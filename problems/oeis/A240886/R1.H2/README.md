# oeis-a240886.R1.H2

[Left to Solve](https://lefttosolve.com/p/oeis-a240886.R1.H2) · [OEIS A240886](https://oeis.org/A240886)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T12:53:20Z
- Time spent · 43 min
- Outcome · checkpoint → promoted

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 32/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-15T12:53:20Z · checkpoint · round 1 · closeness 32 · new-lemmas 298 · continue 1 · stall 0 · 29m
- 2026-12-15T13:06:54Z · promoted · 43m · closeness 32 · lemmas 298

**Lean files.** [`Band.lean`](lean/unverified/Band.lean), [`Base.lean`](lean/unverified/Base.lean), [`Bench.lean`](lean/unverified/Bench.lean), [`Bits.lean`](lean/unverified/Bits.lean), [`Bridge.lean`](lean/unverified/Bridge.lean), [`Chain.lean`](lean/unverified/Chain.lean), [`Coeff.lean`](lean/unverified/Coeff.lean), [`Convolve.lean`](lean/unverified/Convolve.lean), [`Count.lean`](lean/unverified/Count.lean), [`Exact.lean`](lean/unverified/Exact.lean), [`FinalAudit.lean`](lean/unverified/FinalAudit.lean), [`Finish.lean`](lean/unverified/Finish.lean), [`Initial.lean`](lean/unverified/Initial.lean), [`Light.lean`](lean/unverified/Light.lean), [`Low.lean`](lean/unverified/Low.lean), [`Mean.lean`](lean/unverified/Mean.lean), [`Medium.lean`](lean/unverified/Medium.lean), [`Oct15.lean`](lean/unverified/Oct15.lean), [`Oct16.lean`](lean/unverified/Oct16.lean), [`Oct17.lean`](lean/unverified/Oct17.lean), [`Oct18.lean`](lean/unverified/Oct18.lean), [`Oct18end.lean`](lean/unverified/Oct18end.lean), [`Omit.lean`](lean/unverified/Omit.lean), [`OmitAudit.lean`](lean/unverified/OmitAudit.lean), [`Pack.lean`](lean/unverified/Pack.lean), [`Part0.lean`](lean/unverified/Part0.lean), [`Part1.lean`](lean/unverified/Part1.lean), [`Part2.lean`](lean/unverified/Part2.lean), [`Part3.lean`](lean/unverified/Part3.lean), [`Part4.lean`](lean/unverified/Part4.lean), [`Part5.lean`](lean/unverified/Part5.lean), [`Part6.lean`](lean/unverified/Part6.lean), [`Partial.lean`](lean/unverified/Partial.lean), [`Prefix.lean`](lean/unverified/Prefix.lean), [`Progression.lean`](lean/Progression.lean), [`Query.lean`](lean/unverified/Query.lean), [`Rows.lean`](lean/unverified/Rows.lean), [`Sample.lean`](lean/unverified/Sample.lean), [`Scalar.lean`](lean/unverified/Scalar.lean), [`Score.lean`](lean/unverified/Score.lean), [`See.lean`](lean/unverified/See.lean), [`SeedCheck.lean`](lean/unverified/SeedCheck.lean), [`Short.lean`](lean/unverified/Short.lean), [`ShortCount.lean`](lean/unverified/ShortCount.lean), [`Sieve.lean`](lean/Sieve.lean), [`Sift.lean`](lean/unverified/Sift.lean), [`Simple.lean`](lean/unverified/Simple.lean), [`Smoothed.lean`](lean/unverified/Smoothed.lean), [`Speed.lean`](lean/unverified/Speed.lean), [`Split.lean`](lean/unverified/Split.lean), [`Tail.lean`](lean/unverified/Tail.lean), [`TargetRed.lean`](lean/unverified/TargetRed.lean), [`TestTable.lean`](lean/unverified/TestTable.lean), [`Theta.lean`](lean/Theta.lean), [`Unif.lean`](lean/unverified/Unif.lean), [`Upper.lean`](lean/unverified/Upper.lean), [`Verify.lean`](lean/unverified/Verify.lean), [`Wheel.lean`](lean/unverified/Wheel.lean), [`Wide.lean`](lean/unverified/Wide.lean), [`Salvage.lean`](lean/unverified/Salvage.lean), [`scout-oeis-a240886.R1.H2.lean`](lean/unverified/scout-oeis-a240886.R1.H2.lean)

## Lemma index

### [`Band.lean`](lean/unverified/Band.lean)

**unverified (not standalone, imports `Bits.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Bits'

- `repeat_bits` · line 5 · unverified · axioms unavailable

```lean
lemma repeat_bits {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) (k i : ℕ)
    (hi : i < p*k) :
    (gs p k * (2^r - 1)).testBit i = decide (i % p < r)
```

- `test_runs` · line 24 · unverified · axioms unavailable

```lean
lemma test_runs {S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (runs S p r).testBit i = decide (i % p < r)
```

- `test_band` · line 36 · unverified · axioms unavailable

```lean
lemma test_band {a S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (band a S p r).testBit i = decide ((a+i) % p < r)
```

### [`Base.lean`](lean/unverified/Base.lean)

**unverified (not standalone, imports `Convolve.lean`, `SeedCheck.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'SeedCheck'

- `base_le` · line 6 · unverified · axioms unavailable

```lean
theorem base_le (a x : ℕ) : (∑ i ∈ range 729, baseTerm a x i) ≤ seed x
```

- `window_base` · line 35 · unverified · axioms unavailable

```lean
lemma window_base (c a : ℕ) : window c 729 a ≤ seed ((Nat.digits 3 a).sum + 12 - c)
```

- `window_next` · line 49 · unverified · axioms unavailable

```lean
lemma window_next (c b a : ℕ) :
    window c (b*3) a = window c b (3*a) + window c b (3*a+1) + window c b (3*a+2)
```

- `window_le` · line 59 · unverified · axioms unavailable

```lean
theorem window_le (j c a : ℕ) :
    window c (3^(6+j)) a ≤ trinum j ((Nat.digits 3 a).sum + 2*(6+j) - c)
```

### [`Bench.lean`](lean/unverified/Bench.lean)

**unverified (not standalone, imports `Sift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sift'

No named theorems or lemmas found.

### [`Bits.lean`](lean/unverified/Bits.lean)

**unverified (not standalone, imports `TargetRed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TargetRed'

- `gs_mul` · line 15 · unverified · axioms unavailable

```lean
lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k)
```

- `gsF_eq` · line 25 · unverified · axioms unavailable

```lean
lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k
```

- `testBit_gs` · line 31 · unverified · axioms unavailable

```lean
lemma testBit_gs {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (gs p k).testBit i = decide (p ∣ i ∧ i < p * k)
```

- `mskR_eq` · line 65 · unverified · axioms unavailable

```lean
lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n
```

- `land_mskR` · line 74 · unverified · axioms unavailable

```lean
lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n)
```

- `laneSum_step` · line 90 · unverified · axioms unavailable

```lean
lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x
```

- `laneSum_popL` · line 127 · unverified · axioms unavailable

```lean
lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x
```

- `laneSum_one_count` · line 137 · unverified · axioms unavailable

```lean
lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n
```

- `pcnt_eq` · line 149 · unverified · axioms unavailable

```lean
lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d)
```

### [`Bridge.lean`](lean/unverified/Bridge.lean)

**unverified (not standalone, imports `Medium.lean`, `Smoothed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Smoothed'

- `medium_decay` · line 6 · unverified · axioms unavailable

```lean
lemma medium_decay {w : ℕ} (hw : 819 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 31/1000
```

- `ratio_medium` · line 26 · unverified · axioms unavailable

```lean
theorem ratio_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `medium_blocks` · line 58 · unverified · axioms unavailable

```lean
theorem medium_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^818 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

### [`Chain.lean`](lean/unverified/Chain.lean)

**unverified (not standalone, imports `Upper.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Upper'

- `certify_bound` · line 15 · unverified · axioms unavailable

```lean
theorem certify_bound {l : List ℕ} {w d stop k a v : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a + k*2^d ≤ 3^w)
    (hc : certify l w d stop k a v = true) (hv : digitSumPrimesBelow a ≤ v) :
    covered d a k ∧ digitSumPrimesBelow (a + k*2^d) ≤ stop
```

- `checkBatch` · line 42 · unverified · axioms unavailable

```lean
theorem checkBatch {l : List ℕ} {w d a k v z : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a+k*2^d ≤ 3^w)
    (hc : certify l w d z k a v = true) : Batch d a k v z
```

- `Batch.join` · line 48 · unverified · axioms unavailable

```lean
theorem Batch.join {d a k v y j z : ℕ} (b : Batch d a k v y)
    (c : Batch d (a+k*2^d) j y z) : Batch d a (k+j) v z
```

- `at_octave` · line 61 · unverified · axioms unavailable

```lean
theorem at_octave {d : ℕ} (h : covered d (2^(d+8)) 256) (hd : 16 ≤ d) :
    ∀ part < 256, digitSumPrimesBelow ((257+part)*2^d) < (256+part)*2^d
```

### [`Coeff.lean`](lean/unverified/Coeff.lean)

**unverified (not standalone, imports `Convolve.lean`, `Prefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Convolve'

- `record_ok` · line 6 · unverified · axioms unavailable

```lean
lemma record_ok {x : ℕ} (hx : x ≤ 1800) :
    100 * trinum 744 x * 8^1500 * 7^x ≤ 23 * 169^750 * 8^x
```

- `as_rational` · line 15 · unverified · axioms unavailable

```lean
lemma as_rational {u x k : ℕ}
    (h : 100 * u * 8^(2*k) * 7^x ≤ 23 * 169^k * 8^x) :
    (u:ℚ) * (8/7 : ℚ)^(2*k) ≤ (23/100 : ℚ)*(169/49 : ℚ)^k * (8/7 : ℚ)^x
```

- `trinum_rat` · line 23 · unverified · axioms unavailable

```lean
lemma trinum_rat {v c : ℕ} (hi : v+1500-c ≤ 1800) :
    (trinum 744 (v+1500-c) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (8/7 : ℚ)^v
```

### [`Convolve.lean`](lean/unverified/Convolve.lean)

**unverified (not standalone, imports `TestTable.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TestTable'

- `trinum_zero` · line 4 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 9 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 1800) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 22 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 744) (i : ℕ) (hi : i ≤ 1800) :
    lane rad (table k) i = trinum k i
```

### [`Count.lean`](lean/unverified/Count.lean)

**unverified (not standalone, imports `TargetRed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TargetRed'

- `integral_cap` · line 8 · unverified · axioms unavailable

```lean
lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c
```

- `count_wide` · line 19 · unverified · axioms unavailable

```lean
lemma count_wide (ht : ThetaBound) {x w : ℝ} (hw : 900 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0973*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.917*x
```

- `card_wide` · line 82 · unverified · axioms unavailable

```lean
lemma card_wide (ht : ThetaBound) {w n : ℕ} (hw : 900 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 917/1000*n
```

### [`Exact.lean`](lean/unverified/Exact.lean)

**unverified (not standalone, imports `Mean.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Mean'

- `extra_exact` · line 5 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 26 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 42 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 48 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.005*w*(3:ℝ)^w
```

### [`FinalAudit.lean`](lean/unverified/FinalAudit.lean)

**unverified (not standalone, imports `Simple.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Simple'

No named theorems or lemmas found.

### [`Finish.lean`](lean/unverified/Finish.lean)

**unverified (not standalone, imports `Partial.lean`, `Rows.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Rows'

- `ratio_short` · line 6 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `large_ratio` · line 39 · unverified · axioms unavailable

```lean
theorem large_ratio {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 48 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 73 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

### [`Initial.lean`](lean/unverified/Initial.lean)

**unverified (not standalone, imports `Chain.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Chain'

- `top14` · line 8 · unverified · axioms unavailable

```lean
theorem top14 : digitSumPrimesBelow 262144 ≤ 264773
```

### [`Light.lean`](lean/unverified/Light.lean)

**unverified (not standalone, imports `Count.lean`, `Oct18end.lean`, `SeedCheck.lean`, `Sieve.lean`, `TestTable.lean`, `Theta.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct18end'

- `trinum_zero` · line 10 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 15 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 1800) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 27 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 744) (i : ℕ) (hi : i ≤ 1800) :
    lane rad (table k) i = trinum k i
```

- `record_ok` · line 72 · unverified · axioms unavailable

```lean
lemma record_ok {x : ℕ} (hx : x ≤ 1800) :
    100 * trinum 744 x * 8^1500 * 7^x ≤ 23 * 169^750 * 8^x
```

- `as_rational` · line 81 · unverified · axioms unavailable

```lean
lemma as_rational {u x k : ℕ}
    (h : 100 * u * 8^(2*k) * 7^x ≤ 23 * 169^k * 8^x) :
    (u:ℚ) * (8/7 : ℚ)^(2*k) ≤ (23/100 : ℚ)*(169/49 : ℚ)^k * (8/7 : ℚ)^x
```

- `trinum_rat` · line 89 · unverified · axioms unavailable

```lean
lemma trinum_rat {v c : ℕ} (hi : v+1500-c ≤ 1800) :
    (trinum 744 (v+1500-c) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (8/7 : ℚ)^v
```

- `base_le` · line 110 · unverified · axioms unavailable

```lean
theorem base_le (a x : ℕ) : (∑ i ∈ range 729, baseTerm a x i) ≤ seed x
```

- `window_base` · line 139 · unverified · axioms unavailable

```lean
lemma window_base (c a : ℕ) : window c 729 a ≤ seed ((Nat.digits 3 a).sum + 12 - c)
```

- `window_next` · line 153 · unverified · axioms unavailable

```lean
lemma window_next (c b a : ℕ) :
    window c (b*3) a = window c b (3*a) + window c b (3*a+1) + window c b (3*a+2)
```

- `window_le` · line 163 · unverified · axioms unavailable

```lean
theorem window_le (j c a : ℕ) :
    window c (3^(6+j)) a ≤ trinum j ((Nat.digits 3 a).sum + 2*(6+j) - c)
```

- `excess_sum` · line 190 · unverified · axioms unavailable

```lean
lemma excess_sum {m w c : ℕ} (hw : w ≤ 1800) (hw' : 750 ≤ w)
    (hc : w ≤ c) (hm : m ≤ 3^(w-750)) :
    ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * mass m
```

- `rounded` · line 204 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `recombine` · line 214 · unverified · axioms unavailable

```lean
lemma recombine (w k m c : ℕ) (hk : k ≤ w) :
    23/100 * (169/49 : ℚ)^k / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-k)) =
    23/100 * (3^k*m : ℚ) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c)
```

- `smooth_prefix` · line 222 · unverified · axioms unavailable

```lean
lemma smooth_prefix {w n c : ℕ} (hw : 750 ≤ w) (hu : w ≤ 1800)
    (hc : w ≤ c) (hn : n ≤ 3^w) :
    ((∑ i ∈ range n, extraDigit c i : ℕ) : ℚ) ≤
      23/100 * ((n:ℚ)+3^750) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c)
```

- `primes_excess` · line 238 · unverified · axioms unavailable

```lean
theorem primes_excess (n c : ℕ) (hc : 10 ≤ c) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card*c +
    ∑ i ∈ range n, extraDigit c i
```

- `count_medium` · line 262 · unverified · axioms unavailable

```lean
lemma count_medium (ht : ThetaBound) {x w : ℝ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0972*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.918*x
```

- `card_medium` · line 325 · unverified · axioms unavailable

```lean
lemma card_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 918/1000*n
```

- `medium_decay` · line 357 · unverified · axioms unavailable

```lean
lemma medium_decay {w : ℕ} (hw : 819 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 31/1000
```

- `ratio_medium` · line 377 · unverified · axioms unavailable

```lean
theorem ratio_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `medium_blocks` · line 408 · unverified · axioms unavailable

```lean
theorem medium_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^818 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `low_octaves` · line 433 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `high_octaves` · line 440 · unverified · axioms unavailable

```lean
theorem high_octaves (o p : ℕ) (lo : 3^818 ≤ (257+p)*2^o)
    (hi : (256+p)*2^o < 3^1760) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `close` · line 450 · unverified · axioms unavailable

```lean
theorem close (mid : Middle) : H2
```

- `pcAP_bound` · line 474 · unverified · axioms unavailable

```lean
theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2
```

- `sieve_level` · line 495 · unverified · axioms unavailable

```lean
lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 500) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100
```

- `progression_estimate` · line 517 · unverified · axioms unavailable

```lean
lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 500)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N
```

- `sum_rect` · line 537 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 543 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 550 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 585 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 500) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 592 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 500)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

- `total_step` · line 611 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 614 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 626 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

- `small_seed` · line 674 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 410) : seed i ≤ 310000
```

- `lane_pack` · line 676 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 411)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 691 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 696 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 410) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 708 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 410) (i : ℕ) (hi : i ≤ 410) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 756 · unverified · axioms unavailable

```lean
lemma tested : (List.range 176).all (fun i => test (i+235)) = true
```

- `computed` · line 758 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 410) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 1000 * trinum d (d-13) ≤ 5*d*3^d
```

- `extra_exact` · line 773 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 794 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 810 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 816 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.005*w*(3:ℝ)^w
```

- `count_short` · line 827 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 890 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

- `rows` · line 922 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 410) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 946 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 410) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0151*(3:ℝ)^k*M
```

- `bulk_short` · line 968 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

- `ratio_short` · line 988 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `large_ratio` · line 1021 · unverified · axioms unavailable

```lean
theorem large_ratio {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 1029 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 1054 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

### [`Low.lean`](lean/unverified/Low.lean)

**unverified (not standalone, imports `Prefix.lean`, `Upper.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prefix'

- `test_low` · line 16 · unverified · axioms unavailable

```lean
theorem test_low : (List.range 70).all (fun a => decide (4*lowSum a ≤ 169^6)) = true
```

- `low_period` · line 19 · unverified · axioms unavailable

```lean
theorem low_period (a i : ℕ) : lowTerm a i = lowTerm (a%70) i
```

- `low_bound` · line 24 · unverified · axioms unavailable

```lean
theorem low_bound (a : ℕ) : 4*(∑ i ∈ range 729, lowTerm a i) ≤ 169^6
```

- `wt_block` · line 31 · unverified · axioms unavailable

```lean
lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i
```

### [`Mean.lean`](lean/unverified/Mean.lean)

**unverified (not standalone, imports `Short.lean`, `Split.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Split'

- `total_step` · line 8 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 11 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 23 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

### [`Medium.lean`](lean/unverified/Medium.lean)

**unverified (not standalone, imports `Count.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Count'

- `count_medium` · line 4 · unverified · axioms unavailable

```lean
lemma count_medium (ht : ThetaBound) {x w : ℝ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0972*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.918*x
```

- `card_medium` · line 67 · unverified · axioms unavailable

```lean
lemma card_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 918/1000*n
```

### [`Oct15.lean`](lean/unverified/Oct15.lean)

**unverified (not standalone, imports `Initial.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Initial'

- `low15` · line 7 · unverified · axioms unavailable

```lean
theorem low15 : ∀ p ∈ list15, 2 ≤ p
```

- `high15` · line 11 · unverified · axioms unavailable

```lean
theorem high15 : ∀ p ∈ list15, p < 262144
```

- `cert15_0` · line 15 · unverified · axioms unavailable

```lean
theorem cert15_0 : Batch 18 262144 8 264773 2331861
```

- `cert15_8` · line 19 · unverified · axioms unavailable

```lean
theorem cert15_8 : Batch 18 2359296 8 2331861 4454218
```

- `cert15_16` · line 23 · unverified · axioms unavailable

```lean
theorem cert15_16 : Batch 18 4456448 8 4454218 6459015
```

- `cert15_24` · line 27 · unverified · axioms unavailable

```lean
theorem cert15_24 : Batch 18 6553600 8 6459015 8529520
```

- `cert15_32` · line 31 · unverified · axioms unavailable

```lean
theorem cert15_32 : Batch 18 8650752 8 8529520 10615941
```

- `cert15_40` · line 35 · unverified · axioms unavailable

```lean
theorem cert15_40 : Batch 18 10747904 8 10615941 12742008
```

- `cert15_48` · line 39 · unverified · axioms unavailable

```lean
theorem cert15_48 : Batch 18 12845056 8 12742008 14839179
```

- `cert15_56` · line 43 · unverified · axioms unavailable

```lean
theorem cert15_56 : Batch 18 14942208 7 14839179 16487970
```

- `full15` · line 47 · unverified · axioms unavailable

```lean
theorem full15 : Batch 18 262144 63 264773 16487970
```

- `top15` · line 49 · unverified · axioms unavailable

```lean
theorem top15 : digitSumPrimesBelow 16777216 ≤ 16487970
```

### [`Oct16.lean`](lean/unverified/Oct16.lean)

**unverified (not standalone, imports `Oct15.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct15'

- `low16` · line 7 · unverified · axioms unavailable

```lean
theorem low16 : ∀ p ∈ list16, 2 ≤ p
```

- `high16` · line 11 · unverified · axioms unavailable

```lean
theorem high16 : ∀ p ∈ list16, p < 262144
```

- `cert16_0` · line 15 · unverified · axioms unavailable

```lean
theorem cert16_0 : Batch 16 16777216 16 16487970 17495834
```

- `cert16_16` · line 19 · unverified · axioms unavailable

```lean
theorem cert16_16 : Batch 16 17825792 16 17495834 18531362
```

- `cert16_32` · line 23 · unverified · axioms unavailable

```lean
theorem cert16_32 : Batch 16 18874368 16 18531362 19497500
```

- `cert16_48` · line 27 · unverified · axioms unavailable

```lean
theorem cert16_48 : Batch 16 19922944 16 19497500 20494177
```

- `cert16_64` · line 31 · unverified · axioms unavailable

```lean
theorem cert16_64 : Batch 16 20971520 16 20494177 21517646
```

- `cert16_80` · line 35 · unverified · axioms unavailable

```lean
theorem cert16_80 : Batch 16 22020096 16 21517646 22569280
```

- `cert16_96` · line 39 · unverified · axioms unavailable

```lean
theorem cert16_96 : Batch 16 23068672 16 22569280 23657055
```

- `cert16_112` · line 43 · unverified · axioms unavailable

```lean
theorem cert16_112 : Batch 16 24117248 16 23657055 24667350
```

- `cert16_128` · line 47 · unverified · axioms unavailable

```lean
theorem cert16_128 : Batch 16 25165824 16 24667350 25711775
```

- `cert16_144` · line 51 · unverified · axioms unavailable

```lean
theorem cert16_144 : Batch 16 26214400 16 25711775 26816181
```

- `cert16_160` · line 55 · unverified · axioms unavailable

```lean
theorem cert16_160 : Batch 16 27262976 16 26816181 27935144
```

- `cert16_176` · line 59 · unverified · axioms unavailable

```lean
theorem cert16_176 : Batch 16 28311552 16 27935144 28940022
```

- `cert16_192` · line 63 · unverified · axioms unavailable

```lean
theorem cert16_192 : Batch 16 29360128 16 28940022 29918059
```

- `cert16_208` · line 67 · unverified · axioms unavailable

```lean
theorem cert16_208 : Batch 16 30408704 16 29918059 30901077
```

- `cert16_224` · line 71 · unverified · axioms unavailable

```lean
theorem cert16_224 : Batch 16 31457280 16 30901077 31933894
```

- `cert16_240` · line 75 · unverified · axioms unavailable

```lean
theorem cert16_240 : Batch 16 32505856 16 31933894 33017598
```

- `full16` · line 79 · unverified · axioms unavailable

```lean
theorem full16 : Batch 16 16777216 256 16487970 33017598
```

- `top16` · line 81 · unverified · axioms unavailable

```lean
theorem top16 : digitSumPrimesBelow 33554432 ≤ 33017598
```

- `octave16` · line 83 · unverified · axioms unavailable

```lean
theorem octave16 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^16) < (256+part)*2^16
```

### [`Oct17.lean`](lean/unverified/Oct17.lean)

**unverified (not standalone, imports `Oct16.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct16'

- `low17` · line 7 · unverified · axioms unavailable

```lean
theorem low17 : ∀ p ∈ list17, 2 ≤ p
```

- `high17` · line 11 · unverified · axioms unavailable

```lean
theorem high17 : ∀ p ∈ list17, p < 262144
```

- `cert17_0` · line 15 · unverified · axioms unavailable

```lean
theorem cert17_0 : Batch 17 33554432 8 33017598 33991077
```

- `cert17_8` · line 19 · unverified · axioms unavailable

```lean
theorem cert17_8 : Batch 17 34603008 8 33991077 35016578
```

- `cert17_16` · line 23 · unverified · axioms unavailable

```lean
theorem cert17_16 : Batch 17 35651584 8 35016578 36102658
```

- `cert17_24` · line 27 · unverified · axioms unavailable

```lean
theorem cert17_24 : Batch 17 36700160 8 36102658 37190634
```

- `cert17_32` · line 31 · unverified · axioms unavailable

```lean
theorem cert17_32 : Batch 17 37748736 8 37190634 38274144
```

- `cert17_40` · line 35 · unverified · axioms unavailable

```lean
theorem cert17_40 : Batch 17 38797312 8 38274144 39354398
```

- `cert17_48` · line 39 · unverified · axioms unavailable

```lean
theorem cert17_48 : Batch 17 39845888 8 39354398 40430542
```

- `cert17_56` · line 43 · unverified · axioms unavailable

```lean
theorem cert17_56 : Batch 17 40894464 8 40430542 41561948
```

- `cert17_64` · line 47 · unverified · axioms unavailable

```lean
theorem cert17_64 : Batch 17 41943040 8 41561948 42749056
```

- `cert17_72` · line 51 · unverified · axioms unavailable

```lean
theorem cert17_72 : Batch 17 42991616 8 42749056 43600166
```

- `cert17_80` · line 55 · unverified · axioms unavailable

```lean
theorem cert17_80 : Batch 17 44040192 8 43600166 44494185
```

- `cert17_88` · line 59 · unverified · axioms unavailable

```lean
theorem cert17_88 : Batch 17 45088768 8 44494185 45435912
```

- `cert17_96` · line 63 · unverified · axioms unavailable

```lean
theorem cert17_96 : Batch 17 46137344 8 45435912 46385212
```

- `cert17_104` · line 67 · unverified · axioms unavailable

```lean
theorem cert17_104 : Batch 17 47185920 8 46385212 47344796
```

- `cert17_112` · line 71 · unverified · axioms unavailable

```lean
theorem cert17_112 : Batch 17 48234496 8 47344796 48277075
```

- `cert17_120` · line 75 · unverified · axioms unavailable

```lean
theorem cert17_120 : Batch 17 49283072 8 48277075 49225330
```

- `cert17_128` · line 79 · unverified · axioms unavailable

```lean
theorem cert17_128 : Batch 17 50331648 8 49225330 50230751
```

- `cert17_136` · line 83 · unverified · axioms unavailable

```lean
theorem cert17_136 : Batch 17 51380224 8 50230751 51273141
```

- `cert17_144` · line 87 · unverified · axioms unavailable

```lean
theorem cert17_144 : Batch 17 52428800 8 51273141 52235428
```

- `cert17_152` · line 91 · unverified · axioms unavailable

```lean
theorem cert17_152 : Batch 17 53477376 8 52235428 53232515
```

- `cert17_160` · line 95 · unverified · axioms unavailable

```lean
theorem cert17_160 : Batch 17 54525952 8 53232515 54266978
```

- `cert17_168` · line 99 · unverified · axioms unavailable

```lean
theorem cert17_168 : Batch 17 55574528 8 54266978 55325590
```

- `cert17_176` · line 103 · unverified · axioms unavailable

```lean
theorem cert17_176 : Batch 17 56623104 8 55325590 56382098
```

- `cert17_184` · line 107 · unverified · axioms unavailable

```lean
theorem cert17_184 : Batch 17 57671680 8 56382098 57290489
```

- `cert17_192` · line 111 · unverified · axioms unavailable

```lean
theorem cert17_192 : Batch 17 58720256 8 57290489 58227746
```

- `cert17_200` · line 115 · unverified · axioms unavailable

```lean
theorem cert17_200 : Batch 17 59768832 8 58227746 59224548
```

- `cert17_208` · line 119 · unverified · axioms unavailable

```lean
theorem cert17_208 : Batch 17 60817408 8 59224548 60241764
```

- `cert17_216` · line 123 · unverified · axioms unavailable

```lean
theorem cert17_216 : Batch 17 61865984 8 60241764 61211619
```

- `cert17_224` · line 127 · unverified · axioms unavailable

```lean
theorem cert17_224 : Batch 17 62914560 8 61211619 62206677
```

- `cert17_232` · line 131 · unverified · axioms unavailable

```lean
theorem cert17_232 : Batch 17 63963136 8 62206677 63216410
```

- `cert17_240` · line 135 · unverified · axioms unavailable

```lean
theorem cert17_240 : Batch 17 65011712 8 63216410 64264550
```

- `cert17_248` · line 139 · unverified · axioms unavailable

```lean
theorem cert17_248 : Batch 17 66060288 8 64264550 65356068
```

- `full17` · line 143 · unverified · axioms unavailable

```lean
theorem full17 : Batch 17 33554432 256 33017598 65356068
```

- `top17` · line 145 · unverified · axioms unavailable

```lean
theorem top17 : digitSumPrimesBelow 67108864 ≤ 65356068
```

- `octave17` · line 147 · unverified · axioms unavailable

```lean
theorem octave17 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^17) < (256+part)*2^17
```

### [`Oct18.lean`](lean/unverified/Oct18.lean)

**unverified (not standalone, imports `Oct17.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct17'

- `low18` · line 7 · unverified · axioms unavailable

```lean
theorem low18 : ∀ p ∈ list18, 2 ≤ p
```

- `high18` · line 11 · unverified · axioms unavailable

```lean
theorem high18 : ∀ p ∈ list18, p < 262144
```

- `cert18_0` · line 15 · unverified · axioms unavailable

```lean
theorem cert18_0 : Batch 18 67108864 4 65356068 66361408
```

- `cert18_4` · line 19 · unverified · axioms unavailable

```lean
theorem cert18_4 : Batch 18 68157440 4 66361408 67406088
```

- `cert18_8` · line 23 · unverified · axioms unavailable

```lean
theorem cert18_8 : Batch 18 69206016 4 67406088 68509961
```

- `cert18_12` · line 27 · unverified · axioms unavailable

```lean
theorem cert18_12 : Batch 18 70254592 4 68509961 69622514
```

- `cert18_16` · line 31 · unverified · axioms unavailable

```lean
theorem cert18_16 : Batch 18 71303168 4 69622514 70650806
```

- `cert18_20` · line 35 · unverified · axioms unavailable

```lean
theorem cert18_20 : Batch 18 72351744 4 70650806 71636986
```

- `cert18_24` · line 39 · unverified · axioms unavailable

```lean
theorem cert18_24 : Batch 18 73400320 4 71636986 72626335
```

- `cert18_28` · line 43 · unverified · axioms unavailable

```lean
theorem cert18_28 : Batch 18 74448896 4 72626335 73668891
```

- `cert18_32` · line 47 · unverified · axioms unavailable

```lean
theorem cert18_32 : Batch 18 75497472 4 73668891 74766561
```

- `cert18_36` · line 51 · unverified · axioms unavailable

```lean
theorem cert18_36 : Batch 18 76546048 4 74766561 75750285
```

- `cert18_40` · line 55 · unverified · axioms unavailable

```lean
theorem cert18_40 : Batch 18 77594624 4 75750285 76785648
```

- `cert18_44` · line 59 · unverified · axioms unavailable

```lean
theorem cert18_44 : Batch 18 78643200 4 76785648 77877429
```

- `cert18_48` · line 63 · unverified · axioms unavailable

```lean
theorem cert18_48 : Batch 18 79691776 4 77877429 78969570
```

- `cert18_52` · line 67 · unverified · axioms unavailable

```lean
theorem cert18_52 : Batch 18 80740352 4 78969570 80070863
```

- `cert18_56` · line 71 · unverified · axioms unavailable

```lean
theorem cert18_56 : Batch 18 81788928 4 80070863 81157287
```

- `cert18_60` · line 75 · unverified · axioms unavailable

```lean
theorem cert18_60 : Batch 18 82837504 4 81157287 82247709
```

- `cert18_64` · line 79 · unverified · axioms unavailable

```lean
theorem cert18_64 : Batch 18 83886080 4 82247709 83394512
```

- `cert18_68` · line 83 · unverified · axioms unavailable

```lean
theorem cert18_68 : Batch 18 84934656 4 83394512 84589911
```

- `cert18_72` · line 87 · unverified · axioms unavailable

```lean
theorem cert18_72 : Batch 18 85983232 4 84589911 85486769
```

- `cert18_76` · line 91 · unverified · axioms unavailable

```lean
theorem cert18_76 : Batch 18 87031808 4 85486769 86403283
```

- `cert18_80` · line 95 · unverified · axioms unavailable

```lean
theorem cert18_80 : Batch 18 88080384 4 86403283 87361458
```

- `cert18_84` · line 99 · unverified · axioms unavailable

```lean
theorem cert18_84 : Batch 18 89128960 4 87361458 88332897
```

- `cert18_88` · line 103 · unverified · axioms unavailable

```lean
theorem cert18_88 : Batch 18 90177536 4 88332897 89326089
```

- `cert18_92` · line 107 · unverified · axioms unavailable

```lean
theorem cert18_92 : Batch 18 91226112 4 89326089 90275609
```

- `cert18_96` · line 111 · unverified · axioms unavailable

```lean
theorem cert18_96 : Batch 18 92274688 4 90275609 91244115
```

- `cert18_100` · line 115 · unverified · axioms unavailable

```lean
theorem cert18_100 : Batch 18 93323264 4 91244115 92273078
```

- `cert18_104` · line 119 · unverified · axioms unavailable

```lean
theorem cert18_104 : Batch 18 94371840 4 92273078 93335210
```

- `cert18_108` · line 123 · unverified · axioms unavailable

```lean
theorem cert18_108 : Batch 18 95420416 4 93335210 94329677
```

- `cert18_112` · line 127 · unverified · axioms unavailable

```lean
theorem cert18_112 : Batch 18 96468992 4 94329677 95356634
```

- `cert18_116` · line 131 · unverified · axioms unavailable

```lean
theorem cert18_116 : Batch 18 97517568 4 95356634 96411513
```

- `cert18_120` · line 135 · unverified · axioms unavailable

```lean
theorem cert18_120 : Batch 18 98566144 4 96411513 97492491
```

- `cert18_124` · line 139 · unverified · axioms unavailable

```lean
theorem cert18_124 : Batch 18 99614720 4 97492491 98581497
```

- `cert18_128` · line 143 · unverified · axioms unavailable

```lean
theorem cert18_128 : Batch 18 100663296 4 98581497 99515179
```

- `cert18_132` · line 147 · unverified · axioms unavailable

```lean
theorem cert18_132 : Batch 18 101711872 4 99515179 100486073
```

- `cert18_136` · line 151 · unverified · axioms unavailable

```lean
theorem cert18_136 : Batch 18 102760448 4 100486073 101510436
```

- `cert18_140` · line 155 · unverified · axioms unavailable

```lean
theorem cert18_140 : Batch 18 103809024 4 101510436 102552570
```

- `cert18_144` · line 159 · unverified · axioms unavailable

```lean
theorem cert18_144 : Batch 18 104857600 4 102552570 103555706
```

- `cert18_148` · line 163 · unverified · axioms unavailable

```lean
theorem cert18_148 : Batch 18 105906176 4 103555706 104575088
```

- `cert18_152` · line 167 · unverified · axioms unavailable

```lean
theorem cert18_152 : Batch 18 106954752 4 104575088 105611453
```

- `cert18_156` · line 171 · unverified · axioms unavailable

```lean
theorem cert18_156 : Batch 18 108003328 4 105611453 106690750
```

- `cert18_160` · line 175 · unverified · axioms unavailable

```lean
theorem cert18_160 : Batch 18 109051904 4 106690750 107818634
```

- `cert18_164` · line 179 · unverified · axioms unavailable

```lean
theorem cert18_164 : Batch 18 110100480 4 107818634 108843174
```

- `cert18_168` · line 183 · unverified · axioms unavailable

```lean
theorem cert18_168 : Batch 18 111149056 4 108843174 109920646
```

- `cert18_172` · line 187 · unverified · axioms unavailable

```lean
theorem cert18_172 : Batch 18 112197632 4 109920646 111052549
```

- `cert18_176` · line 191 · unverified · axioms unavailable

```lean
theorem cert18_176 : Batch 18 113246208 4 111052549 112184732
```

- `cert18_180` · line 195 · unverified · axioms unavailable

```lean
theorem cert18_180 : Batch 18 114294784 4 112184732 113251168
```

- `cert18_184` · line 199 · unverified · axioms unavailable

```lean
theorem cert18_184 : Batch 18 115343360 4 113251168 114271888
```

- `cert18_188` · line 203 · unverified · axioms unavailable

```lean
theorem cert18_188 : Batch 18 116391936 4 114271888 115285908
```

- `cert18_192` · line 207 · unverified · axioms unavailable

```lean
theorem cert18_192 : Batch 18 117440512 4 115285908 116356994
```

- `cert18_196` · line 211 · unverified · axioms unavailable

```lean
theorem cert18_196 : Batch 18 118489088 4 116356994 117476660
```

- `cert18_200` · line 215 · unverified · axioms unavailable

```lean
theorem cert18_200 : Batch 18 119537664 4 117476660 118493729
```

- `cert18_204` · line 219 · unverified · axioms unavailable

```lean
theorem cert18_204 : Batch 18 120586240 4 118493729 119563200
```

- `cert18_208` · line 223 · unverified · axioms unavailable

```lean
theorem cert18_208 : Batch 18 121634816 4 119563200 120678294
```

- `cert18_212` · line 227 · unverified · axioms unavailable

```lean
theorem cert18_212 : Batch 18 122683392 4 120678294 121805600
```

- `cert18_216` · line 231 · unverified · axioms unavailable

```lean
theorem cert18_216 : Batch 18 123731968 4 121805600 122943515
```

- `cert18_220` · line 235 · unverified · axioms unavailable

```lean
theorem cert18_220 : Batch 18 124780544 4 122943515 124056025
```

- `cert18_224` · line 239 · unverified · axioms unavailable

```lean
theorem cert18_224 : Batch 18 125829120 4 124056025 125180472
```

- `cert18_228` · line 243 · unverified · axioms unavailable

```lean
theorem cert18_228 : Batch 18 126877696 4 125180472 126359345
```

- `cert18_232` · line 247 · unverified · axioms unavailable

```lean
theorem cert18_232 : Batch 18 127926272 4 126359345 127581823
```

- `cert18_236` · line 251 · unverified · axioms unavailable

```lean
theorem cert18_236 : Batch 18 128974848 4 127581823 128437509
```

- `cert18_240` · line 255 · unverified · axioms unavailable

```lean
theorem cert18_240 : Batch 18 130023424 4 128437509 129279812
```

- `cert18_244` · line 259 · unverified · axioms unavailable

```lean
theorem cert18_244 : Batch 18 131072000 4 129279812 130153679
```

- `cert18_248` · line 263 · unverified · axioms unavailable

```lean
theorem cert18_248 : Batch 18 132120576 4 130153679 131050559
```

- `cert18_252` · line 267 · unverified · axioms unavailable

```lean
theorem cert18_252 : Batch 18 133169152 4 131050559 131969464
```

- `full18` · line 271 · unverified · axioms unavailable

```lean
theorem full18 : Batch 18 67108864 256 65356068 131969464
```

- `top18` · line 273 · unverified · axioms unavailable

```lean
theorem top18 : digitSumPrimesBelow 134217728 ≤ 131969464
```

- `octave18` · line 275 · unverified · axioms unavailable

```lean
theorem octave18 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^18) < (256+part)*2^18
```

### [`Oct18end.lean`](lean/unverified/Oct18end.lean)

**unverified (not standalone, imports `Part6.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part6'

- `cert18_224` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_224 : Batch 18 125829120 4 124056025 125180472
```

- `cert18_228` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_228 : Batch 18 126877696 4 125180472 126359345
```

- `cert18_232` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_232 : Batch 18 127926272 4 126359345 127581823
```

- `cert18_236` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_236 : Batch 18 128974848 4 127581823 128437509
```

- `cert18_240` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_240 : Batch 18 130023424 4 128437509 129279812
```

- `cert18_244` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_244 : Batch 18 131072000 4 129279812 130153679
```

- `cert18_248` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_248 : Batch 18 132120576 4 130153679 131050559
```

- `cert18_252` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_252 : Batch 18 133169152 4 131050559 131969464
```

- `full18` · line 38 · unverified · axioms unavailable

```lean
theorem full18 : Batch 18 67108864 256 65356068 131969464
```

- `top18` · line 40 · unverified · axioms unavailable

```lean
theorem top18 : digitSumPrimesBelow 134217728 ≤ 131969464
```

- `octave18` · line 42 · unverified · axioms unavailable

```lean
theorem octave18 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^18) < (256+part)*2^18
```

### [`Omit.lean`](lean/unverified/Omit.lean)

**unverified (not standalone, imports `Simple.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Simple'

- `omit_zero` · line 5 · unverified · axioms unavailable

```lean
theorem omit_zero {k j v M : ℕ} (hk : 0 < k) (hj : 3 ∣ j) (hv : 2 ≤ v) :
    pcAP j (3^k) M * digitExtra v j = 0
```

- `eligible_exact` · line 20 · unverified · axioms unavailable

```lean
theorem eligible_exact {k v : ℕ} (hv : 2 ≤ v) (hv' : v ≤ 2*k+1) :
    ∑ j ∈ range (3^(k+1)), eligible v j =
    Short.trinum k (2*k+1-v) + Short.trinum k (2*k+2-v)
```

- `col_eligible` · line 37 · unverified · axioms unavailable

```lean
theorem col_eligible {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (v : ℕ) (hv : 2 ≤ v) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j : ℕ):ℝ) * h ≤
      3.01*(M:ℝ) * (∑ j ∈ range (3^k), eligible v j : ℕ)
```

- `col_eligible_bound` · line 53 · unverified · axioms unavailable

```lean
theorem col_eligible_bound {h M k t : ℕ} (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (ht : 1 ≤ t) (ht' : t ≤ k) :
    ((∑ j ∈ range (3^(k+1)), pcAP j (3^(k+1)) M * digitExtra (k+1+t) j : ℕ):ℝ) * h ≤
      3.01*(M:ℝ) * ((Short.trinum k (k-t) + Short.trinum k (k+1-t) : ℕ) : ℝ)
```

- `scalar_verified` · line 72 · unverified · axioms unavailable

```lean
theorem scalar_verified : (List.range 100).all (fun i => scalar (370+i)) = true
```

### [`OmitAudit.lean`](lean/unverified/OmitAudit.lean)

**unverified (not standalone, imports `Omit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Omit'

No named theorems or lemmas found.

### [`Pack.lean`](lean/unverified/Pack.lean)

**unverified (not standalone, imports `TargetRed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TargetRed'

- `lane_zero` · line 15 · unverified · axioms unavailable

```lean
lemma lane_zero (b z : ℕ) : lane b z 0 = z % b
```

- `lane_succ` · line 16 · unverified · axioms unavailable

```lean
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j
```

- `lane_add` · line 19 · unverified · axioms unavailable

```lean
lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n
```

- `lane_mul` · line 36 · unverified · axioms unavailable

```lean
lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1)
```

- `small_seed` · line 46 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 1800) : seed i ≤ 310000
```

- `lane_pack` · line 52 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 1801)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

### [`Part0.lean`](lean/unverified/Part0.lean)

**unverified (not standalone, imports `Oct17.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct17'

- `low18` · line 7 · unverified · axioms unavailable

```lean
theorem low18 : ∀ p ∈ list18, 2 ≤ p
```

- `high18` · line 11 · unverified · axioms unavailable

```lean
theorem high18 : ∀ p ∈ list18, p < 262144
```

- `cert18_0` · line 15 · unverified · axioms unavailable

```lean
theorem cert18_0 : Batch 18 67108864 4 65356068 66361408
```

- `cert18_4` · line 19 · unverified · axioms unavailable

```lean
theorem cert18_4 : Batch 18 68157440 4 66361408 67406088
```

- `cert18_8` · line 23 · unverified · axioms unavailable

```lean
theorem cert18_8 : Batch 18 69206016 4 67406088 68509961
```

- `cert18_12` · line 27 · unverified · axioms unavailable

```lean
theorem cert18_12 : Batch 18 70254592 4 68509961 69622514
```

- `cert18_16` · line 31 · unverified · axioms unavailable

```lean
theorem cert18_16 : Batch 18 71303168 4 69622514 70650806
```

- `cert18_20` · line 35 · unverified · axioms unavailable

```lean
theorem cert18_20 : Batch 18 72351744 4 70650806 71636986
```

- `cert18_24` · line 39 · unverified · axioms unavailable

```lean
theorem cert18_24 : Batch 18 73400320 4 71636986 72626335
```

- `cert18_28` · line 43 · unverified · axioms unavailable

```lean
theorem cert18_28 : Batch 18 74448896 4 72626335 73668891
```

### [`Part1.lean`](lean/unverified/Part1.lean)

**unverified (not standalone, imports `Part0.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part0'

- `cert18_32` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_32 : Batch 18 75497472 4 73668891 74766561
```

- `cert18_36` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_36 : Batch 18 76546048 4 74766561 75750285
```

- `cert18_40` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_40 : Batch 18 77594624 4 75750285 76785648
```

- `cert18_44` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_44 : Batch 18 78643200 4 76785648 77877429
```

- `cert18_48` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_48 : Batch 18 79691776 4 77877429 78969570
```

- `cert18_52` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_52 : Batch 18 80740352 4 78969570 80070863
```

- `cert18_56` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_56 : Batch 18 81788928 4 80070863 81157287
```

- `cert18_60` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_60 : Batch 18 82837504 4 81157287 82247709
```

### [`Part2.lean`](lean/unverified/Part2.lean)

**unverified (not standalone, imports `Part1.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part1'

- `cert18_64` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_64 : Batch 18 83886080 4 82247709 83394512
```

- `cert18_68` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_68 : Batch 18 84934656 4 83394512 84589911
```

- `cert18_72` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_72 : Batch 18 85983232 4 84589911 85486769
```

- `cert18_76` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_76 : Batch 18 87031808 4 85486769 86403283
```

- `cert18_80` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_80 : Batch 18 88080384 4 86403283 87361458
```

- `cert18_84` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_84 : Batch 18 89128960 4 87361458 88332897
```

- `cert18_88` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_88 : Batch 18 90177536 4 88332897 89326089
```

- `cert18_92` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_92 : Batch 18 91226112 4 89326089 90275609
```

### [`Part3.lean`](lean/unverified/Part3.lean)

**unverified (not standalone, imports `Part2.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part2'

- `cert18_96` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_96 : Batch 18 92274688 4 90275609 91244115
```

- `cert18_100` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_100 : Batch 18 93323264 4 91244115 92273078
```

- `cert18_104` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_104 : Batch 18 94371840 4 92273078 93335210
```

- `cert18_108` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_108 : Batch 18 95420416 4 93335210 94329677
```

- `cert18_112` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_112 : Batch 18 96468992 4 94329677 95356634
```

- `cert18_116` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_116 : Batch 18 97517568 4 95356634 96411513
```

- `cert18_120` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_120 : Batch 18 98566144 4 96411513 97492491
```

- `cert18_124` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_124 : Batch 18 99614720 4 97492491 98581497
```

### [`Part4.lean`](lean/unverified/Part4.lean)

**unverified (not standalone, imports `Part3.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part3'

- `cert18_128` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_128 : Batch 18 100663296 4 98581497 99515179
```

- `cert18_132` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_132 : Batch 18 101711872 4 99515179 100486073
```

- `cert18_136` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_136 : Batch 18 102760448 4 100486073 101510436
```

- `cert18_140` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_140 : Batch 18 103809024 4 101510436 102552570
```

- `cert18_144` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_144 : Batch 18 104857600 4 102552570 103555706
```

- `cert18_148` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_148 : Batch 18 105906176 4 103555706 104575088
```

- `cert18_152` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_152 : Batch 18 106954752 4 104575088 105611453
```

- `cert18_156` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_156 : Batch 18 108003328 4 105611453 106690750
```

### [`Part5.lean`](lean/unverified/Part5.lean)

**unverified (not standalone, imports `Part4.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part4'

- `cert18_160` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_160 : Batch 18 109051904 4 106690750 107818634
```

- `cert18_164` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_164 : Batch 18 110100480 4 107818634 108843174
```

- `cert18_168` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_168 : Batch 18 111149056 4 108843174 109920646
```

- `cert18_172` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_172 : Batch 18 112197632 4 109920646 111052549
```

- `cert18_176` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_176 : Batch 18 113246208 4 111052549 112184732
```

- `cert18_180` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_180 : Batch 18 114294784 4 112184732 113251168
```

- `cert18_184` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_184 : Batch 18 115343360 4 113251168 114271888
```

- `cert18_188` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_188 : Batch 18 116391936 4 114271888 115285908
```

### [`Part6.lean`](lean/unverified/Part6.lean)

**unverified (not standalone, imports `Part5.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Part5'

- `cert18_192` · line 6 · unverified · axioms unavailable

```lean
theorem cert18_192 : Batch 18 117440512 4 115285908 116356994
```

- `cert18_196` · line 10 · unverified · axioms unavailable

```lean
theorem cert18_196 : Batch 18 118489088 4 116356994 117476660
```

- `cert18_200` · line 14 · unverified · axioms unavailable

```lean
theorem cert18_200 : Batch 18 119537664 4 117476660 118493729
```

- `cert18_204` · line 18 · unverified · axioms unavailable

```lean
theorem cert18_204 : Batch 18 120586240 4 118493729 119563200
```

- `cert18_208` · line 22 · unverified · axioms unavailable

```lean
theorem cert18_208 : Batch 18 121634816 4 119563200 120678294
```

- `cert18_212` · line 26 · unverified · axioms unavailable

```lean
theorem cert18_212 : Batch 18 122683392 4 120678294 121805600
```

- `cert18_216` · line 30 · unverified · axioms unavailable

```lean
theorem cert18_216 : Batch 18 123731968 4 121805600 122943515
```

- `cert18_220` · line 34 · unverified · axioms unavailable

```lean
theorem cert18_220 : Batch 18 124780544 4 122943515 124056025
```

### [`Partial.lean`](lean/unverified/Partial.lean)

**unverified (not standalone, imports `Bridge.lean`, `Oct18end.lean`, `Theta.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct18end'

- `low_octaves` · line 7 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `high_octaves` · line 14 · unverified · axioms unavailable

```lean
theorem high_octaves (o p : ℕ) (lo : 3^818 ≤ (257+p)*2^o)
    (hi : (256+p)*2^o < 3^1760) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `close` · line 24 · unverified · axioms unavailable

```lean
theorem close (mid : Middle) : H2
```

### [`Prefix.lean`](lean/unverified/Prefix.lean)

**unverified (not standalone, imports `TargetRed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TargetRed'

- `wt_pos` · line 9 · unverified · axioms unavailable

```lean
lemma wt_pos (n : ℕ) : 0 < wt n
```

- `wt_append` · line 11 · unverified · axioms unavailable

```lean
lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n
```

- `mass_step` · line 14 · unverified · axioms unavailable

```lean
lemma mass_step (n : ℕ) : mass (n+1) = mass n + wt n
```

- `mass_triple` · line 16 · unverified · axioms unavailable

```lean
lemma mass_triple (n : ℕ) : mass (3*n) = 169/49 * mass n
```

- `mass_prefix` · line 25 · unverified · axioms unavailable

```lean
lemma mass_prefix (w n : ℕ) (hn : n ≤ 3^w) :
    mass n ≤ n * (169/147 : ℚ)^w
```

### [`Progression.lean`](lean/Progression.lean)

**verified (not standalone, imports `Sieve.lean`).**

- `TernaryBound.pcAP_bound` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TernaryBound.pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
  ↑(pcAP r q N) ≤ ↑z + ↑N / (↑q.totient / ↑q * Real.log ↑z) + ↑z ^ 2
```

- `TernaryBound.sieve_level` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TernaryBound.sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 500) (n : 3 ^ (m - 1) ≤ N) :
  ∃ z, 2 ≤ z ∧ ↑m / 2 ≤ Real.log ↑z ∧ (↑z + ↑z ^ 2) * ↑m ≤ ↑N / 100
```

- `TernaryBound.progression_estimate` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TernaryBound.progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q) (hd : D * (↑q.totient / ↑q) = 2)
  (lo : 150 ≤ m) (hi : m ≤ 500) (n : 3 ^ (m - 1) ≤ N) : ↑(pcAP r q N) * ↑m ≤ (D + 1e-2) * ↑N
```

### [`Query.lean`](lean/unverified/Query.lean)

**unverified (not standalone, imports `TargetRed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'TargetRed'

No named theorems or lemmas found.

### [`Rows.lean`](lean/unverified/Rows.lean)

**unverified (not standalone, imports `Exact.lean`, `ShortCount.lean`, `Smoothed.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Exact'

- `rows` · line 7 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 410) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 31 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 410) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0151*(3:ℝ)^k*M
```

- `bulk_short` · line 53 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

### [`Sample.lean`](lean/unverified/Sample.lean)

**unverified (not standalone, imports `Initial.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Initial'

- `low15` · line 7 · unverified · axioms unavailable

```lean
theorem low15 : ∀ p ∈ list15, 2 ≤ p
```

- `high15` · line 11 · unverified · axioms unavailable

```lean
theorem high15 : ∀ p ∈ list15, p < 262144
```

- `cert15_0` · line 15 · unverified · axioms unavailable

```lean
theorem cert15_0 : Batch 18 262144 8 264773 2331861
```

### [`Scalar.lean`](lean/unverified/Scalar.lean)

**unverified (not standalone, imports `Omit.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Omit'

- `value_eq` · line 5 · unverified · axioms unavailable

```lean
lemma value_eq {d x : ℕ} (hd : d ≤ 881) (hx : x ≤ 881) :
    Short.value d x = Short.trinum d x
```

- `scalar_at` · line 10 · unverified · axioms unavailable

```lean
lemma scalar_at {w : ℕ} (hw : 370 ≤ w) (hu : w < 470) : scalar w = true
```

### [`Score.lean`](lean/unverified/Score.lean)

**unverified (not standalone, imports `Sift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sift'

- `atLeast_eq` · line 5 · unverified · axioms unavailable

```lean
theorem atLeast_eq (d a m : ℕ) {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) :
    atLeast d a m p r = ∑ i ∈ range (2^d),
        if m.testBit i then (if r ≤ (a+i) % p then 1 else 0) else 0
```

- `contribution_eq` · line 16 · unverified · axioms unavailable

```lean
theorem contribution_eq (d a m : ℕ) {q : ℕ} (hq : 0 < q) :
    contribution d a m q = ∑ i ∈ range (2^d),
      if m.testBit i then (a+i) / q % 3 else 0
```

- `score_eq` · line 33 · unverified · axioms unavailable

```lean
theorem score_eq (d a m w : ℕ) :
    score d a m w = ∑ i ∈ range (2^d), if m.testBit i then
      ∑ j ∈ range w, (a+i) / 3^j % 3 else 0
```

- `sum_trits` · line 45 · unverified · axioms unavailable

```lean
theorem sum_trits (w n : ℕ) (hn : n < 3^w) :
    ∑ j ∈ range w, n / 3^j % 3 = (Nat.digits 3 n).sum
```

### [`See.lean`](lean/unverified/See.lean)

**unverified (not standalone, imports `Low.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Low'

No named theorems or lemmas found.

### [`SeedCheck.lean`](lean/unverified/SeedCheck.lean)

**unverified (not standalone, imports `Low.lean`, `Pack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pack'

- `smallRows` · line 18 · unverified · axioms unavailable

```lean
theorem smallRows : (List.range 70).all smallRow = true
```

### [`Short.lean`](lean/unverified/Short.lean)

**unverified (not standalone, imports `Convolve.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Convolve'

- `small_seed` · line 14 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 410) : seed i ≤ 310000
```

- `lane_pack` · line 16 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 411)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 31 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 36 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 410) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 49 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 410) (i : ℕ) (hi : i ≤ 410) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 97 · unverified · axioms unavailable

```lean
lemma tested : (List.range 176).all (fun i => test (i+235)) = true
```

- `computed` · line 99 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 410) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 1000 * trinum d (d-13) ≤ 5*d*3^d
```

### [`ShortCount.lean`](lean/unverified/ShortCount.lean)

**unverified (not standalone, imports `Count.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Count'

- `count_short` · line 4 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 67 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

### [`Sieve.lean`](lean/Sieve.lean)

**verified.**

- `HilbertDB.BrunTitchmarsh.sum_interval_neg_one_pow` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.sum_interval_neg_one_pow.{u_1} {ι : Type u_1} [DecidableEq ι] {U T : Finset ι} (hUT : U ⊆ T) :
  ∑ S ∈ T.powerset with U ⊆ S, (-1) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `HilbertDB.BrunTitchmarsh.hFun_pos` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.hFun_pos.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) : 0 < HilbertDB.BrunTitchmarsh.hFun g p
```

- `HilbertDB.BrunTitchmarsh.prod_hFun_pos` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_hFun_pos.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι} (hS : S ⊆ Q) :
  0 < ∏ p ∈ S, HilbertDB.BrunTitchmarsh.hFun g p
```

- `HilbertDB.BrunTitchmarsh.one_le_selbergG` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.one_le_selbergG.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) :
  1 ≤ HilbertDB.BrunTitchmarsh.selbergG g D
```

- `HilbertDB.BrunTitchmarsh.selbergWeight_mul_prod` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergWeight_mul_prod.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
  HilbertDB.BrunTitchmarsh.selbergWeight g D S * ∏ p ∈ S, g p =
    (-1) ^ S.card / HilbertDB.BrunTitchmarsh.selbergG g D *
      ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, HilbertDB.BrunTitchmarsh.hFun g p
```

- `HilbertDB.BrunTitchmarsh.selbergY` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergY.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
  (U : Finset ι) :
  ∑ S ∈ D with U ⊆ S, HilbertDB.BrunTitchmarsh.selbergWeight g D S * ∏ p ∈ S, g p =
    if U ∈ D then ((-1) ^ U.card * ∏ p ∈ U, HilbertDB.BrunTitchmarsh.hFun g p) / HilbertDB.BrunTitchmarsh.selbergG g D
    else 0
```

- `HilbertDB.BrunTitchmarsh.prod_union_eq` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_union_eq.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι} (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
  ∏ p ∈ S₁ ∪ S₂, g p =
    ((∏ p ∈ S₁, g p) * ∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, HilbertDB.BrunTitchmarsh.hFun g p)⁻¹ else 0
```

- `HilbertDB.BrunTitchmarsh.selberg_mainTerm` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `HilbertDB.BrunTitchmarsh.abs_selbergWeight_le` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.abs_selbergWeight_le.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q)
  (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) {S : Finset ι} (hS : S ∈ D) :
  |HilbertDB.BrunTitchmarsh.selbergWeight g D S| ≤ 1
```

- `HilbertDB.BrunTitchmarsh.selbergWeight_empty` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergWeight_empty.{u_1} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) :
  HilbertDB.BrunTitchmarsh.selbergWeight g D ∅ = 1
```

- `HilbertDB.BrunTitchmarsh.selberg_sieve_abstract` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selberg_sieve_abstract.{u_1, u_2} {ι : Type u_1} [DecidableEq ι] {Q : Finset ι} {g : ι → ℝ}
  {D : Finset (Finset ι)} {α : Type u_2} (A : Finset α) (E : α → Finset ι) (hg0 : ∀ p ∈ Q, 0 < g p)
  (hg1 : ∀ p ∈ Q, g p < 1) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) (X : ℝ)
  (r : Finset ι → ℝ) (hr : ∀ S ⊆ Q, ↑{a ∈ A | S ⊆ E a}.card = X * ∏ p ∈ S, g p + r S) :
  ↑{a ∈ A | Disjoint Q (E a)}.card ≤ X / HilbertDB.BrunTitchmarsh.selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `HilbertDB.BrunTitchmarsh.count_periodic_mul` · line 357 · verified · axioms `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ (n : ℕ), P n ↔ P (n % m))
  (q : ℕ) : Nat.count P (m * q) = q * Nat.count P m
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_periodic` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
  (hper : ∀ (n : ℕ), P n ↔ P (n % m)) (N : ℕ) :
  |↑(Finset.filter P (Finset.range N)).card - ↑N * ↑(Finset.filter P (Finset.range m)).card / ↑m| ≤
    ↑(Finset.filter P (Finset.range m)).card
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_mul` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
  (Finset.filter F (Finset.range (p * m))).card = ∑ j ∈ Finset.range p, {t ∈ Finset.range m | F (j + p * t)}.card
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_shift` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m)
  (hpm : p.Coprime m) (hper : ∀ (n : ℕ), P n ↔ P (n % m)) (j : ℕ) :
  {t ∈ Finset.range m | P (j + p * t)}.card = (Finset.filter P (Finset.range m)).card
```

- `HilbertDB.BrunTitchmarsh.card_filter_range_prod` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p))
  (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (↑S).Pairwise Nat.Coprime) :
  {r ∈ Finset.range (∏ p ∈ S, p) | ∀ p ∈ S, C p r}.card = ∏ p ∈ S, (Finset.filter (C p) (Finset.range p)).card
```

- `HilbertDB.BrunTitchmarsh.card_residue_error` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p)) (S : Finset ℕ)
  (hS : ∀ p ∈ S, 0 < p) (hSc : (↑S).Pairwise Nat.Coprime) (N : ℕ) :
  |↑{n ∈ Finset.range N | ∀ p ∈ S, C p n}.card - ↑N * ∏ p ∈ S, ↑(HilbertDB.BrunTitchmarsh.omega C p) / ↑p| ≤
    ∏ p ∈ S, ↑(HilbertDB.BrunTitchmarsh.omega C p)
```

- `HilbertDB.BrunTitchmarsh.selberg_residue` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (hQc : (↑Q).Pairwise Nat.Coprime)
  (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p)) (hω0 : ∀ p ∈ Q, 0 < HilbertDB.BrunTitchmarsh.omega C p)
  (hω1 : ∀ p ∈ Q, HilbertDB.BrunTitchmarsh.omega C p < p) (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q)
  (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
  ↑{n ∈ Finset.range N | ∀ p ∈ Q, ¬C p n}.card ≤
    ↑N / HilbertDB.BrunTitchmarsh.selbergG (fun p => ↑(HilbertDB.BrunTitchmarsh.omega C p) / ↑p) D +
      ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, ↑(HilbertDB.BrunTitchmarsh.omega C p)
```

- `HilbertDB.BrunTitchmarsh.levelFamily_subset` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.levelFamily_subset {Q : Finset ℕ} {z : ℕ} (S : Finset ℕ) :
  S ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z → S ⊆ Q
```

- `HilbertDB.BrunTitchmarsh.levelFamily_down` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} (S : Finset ℕ) :
  S ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z → ∀ T ⊆ S, T ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z
```

- `HilbertDB.BrunTitchmarsh.empty_mem_levelFamily` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) :
  ∅ ∈ HilbertDB.BrunTitchmarsh.levelFamily Q z
```

- `HilbertDB.BrunTitchmarsh.prod_injOn` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (↑Q).Pairwise Nat.Coprime)
  {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `HilbertDB.BrunTitchmarsh.card_levelFamily_le` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (↑Q).Pairwise Nat.Coprime)
  (z : ℕ) : (HilbertDB.BrunTitchmarsh.levelFamily Q z).card ≤ z
```

- `HilbertDB.BrunTitchmarsh.selberg_residue_level` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `HilbertDB.BrunTitchmarsh.selbergG_congr` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q) {g g' : ℕ → ℝ}
  (h : ∀ p ∈ Q, g p = g' p) : HilbertDB.BrunTitchmarsh.selbergG g D = HilbertDB.BrunTitchmarsh.selbergG g' D
```

- `HilbertDB.BrunTitchmarsh.hFun_inv_nonneg` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p
```

- `HilbertDB.BrunTitchmarsh.geom_le_hFun` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
  ∑ k ∈ Finset.Ico 1 K, (1 / ↑p) ^ k ≤ HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p
```

- `HilbertDB.BrunTitchmarsh.sum_fiber_le_prod` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (z : ℕ) :
  ∑ m ∈ Finset.Ico 1 z with m.primeFactors = S, 1 / ↑m ≤ ∏ p ∈ S, HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p
```

- `HilbertDB.BrunTitchmarsh.harmonic_le_selbergG` · line 738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (z : ℕ)
  (hQz : ∀ (p : ℕ), Nat.Prime p → p < z → p ∈ Q) :
  ∑ m ∈ Finset.Ico 1 z, 1 / ↑m ≤
    HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p) (HilbertDB.BrunTitchmarsh.levelFamily Q z)
```

- `HilbertDB.BrunTitchmarsh.log_le_sum_Ico_inv` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) : Real.log ↑z ≤ ∑ m ∈ Finset.Ico 1 z, 1 / ↑m
```

- `HilbertDB.BrunTitchmarsh.log_le_selbergG` · line 770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (z : ℕ) (hz : 1 ≤ z)
  (hQz : ∀ (p : ℕ), Nat.Prime p → p < z → p ∈ Q) :
  Real.log ↑z ≤ HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p) (HilbertDB.BrunTitchmarsh.levelFamily Q z)
```

- `HilbertDB.BrunTitchmarsh.selbergG_le_prod_mul` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
  HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
      (HilbertDB.BrunTitchmarsh.levelFamily (Finset.filter Nat.Prime (Finset.range z)) z) ≤
    (∏ p ∈ q.primeFactors, (1 + HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p)) *
      HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
        (HilbertDB.BrunTitchmarsh.levelFamily ({p ∈ Finset.range z | Nat.Prime p ∧ ¬p ∣ q}) z)
```

- `HilbertDB.BrunTitchmarsh.prod_one_add_hFun_mul_totient` · line 826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
  (∏ p ∈ q.primeFactors, (1 + HilbertDB.BrunTitchmarsh.hFun (fun p => 1 / ↑p) p)) * (↑q.totient / ↑q) = 1
```

- `HilbertDB.BrunTitchmarsh.totient_mul_log_le_selbergG` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HilbertDB.BrunTitchmarsh.totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
  ↑q.totient / ↑q * Real.log ↑z ≤
    HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
      (HilbertDB.BrunTitchmarsh.levelFamily ({p ∈ Finset.range z | Nat.Prime p ∧ ¬p ∣ q}) z)
```

- `BTSharp.selberg_residue_level_one` · line 872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BTSharp.selberg_residue_level_one (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
  (hQc : (↑Q).Pairwise Nat.Coprime) (C : ℕ → ℕ → Prop) (hper : ∀ (p n : ℕ), C p n ↔ C p (n % p))
  (hω : ∀ p ∈ Q, HilbertDB.BrunTitchmarsh.omega C p = 1) :
  ↑{n ∈ Finset.range N | ∀ p ∈ Q, ¬C p n}.card ≤
    ↑N /
        HilbertDB.BrunTitchmarsh.selbergG (fun p => ↑(HilbertDB.BrunTitchmarsh.omega C p) / ↑p)
          (HilbertDB.BrunTitchmarsh.levelFamily Q z) +
      ↑z ^ 2
```

- `BTSharp.sifted_count_sharp` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BTSharp.sifted_count_sharp (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
  ↑{j ∈ Finset.range N | Nat.Prime (r + q * j) ∧ z ≤ r + q * j}.card ≤
    ↑N /
        HilbertDB.BrunTitchmarsh.selbergG (fun p => 1 / ↑p)
          (HilbertDB.BrunTitchmarsh.levelFamily ({p ∈ Finset.range z | Nat.Prime p ∧ ¬p ∣ q}) z) +
      ↑z ^ 2
```

### [`Sift.lean`](lean/unverified/Sift.lean)

**unverified (not standalone, imports `Band.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Band'

- `test_crosses` · line 7 · unverified · axioms unavailable

```lean
theorem test_crosses {a S p i : ℕ} (hp : 0 < p) (hi : i < S) :
    (crosses a S p).testBit i = true ↔ p ∣ a+i
```

- `test_survivors` · line 26 · unverified · axioms unavailable

```lean
theorem test_survivors {l : List ℕ} {a S i : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hi : i < S) :
    (survivors l a S).testBit i = true ↔ avoided l (a+i)
```

### [`Simple.lean`](lean/unverified/Simple.lean)

**unverified (not standalone, imports `Oct18end.lean`, `Sieve.lean`, `Theta.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Oct18end'

- `integral_cap` · line 10 · unverified · axioms unavailable

```lean
lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c
```

- `count_short` · line 24 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 87 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

- `lane_zero` · line 119 · unverified · axioms unavailable

```lean
lemma lane_zero (b z : ℕ) : lane b z 0 = z % b
```

- `lane_succ` · line 120 · unverified · axioms unavailable

```lean
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j
```

- `lane_add` · line 123 · unverified · axioms unavailable

```lean
lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n
```

- `lane_mul` · line 140 · unverified · axioms unavailable

```lean
lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1)
```

- `wt_append` · line 151 · unverified · axioms unavailable

```lean
lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n
```

- `wt_block` · line 154 · unverified · axioms unavailable

```lean
lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i
```

- `rounded` · line 170 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `pcAP_bound` · line 186 · unverified · axioms unavailable

```lean
theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2
```

- `sieve_level` · line 207 · unverified · axioms unavailable

```lean
lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 881) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100
```

- `progression_estimate` · line 229 · unverified · axioms unavailable

```lean
lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 881)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N
```

- `sum_rect` · line 249 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 255 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 262 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 297 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 881) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 304 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

- `total_step` · line 323 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 326 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 338 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

- `small_seed` · line 386 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 881) : seed i ≤ 310000
```

- `lane_pack` · line 388 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 882)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 403 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 408 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 881) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 420 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 881) (i : ℕ) (hi : i ≤ 881) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 468 · unverified · axioms unavailable

```lean
lemma tested : (List.range 647).all (fun i => test (i+235)) = true
```

- `computed` · line 470 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 881) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 10000 * trinum d (d-13) ≤ 52*d*3^d
```

- `extra_exact` · line 485 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 506 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 522 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 528 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.0052*w*(3:ℝ)^w
```

- `rows` · line 540 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 881) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 564 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 881) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0157*(3:ℝ)^k*M
```

- `bulk_short` · line 586 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

- `low_octaves` · line 606 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `ratio_short` · line 617 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 651 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 676 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

### [`Smoothed.lean`](lean/unverified/Smoothed.lean)

**unverified (not standalone, imports `Base.lean`, `Coeff.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Base'

- `excess_sum` · line 6 · unverified · axioms unavailable

```lean
lemma excess_sum {m w c : ℕ} (hw : w ≤ 1800) (hw' : 750 ≤ w)
    (hc : w ≤ c) (hm : m ≤ 3^(w-750)) :
    ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * mass m
```

- `rounded` · line 20 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `recombine` · line 30 · unverified · axioms unavailable

```lean
lemma recombine (w k m c : ℕ) (hk : k ≤ w) :
    23/100 * (169/49 : ℚ)^k / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-k)) =
    23/100 * (3^k*m : ℚ) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c)
```

- `smooth_prefix` · line 38 · unverified · axioms unavailable

```lean
lemma smooth_prefix {w n c : ℕ} (hw : 750 ≤ w) (hu : w ≤ 1800)
    (hc : w ≤ c) (hn : n ≤ 3^w) :
    ((∑ i ∈ range n, extraDigit c i : ℕ) : ℚ) ≤
      23/100 * ((n:ℚ)+3^750) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c)
```

- `primes_excess` · line 54 · unverified · axioms unavailable

```lean
theorem primes_excess (n c : ℕ) (hc : 10 ≤ c) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card*c +
    ∑ i ∈ range n, extraDigit c i
```

### [`Speed.lean`](lean/unverified/Speed.lean)

**unverified (not standalone, imports `Sift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Sift'

No named theorems or lemmas found.

### [`Split.lean`](lean/unverified/Split.lean)

**unverified (not standalone, imports `Base.lean`, `Progression.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Base'

- `sum_rect` · line 8 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 14 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 21 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 56 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 500) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 63 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 500)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

### [`Tail.lean`](lean/unverified/Tail.lean)

**unverified (not standalone, imports `Prefix.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Prefix'

- `excess` · line 5 · unverified · axioms unavailable

```lean
lemma excess (k : ℕ) : (k : ℚ) ≤ 3 * (8/7 : ℚ)^k
```

- `linear_major` · line 16 · unverified · axioms unavailable

```lean
lemma linear_major (s c : ℕ) :
    (s : ℚ) ≤ c + 3 / (8/7 : ℚ)^c * (8/7 : ℚ)^s
```

- `decay` · line 25 · unverified · axioms unavailable

```lean
lemma decay {w : ℕ} (hw : 1066 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 11/1000
```

### [`TargetRed.lean`](lean/unverified/TargetRed.lean)

**unverified — fails · excluded sibling `TargetDefs.lean`.**

First error

> unknown module prefix 'TargetDefs'

- `digit_append` · line 17 · unverified · axioms unavailable

```lean
theorem digit_append (number digit : ℕ) (small : digit < 3) :
    (Nat.digits 3 (digit+3*number)).sum = digit+(Nat.digits 3 number).sum
```

- `triples` · line 23 · unverified · axioms unavailable

```lean
private theorem triples (weight : ℕ → ℚ) (count : ℕ) :
    ∑ index ∈ range (3*count), weight index =
    ∑ index ∈ range count, (weight (0+3*index)+weight (1+3*index)+weight (2+3*index))
```

- `digit_moment` · line 33 · unverified · axioms unavailable

```lean
theorem digit_moment (rate : ℚ) (width : ℕ) :
    ∑ number ∈ range (3^width), rate^(Nat.digits 3 number).sum = (1+rate+rate^2)^width
```

- `bernoulli` · line 46 · unverified · axioms unavailable

```lean
private theorem bernoulli (extra : ℕ) : 1+(extra : ℚ)/7 ≤ (8/7 : ℚ)^extra
```

- `linear_bound` · line 53 · unverified · axioms unavailable

```lean
private theorem linear_bound (value cutoff : ℕ) :
    (value : ℚ) ≤ cutoff + (7/(8/7 : ℚ)^cutoff)*(8/7 : ℚ)^value
```

- `exponential_tail` · line 62 · unverified · axioms unavailable

```lean
private theorem exponential_tail {width : ℕ} (wide : 1760 ≤ width) :
    (169/168 : ℚ)^width/(8/7 : ℚ)^(width/11) < 1/8085
```

- `weighted_upper` · line 80 · unverified · axioms unavailable

```lean
theorem weighted_upper {number width : ℕ} (upper : number ≤ 3^width) :
    (digitSumPrimesBelow number : ℚ) ≤ ((range number).filter Nat.Prime).card*(width+width/11 : ℕ) +
    (7/(8/7 : ℚ)^(width+width/11))*(1+8/7+(8/7)^2)^width
```

- `digit_sum_lt_of_count` · line 93 · unverified · axioms unavailable

```lean
theorem digit_sum_lt_of_count {number width : ℕ} (wide : 1760 ≤ width)
    (lower : 3^(width-1) ≤ number) (upper : number ≤ 3^width)
    (count : 35*width*((range number).filter Nat.Prime).card ≤ 32*number) : digitSumPrimesBelow number < number
```

- `digit_sum_lt_large` · line 114 · unverified · axioms unavailable

```lean
theorem digit_sum_lt_large (primeEstimate : H3) {number : ℕ} (huge : 3^1760 ≤ number) :
    digitSumPrimesBelow number < number
```

- `increasing` · line 138 · unverified · axioms unavailable

```lean
private theorem increasing : Monotone digitSumPrimesBelow
```

- `digit_sum_lt_middle` · line 143 · unverified · axioms unavailable

```lean
theorem digit_sum_lt_middle (blocks : H2) {number : ℕ} (above : 2^24 ≤ number) (below : number < 3^1760) :
    digitSumPrimesBelow number < number
```

- `main` · line 170 · unverified · axioms unavailable

```lean
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240886.main
```

### [`TestTable.lean`](lean/unverified/TestTable.lean)

**unverified (not standalone, imports `Pack.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Pack'

- `valid_record` · line 13 · unverified · axioms unavailable

```lean
lemma valid_record : (List.range 1801).all check_record = true
```

### [`Theta.lean`](lean/Theta.lean)

**verified.**

- `WheelTableA590.rankIndex_eq` · line 16 · verified · axioms none

```lean
WheelTableA590.rankIndex_eq (j : ℕ) (f : ℕ → ℕ) : WheelTableA590.rankIndex j f = f j
```

- `WheelTableA590.indexNat_eq` · line 31 · verified · axioms none

```lean
WheelTableA590.indexNat_eq (n : ℕ) : WheelTableA590.indexNat n = WheelTableA590.index n
```

- `A165660FinCert.batchJoin` · line 216 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.batchJoin {f : ℕ → Bool} {a m b : ℕ} (left : A165660FinCert.Batch f a m)
  (right : A165660FinCert.Batch f m b) : A165660FinCert.Batch f a b
```

- `A165660FinCert.findRange` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.findRange (e : ℕ → ℕ) (n j : ℕ) (lo : e 0 ≤ j) (hi : j < e n) : ∃ i < n, e i ≤ j ∧ j < e (i + 1)
```

- `A165660FinCert.coveredByRanges` · line 233 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.coveredByRanges {f : ℕ → Bool} {e : ℕ → ℕ} {n limit : ℕ} (start : e 0 = 0) (stop : e n = limit)
  (checks : A165660FinCert.Batch (A165660FinCert.checkRange f e) 0 n) (j : ℕ) : j < limit → f j = true
```

- `A165660FinCert.pairGroupChecked` · line 251 · verified · axioms `propext`

```lean
A165660FinCert.pairGroupChecked (i : ℕ) (hi : i < 57) : A165660FinCert.pairGroupCheck i = true
```

- `A165660FinCert.bigChain` · line 257 · verified · axioms `propext`

```lean
A165660FinCert.bigChain : List.IsChain (fun x1 x2 => x1 < x2) A165660FinCert.bigPrimes
```

- `A165660FinCert.bigLength` · line 261 · verified · axioms `propext`

```lean
A165660FinCert.bigLength : A165660FinCert.bigPrimes.length = 2246
```

- `A165660FinCert.oracleBatch0` · line 272 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch0 : A165660FinCert.Batch A165660FinCert.oracleCheck 0 24
```

- `A165660FinCert.oracleBatch24` · line 279 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch24 : A165660FinCert.Batch A165660FinCert.oracleCheck 24 48
```

- `A165660FinCert.oracleBatch48` · line 286 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch48 : A165660FinCert.Batch A165660FinCert.oracleCheck 48 72
```

- `A165660FinCert.oracleBatch72` · line 293 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch72 : A165660FinCert.Batch A165660FinCert.oracleCheck 72 96
```

- `A165660FinCert.oracleBatch96` · line 300 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch96 : A165660FinCert.Batch A165660FinCert.oracleCheck 96 120
```

- `A165660FinCert.oracleBatch120` · line 307 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch120 : A165660FinCert.Batch A165660FinCert.oracleCheck 120 144
```

- `A165660FinCert.oracleBatch144` · line 314 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch144 : A165660FinCert.Batch A165660FinCert.oracleCheck 144 168
```

- `A165660FinCert.oracleBatch168` · line 321 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch168 : A165660FinCert.Batch A165660FinCert.oracleCheck 168 192
```

- `A165660FinCert.oracleBatch192` · line 328 · verified · axioms `propext`

```lean
A165660FinCert.oracleBatch192 : A165660FinCert.Batch A165660FinCert.oracleCheck 192 195
```

- `A165660FinCert.oracleClosed` · line 333 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.oracleClosed (j : ℕ) : j < 198704 → SmallOracleRaw.test j = true
```

- `A165660FinCert.siftBatch0` · line 354 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch0 : A165660FinCert.Batch A165660FinCert.siftCheck 0 24
```

- `A165660FinCert.siftBatch24` · line 361 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch24 : A165660FinCert.Batch A165660FinCert.siftCheck 24 48
```

- `A165660FinCert.siftBatch48` · line 368 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch48 : A165660FinCert.Batch A165660FinCert.siftCheck 48 72
```

- `A165660FinCert.siftBatch72` · line 375 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch72 : A165660FinCert.Batch A165660FinCert.siftCheck 72 96
```

- `A165660FinCert.siftBatch96` · line 382 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch96 : A165660FinCert.Batch A165660FinCert.siftCheck 96 120
```

- `A165660FinCert.siftBatch120` · line 389 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch120 : A165660FinCert.Batch A165660FinCert.siftCheck 120 144
```

- `A165660FinCert.siftBatch144` · line 396 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch144 : A165660FinCert.Batch A165660FinCert.siftCheck 144 168
```

- `A165660FinCert.siftBatch168` · line 403 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch168 : A165660FinCert.Batch A165660FinCert.siftCheck 168 192
```

- `A165660FinCert.siftBatch192` · line 410 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch192 : A165660FinCert.Batch A165660FinCert.siftCheck 192 216
```

- `A165660FinCert.siftBatch216` · line 417 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch216 : A165660FinCert.Batch A165660FinCert.siftCheck 216 240
```

- `A165660FinCert.siftBatch240` · line 424 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch240 : A165660FinCert.Batch A165660FinCert.siftCheck 240 264
```

- `A165660FinCert.siftBatch264` · line 431 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch264 : A165660FinCert.Batch A165660FinCert.siftCheck 264 288
```

- `A165660FinCert.siftBatch288` · line 438 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch288 : A165660FinCert.Batch A165660FinCert.siftCheck 288 312
```

- `A165660FinCert.siftBatch312` · line 445 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch312 : A165660FinCert.Batch A165660FinCert.siftCheck 312 336
```

- `A165660FinCert.siftBatch336` · line 452 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch336 : A165660FinCert.Batch A165660FinCert.siftCheck 336 360
```

- `A165660FinCert.siftBatch360` · line 459 · verified · axioms `propext`

```lean
A165660FinCert.siftBatch360 : A165660FinCert.Batch A165660FinCert.siftCheck 360 380
```

- `A165660FinCert.siftClosed` · line 464 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.siftClosed (j : ℕ) : j < 3949 → A165660FinCert.sieveOK j = true
```

- `A165660FinCert.pairBatch0` · line 492 · verified · axioms `propext`

```lean
A165660FinCert.pairBatch0 : A165660FinCert.Batch A165660FinCert.pairCheck 0 24
```

- `A165660FinCert.pairBatch24` · line 499 · verified · axioms `propext`

```lean
A165660FinCert.pairBatch24 : A165660FinCert.Batch A165660FinCert.pairCheck 24 48
```

- `A165660FinCert.pairBatch48` · line 506 · verified · axioms `propext`

```lean
A165660FinCert.pairBatch48 : A165660FinCert.Batch A165660FinCert.pairCheck 48 72
```

- `A165660FinCert.pairBatch72` · line 513 · verified · axioms `propext`

```lean
A165660FinCert.pairBatch72 : A165660FinCert.Batch A165660FinCert.pairCheck 72 96
```

- `A165660FinCert.pairBatch96` · line 520 · verified · axioms `propext`

```lean
A165660FinCert.pairBatch96 : A165660FinCert.Batch A165660FinCert.pairCheck 96 120
```

- `A165660FinCert.pairBatch120` · line 527 · verified · axioms `propext`

```lean
A165660FinCert.pairBatch120 : A165660FinCert.Batch A165660FinCert.pairCheck 120 121
```

- `A165660FinCert.pairClosed` · line 532 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.pairClosed (j : ℕ) : j < 3950 → A165660FinCert.piFastOK j = true
```

- `A165660FinCert.weightBatch0` · line 550 · verified · axioms `propext`

```lean
A165660FinCert.weightBatch0 : A165660FinCert.Batch A165660FinCert.weightCheck 0 16
```

- `A165660FinCert.weightClosed` · line 555 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.weightClosed (j : ℕ) : j < 124 → A165660FinCert.weightOK j = true
```

- `FTStrike.pulses_succ` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.pulses_succ {step : ℕ} (hs : 0 < step) (len : ℕ) :
  FTStrike.pulses step (len + 1) = FTStrike.pulses step len <<< step ||| 1
```

- `FTStrike.pulses_bit` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.pulses_bit {step : ℕ} (hs : 0 < step) (len i : ℕ) :
  (FTStrike.pulses step len).testBit i = true ↔ ∃ j < len, i = step * j
```

- `FTStrike.phase_bounds` · line 599 · verified · axioms `Quot.sound`, `propext`

```lean
FTStrike.phase_bounds {p : ℕ} (hp : 0 < p) (lo : ℕ) : FTStrike.phase lo p < p ∧ p ∣ lo + FTStrike.phase lo p
```

- `FTStrike.divides_phase` · line 609 · verified · axioms `Quot.sound`, `propext`

```lean
FTStrike.divides_phase {p : ℕ} (hp : 0 < p) (lo i : ℕ) : p ∣ lo + i ↔ ∃ j, i = FTStrike.phase lo p + p * j
```

- `FTStrike.progression_bit` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.progression_bit {width p : ℕ} (hw : 0 < width) (hp : 0 < p) (lo len i : ℕ) (hi : i < len) :
  (FTStrike.progressionMask width lo len p).testBit (width * i) = true ↔ p ∣ lo + i
```

- `FTStrike.pulses_lt` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.pulses_lt (step len : ℕ) : FTStrike.pulses step len < 2 ^ (step * len)
```

- `FTStrike.laneSum_lt` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.laneSum_lt {w len : ℕ} {f : ℕ → ℕ} (hf : ∀ i < len, f i < 2 ^ w) : FTStrike.laneSum w len f < 2 ^ (w * len)
```

- `FTStrike.laneSum_testBit` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.laneSum_testBit {w len : ℕ} {f : ℕ → ℕ} (hw : 0 < w) (hf : ∀ i < len, f i < 2 ^ w) (k : ℕ) :
  (FTStrike.laneSum w len f).testBit k = if k / w < len then (f (k / w)).testBit (k % w) else false
```

- `FTStrike.laneMask_testBit` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.laneMask_testBit {w len : ℕ} (hw : 0 < w) (k : ℕ) :
  ((2 ^ w - 1) * FTStrike.pulses (2 * w) len).testBit k = decide (k / (2 * w) < len ∧ k % (2 * w) < w)
```

- `FTStrike.swarStep` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.swarStep {w len : ℕ} (hw : 0 < w) {f : ℕ → ℕ} (hf : ∀ i < 2 * len, f i < 2 ^ w) :
  have x := FTStrike.laneSum w (2 * len) f;
  have m := (2 ^ w - 1) * FTStrike.pulses (2 * w) len;
  (x &&& m) + (x >>> w &&& m) = FTStrike.laneSum (2 * w) len fun j => f (2 * j) + f (2 * j + 1)
```

- `FTStrike.laneSum_mod_eq` · line 788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.laneSum_mod_eq (len : ℕ) (f : ℕ → ℕ) : FTStrike.laneSum 16 len f ≡ ∑ i ∈ Finset.range len, f i [MOD 65535]
```

- `FTStrike.laneSum_mod` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.laneSum_mod {len : ℕ} {f : ℕ → ℕ} (hsum : ∑ i ∈ Finset.range len, f i < 65535) :
  FTStrike.laneSum 16 len f % 65535 = ∑ i ∈ Finset.range len, f i
```

- `FTStrike.eq_laneSum_one` · line 807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.eq_laneSum_one {len word : ℕ} (hword : word < 2 ^ len) :
  word = FTStrike.laneSum 1 len fun i => (word.testBit i).toNat
```

- `FTStrike.swarPop_eq` · line 831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FTStrike.swarPop_eq {m w : ℕ} (hm : 16 * m < 65535) (hw : w < 2 ^ (16 * m)) :
  FTStrike.swarPop m w = ∑ i ∈ Finset.range (16 * m), (w.testBit i).toNat
```

- `A165660FinCert.psPos` · line 900 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.psPos {p : ℕ} (hp : p ∈ A165660FinCert.primes) : 0 < p
```

- `A165660FinCert.bitHits` · line 907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.bitHits {p : ℕ} (hp : 0 < p) (b i : ℕ) (hi : i < A165660FinCert.width) :
  (A165660FinCert.pattern p <<< A165660FinCert.phase b p).testBit i = true ↔ p ∣ b + i
```

- `A165660FinCert.bitsFold` · line 912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.bitsFold (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p) (b i acc : ℕ) (hi : i < A165660FinCert.width) :
  (List.foldl (fun v p => v ||| A165660FinCert.pattern p <<< A165660FinCert.phase b p) acc ps).testBit i = true ↔
    acc.testBit i = true ∨ ∃ p ∈ ps, p ∣ b + i
```

- `A165660FinCert.sieveBit` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.sieveBit (b i : ℕ) (hi : i < A165660FinCert.width) :
  (A165660FinCert.sieve b).testBit i = A165660FinCert.survives (b + i)
```

- `A165660FinCert.sieveSmall` · line 931 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.sieveSmall (b : ℕ) : A165660FinCert.sieve b < 2 ^ A165660FinCert.width
```

- `A165660FinCert.popCorrect` · line 940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.popCorrect {w : ℕ} (hw : w < 2 ^ A165660FinCert.width) :
  A165660FinCert.pop w = ∑ i ∈ Finset.range A165660FinCert.width, (w.testBit i).toNat
```

- `A165660FinCert.fullCount` · line 959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.fullCount (b : ℕ) :
  A165660FinCert.pop (A165660FinCert.sieve b) = A165660FinCert.countLen b A165660FinCert.width
```

- `A165660FinCert.partCount` · line 963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.partCount (b n : ℕ) (hn : n ≤ A165660FinCert.width) :
  A165660FinCert.pop (A165660FinCert.sieve b % 2 ^ n) = A165660FinCert.countLen b n
```

- `A165660FinCert.countSplit` · line 974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.countSplit (b u v : ℕ) :
  A165660FinCert.countLen b (u + v) = A165660FinCert.countLen b u + A165660FinCert.countLen (b + u) v
```

- `A165660FinCert.fullBlocks` · line 981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.fullBlocks (b k : ℕ) :
  (List.map (fun j => A165660FinCert.pop (A165660FinCert.sieve (b + j * A165660FinCert.width))) (List.range k)).sum =
    A165660FinCert.countLen b (k * A165660FinCert.width)
```

- `A165660FinCert.segment_sound` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.segment_sound (b n : ℕ) : A165660FinCert.segment b n = A165660FinCert.countLen b n
```

- `A165660Meissel.meissel` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Meissel.meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y + 1) ^ 3) (sq : x < (z + 1) ^ 2) :
  {n ∈ Finset.Icc 1 x | ∀ p ∈ y.primesLE, ¬p ∣ n}.card + y.primesLE.card =
    1 + x.primesLE.card + ∑ p ∈ z.primesLE with y < p, {x ∈ (x / p).primesLE | p ≤ x}.card
```

- `A165660Meissel.prime_row` · line 1124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Meissel.prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
  {x ∈ t.primesLE | p ≤ x}.card = t.primeCounting - (p - 1).primeCounting
```

- `A165660Meissel.row_all` · line 1141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Meissel.row_all {p n : ℕ} (hp : 0 < p) : {x ∈ n.primesLE | p ≤ x}.card = n.primeCounting - (p - 1).primeCounting
```

- `A165660Meissel.primeCount_of_rough` · line 1152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Meissel.primeCount_of_rough (tab : ℕ → ℕ) (htab : ∀ n ≤ 745089, tab n = n.primeCounting) {x : ℕ} (hx : 800 ≤ x)
  (hh : x ≤ 450232320) {big : List ℕ} (hn : big.Nodup) (he : big.toFinset = {x ∈ Nat.primesLE 21220 | 800 < x}) :
  x.primeCounting = A165660Meissel.rough x + tab 800 - 1 - (List.map (A165660Meissel.pairTerm tab x) big).sum
```

- `A165660FinCert.isRough` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.isRough (hps : A165660FinCert.FactorListOk) (n : ℕ) :
  A165660FinCert.survives n = true ↔ ∀ p ∈ Nat.primesLE 800, ¬p ∣ n
```

- `A165660FinCert.rough_range` · line 1187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.rough_range (hps : A165660FinCert.FactorListOk) (n : ℕ) :
  A165660Meissel.rough n = A165660FinCert.countLen 1 n
```

- `A165660FinCert.rough_delta` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.rough_delta (hps : A165660FinCert.FactorListOk) {a b : ℕ} (ab : a ≤ b) :
  A165660Meissel.rough b = A165660Meissel.rough a + A165660FinCert.segment (a + 1) (b - a)
```

- `A165660FinCert.rough_correct` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.rough_correct (hps : A165660FinCert.FactorListOk)
  (edges : ∀ j < A165660FinCert.last, A165660FinCert.edge j ≤ A165660FinCert.edge (j + 1))
  (cells : ∀ j < A165660FinCert.last, A165660FinCert.sieveOK j = true) (j : ℕ) :
  j ≤ A165660FinCert.last → A165660FinCert.phi j = A165660Meissel.rough (A165660FinCert.edge j)
```

- `HonestPi.shift_index` · line 1245 · verified · axioms `Quot.sound`, `propext`

```lean
HonestPi.shift_index (q r : ℕ) : WheelTableA590.index (30 * q + r) = 8 * q + WheelTableA590.index r
```

- `HonestPi.shift_number` · line 1250 · verified · axioms `Quot.sound`, `propext`

```lean
HonestPi.shift_number (q j : ℕ) : SmallOracleRaw.number (8 * q + j) = 30 * q + SmallOracleRaw.number j
```

- `HonestPi.wheel_step` · line 1255 · verified · axioms `Quot.sound`, `propext`

```lean
HonestPi.wheel_step (n : ℕ) :
  WheelTableA590.index (n + 1) = WheelTableA590.index n ∧ (2 ∣ n + 1 ∨ 3 ∣ n + 1 ∨ 5 ∣ n + 1) ∨
    WheelTableA590.index (n + 1) = WheelTableA590.index n + 1 ∧ SmallOracleRaw.number (WheelTableA590.index n) = n + 1
```

- `HonestPi.skips_composite` · line 1282 · verified · axioms `Quot.sound`, `propext`

```lean
HonestPi.skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬Nat.Prime n
```

- `HonestPi.index_bound` · line 1287 · verified · axioms `Quot.sound`, `propext`

```lean
HonestPi.index_bound {n b : ℕ} (h : n ≤ b) : WheelTableA590.index n < 8 * (b / 30 + 2)
```

- `HonestPi.light_ok` · line 1304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HonestPi.light_ok {n : ℕ} (hn : n ≤ 863) : HonestPi.light n = true ↔ Nat.Prime n
```

- `HonestPi.joinSmall` · line 1330 · verified · axioms `propext`

```lean
HonestPi.joinSmall {lo a b : ℕ} (h : HonestPi.smallValid lo a) (k : HonestPi.smallValid (lo + a) b) :
  HonestPi.smallValid lo (a + b)
```

- `HonestPi.sp0` · line 1336 · verified · axioms none

```lean
HonestPi.sp0 : HonestPi.smallValid 0 54
```

- `HonestPi.sp54` · line 1338 · verified · axioms none

```lean
HonestPi.sp54 : HonestPi.smallValid 54 54
```

- `HonestPi.sp108` · line 1340 · verified · axioms none

```lean
HonestPi.sp108 : HonestPi.smallValid 108 54
```

- `HonestPi.sp162` · line 1342 · verified · axioms none

```lean
HonestPi.sp162 : HonestPi.smallValid 162 54
```

- `HonestPi.sp216` · line 1344 · verified · axioms none

```lean
HonestPi.sp216 : HonestPi.smallValid 216 54
```

- `HonestPi.sp270` · line 1346 · verified · axioms none

```lean
HonestPi.sp270 : HonestPi.smallValid 270 54
```

- `HonestPi.sp324` · line 1348 · verified · axioms none

```lean
HonestPi.sp324 : HonestPi.smallValid 324 54
```

- `HonestPi.sp378` · line 1350 · verified · axioms none

```lean
HonestPi.sp378 : HonestPi.smallValid 378 54
```

- `HonestPi.sp432` · line 1352 · verified · axioms none

```lean
HonestPi.sp432 : HonestPi.smallValid 432 54
```

- `HonestPi.sp486` · line 1354 · verified · axioms none

```lean
HonestPi.sp486 : HonestPi.smallValid 486 54
```

- `HonestPi.sp540` · line 1356 · verified · axioms none

```lean
HonestPi.sp540 : HonestPi.smallValid 540 54
```

- `HonestPi.sp594` · line 1358 · verified · axioms none

```lean
HonestPi.sp594 : HonestPi.smallValid 594 54
```

- `HonestPi.sp648` · line 1360 · verified · axioms none

```lean
HonestPi.sp648 : HonestPi.smallValid 648 54
```

- `HonestPi.sp702` · line 1362 · verified · axioms none

```lean
HonestPi.sp702 : HonestPi.smallValid 702 54
```

- `HonestPi.sp756` · line 1364 · verified · axioms none

```lean
HonestPi.sp756 : HonestPi.smallValid 756 54
```

- `HonestPi.sp810` · line 1366 · verified · axioms none

```lean
HonestPi.sp810 : HonestPi.smallValid 810 54
```

- `HonestPi.smallPrimeDvd` · line 1368 · verified · axioms `Quot.sound`, `propext`

```lean
HonestPi.smallPrimeDvd (p : ℕ) (bound : p ≤ 863) (hp : Nat.Prime p) : p ∣ HonestPi.radical
```

- `HonestPi.quick_ok` · line 1377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HonestPi.quick_ok {n : ℕ} (hn : n ≤ 745089) : HonestPi.quick n = true ↔ Nat.Prime n
```

- `HonestPi.rawQuickAgree` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HonestPi.rawQuickAgree {n : ℕ} : SmallOracleRaw.quick n = HonestPi.quick n
```

- `HonestPi.rawStepAgree` · line 1416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HonestPi.rawStepAgree (j : ℕ) : SmallOracleRaw.test j = HonestPi.step j
```

- `HonestPi.allrowsFrom` · line 1420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HonestPi.allrowsFrom (rawOK : ∀ (j : ℕ), 0 ≤ j → j < 198704 → SmallOracleRaw.test j = true) : HonestPi.covered 0 198704
```

- `HonestPi.fast_correct_of` · line 1424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HonestPi.fast_correct_of (allrows : HonestPi.covered 0 198704) (n : ℕ) (bound : n ≤ 745089) :
  HonestPi.fast n = n.primeCounting
```

- `sameWheelCount` · line 1449 · verified · axioms `propext`

```lean
sameWheelCount (n : ℕ) : WheelTableA590.fast n = HonestPi.fast n
```

- `A165660FinCert.smallPi_of` · line 1457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.smallPi_of (rawOK : ∀ (j : ℕ), 0 ≤ j → j < 198704 → SmallOracleRaw.test j = true) (n : ℕ)
  (h : n ≤ 745089) : WheelTableA590.fast n = n.primeCounting
```

- `A165660FinCert.purePrimeList` · line 1465 · verified · axioms none

```lean
A165660FinCert.purePrimeList : List.filter SmallOracleRaw.quick (List.range 801) = A165660FinCert.primes
```

- `A165660FinCert.factorsOK` · line 1469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.factorsOK : A165660FinCert.FactorListOk
```

- `A165660FinCert.PairLogic.groupedAux` · line 1484 · verified · axioms `propext`

```lean
A165660FinCert.PairLogic.groupedAux {x f r : ℕ} {ps : List ℕ} (ok : A165660FinCert.tags f r ps = true) :
  FastGroupBench.sumOne x ps r = (List.map (A165660Meissel.pairTerm WheelTableA590.fast x) ps).sum
```

- `A165660FinCert.PairLogic.groupSmall` · line 1493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.PairLogic.groupSmall (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = n.primeCounting) {x f r : ℕ}
  {ps : List ℕ} (ok : A165660FinCert.tags f r ps = true) (sx : x < f * f) :
  (List.map (A165660Meissel.pairTerm WheelTableA590.fast x) ps).sum = 0
```

- `A165660FinCert.PairLogic.groupCorrect` · line 1506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.PairLogic.groupCorrect (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = n.primeCounting) (x f r : ℕ)
  (ps : List ℕ) (ok : A165660FinCert.tags f r ps = true) :
  (if x < f * f then 0 else FastGroupBench.sumOne x ps r) =
    (List.map (A165660Meissel.pairTerm WheelTableA590.fast x) ps).sum
```

- `A165660FinCert.allPairTags` · line 1517 · verified · axioms `propext`

```lean
A165660FinCert.allPairTags {i : ℕ} (hi : i < 57) :
  A165660FinCert.tags ((A165660FinCert.primeGroup i).headD 0) (139 + 40 * i) (A165660FinCert.primeGroup i) = true
```

- `A165660FinCert.bigNodup` · line 1521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.bigNodup : A165660FinCert.bigPrimes.Nodup
```

- `A165660FinCert.bigSet` · line 1524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.bigSet (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = n.primeCounting) :
  A165660FinCert.bigPrimes.toFinset = {x ∈ Nat.primesLE 21220 | 800 < x}
```

- `A165660FinCert.sumGroups` · line 1554 · verified · axioms `propext`

```lean
A165660FinCert.sumGroups (f w : ℕ → ℕ) (g : ℕ → List ℕ) (groups : List ℕ)
  (check : ∀ i ∈ groups, f i = (List.map w (g i)).sum) :
  (List.map f groups).sum = (List.map w (List.flatMap g groups)).sum
```

- `A165660FinCert.pairSum` · line 1563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.pairSum (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = n.primeCounting) (x : ℕ) :
  FastGroupBench.allS x = (List.map (A165660Meissel.pairTerm WheelTableA590.fast x) A165660FinCert.bigPrimes).sum
```

- `A165660FinCert.rawEdge_step` · line 1576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.rawEdge_step (k : ℕ) :
  1 ≤ A165660FinCert.rawEdge k ∧ A165660FinCert.rawEdge k ≤ A165660FinCert.rawEdge (k + 1)
```

- `A165660FinCert.knotStepAt` · line 1605 · verified · axioms `propext`

```lean
A165660FinCert.knotStepAt (i : Fin A165660FinCert.last) :
  A165660FinCert.knotIndex ↑i ≤ A165660FinCert.knotIndex (↑i + 1)
```

- `A165660FinCert.knotStep` · line 1608 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.knotStep (i : ℕ) :
  A165660FinCert.knotIndex (min i A165660FinCert.last) ≤ A165660FinCert.knotIndex (min (i + 1) A165660FinCert.last)
```

- `A165660FinCert.edge_step` · line 1615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.edge_step (i : ℕ) : 1 ≤ A165660FinCert.edge i ∧ A165660FinCert.edge i ≤ A165660FinCert.edge (i + 1)
```

- `A165660FinCert.edge_ceiling` · line 1619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.edge_ceiling {k : ℕ} (h : k ≤ A165660FinCert.last) : A165660FinCert.edge k ≤ 450232320
```

- `ColtonPiAbel.log_seven_bounds_aux` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonPiAbel.log_seven_bounds_aux : 1.945910148 < Real.log 7 ∧ Real.log 7 < 1.945910150
```

- `ColtonPiAbel.two_mul_div_add_le_log_one_add` · line 1645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonPiAbel.two_mul_div_add_le_log_one_add {d : ℝ} (hd : 0 ≤ d) : 2 * d / (2 + d) ≤ Real.log (1 + d)
```

- `ColtonPiAbel.log_one_add_le_mul_div` · line 1679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonPiAbel.log_one_add_le_mul_div {d : ℝ} (hd : 0 ≤ d) : Real.log (1 + d) ≤ d * (2 + d) / (2 * (1 + d))
```

- `ColtonPiAbel.logAnchors_valid` · line 1739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonPiAbel.logAnchors_valid (x : ℕ × ℕ × ℕ × ℕ) :
  x ∈ ColtonPiAbel.logAnchors →
    0 < x.1 ∧
      0 < x.2.1 ∧
        ↑x.2.2.1 / ↑ColtonPiAbel.logScale ≤ Real.log (↑x.1 / ↑x.2.1) ∧
          Real.log (↑x.1 / ↑x.2.1) ≤ ↑x.2.2.2 / ↑ColtonPiAbel.logScale
```

- `ColtonPiAbel.pickAnchorAux_spec` · line 1853 · verified · axioms `propext`

```lean
ColtonPiAbel.pickAnchorAux_spec (a bp2 : ℕ) (cur : ℕ × ℕ × ℕ × ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
  (hcur_mem : cur ∈ ColtonPiAbel.logAnchors) (hcur_le : cur.1 * bp2 ≤ a * cur.2.1)
  (hL : ∀ x ∈ L, x ∈ ColtonPiAbel.logAnchors) :
  have res := ColtonPiAbel.pickAnchorAux a bp2 cur L;
  res ∈ ColtonPiAbel.logAnchors ∧ res.1 * bp2 ≤ a * res.2.1
```

- `ColtonPiAbel.logRatBounds_correct` · line 1889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonPiAbel.logRatBounds_correct {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
  ↑(ColtonPiAbel.logRatLo a b) / ↑ColtonPiAbel.logScale ≤ Real.log (↑a / ↑b) ∧
    Real.log (↑a / ↑b) ≤ ↑(ColtonPiAbel.logRatHi a b) / ↑ColtonPiAbel.logScale
```

- `A165660FinCert.intLogs` · line 1998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.intLogs {n : ℕ} (hn : 1 ≤ n) :
  ↑(A165660FinCert.logRatBounds n 1).1 ≤ ↑A165660FinCert.logScale * Real.log ↑n ∧
    ↑A165660FinCert.logScale * Real.log ↑n ≤ ↑(A165660FinCert.logRatBounds n 1).2
```

- `A165660FiniteTheta.theta_increment` · line 2011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FiniteTheta.theta_increment {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) :
  (↑b.primeCounting - ↑a.primeCounting) * Real.log ↑a ≤ Chebyshev.theta ↑b - Chebyshev.theta ↑a ∧
    Chebyshev.theta ↑b - Chebyshev.theta ↑a ≤ (↑b.primeCounting - ↑a.primeCounting) * Real.log ↑b
```

- `A165660FiniteTheta.mark_step` · line 2051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FiniteTheta.mark_step (scale : ℕ) {a b : A165660FiniteTheta.Mark} {L U : ℕ}
  (hs : A165660FiniteTheta.Mark.Sound scale a) (ha : 1 ≤ a.n) (hab : a.n ≤ b.n) (hc : b.count = b.n.primeCounting)
  (hL : ↑L ≤ ↑scale * Real.log ↑a.n) (hU : ↑scale * Real.log ↑b.n ≤ ↑U)
  (hl : b.lower ≤ a.lower + (b.count - a.count) * L) (hu : a.upper + (b.count - a.count) * U ≤ b.upper) :
  A165660FiniteTheta.Mark.Sound scale b
```

- `A165660FiniteTheta.theta_between` · line 2073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FiniteTheta.theta_between {scale : ℕ} (sc : 0 < scale) {a b : A165660FiniteTheta.Mark}
  (sa : A165660FiniteTheta.Mark.Sound scale a) (sb : A165660FiniteTheta.Mark.Sound scale b)
  (hl : 199 * scale * b.n ≤ 200 * a.lower) (hh : 200 * b.upper ≤ 201 * scale * a.n) {x : ℝ} (ha : ↑a.n ≤ x)
  (hb : x ≤ ↑b.n) : 199 / 200 * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 201 / 200 * x
```

- `A165660FinCert.scan_sound` · line 2098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.scan_sound
  (scores : ∀ {k : ℕ}, k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting)
  (logs :
    ∀ {n : ℕ},
      1 ≤ n →
        ↑(A165660FinCert.logRatBounds n 1).1 ≤ ↑A165660FinCert.logScale * Real.log ↑n ∧
          ↑A165660FinCert.logScale * Real.log ↑n ≤ ↑(A165660FinCert.logRatBounds n 1).2)
  (edges : ∀ k < A165660FinCert.last, 1 ≤ A165660FinCert.edge k ∧ A165660FinCert.edge k ≤ A165660FinCert.edge (k + 1))
  {j len l u v w : ℕ} (start : A165660FiniteTheta.Mark.Sound A165660FinCert.logScale (A165660FinCert.mark j l u))
  (hi : j + len ≤ A165660FinCert.last) (done : A165660FinCert.scan j len l u = (v, w, true)) :
  A165660FiniteTheta.Mark.Sound A165660FinCert.logScale (A165660FinCert.mark (j + len) v w) ∧
    ∀ (x : ℝ),
      ↑(A165660FinCert.edge j) < x →
        x ≤ ↑(A165660FinCert.edge (j + len)) →
          500000 ≤ x → 199 / 200 * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 201 / 200 * x
```

- `A165660FinCert.finite_theta_of_counts` · line 2153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.finite_theta_of_counts (weights : ∀ i < 124, A165660FinCert.weightOK i = true)
  (scores : ∀ {k : ℕ}, k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting)
  (logs :
    ∀ {n : ℕ},
      1 ≤ n →
        ↑(A165660FinCert.logRatBounds n 1).1 ≤ ↑A165660FinCert.logScale * Real.log ↑n ∧
          ↑A165660FinCert.logScale * Real.log ↑n ≤ ↑(A165660FinCert.logRatBounds n 1).2)
  (edges : ∀ k < A165660FinCert.last, 1 ≤ A165660FinCert.edge k ∧ A165660FinCert.edge k ≤ A165660FinCert.edge (k + 1))
  {x : ℝ} (hx : 500000 ≤ x) (hh : x ≤ 450000000) : 199 / 200 * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 201 / 200 * x
```

- `A165660FinCert.recoveredCount` · line 2197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.recoveredCount (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = n.primeCounting) {n : ℕ} (ha : 800 ≤ n)
  (hb : n ≤ 450232320) : n.primeCounting = A165660Meissel.rough n + 139 - 1 - FastGroupBench.allS n
```

- `A165660FinCert.undoPairSum` · line 2208 · verified · axioms `Quot.sound`, `propext`

```lean
A165660FinCert.undoPairSum {c pairs rough : ℕ} (h : c + 1 + pairs = rough + 139) : c = rough + 139 - 1 - pairs
```

- `A165660FinCert.grid_counts` · line 2211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.grid_counts (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = n.primeCounting)
  (sift : ∀ k < A165660FinCert.last, A165660FinCert.sieveOK k = true)
  (pairs : ∀ k ≤ A165660FinCert.last, A165660FinCert.piFastOK k = true) {k : ℕ} :
  k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting
```

- `A165660FinCert.smallPi` · line 2231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.smallPi (n : ℕ) (hn : n ≤ 745089) : WheelTableA590.fast n = n.primeCounting
```

- `A165660FinCert.certified_grid_counts` · line 2234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.certified_grid_counts {k : ℕ} (hk : k ≤ A165660FinCert.last) :
  A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting
```

- `A165660FinCert.finite_theta` · line 2238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660FinCert.finite_theta {x : ℝ} (hx : 500000 ≤ x) (hh : x ≤ 450000000) : |Chebyshev.theta x - x| ≤ x / 200
```

- `A165660ElementaryPsi.pack_add_length` · line 2262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.pack_add_length (b m n : ℕ) (f : ℕ → ℕ) :
  A165660ElementaryPsi.pack b (m + n) f =
    A165660ElementaryPsi.pack b m f + b ^ m * A165660ElementaryPsi.pack b n fun i => f (m + i)
```

- `A165660ElementaryPsi.floorPrefix_mul` · line 2270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.floorPrefix_mul {b d : ℕ} (hb : 1 ≤ b) (n : ℕ) :
  ((b - 1) * A165660ElementaryPsi.pack b n fun i => i / d) + b ^ d * ∑ j ∈ Finset.range (n / d), (b ^ d) ^ j =
    n / d * b ^ n
```

- `A165660ElementaryPsi.floorBlock_decompose` · line 2300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.floorBlock_decompose {b d : ℕ} (hb : 0 < b) (hd : 0 < d) (lo n : ℕ) :
  (A165660ElementaryPsi.pack b n fun i => (lo + i) / d) =
    lo / d * ∑ j ∈ Finset.range n, b ^ j + (A165660ElementaryPsi.pack b (lo % d + n) fun i => i / d) / b ^ (lo % d)
```

- `A165660ElementaryPsi.floorPrefix_correct` · line 2326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.floorPrefix_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (n : ℕ) :
  A165660ElementaryPsi.floorPrefix b d n = A165660ElementaryPsi.pack b n fun i => i / d
```

- `A165660ElementaryPsi.floorBlock_correct` · line 2337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.floorBlock_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
  A165660ElementaryPsi.floorBlock b d lo n = A165660ElementaryPsi.pack b n fun i => (lo + i) / d
```

- `A165660ElementaryPsi.floorBlock_mul` · line 2346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.floorBlock_mul {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
  ((b - 1) * A165660ElementaryPsi.pack b n fun i => (lo + i) / d) + lo / d + A165660ElementaryPsi.floorJumps b d lo n =
    (lo + n) / d * b ^ n
```

- `A165660ElementaryPsi.jumpWord_correct` · line 2390 · verified · axioms `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.jumpWord_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
  A165660ElementaryPsi.jumpWord w d lo n = A165660ElementaryPsi.floorJumps (2 ^ w) d lo n
```

- `A165660ElementaryPsi.signedPack_cons` · line 2409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.signedPack_cons (c : A165660ElementaryPsi.Kernel) (t : ℕ × ℤ) (b lo n : ℕ) :
  (A165660ElementaryPsi.signedPack b n fun i => A165660ElementaryPsi.value (t :: c) (lo + i)) =
    t.2 * ↑(A165660ElementaryPsi.pack b n fun i => (lo + i) / t.1) +
      A165660ElementaryPsi.signedPack b n fun i => A165660ElementaryPsi.value c (lo + i)
```

- `A165660ElementaryPsi.kernelBlock_mul` · line 2416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.kernelBlock_mul (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w)
  (lo n : ℕ) :
  ((2 ^ w - 1) * A165660ElementaryPsi.signedPack (2 ^ w) n fun i => A165660ElementaryPsi.value c (lo + i)) +
        A165660ElementaryPsi.value c lo +
      A165660ElementaryPsi.jumps c w lo n =
    A165660ElementaryPsi.value c (lo + n) * 2 ^ (w * n)
```

- `A165660ElementaryPsi.kernelWord_correct` · line 2441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.kernelWord_correct (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w)
  (lo n : ℕ) :
  A165660ElementaryPsi.kernelWord c w lo n =
    A165660ElementaryPsi.signedPack (2 ^ w) n fun i => A165660ElementaryPsi.value c (lo + i)
```

- `A165660ElementaryPsi.value_bounds` · line 2460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.value_bounds (c : A165660ElementaryPsi.Kernel) (k : ℕ) :
  -(↑(A165660ElementaryPsi.mass c) * ↑k) ≤ A165660ElementaryPsi.value c k ∧
    A165660ElementaryPsi.value c k ≤ ↑(A165660ElementaryPsi.mass c) * ↑k
```

- `A165660ElementaryPsi.signedPack_add_length` · line 2476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.signedPack_add_length (b m n : ℕ) (f : ℕ → ℤ) :
  A165660ElementaryPsi.signedPack b (m + n) f =
    A165660ElementaryPsi.signedPack b m f + ↑b ^ m * A165660ElementaryPsi.signedPack b n fun i => f (m + i)
```

- `A165660ElementaryPsi.signedPack_bounds` · line 2485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.signedPack_bounds {b : ℕ} (hb : 0 < b) (n : ℕ) (f : ℕ → ℤ)
  (hf : ∀ i < n, -(↑b - 1) ≤ 2 * f i ∧ 2 * f i ≤ ↑b - 1) :
  -(↑b ^ n - 1) ≤ 2 * A165660ElementaryPsi.signedPack b n f ∧ 2 * A165660ElementaryPsi.signedPack b n f ≤ ↑b ^ n - 1
```

- `A165660ElementaryPsi.geom_double` · line 2511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.geom_double (g n : ℕ) :
  ∑ j ∈ Finset.range (n + n), (2 ^ g) ^ j =
    ∑ j ∈ Finset.range n, (2 ^ g) ^ j + (∑ j ∈ Finset.range n, (2 ^ g) ^ j) <<< (g * n)
```

- `A165660ElementaryPsi.pulseAux_correct` · line 2519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.pulseAux_correct (g fuel n : ℕ) (h : n < 2 ^ fuel) :
  A165660ElementaryPsi.pulseAux g fuel n = ∑ j ∈ Finset.range n, (2 ^ g) ^ j
```

- `A165660ElementaryPsi.quickJump_correct` · line 2547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.quickJump_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
  A165660ElementaryPsi.quickJump w d lo n = A165660ElementaryPsi.jumpWord w d lo n
```

- `A165660ElementaryPsi.fastWord_correct` · line 2560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.fastWord_correct (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w)
  (lo n : ℕ) :
  A165660ElementaryPsi.fastWord c w lo n =
    A165660ElementaryPsi.signedPack (2 ^ w) n fun i => A165660ElementaryPsi.value c (lo + i)
```

- `A165660ElementaryPsi.floor_cross_le` · line 2575 · verified · axioms `propext`

```lean
A165660ElementaryPsi.floor_cross_le (a b d : ℕ) (hd : 0 < d) : a * (b / d) ≤ b * (a / d + 1)
```

- `A165660ElementaryPsi.cross_error` · line 2583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.cross_error (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) (k q : ℕ) :
  |↑q * A165660ElementaryPsi.value c k - ↑k * A165660ElementaryPsi.value c q| ≤
    ↑(A165660ElementaryPsi.mass c) * (↑q + ↑k)
```

- `ColtonChebyshev.log_seven_bounds` · line 2625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.log_seven_bounds : 1.945910148 < Real.log 7 ∧ Real.log 7 < 1.945910150
```

- `ColtonChebyshev.T_nat_bounds` · line 2641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.T_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
  ↑n * Real.log ↑n - ↑n + 1 ≤ ColtonChebyshev.T ↑n ∧ ColtonChebyshev.T ↑n ≤ ↑n * Real.log ↑n - ↑n + 1 + Real.log ↑n
```

- `ColtonChebyshev.T_stirling` · line 2673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.T_stirling {x : ℝ} (hx : 1 ≤ x) : |ColtonChebyshev.T x - (x * Real.log x - x + 1)| ≤ Real.log x
```

- `ColtonChebyshev.floor_div_natCast_eq` · line 2713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : ⌊x / ↑k⌋₊ = ⌊x⌋₊ / k
```

- `ColtonChebyshev.T_eq_sum_psi` · line 2732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
  ColtonChebyshev.T x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / ↑k)
```

- `ColtonChebyshev.T_div_eq_sum_dvd` · line 2786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.T_div_eq_sum_dvd {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
  ColtonChebyshev.T (x / ↑d) = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ k, Chebyshev.psi (x / ↑k)
```

- `ColtonChebyshev.abel_sum_Icc` · line 2811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.abel_sum_Icc (h a : ℕ → ℝ) (N : ℕ) (h0 : h 0 = 0) (ha : a (N + 1) = 0) :
  ∑ k ∈ Finset.Icc 1 N, (h k - h (k - 1)) * a k = ∑ k ∈ Finset.Icc 1 N, h k * (a k - a (k + 1))
```

- `ColtonChebyshev.evalH_cons_aux` · line 2832 · verified · axioms `propext`

```lean
ColtonChebyshev.evalH_cons_aux (L : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
  List.foldl (fun acc p => acc + p.2 * ↑(k / p.1)) init L = init + List.foldl (fun acc p => acc + p.2 * ↑(k / p.1)) 0 L
```

- `ColtonChebyshev.evalH_eq_sum` · line 2842 · verified · axioms `propext`

```lean
ColtonChebyshev.evalH_eq_sum (L : List (ℕ × ℤ)) (k : ℕ) :
  ColtonChebyshev.evalH L k = (List.map (fun p => p.2 * ↑(k / p.1)) L).sum
```

- `ColtonChebyshev.evalH_zero` · line 2851 · verified · axioms `Quot.sound`, `propext`

```lean
ColtonChebyshev.evalH_zero (L : List (ℕ × ℤ)) : ColtonChebyshev.evalH L 0 = 0
```

- `ColtonChebyshev.evalH_sub_pred` · line 2857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.evalH_sub_pred (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1) {k : ℕ} (hk : 1 ≤ k) :
  ColtonChebyshev.evalH L k - ColtonChebyshev.evalH L (k - 1) = (List.map (fun p => if p.1 ∣ k then p.2 else 0) L).sum
```

- `ColtonChebyshev.evalH_add` · line 2900 · verified · axioms `Quot.sound`, `propext`

```lean
ColtonChebyshev.evalH_add (L : List (ℕ × ℤ)) (D : ℕ) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (k : ℕ) :
  ColtonChebyshev.evalH L (k + D) = ColtonChebyshev.evalH L k + ColtonChebyshev.evalH L D
```

- `ColtonChebyshev.evalH_periodic` · line 2917 · verified · axioms `Quot.sound`, `propext`

```lean
ColtonChebyshev.evalH_periodic (L : List (ℕ × ℤ)) (D : ℕ) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D)
  (hbal : ColtonChebyshev.evalH L D = 0) (k : ℕ) : ColtonChebyshev.evalH L (k + D) = ColtonChebyshev.evalH L k
```

- `ColtonChebyshev.evalH_mod` · line 2922 · verified · axioms `Quot.sound`, `propext`

```lean
ColtonChebyshev.evalH_mod (L : List (ℕ × ℤ)) (D : ℕ) (_hD : 0 < D) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D)
  (hbal : ColtonChebyshev.evalH L D = 0) (k : ℕ) : ColtonChebyshev.evalH L k = ColtonChebyshev.evalH L (k % D)
```

- `ColtonChebyshev.list_sum_T_eq_abel` · line 2937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.list_sum_T_eq_abel (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1) {x : ℝ} (hx : 0 ≤ x) :
  (List.map (fun p => ↑p.2 * ColtonChebyshev.T (x / ↑p.1)) L).sum =
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ↑(ColtonChebyshev.evalH L k) * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1)))
```

- `ColtonChebyshev.list_mul_bal_aux` · line 2992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.list_mul_bal_aux (L : List (ℕ × ℤ)) (D : ℕ) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) :
  ↑D * (List.map (fun p => ↑p.2 / ↑p.1) L).sum = ↑(List.map (fun p => p.2 * ↑(D / p.1)) L).sum
```

- `ColtonChebyshev.list_sum_T_stirling` · line 3011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.list_sum_T_stirling (L : List (ℕ × ℤ)) (D : ℕ) (hD : 0 < D) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D)
  (hbal : ColtonChebyshev.evalH L D = 0) {x : ℝ} (hx : ↑D ≤ x) :
  |(List.map (fun p => ↑p.2 * ColtonChebyshev.T (x / ↑p.1)) L).sum -
        (-(List.map (fun p => ↑p.2 / ↑p.1 * Real.log ↑p.1) L).sum * x + ↑(ColtonChebyshev.sumC L))| ≤
    ↑(ColtonChebyshev.l1C L) * Real.log x
```

- `ColtonChebyshev.upList_dvd` · line 3100 · verified · axioms `propext`

```lean
ColtonChebyshev.upList_dvd (p : ℕ × ℤ) : p ∈ ColtonChebyshev.upList → 0 < p.1 ∧ p.1 ∣ 2520
```

- `ColtonChebyshev.upList_bal` · line 3101 · verified · axioms none

```lean
ColtonChebyshev.upList_bal : ColtonChebyshev.evalH ColtonChebyshev.upList 2520 = 0
```

- `ColtonChebyshev.upList_sumC` · line 3102 · verified · axioms `propext`

```lean
ColtonChebyshev.upList_sumC : ColtonChebyshev.sumC ColtonChebyshev.upList = -34
```

- `ColtonChebyshev.upList_l1C` · line 3103 · verified · axioms `propext`

```lean
ColtonChebyshev.upList_l1C : ColtonChebyshev.l1C ColtonChebyshev.upList = 250
```

- `ColtonChebyshev.upList_h_nonneg` · line 3106 · verified · axioms none

```lean
ColtonChebyshev.upList_h_nonneg (k : Fin 2520) : 0 ≤ ColtonChebyshev.evalH ColtonChebyshev.upList ↑k
```

- `ColtonChebyshev.upList_h_ge_7` · line 3109 · verified · axioms none

```lean
ColtonChebyshev.upList_h_ge_7 (k : Fin 36) : 1 ≤ ↑k → 7 ≤ ColtonChebyshev.evalH ColtonChebyshev.upList ↑k
```

- `ColtonChebyshev.log_eq_2357` · line 3121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.log_eq_2357 {d : ℕ}
  (h : d = 2 ^ ColtonChebyshev.v2 d * 3 ^ ColtonChebyshev.v3 d * 5 ^ ColtonChebyshev.v5 d * 7 ^ ColtonChebyshev.v7 d) :
  Real.log ↑d =
    ↑(ColtonChebyshev.v2 d) * Real.log 2 + ↑(ColtonChebyshev.v3 d) * Real.log 3 + ↑(ColtonChebyshev.v5 d) * Real.log 5 +
      ↑(ColtonChebyshev.v7 d) * Real.log 7
```

- `ColtonChebyshev.coeff_decomp` · line 3131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.coeff_decomp (L : List (ℕ × ℤ))
  (hfac :
    ∀ p ∈ L,
      p.1 =
        2 ^ ColtonChebyshev.v2 p.1 * 3 ^ ColtonChebyshev.v3 p.1 * 5 ^ ColtonChebyshev.v5 p.1 *
          7 ^ ColtonChebyshev.v7 p.1) :
  -(List.map (fun p => ↑p.2 / ↑p.1 * Real.log ↑p.1) L).sum =
    -(List.map (fun p => ↑p.2 * ↑(ColtonChebyshev.v2 p.1) / ↑p.1) L).sum * Real.log 2 +
          -(List.map (fun p => ↑p.2 * ↑(ColtonChebyshev.v3 p.1) / ↑p.1) L).sum * Real.log 3 +
        -(List.map (fun p => ↑p.2 * ↑(ColtonChebyshev.v5 p.1) / ↑p.1) L).sum * Real.log 5 +
      -(List.map (fun p => ↑p.2 * ↑(ColtonChebyshev.v7 p.1) / ↑p.1) L).sum * Real.log 7
```

- `ColtonChebyshev.upList_fac` · line 3156 · verified · axioms `propext`

```lean
ColtonChebyshev.upList_fac (p : ℕ × ℤ) :
  p ∈ ColtonChebyshev.upList →
    p.1 =
      2 ^ ColtonChebyshev.v2 p.1 * 3 ^ ColtonChebyshev.v3 p.1 * 5 ^ ColtonChebyshev.v5 p.1 * 7 ^ ColtonChebyshev.v7 p.1
```

- `ColtonChebyshev.sum_rat_mul_aux` · line 3160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.sum_rat_mul_aux (L : List (ℕ × ℤ)) (f : ℕ → ℕ) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) :
  2520 * (List.map (fun p => ↑p.2 * ↑(f p.1) / ↑p.1) L).sum =
    ↑(List.map (fun p => p.2 * ↑(f p.1) * ↑(2520 / p.1)) L).sum
```

- `ColtonChebyshev.sum_rat_eq` · line 3179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.sum_rat_eq (L : List (ℕ × ℤ)) (f : ℕ → ℕ) (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) (val : ℤ)
  (hcheck : (List.map (fun p => p.2 * ↑(f p.1) * ↑(2520 / p.1)) L).sum = val) :
  -(List.map (fun p => ↑p.2 * ↑(f p.1) / ↑p.1) L).sum = -↑val / 2520
```

- `ColtonChebyshev.upList_A_le` · line 3187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.upList_A_le : -(List.map (fun p => ↑p.2 / ↑p.1 * Real.log ↑p.1) ColtonChebyshev.upList).sum ≤ 7.18550
```

- `ColtonChebyshev.psi_div_diff_nonneg` · line 3202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.psi_div_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
  0 ≤ Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))
```

- `ColtonChebyshev.sum_psi_diff_telescope` · line 3209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.sum_psi_diff_telescope (x : ℝ) (M : ℕ) :
  ∑ k ∈ Finset.Icc 1 M, (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))) =
    Chebyshev.psi x - Chebyshev.psi (x / ↑(M + 1))
```

- `ColtonChebyshev.psi_step_upper` · line 3217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.psi_step_upper {x : ℝ} (hx : 2520 ≤ x) :
  Chebyshev.psi x - Chebyshev.psi (x / 36) ≤ 1.02650 * x + 36 * Real.log x
```

- `ColtonChebyshev.psi_upper` · line 3257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ColtonChebyshev.psi_upper {x : ℝ} (hx : 1 ≤ x) : Chebyshev.psi x ≤ 1.05583 * x + 7 * Real.log x ^ 2 + 1700
```

- `A165660PsiCap.dividesBlock_sound` · line 3358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660PsiCap.dividesBlock_sound {v a k m : ℕ} (hc : A165660PsiCap.dividesBlock v a k = true) (hm : a < m)
  (hk : m ≤ a + k) : m ∣ v
```

- `A165660PsiCap.valid_sound` · line 3446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660PsiCap.valid_sound {rs : List (ℕ × ℕ)} {a u m : ℕ} (hc : A165660PsiCap.valid a u rs = true)
  (prev : ∀ (k : ℕ), 1 ≤ k → k ≤ a → k ∣ u) (hm : a < m) (hmax : m ≤ 8192) :
  ∃ v, 0 < v ∧ m.lcmUpto ∣ v ∧ 694 * (v.log2 + 1) ≤ 1100 * m
```

- `A165660PsiCap.checked` · line 3470 · verified · axioms none

```lean
A165660PsiCap.checked : A165660PsiCap.valid 0 1 A165660PsiCap.rows = true
```

- `A165660PsiCap.finite_cap` · line 3472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660PsiCap.finite_cap {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8192) : Chebyshev.psi x ≤ 11 / 10 * x
```

- `A165660PsiCap.psi_le_eleven_tenths` · line 3495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660PsiCap.psi_le_eleven_tenths {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 11 / 10 * x
```

- `A165660Envelope.telescope_from` · line 3543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Envelope.telescope_from (x : ℝ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
  (∑ k ∈ Finset.Icc 1 m, if l ≤ k then Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1)) else 0) =
    if l ≤ m then Chebyshev.psi (x / ↑l) - Chebyshev.psi (x / ↑(m + 1)) else 0
```

- `A165660Envelope.weighted_level` · line 3556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Envelope.weighted_level (s : A165660Envelope.Steps) (hs : ∀ a ∈ s, 1 ≤ a.1) {x : ℝ} (hx : 0 ≤ x) (C : ℝ)
  (hc : ∀ (y : ℝ), 0 ≤ y → Chebyshev.psi y ≤ C * y) (m : ℕ) :
  ∑ k ∈ Finset.Icc 1 m, ↑(A165660Envelope.level s k) * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))) ≤
    C * x * ↑(A165660Envelope.cost s)
```

- `A165660LogBounds.divCast_bounds` · line 3595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660LogBounds.divCast_bounds (a b : ℕ) (hb : 0 < b) : ↑(a / b) ≤ ↑a / ↑b ∧ ↑a / ↑b ≤ ↑(a / b) + 1
```

- `A165660LogBounds.sum16_bounds` · line 3605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660LogBounds.sum16_bounds {a b : ℕ} (hb : 0 < b) (hab : 3 * a ≤ b) :
  ↑(A165660LogBounds.sum16 a b) ≤ ↑A165660LogBounds.scale * Real.log ((1 + ↑a / ↑b) / (1 - ↑a / ↑b)) ∧
    ↑A165660LogBounds.scale * Real.log ((1 + ↑a / ↑b) / (1 - ↑a / ↑b)) ≤ ↑(A165660LogBounds.sum16 a b) + 21
```

- `A165660LogBounds.log_bounds` · line 3662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660LogBounds.log_bounds {n : ℕ} (hn : 0 < n) :
  ↑(A165660LogBounds.logLow n) ≤ ↑A165660LogBounds.scale * Real.log ↑n ∧
    ↑A165660LogBounds.scale * Real.log ↑n ≤ ↑(A165660LogBounds.logHigh n)
```

- `A165660ElementaryPsi.point_stirling` · line 3705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.point_stirling {d : ℕ} {x : ℝ} (hd : 0 < d) (hx : ↑d ≤ x) :
  |ColtonChebyshev.T (x / ↑d) - ((x * Real.log x - x) / ↑d - x * (Real.log ↑d / ↑d))| ≤ 1 + Real.log x
```

- `A165660ElementaryPsi.kernel_stirling` · line 3720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.kernel_stirling (c : A165660ElementaryPsi.Kernel) (x : ℝ) (hc : ∀ t ∈ c, 0 < t.1 ∧ ↑t.1 ≤ x) :
  |A165660ElementaryPsi.factorialKernel c x -
        ((x * Real.log x - x) * A165660ElementaryPsi.reciprocal c - x * A165660ElementaryPsi.logMoment c)| ≤
    ↑(A165660ElementaryPsi.mass c) * (1 + Real.log x)
```

- `A165660ElementaryPsi.abel_kernel` · line 3740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.abel_kernel (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) {x : ℝ} (hx : 0 ≤ x) :
  A165660ElementaryPsi.factorialKernel c x =
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ↑(A165660ElementaryPsi.value c k) * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1)))
```

- `A165660ElementaryPsi.total_mass` · line 3744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.total_mass {x : ℝ} (_hx : 0 ≤ x) :
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))) = Chebyshev.psi x
```

- `A165660ElementaryPsi.frac_center` · line 3754 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.frac_center (k : ℕ) {d : ℕ} (hd : 0 < d) : |↑(k / d) - ↑k / ↑d + 1 / 2| ≤ 1 / 2
```

- `A165660ElementaryPsi.centered_bound` · line 3763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.centered_bound (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) (k : ℕ) :
  |↑(A165660ElementaryPsi.value c k) - ↑k * A165660ElementaryPsi.reciprocal c +
        ↑(A165660ElementaryPsi.totalCoeff c) / 2| ≤
    ↑(A165660ElementaryPsi.mass c) / 2
```

- `A165660ElementaryPsi.log_cost` · line 3783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.log_cost {x : ℝ} (hx : 450000000 ≤ x) : 1 + Real.log x ≤ 22 * x / 450000000
```

- `A165660ElementaryPsi.zdiv_bounds` · line 3805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.zdiv_bounds (a : ℤ) {d : ℕ} (hd : 0 < d) : ↑(a / ↑d) ≤ ↑a / ↑d ∧ ↑a / ↑d ≤ ↑(a / ↑d) + 1
```

- `A165660ElementaryPsi.s_bounds` · line 3815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.s_bounds (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) :
  ↑(A165660ElementaryPsi.lowerS c) ≤ 10000000000000000 * A165660ElementaryPsi.reciprocal c ∧
    10000000000000000 * A165660ElementaryPsi.reciprocal c ≤ ↑(A165660ElementaryPsi.lowerS c) + ↑(List.length c)
```

- `A165660ElementaryPsi.signedBounds_correct` · line 3830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.signedBounds_correct (c : A165660ElementaryPsi.Kernel) (hc : ∀ t ∈ c, 0 < t.1) (l u : ℕ → ℤ)
  (v : ℕ → ℝ) (hv : ∀ t ∈ c, ↑(l t.1) ≤ v t.1 ∧ v t.1 ≤ ↑(u t.1)) :
  ↑(A165660ElementaryPsi.signedBounds c l u).1 ≤ (List.map (fun t => ↑t.2 * v t.1 / ↑t.1) c).sum ∧
    (List.map (fun t => ↑t.2 * v t.1 / ↑t.1) c).sum ≤ ↑(A165660ElementaryPsi.signedBounds c l u).2
```

- `A165660ElementaryPsi.pulseCast` · line 3868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.pulseCast (n : ℕ) : ↑(FTStrike.pulses 12 n) = ∑ i ∈ Finset.range n, 4096 ^ i
```

- `A165660ElementaryPsi.digitMask_bit` · line 3877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.digitMask_bit {n i : ℕ} (hi : i < n) :
  (A165660ElementaryPsi.digitMask n).testBit (12 * i + 11) = true
```

- `A165660ElementaryPsi.packLanes` · line 3885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.packLanes (n : ℕ) (g : ℕ → ℤ) (hg : ∀ j < n, 0 ≤ g j) :
  (A165660ElementaryPsi.signedPack 4096 n g).toNat = FTStrike.laneSum 12 n fun j => (g j).toNat
```

- `A165660ElementaryPsi.digitLower` · line 3896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.digitLower {n : ℕ} {g : ℕ → ℤ} (hg : ∀ i < n, 0 ≤ g i ∧ g i < 4096)
  (h :
    (A165660ElementaryPsi.signedPack 4096 n g).toNat &&& A165660ElementaryPsi.digitMask n =
      A165660ElementaryPsi.digitMask n)
  {i : ℕ} (hi : i < n) : 2048 ≤ g i
```

- `A165660ElementaryPsi.affPack` · line 3917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.affPack (n : ℕ) (f : ℕ → ℤ) (a b : ℤ) :
  (A165660ElementaryPsi.signedPack 4096 n fun i => a + b * f i) =
    a * ↑(FTStrike.pulses 12 n) + b * A165660ElementaryPsi.signedPack 4096 n f
```

- `A165660ElementaryPsi.bitBand_sound` · line 3933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660ElementaryPsi.bitBand_sound (lower upper : ℤ) (n : ℕ) (f : ℕ → ℤ) (hl : -64 ≤ lower ∧ lower ≤ 63)
  (hu : -64 ≤ upper ∧ upper ≤ 63) (hf : ∀ i < n, -1000 ≤ f i ∧ f i ≤ 1000)
  (checked : A165660ElementaryPsi.bitBand lower upper n (A165660ElementaryPsi.signedPack 4096 n f) = true) (i : ℕ)
  (hi : i < n) : lower ≤ f i ∧ f i ≤ upper
```

- `A165660Compact.coeffs_pos` · line 3971 · verified · axioms `propext`

```lean
A165660Compact.coeffs_pos (t : ℕ × ℤ) : t ∈ A165660Compact.coeffs → 0 < t.1
```

- `A165660Compact.coeffs_le_D` · line 3974 · verified · axioms `propext`

```lean
A165660Compact.coeffs_le_D (t : ℕ × ℤ) : t ∈ A165660Compact.coeffs → t.1 ≤ A165660Compact.D
```

- `A165660Compact.coeffs_mass` · line 3977 · verified · axioms `propext`

```lean
A165660Compact.coeffs_mass : A165660ElementaryPsi.mass A165660Compact.coeffs = 562
```

- `A165660Compact.coeffs_sum` · line 3980 · verified · axioms `propext`

```lean
A165660Compact.coeffs_sum : A165660ElementaryPsi.totalCoeff A165660Compact.coeffs = -2
```

- `A165660Compact.trueKernel_stirling` · line 3985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.trueKernel_stirling {x : ℝ} (hx : ↑A165660Compact.D ≤ x) :
  |A165660Compact.trueKernel x - x * A165660Compact.slope| ≤
    (↑(A165660ElementaryPsi.mass A165660Compact.coeffs) + |A165660Compact.correction|) * (1 + Real.log x)
```

- `A165660Compact.trueKernel_abel` · line 4001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.trueKernel_abel {x : ℝ} (hx : 0 ≤ x) :
  A165660Compact.trueKernel x =
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, A165660Compact.floorReal k * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1)))
```

- `A165660Compact.diff_bound` · line 4016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.diff_bound {d : ℕ} (hd : 0 < d) :
  ↑(A165660Compact.lowDiff d) ≤ ↑A165660LogBounds.scale * (Real.log ↑A165660Compact.D - Real.log ↑d) ∧
    ↑A165660LogBounds.scale * (Real.log ↑A165660Compact.D - Real.log ↑d) ≤ ↑(A165660Compact.highDiff d)
```

- `A165660Compact.slope_expand` · line 4023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.slope_expand (c : A165660ElementaryPsi.Kernel) :
  (List.map (fun t => ↑t.2 * (↑A165660LogBounds.scale * (Real.log ↑A165660Compact.D - Real.log ↑t.1)) / ↑t.1) c).sum =
    ↑A165660LogBounds.scale *
      (A165660ElementaryPsi.reciprocal c * Real.log ↑A165660Compact.D - A165660ElementaryPsi.logMoment c)
```

- `A165660Compact.log2_scaled` · line 4033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.log2_scaled : A165660LogBounds.sum16 1 3 = 6931471805599446
```

- `A165660Compact.logD_scaled` · line 4034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.logD_scaled : A165660LogBounds.logLow A165660Compact.D = 68232861223556799
```

- `A165660Compact.logD_scaled_hi` · line 4035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.logD_scaled_hi : A165660LogBounds.logHigh A165660Compact.D = 68232861223557009
```

- `A165660Compact.litLow_correct` · line 4044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.litLow_correct (d : ℕ) : A165660LogBounds.logLow d = A165660Compact.litLow d
```

- `A165660Compact.diffLo_eq` · line 4048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.diffLo_eq : A165660Compact.lowDiff = A165660Compact.fastDiffLo
```

- `A165660Compact.diffHi_eq` · line 4054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.diffHi_eq : A165660Compact.highDiff = A165660Compact.fastDiffHi
```

- `A165660Compact.kernel_slope_sum` · line 4062 · verified · axioms `propext`

```lean
A165660Compact.kernel_slope_sum : A165660ElementaryPsi.lowerS A165660Compact.coeffs = -2840896594
```

- `A165660Compact.kernel_len` · line 4065 · verified · axioms `propext`

```lean
A165660Compact.kernel_len : List.length A165660Compact.coeffs = 560
```

- `A165660Compact.correction_bounds` · line 4067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.correction_bounds : 0 ≤ A165660Compact.correction ∧ A165660Compact.correction ≤ 1 / 3000
```

- `A165660Compact.log_certificate` · line 4077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.log_certificate :
  A165660ElementaryPsi.signedBounds A165660Compact.coeffs A165660Compact.fastDiffLo A165660Compact.fastDiffHi =
    (9999761970906975, 9999761970909131)
```

- `A165660Compact.slope_bounds` · line 4079 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.slope_bounds : 0.999975 ≤ A165660Compact.slope ∧ A165660Compact.slope ≤ 0.999978
```

- `A165660Compact.all_floor_bound` · line 4087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.all_floor_bound (hcor : |A165660Compact.correction| ≤ 1) (k : ℕ) : |A165660Compact.floorReal k - 1| ≤ 285
```

- `A165660Compact.up_good` · line 4163 · verified · axioms none

```lean
A165660Compact.up_good : A165660Compact.GoodIndices A165660Compact.upS
```

- `A165660Compact.down_good` · line 4166 · verified · axioms none

```lean
A165660Compact.down_good : A165660Compact.GoodIndices A165660Compact.downS
```

- `A165660Compact.up_zero` · line 4169 · verified · axioms `propext`

```lean
A165660Compact.up_zero : (List.map Prod.snd A165660Compact.upS).sum = 0
```

- `A165660Compact.down_zero` · line 4172 · verified · axioms `propext`

```lean
A165660Compact.down_zero : (List.map Prod.snd A165660Compact.downS).sum = 0
```

- `A165660Compact.up_price` · line 4175 · verified · axioms `propext`

```lean
A165660Compact.up_price : A165660Compact.price A165660Compact.upS ≤ 384000000
```

- `A165660Compact.down_price` · line 4178 · verified · axioms `propext`

```lean
A165660Compact.down_price : A165660Compact.price A165660Compact.downS ≤ 389000000
```

- `A165660Compact.extra_cost` · line 4179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.extra_cost : A165660Envelope.cost A165660Compact.extra / 3000 < 717 / 1000000
```

- `A165660Compact.tier_mem` · line 4189 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.tier_mem (d : ℕ) : A165660Compact.tier d ∈ A165660Compact.tiers
```

- `A165660Compact.tier_lower` · line 4191 · verified · axioms none

```lean
A165660Compact.tier_lower (d : ℕ) : 50 ≤ (A165660Compact.tier d).2
```

- `A165660Compact.tier_size` · line 4193 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.tier_size {d : ℕ} (hd : d ≤ A165660Compact.U + 1) : (A165660Compact.tier d).1 * d ≤ 450000000
```

- `A165660Compact.signed_moment` · line 4209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.signed_moment (L : A165660ElementaryPsi.Kernel) (hg : A165660Compact.GoodIndices L) {x : ℝ}
  (hx : 450000000 ≤ x) :
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ↑(A165660Compact.signedLevel L k) * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))) =
    (List.map (fun t => ↑t.2 * Chebyshev.psi (x / ↑t.1)) L).sum
```

- `A165660Compact.local_price` · line 4238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.local_price (t : ℕ × ℤ) {x : ℝ} (hx : 0 ≤ x) (hq : A165660Compact.Placewise x)
  (hd : 2 ≤ t.1 ∧ t.1 ≤ A165660Compact.U + 1) :
  ↑t.2 * Chebyshev.psi (x / ↑t.1) ≤ ↑(A165660Compact.priceTerm t) * x / 100000000000
```

- `A165660Compact.charged` · line 4265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.charged (L : A165660ElementaryPsi.Kernel) (hg : A165660Compact.GoodIndices L) {x : ℝ}
  (hx : 450000000 ≤ x) (hq : A165660Compact.Placewise x) :
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ↑(A165660Compact.signedLevel L k) * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))) ≤
    ↑(A165660Compact.price L) * x / 100000000000
```

- `A165660Compact.level_zero_after` · line 4278 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.level_zero_after (L : A165660ElementaryPsi.Kernel) (hg : A165660Compact.GoodIndices L)
  (h0 : (List.map Prod.snd L).sum = 0) {k : ℕ} (hk : A165660Compact.U < k) : A165660Compact.signedLevel L k = 0
```

- `A165660Compact.extra_finite` · line 4287 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.extra_finite (k : ℕ) (hk : k ≤ A165660Compact.U) :
  k / A165660Compact.D ≤ A165660Envelope.level A165660Compact.extra k
```

- `A165660Compact.extra_large` · line 4309 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.extra_large (k : ℕ) (hk : A165660Compact.U < k) : 855000 ≤ A165660Envelope.level A165660Compact.extra k
```

- `A165660Compact.point_bounds` · line 4315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.point_bounds (hw : A165660Compact.SmallWindows) {k : ℕ} (hk : 1 ≤ k) :
  -(↑(A165660Compact.signedLevel A165660Compact.downS k) + ↑(A165660Envelope.level A165660Compact.extra k) / 3000) ≤
      A165660Compact.floorReal k - 1 ∧
    A165660Compact.floorReal k - 1 ≤
      ↑(A165660Compact.signedLevel A165660Compact.upS k) + ↑(A165660Envelope.level A165660Compact.extra k) / 3000
```

- `A165660Compact.boundary_first` · line 4345 · verified · axioms none

```lean
A165660Compact.boundary_first : A165660Compact.boundary 0 = 1
```

- `A165660Compact.boundary_last` · line 4346 · verified · axioms none

```lean
A165660Compact.boundary_last : A165660Compact.boundary A165660Compact.blockCount = A165660Compact.U + 1
```

- `A165660Compact.at_scale` · line 4348 · verified · axioms `propext`

```lean
A165660Compact.at_scale : A165660ElementaryPsi.value A165660Compact.coeffs 100000000 = -22
```

- `A165660Compact.small_digits` · line 4350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.small_digits {k : ℕ} (hk : k ≤ A165660Compact.U) :
  -1000 ≤ A165660ElementaryPsi.value A165660Compact.coeffs k ∧ A165660ElementaryPsi.value A165660Compact.coeffs k ≤ 1000
```

- `A165660Compact.stamp_up` · line 4357 · verified · axioms none

```lean
A165660Compact.stamp_up :
  A165660Compact.stamps A165660Compact.hiVal (A165660Compact.blockCount + 1) = A165660Compact.upS
```

- `A165660Compact.stamp_down` · line 4358 · verified · axioms none

```lean
A165660Compact.stamp_down :
  A165660Compact.stamps A165660Compact.loVal (A165660Compact.blockCount + 1) = A165660Compact.downS
```

- `A165660Compact.stamp_succ` · line 4360 · verified · axioms `propext`

```lean
A165660Compact.stamp_succ (f : ℕ → ℤ) (n k : ℕ) :
  A165660Compact.signedLevel (A165660Compact.stamps f (n + 1)) k =
    A165660Compact.signedLevel (A165660Compact.stamps f n) k +
      if A165660Compact.boundary n ≤ k then A165660Compact.stepAt f n else 0
```

- `A165660Compact.boundaries_ordered` · line 4371 · verified · axioms none

```lean
A165660Compact.boundaries_ordered (i : Fin A165660Compact.blockCount) :
  A165660Compact.boundary ↑i < A165660Compact.boundary (↑i + 1)
```

- `A165660Compact.boundary_mono` · line 4374 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.boundary_mono (a b : ℕ) (h : a ≤ b) (hB : b ≤ A165660Compact.blockCount) :
  A165660Compact.boundary a ≤ A165660Compact.boundary b
```

- `A165660Compact.stamp_level` · line 4388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.stamp_level (f : ℕ → ℤ) {i k : ℕ} (hi : i < A165660Compact.blockCount)
  (ha : A165660Compact.boundary i ≤ k) (hb : k < A165660Compact.boundary (i + 1)) :
  A165660Compact.signedLevel (A165660Compact.stamps f (A165660Compact.blockCount + 1)) k = f i
```

- `A165660Compact.testBlock_sound` · line 4431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.testBlock_sound {i k : ℕ} (hi : i < A165660Compact.blockCount) (ha : A165660Compact.boundary i ≤ k)
  (hb : k < A165660Compact.boundary (i + 1)) (hr : A165660Compact.testBlock i = true) :
  -A165660Compact.signedLevel A165660Compact.downS k ≤ A165660ElementaryPsi.value A165660Compact.coeffs k - 1 ∧
    A165660ElementaryPsi.value A165660Compact.coeffs k - 1 ≤ A165660Compact.signedLevel A165660Compact.upS k
```

- `A165660Compact.find_boundary` · line 4454 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.find_boundary (n k : ℕ) (hl : A165660Compact.boundary 0 ≤ k) (hh : k < A165660Compact.boundary n) :
  ∃ i < n, A165660Compact.boundary i ≤ k ∧ k < A165660Compact.boundary (i + 1)
```

- `A165660Compact.windows_from_tests` · line 4464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.windows_from_tests (h : ∀ i < A165660Compact.blockCount, A165660Compact.testBlock i = true) :
  A165660Compact.SmallWindows
```

- `A165660Compact.difference` · line 4479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.difference {x : ℝ} (hx : 0 ≤ x) :
  A165660Compact.trueKernel x - Chebyshev.psi x =
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (A165660Compact.floorReal k - 1) * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1)))
```

- `A165660Compact.extra_charge` · line 4486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.extra_charge {x : ℝ} (hx : 0 ≤ x) :
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
      ↑(A165660Envelope.level A165660Compact.extra k) / 3000 * (Chebyshev.psi (x / ↑k) - Chebyshev.psi (x / ↑(k + 1))) ≤
    11 / 10 * x * (717 / 1000000)
```

- `A165660Compact.psi_step` · line 4503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.psi_step (hw : A165660Compact.SmallWindows) {x : ℝ} (hx : 450000000 ≤ x)
  (hq : A165660Compact.Placewise x) : 0.99510 * x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ 1.00485 * x
```

- `A165660Compact.compact_psi` · line 4539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.compact_psi (hw : A165660Compact.SmallWindows) (hf : A165660Compact.FiniteSupport) {x : ℝ}
  (hx : 450000000 ≤ x) : 0.99510 * x ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ 1.00485 * x
```

- `A165660Compact.compact_theta` · line 4581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.compact_theta (hw : A165660Compact.SmallWindows) (hf : A165660Compact.FiniteSupport) {x : ℝ}
  (hx : 450000000 ≤ x) : 199 / 200 * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 201 / 200 * x
```

- `A165660Compact.split_word` · line 4630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.split_word (m n : ℕ) (hm : m ≤ n) (f : ℕ → ℤ) (hf : ∀ j < m, -4095 ≤ 2 * f j ∧ 2 * f j ≤ 4095) :
  have base := 4096 ^ m;
  have word := A165660ElementaryPsi.signedPack 4096 n f;
  A165660ElementaryPsi.centerDigit base word = A165660ElementaryPsi.signedPack 4096 m f ∧
    (word - A165660ElementaryPsi.centerDigit base word) / base =
      A165660ElementaryPsi.signedPack 4096 (n - m) fun j => f (m + j)
```

- `A165660Compact.chunk_step` · line 4673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.chunk_step {i n : ℕ} (hi : i + (n + 1) ≤ A165660Compact.blockCount)
  (h : A165660Compact.testChunk i (n + 1) = true) :
  A165660Compact.testBlock i = true ∧ A165660Compact.testChunk (i + 1) n = true
```

- `A165660Compact.testChunk_sound` · line 4724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.testChunk_sound {i n j : ℕ} (hi : i + n ≤ A165660Compact.blockCount)
  (h : A165660Compact.testChunk i n = true) (ha : i ≤ j) (hb : j < i + n) : A165660Compact.testBlock j = true
```

- `A165660Compact.psi_le_theta_two_sqrt` · line 4743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.psi_le_theta_two_sqrt {x : ℝ} (hx : 1000 ≤ x) : Chebyshev.psi x ≤ Chebyshev.theta x + 2 * √x
```

- `A165660Compact.tiers_meta` · line 4775 · verified · axioms none

```lean
A165660Compact.tiers_meta (t : ℕ × ℕ) : t ∈ A165660Compact.tiers → 1000 ≤ t.1 ∧ t.2 ≤ 10000
```

- `A165660Compact.bin_band` · line 4777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.bin_band {a b : A165660FiniteTheta.Mark} (sa : A165660FiniteTheta.Mark.Sound A165660FinCert.logScale a)
  (sb : A165660FiniteTheta.Mark.Sound A165660FinCert.logScale b)
  (hOK : A165660Compact.tierOK a.n b.n a.lower b.upper = true) {t : ℕ × ℕ} (ht : t ∈ A165660Compact.tiers) {y : ℝ}
  (hT : ↑t.1 ≤ y) (ha : ↑a.n ≤ y) (hb : y ≤ ↑b.n) :
  (10000 - ↑t.2) * y ≤ 10000 * Chebyshev.psi y ∧ 10000 * Chebyshev.psi y ≤ (10000 + ↑t.2) * y
```

- `A165660Compact.scan_sound
` · line 4814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.scan_sound
  (scores : ∀ {k : ℕ}, k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting)
  {j n l u v w : ℕ} (initial : A165660FiniteTheta.Mark.Sound A165660FinCert.logScale (A165660FinCert.mark j l u))
  (hEnd : j + n ≤ A165660FinCert.last) (hDone : A165660Compact.supportScan j n l u = (v, w, true)) :
  A165660FiniteTheta.Mark.Sound A165660FinCert.logScale (A165660FinCert.mark (j + n) v w) ∧
    ∀ t ∈ A165660Compact.tiers,
      ∀ (y : ℝ),
        ↑t.1 ≤ y →
          ↑(A165660FinCert.edge j) < y →
            y ≤ ↑(A165660FinCert.edge (j + n)) →
              (10000 - ↑t.2) * y ≤ 10000 * Chebyshev.psi y ∧ 10000 * Chebyshev.psi y ≤ (10000 + ↑t.2) * y
```

- `A165660Compact.support_from_grid` · line 4852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.support_from_grid
  (scores : ∀ {k : ℕ}, k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting)
  (checks : ∀ i < 124, A165660Compact.supportOK i = true) : A165660Compact.FiniteSupport
```

- `A165660Compact.checkedAt` · line 4898 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.checkedAt {f : ℕ → Bool} {a b i : ℕ} (h : A165660FinCert.Checked f a b) (ha : a ≤ i) (hb : i < b) :
  f i = true
```

- `A165660Compact.checkedJoin` · line 4902 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.checkedJoin {f : ℕ → Bool} {a m b : ℕ} (left : A165660FinCert.Checked f a m)
  (right : A165660FinCert.Checked f m b) : A165660FinCert.Checked f a b
```

- `A165660Compact.Window_0` · line 4917 · verified · axioms `propext`

```lean
A165660Compact.Window_0 : A165660FinCert.Checked A165660Compact.checkWindowGroup 0 2
```

- `A165660Compact.Window_2` · line 4923 · verified · axioms `propext`

```lean
A165660Compact.Window_2 : A165660FinCert.Checked A165660Compact.checkWindowGroup 2 4
```

- `A165660Compact.Window_4` · line 4929 · verified · axioms `propext`

```lean
A165660Compact.Window_4 : A165660FinCert.Checked A165660Compact.checkWindowGroup 4 6
```

- `A165660Compact.Window_6` · line 4935 · verified · axioms `propext`

```lean
A165660Compact.Window_6 : A165660FinCert.Checked A165660Compact.checkWindowGroup 6 8
```

- `A165660Compact.Window_8` · line 4941 · verified · axioms `propext`

```lean
A165660Compact.Window_8 : A165660FinCert.Checked A165660Compact.checkWindowGroup 8 10
```

- `A165660Compact.Window_10` · line 4947 · verified · axioms `propext`

```lean
A165660Compact.Window_10 : A165660FinCert.Checked A165660Compact.checkWindowGroup 10 12
```

- `A165660Compact.Window_12` · line 4953 · verified · axioms `propext`

```lean
A165660Compact.Window_12 : A165660FinCert.Checked A165660Compact.checkWindowGroup 12 14
```

- `A165660Compact.Window_14` · line 4959 · verified · axioms `propext`

```lean
A165660Compact.Window_14 : A165660FinCert.Checked A165660Compact.checkWindowGroup 14 16
```

- `A165660Compact.Window_16` · line 4965 · verified · axioms `propext`

```lean
A165660Compact.Window_16 : A165660FinCert.Checked A165660Compact.checkWindowGroup 16 18
```

- `A165660Compact.Window_18` · line 4971 · verified · axioms `propext`

```lean
A165660Compact.Window_18 : A165660FinCert.Checked A165660Compact.checkWindowGroup 18 20
```

- `A165660Compact.Window_20` · line 4977 · verified · axioms `propext`

```lean
A165660Compact.Window_20 : A165660FinCert.Checked A165660Compact.checkWindowGroup 20 22
```

- `A165660Compact.Window_22` · line 4983 · verified · axioms `propext`

```lean
A165660Compact.Window_22 : A165660FinCert.Checked A165660Compact.checkWindowGroup 22 24
```

- `A165660Compact.Window_24` · line 4989 · verified · axioms `propext`

```lean
A165660Compact.Window_24 : A165660FinCert.Checked A165660Compact.checkWindowGroup 24 26
```

- `A165660Compact.Window_26` · line 4995 · verified · axioms `propext`

```lean
A165660Compact.Window_26 : A165660FinCert.Checked A165660Compact.checkWindowGroup 26 28
```

- `A165660Compact.Window_28` · line 5001 · verified · axioms `propext`

```lean
A165660Compact.Window_28 : A165660FinCert.Checked A165660Compact.checkWindowGroup 28 30
```

- `A165660Compact.Window_30` · line 5007 · verified · axioms `propext`

```lean
A165660Compact.Window_30 : A165660FinCert.Checked A165660Compact.checkWindowGroup 30 32
```

- `A165660Compact.Window_32` · line 5013 · verified · axioms `propext`

```lean
A165660Compact.Window_32 : A165660FinCert.Checked A165660Compact.checkWindowGroup 32 34
```

- `A165660Compact.Window_34` · line 5019 · verified · axioms `propext`

```lean
A165660Compact.Window_34 : A165660FinCert.Checked A165660Compact.checkWindowGroup 34 36
```

- `A165660Compact.Window_36` · line 5025 · verified · axioms `propext`

```lean
A165660Compact.Window_36 : A165660FinCert.Checked A165660Compact.checkWindowGroup 36 38
```

- `A165660Compact.Window_38` · line 5031 · verified · axioms `propext`

```lean
A165660Compact.Window_38 : A165660FinCert.Checked A165660Compact.checkWindowGroup 38 40
```

- `A165660Compact.Window_40` · line 5037 · verified · axioms `propext`

```lean
A165660Compact.Window_40 : A165660FinCert.Checked A165660Compact.checkWindowGroup 40 42
```

- `A165660Compact.Window_42` · line 5043 · verified · axioms `propext`

```lean
A165660Compact.Window_42 : A165660FinCert.Checked A165660Compact.checkWindowGroup 42 44
```

- `A165660Compact.Window_44` · line 5049 · verified · axioms `propext`

```lean
A165660Compact.Window_44 : A165660FinCert.Checked A165660Compact.checkWindowGroup 44 46
```

- `A165660Compact.Window_46` · line 5055 · verified · axioms `propext`

```lean
A165660Compact.Window_46 : A165660FinCert.Checked A165660Compact.checkWindowGroup 46 48
```

- `A165660Compact.Window_48` · line 5061 · verified · axioms `propext`

```lean
A165660Compact.Window_48 : A165660FinCert.Checked A165660Compact.checkWindowGroup 48 50
```

- `A165660Compact.Window_50` · line 5067 · verified · axioms `propext`

```lean
A165660Compact.Window_50 : A165660FinCert.Checked A165660Compact.checkWindowGroup 50 52
```

- `A165660Compact.Window_52` · line 5073 · verified · axioms `propext`

```lean
A165660Compact.Window_52 : A165660FinCert.Checked A165660Compact.checkWindowGroup 52 54
```

- `A165660Compact.Window_54` · line 5079 · verified · axioms `propext`

```lean
A165660Compact.Window_54 : A165660FinCert.Checked A165660Compact.checkWindowGroup 54 56
```

- `A165660Compact.Window_56` · line 5085 · verified · axioms `propext`

```lean
A165660Compact.Window_56 : A165660FinCert.Checked A165660Compact.checkWindowGroup 56 58
```

- `A165660Compact.Window_58` · line 5091 · verified · axioms `propext`

```lean
A165660Compact.Window_58 : A165660FinCert.Checked A165660Compact.checkWindowGroup 58 60
```

- `A165660Compact.allWindowChecks` · line 5095 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.allWindowChecks : A165660FinCert.Checked A165660Compact.checkWindowGroup 0 60
```

- `A165660Compact.Support_0` · line 5100 · verified · axioms `propext`

```lean
A165660Compact.Support_0 : A165660FinCert.Checked A165660Compact.supportOK 0 8
```

- `A165660Compact.Support_8` · line 5106 · verified · axioms `propext`

```lean
A165660Compact.Support_8 : A165660FinCert.Checked A165660Compact.supportOK 8 16
```

- `A165660Compact.Support_16` · line 5112 · verified · axioms `propext`

```lean
A165660Compact.Support_16 : A165660FinCert.Checked A165660Compact.supportOK 16 24
```

- `A165660Compact.Support_24` · line 5118 · verified · axioms `propext`

```lean
A165660Compact.Support_24 : A165660FinCert.Checked A165660Compact.supportOK 24 32
```

- `A165660Compact.Support_32` · line 5124 · verified · axioms `propext`

```lean
A165660Compact.Support_32 : A165660FinCert.Checked A165660Compact.supportOK 32 40
```

- `A165660Compact.Support_40` · line 5130 · verified · axioms `propext`

```lean
A165660Compact.Support_40 : A165660FinCert.Checked A165660Compact.supportOK 40 48
```

- `A165660Compact.Support_48` · line 5136 · verified · axioms `propext`

```lean
A165660Compact.Support_48 : A165660FinCert.Checked A165660Compact.supportOK 48 56
```

- `A165660Compact.Support_56` · line 5142 · verified · axioms `propext`

```lean
A165660Compact.Support_56 : A165660FinCert.Checked A165660Compact.supportOK 56 64
```

- `A165660Compact.Support_64` · line 5148 · verified · axioms `propext`

```lean
A165660Compact.Support_64 : A165660FinCert.Checked A165660Compact.supportOK 64 72
```

- `A165660Compact.Support_72` · line 5154 · verified · axioms `propext`

```lean
A165660Compact.Support_72 : A165660FinCert.Checked A165660Compact.supportOK 72 80
```

- `A165660Compact.Support_80` · line 5160 · verified · axioms `propext`

```lean
A165660Compact.Support_80 : A165660FinCert.Checked A165660Compact.supportOK 80 88
```

- `A165660Compact.Support_88` · line 5166 · verified · axioms `propext`

```lean
A165660Compact.Support_88 : A165660FinCert.Checked A165660Compact.supportOK 88 96
```

- `A165660Compact.Support_96` · line 5172 · verified · axioms `propext`

```lean
A165660Compact.Support_96 : A165660FinCert.Checked A165660Compact.supportOK 96 104
```

- `A165660Compact.Support_104` · line 5178 · verified · axioms `propext`

```lean
A165660Compact.Support_104 : A165660FinCert.Checked A165660Compact.supportOK 104 112
```

- `A165660Compact.Support_112` · line 5184 · verified · axioms `propext`

```lean
A165660Compact.Support_112 : A165660FinCert.Checked A165660Compact.supportOK 112 120
```

- `A165660Compact.Support_120` · line 5190 · verified · axioms `propext`

```lean
A165660Compact.Support_120 : A165660FinCert.Checked A165660Compact.supportOK 120 124
```

- `A165660Compact.allSupportChecks` · line 5194 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.allSupportChecks : A165660FinCert.Checked A165660Compact.supportOK 0 124
```

- `A165660Compact.small_windows_certified` · line 5197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.small_windows_certified : A165660Compact.SmallWindows
```

- `A165660Compact.support_checks_certified` · line 5205 · verified · axioms `Quot.sound`, `propext`

```lean
A165660Compact.support_checks_certified (i : ℕ) : i < 124 → A165660Compact.supportOK i = true
```

- `A165660Compact.finite_support_of_grid` · line 5208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.finite_support_of_grid
  (counts : ∀ {k : ℕ}, k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting) :
  A165660Compact.FiniteSupport
```

- `A165660Compact.theta_large_of_grid` · line 5212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.theta_large_of_grid
  (counts : ∀ {k : ℕ}, k ≤ A165660FinCert.last → A165660FinCert.piCount k = (A165660FinCert.edge k).primeCounting)
  (x : ℝ) : 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200
```

- `A165660Compact.theta_large` · line 5224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A165660Compact.theta_large (x : ℝ) : 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200
```

### [`Unif.lean`](lean/unverified/Unif.lean)

**unverified (not standalone, imports `Finish.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Finish'

- `integral_cap` · line 10 · unverified · axioms unavailable

```lean
lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c
```

- `count_short` · line 24 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 87 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

- `lane_zero` · line 119 · unverified · axioms unavailable

```lean
lemma lane_zero (b z : ℕ) : lane b z 0 = z % b
```

- `lane_succ` · line 120 · unverified · axioms unavailable

```lean
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j
```

- `lane_add` · line 123 · unverified · axioms unavailable

```lean
lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n
```

- `lane_mul` · line 140 · unverified · axioms unavailable

```lean
lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1)
```

- `wt_append` · line 151 · unverified · axioms unavailable

```lean
lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n
```

- `wt_block` · line 154 · unverified · axioms unavailable

```lean
lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i
```

- `rounded` · line 170 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `pcAP_bound` · line 186 · unverified · axioms unavailable

```lean
theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2
```

- `sieve_level` · line 207 · unverified · axioms unavailable

```lean
lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 881) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100
```

- `progression_estimate` · line 229 · unverified · axioms unavailable

```lean
lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 881)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N
```

- `sum_rect` · line 249 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 255 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 262 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 297 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 881) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 304 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

- `total_step` · line 323 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 326 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 338 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

- `small_seed` · line 386 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 881) : seed i ≤ 310000
```

- `lane_pack` · line 388 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 882)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 403 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 408 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 881) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 420 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 881) (i : ℕ) (hi : i ≤ 881) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 468 · unverified · axioms unavailable

```lean
lemma tested : (List.range 647).all (fun i => test (i+235)) = true
```

- `computed` · line 470 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 881) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 10000 * trinum d (d-13) ≤ 52*d*3^d
```

- `extra_exact` · line 485 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 506 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 522 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 528 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.0052*w*(3:ℝ)^w
```

- `rows` · line 540 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 881) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 564 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 881) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0157*(3:ℝ)^k*M
```

- `bulk_short` · line 586 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

- `low_octaves` · line 606 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `ratio_short` · line 617 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 651 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 676 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

### [`Upper.lean`](lean/unverified/Upper.lean)

**unverified (not standalone, imports `Score.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Score'

- `segment_eq` · line 8 · unverified · axioms unavailable

```lean
lemma segment_eq {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) :
    segment l w d a = ∑ i ∈ range (2^d), rough l (a+i)
```

- `s_le` · line 17 · unverified · axioms unavailable

```lean
lemma s_le {w n : ℕ} (h : n < 3^w) : (Nat.digits 3 n).sum ≤ 2*w
```

- `missed` · line 23 · unverified · axioms unavailable

```lean
lemma missed {l : List ℕ} {n : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hn : n.Prime)
    (h : ¬avoided l n) : n ∈ l
```

- `segment_upper` · line 33 · unverified · axioms unavailable

```lean
lemma segment_upper {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) (ha : ∀ p ∈ l, p < a) :
    digitSumPrimesBelow (a+2^d) ≤ digitSumPrimesBelow a + segment l w d a
```

- `initial_upper` · line 49 · unverified · axioms unavailable

```lean
lemma initial_upper {l : List ℕ} {w d : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : 2^d ≤ 3^w) :
    digitSumPrimesBelow (2^d) ≤ segment l w d 0 + l.length*(2*w)
```

### [`Verify.lean`](lean/unverified/Verify.lean)

**unverified (not standalone, imports `Finish.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Finish'

No named theorems or lemmas found.

### [`Wheel.lean`](lean/unverified/Wheel.lean)

**unverified (not standalone, imports `Low.lean`, `Tail.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Low'

- `kept_nonneg` · line 8 · unverified · axioms unavailable

```lean
lemma kept_nonneg (n : ℕ) : 0 ≤ kept n
```

- `kept_block` · line 14 · unverified · axioms unavailable

```lean
lemma kept_block (a i : ℕ) (hi : i < 729) :
    kept (729*a+i) = wt a * (lowTerm a i : ℚ) / 7^12
```

- `kept_sum` · line 32 · unverified · axioms unavailable

```lean
lemma kept_sum (m : ℕ) :
    ∑ i ∈ range (729*m), kept i ≤ (169/49 : ℚ)^6 / 4 * mass m
```

- `kept_prefix` · line 48 · unverified · axioms unavailable

```lean
lemma kept_prefix {w n : ℕ} (hw : 6 ≤ w) (hn : n ≤ 3^w) :
    ∑ i ∈ range n, kept i ≤ (n+729 : ℚ) / 4 * (169/147 : ℚ)^w
```

- `prime_major` · line 73 · unverified · axioms unavailable

```lean
lemma prime_major {p c : ℕ} (hp : p.Prime) (hc : 10 ≤ c) :
    ((Nat.digits 3 p).sum : ℚ) ≤ c + 3 / (8/7 : ℚ)^c * kept p
```

- `moment_major` · line 84 · unverified · axioms unavailable

```lean
theorem moment_major {w n c : ℕ} (hw : 6 ≤ w) (hc : 10 ≤ c) (hn : n ≤ 3^w) :
    (digitSumPrimesBelow n : ℚ) ≤
      ((range n).filter Nat.Prime).card * (c : ℚ) +
      (3 / (8/7 : ℚ)^c) * ((n+729 : ℚ) / 4 * (169/147 : ℚ)^w)
```

### [`Wide.lean`](lean/unverified/Wide.lean)

**unverified (not standalone, imports `Count.lean`, `Wheel.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Count'

- `ratio_wide` · line 6 · unverified · axioms unavailable

```lean
theorem ratio_wide (ht : ThetaBound) {w n : ℕ} (hw : 1066 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `large_blocks` · line 35 · unverified · axioms unavailable

```lean
theorem large_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^1065 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

### [`Salvage.lean`](lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `rankIndex_eq` · line 17 · unverified · axioms unavailable

```lean
theorem rankIndex_eq (j : Nat) (f : Nat → Nat) : rankIndex j f = f j
```

- `indexNat_eq` · line 32 · unverified · axioms unavailable

```lean
theorem indexNat_eq (n : Nat) : indexNat n = index n
```

- `batchJoin` · line 217 · unverified · axioms unavailable

```lean
theorem batchJoin {f : ℕ → Bool} {a m b : ℕ}
    (left : Batch f a m) (right : Batch f m b) : Batch f a b
```

- `findRange` · line 224 · unverified · axioms unavailable

```lean
private theorem findRange (e : ℕ → ℕ) (n j : ℕ) (lo : e 0 ≤ j) (hi : j < e n) :
    ∃ i < n, e i ≤ j ∧ j < e (i + 1)
```

- `coveredByRanges` · line 234 · unverified · axioms unavailable

```lean
theorem coveredByRanges {f : ℕ → Bool} {e : ℕ → ℕ} {n limit : ℕ}
    (start : e 0 = 0) (stop : e n = limit)
    (checks : Batch (checkRange f e) 0 n) : ∀ j < limit, f j = true
```

- `pairGroupChecked` · line 252 · unverified · axioms unavailable

```lean
theorem pairGroupChecked (i : ℕ) (hi : i < 57) : pairGroupCheck i = true
```

- `bigChain` · line 258 · unverified · axioms unavailable

```lean
theorem bigChain : bigPrimes.IsChain (· < ·)
```

- `bigLength` · line 262 · unverified · axioms unavailable

```lean
theorem bigLength : bigPrimes.length = 2246
```

- `oracleBatch0` · line 273 · unverified · axioms unavailable

```lean
private theorem oracleBatch0 : Batch oracleCheck 0 24
```

- `oracleBatch24` · line 280 · unverified · axioms unavailable

```lean
private theorem oracleBatch24 : Batch oracleCheck 24 48
```

- `oracleBatch48` · line 287 · unverified · axioms unavailable

```lean
private theorem oracleBatch48 : Batch oracleCheck 48 72
```

- `oracleBatch72` · line 294 · unverified · axioms unavailable

```lean
private theorem oracleBatch72 : Batch oracleCheck 72 96
```

- `oracleBatch96` · line 301 · unverified · axioms unavailable

```lean
private theorem oracleBatch96 : Batch oracleCheck 96 120
```

- `oracleBatch120` · line 308 · unverified · axioms unavailable

```lean
private theorem oracleBatch120 : Batch oracleCheck 120 144
```

- `oracleBatch144` · line 315 · unverified · axioms unavailable

```lean
private theorem oracleBatch144 : Batch oracleCheck 144 168
```

- `oracleBatch168` · line 322 · unverified · axioms unavailable

```lean
private theorem oracleBatch168 : Batch oracleCheck 168 192
```

- `oracleBatch192` · line 329 · unverified · axioms unavailable

```lean
private theorem oracleBatch192 : Batch oracleCheck 192 195
```

- `oracleClosed` · line 334 · unverified · axioms unavailable

```lean
theorem oracleClosed : ∀ j < 198704, SmallOracleRaw.test j = true
```

- `siftBatch0` · line 355 · unverified · axioms unavailable

```lean
private theorem siftBatch0 : Batch siftCheck 0 24
```

- `siftBatch24` · line 362 · unverified · axioms unavailable

```lean
private theorem siftBatch24 : Batch siftCheck 24 48
```

- `siftBatch48` · line 369 · unverified · axioms unavailable

```lean
private theorem siftBatch48 : Batch siftCheck 48 72
```

- `siftBatch72` · line 376 · unverified · axioms unavailable

```lean
private theorem siftBatch72 : Batch siftCheck 72 96
```

- `siftBatch96` · line 383 · unverified · axioms unavailable

```lean
private theorem siftBatch96 : Batch siftCheck 96 120
```

- `siftBatch120` · line 390 · unverified · axioms unavailable

```lean
private theorem siftBatch120 : Batch siftCheck 120 144
```

- `siftBatch144` · line 397 · unverified · axioms unavailable

```lean
private theorem siftBatch144 : Batch siftCheck 144 168
```

- `siftBatch168` · line 404 · unverified · axioms unavailable

```lean
private theorem siftBatch168 : Batch siftCheck 168 192
```

- `siftBatch192` · line 411 · unverified · axioms unavailable

```lean
private theorem siftBatch192 : Batch siftCheck 192 216
```

- `siftBatch216` · line 418 · unverified · axioms unavailable

```lean
private theorem siftBatch216 : Batch siftCheck 216 240
```

- `siftBatch240` · line 425 · unverified · axioms unavailable

```lean
private theorem siftBatch240 : Batch siftCheck 240 264
```

- `siftBatch264` · line 432 · unverified · axioms unavailable

```lean
private theorem siftBatch264 : Batch siftCheck 264 288
```

- `siftBatch288` · line 439 · unverified · axioms unavailable

```lean
private theorem siftBatch288 : Batch siftCheck 288 312
```

- `siftBatch312` · line 446 · unverified · axioms unavailable

```lean
private theorem siftBatch312 : Batch siftCheck 312 336
```

- `siftBatch336` · line 453 · unverified · axioms unavailable

```lean
private theorem siftBatch336 : Batch siftCheck 336 360
```

- `siftBatch360` · line 460 · unverified · axioms unavailable

```lean
private theorem siftBatch360 : Batch siftCheck 360 380
```

- `siftClosed` · line 465 · unverified · axioms unavailable

```lean
theorem siftClosed : ∀ j < 3949, sieveOK j = true
```

- `pairBatch0` · line 493 · unverified · axioms unavailable

```lean
private theorem pairBatch0 : Batch pairCheck 0 24
```

- `pairBatch24` · line 500 · unverified · axioms unavailable

```lean
private theorem pairBatch24 : Batch pairCheck 24 48
```

- `pairBatch48` · line 507 · unverified · axioms unavailable

```lean
private theorem pairBatch48 : Batch pairCheck 48 72
```

- `pairBatch72` · line 514 · unverified · axioms unavailable

```lean
private theorem pairBatch72 : Batch pairCheck 72 96
```

- `pairBatch96` · line 521 · unverified · axioms unavailable

```lean
private theorem pairBatch96 : Batch pairCheck 96 120
```

- `pairBatch120` · line 528 · unverified · axioms unavailable

```lean
private theorem pairBatch120 : Batch pairCheck 120 121
```

- `pairClosed` · line 533 · unverified · axioms unavailable

```lean
theorem pairClosed : ∀ j < 3950, piFastOK j = true
```

- `weightBatch0` · line 551 · unverified · axioms unavailable

```lean
private theorem weightBatch0 : Batch weightCheck 0 16
```

- `weightClosed` · line 556 · unverified · axioms unavailable

```lean
theorem weightClosed : ∀ j < 124, weightOK j = true
```

- `pulses_succ` · line 568 · unverified · axioms unavailable

```lean
lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1
```

- `pulses_bit` · line 577 · unverified · axioms unavailable

```lean
theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j
```

- `phase_bounds` · line 600 · unverified · axioms unavailable

```lean
lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p
```

- `divides_phase` · line 610 · unverified · axioms unavailable

```lean
lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j
```

- `progression_bit` · line 632 · unverified · axioms unavailable

```lean
lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i
```

- `pulses_lt` · line 650 · unverified · axioms unavailable

```lean
private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len)
```

- `laneSum_lt` · line 658 · unverified · axioms unavailable

```lean
private lemma laneSum_lt {w len : Nat} {f : Nat → Nat} (hf : ∀ i < len, f i < 2 ^ w) :
    laneSum w len f < 2 ^ (w * len)
```

- `laneSum_testBit` · line 676 · unverified · axioms unavailable

```lean
private lemma laneSum_testBit {w len : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < len, f i < 2 ^ w) (k : Nat) :
    (laneSum w len f).testBit k = (if k / w < len then (f (k / w)).testBit (k % w) else false)
```

- `laneMask_testBit` · line 713 · unverified · axioms unavailable

```lean
private lemma laneMask_testBit {w len : Nat} (hw : 0 < w) (k : Nat) :
    ((2 ^ w - 1) * pulses (2 * w) len).testBit k = decide (k / (2 * w) < len ∧ k % (2 * w) < w)
```

- `swarStep` · line 731 · unverified · axioms unavailable

```lean
private lemma swarStep {w len : Nat} (hw : 0 < w) {f : Nat → Nat}
    (hf : ∀ i < 2 * len, f i < 2 ^ w) :
    let x
```

- `laneSum_mod_eq` · line 789 · unverified · axioms unavailable

```lean
private lemma laneSum_mod_eq (len : Nat) (f : Nat → Nat) :
    laneSum 16 len f ≡ ∑ i ∈ range len, f i [MOD 65535]
```

- `laneSum_mod` · line 801 · unverified · axioms unavailable

```lean
private lemma laneSum_mod {len : Nat} {f : Nat → Nat}
    (hsum : ∑ i ∈ range len, f i < 65535) :
    laneSum 16 len f % 65535 = ∑ i ∈ range len, f i
```

- `eq_laneSum_one` · line 808 · unverified · axioms unavailable

```lean
private lemma eq_laneSum_one {len word : Nat} (hword : word < 2 ^ len) :
    word = laneSum 1 len (fun i => (word.testBit i).toNat)
```

- `swarPop_eq` · line 832 · unverified · axioms unavailable

```lean
theorem swarPop_eq {m w : Nat} (hm : 16 * m < 65535) (hw : w < 2 ^ (16 * m)) :
    swarPop m w = ∑ i ∈ range (16 * m), (w.testBit i).toNat
```

- `psPos` · line 901 · unverified · axioms unavailable

```lean
theorem psPos {p : Nat} (hp : p ∈ primes) : 0<p
```

- `bitHits` · line 908 · unverified · axioms unavailable

```lean
theorem bitHits {p : Nat} (hp : 0 < p) (b i : Nat) (hi : i<width) :
    ((pattern p) <<< phase b p).testBit i = true ↔ p∣b+i
```

- `bitsFold` · line 913 · unverified · axioms unavailable

```lean
theorem bitsFold (ps : List Nat) (hp : ∀ p ∈ ps, 0<p) (b i acc : Nat) (hi : i<width) :
    ((ps.foldl (fun v p => v ||| (pattern p <<< phase b p)) acc).testBit i = true) ↔
      acc.testBit i = true ∨ ∃ p ∈ ps, p∣b+i
```

- `sieveBit` · line 927 · unverified · axioms unavailable

```lean
theorem sieveBit (b i : Nat) (hi : i < width) : (sieve b).testBit i = survives (b+i)
```

- `sieveSmall` · line 932 · unverified · axioms unavailable

```lean
theorem sieveSmall (b : Nat) : sieve b < 2^width
```

- `popCorrect` · line 941 · unverified · axioms unavailable

```lean
theorem popCorrect {w : Nat} (hw : w < 2^width) :
    pop w = ∑ i ∈ range width, (w.testBit i).toNat
```

- `fullCount` · line 960 · unverified · axioms unavailable

```lean
theorem fullCount (b : Nat) : pop (sieve b) = countLen b width
```

- `partCount` · line 964 · unverified · axioms unavailable

```lean
theorem partCount (b n : Nat) (hn : n ≤ width) : pop (sieve b % 2^n) = countLen b n
```

- `countSplit` · line 975 · unverified · axioms unavailable

```lean
theorem countSplit (b u v : Nat) : countLen b (u+v) = countLen b u + countLen (b+u) v
```

- `fullBlocks` · line 982 · unverified · axioms unavailable

```lean
theorem fullBlocks (b k : Nat) :
    ((List.range k).map (fun j => pop (sieve (b+j*width)))).sum = countLen b (k*width)
```

- `segment_sound` · line 996 · unverified · axioms unavailable

```lean
theorem segment_sound (b n : Nat) : segment b n = countLen b n
```

- `meissel` · line 1009 · unverified · axioms unavailable

```lean
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card
```

- `prime_row` · line 1126 · unverified · axioms unavailable

```lean
lemma prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
    ((Nat.primesLE t).filter (p ≤ ·)).card = Nat.primeCounting t - Nat.primeCounting (p-1)
```

- `row_all` · line 1142 · unverified · axioms unavailable

```lean
private lemma row_all {p n : ℕ} (hp : 0 < p) :
    ((Nat.primesLE n).filter (p ≤ ·)).card = Nat.primeCounting n - Nat.primeCounting (p-1)
```

- `primeCount_of_rough` · line 1154 · unverified · axioms unavailable

```lean
theorem primeCount_of_rough (tab : ℕ → ℕ) (htab : ∀ n ≤ 745089, tab n=Nat.primeCounting n)
    {x : ℕ} (hx : 800 ≤ x) (hh : x ≤ 450232320)
    {big : List ℕ} (hn : big.Nodup) (he : big.toFinset = (Nat.primesLE 21220).filter (800 < ·)) :
    Nat.primeCounting x = rough x + tab 800 - 1 - (big.map (pairTerm tab x)).sum
```

- `isRough` · line 1181 · unverified · axioms unavailable

```lean
theorem isRough (hps : FactorListOk) (n : Nat) : survives n=true ↔ ∀ p∈Nat.primesLE 800, ¬p∣n
```

- `rough_range` · line 1188 · unverified · axioms unavailable

```lean
theorem rough_range (hps : FactorListOk) (n : Nat) : rough n = countLen 1 n
```

- `rough_delta` · line 1211 · unverified · axioms unavailable

```lean
theorem rough_delta (hps : FactorListOk) {a b : Nat} (ab : a ≤ b) : rough b = rough a + segment (a+1) (b-a)
```

- `rough_correct` · line 1221 · unverified · axioms unavailable

```lean
theorem rough_correct (hps : FactorListOk) (edges : ∀ j<last, edge j≤edge (j+1)) (cells : ∀ j<last, sieveOK j=true) :
    ∀ j ≤ last, phi j = rough (edge j)
```

- `shift_index` · line 1246 · unverified · axioms unavailable

```lean
theorem shift_index (q r : ℕ) : index (30*q+r) = 8*q+index r
```

- `shift_number` · line 1251 · unverified · axioms unavailable

```lean
theorem shift_number (q j : ℕ) : number (8*q+j) = 30*q+number j
```

- `wheel_step` · line 1256 · unverified · axioms unavailable

```lean
theorem wheel_step (n : ℕ) :
    (index (n+1) = index n ∧ (2 ∣ n+1 ∨ 3 ∣ n+1 ∨ 5 ∣ n+1)) ∨
    (index (n+1) = index n+1 ∧ number (index n) = n+1)
```

- `skips_composite` · line 1283 · unverified · axioms unavailable

```lean
theorem skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬ n.Prime
```

- `index_bound` · line 1288 · unverified · axioms unavailable

```lean
theorem index_bound {n b : ℕ} (h : n ≤ b) : index n < 8*(b/30+2)
```

- `light_ok` · line 1305 · unverified · axioms unavailable

```lean
theorem light_ok {n : ℕ} (hn : n≤863) : light n=true ↔ n.Prime
```

- `joinSmall` · line 1331 · unverified · axioms unavailable

```lean
theorem joinSmall {lo a b : ℕ} (h : smallValid lo a) (k : smallValid (lo+a) b) :
    smallValid lo (a+b)
```

- `sp0` · line 1337 · unverified · axioms unavailable

```lean
theorem sp0 : smallValid 0 54
```

- `sp54` · line 1339 · unverified · axioms unavailable

```lean
theorem sp54 : smallValid 54 54
```

- `sp108` · line 1341 · unverified · axioms unavailable

```lean
theorem sp108 : smallValid 108 54
```

- `sp162` · line 1343 · unverified · axioms unavailable

```lean
theorem sp162 : smallValid 162 54
```

- `sp216` · line 1345 · unverified · axioms unavailable

```lean
theorem sp216 : smallValid 216 54
```

- `sp270` · line 1347 · unverified · axioms unavailable

```lean
theorem sp270 : smallValid 270 54
```

- `sp324` · line 1349 · unverified · axioms unavailable

```lean
theorem sp324 : smallValid 324 54
```

- `sp378` · line 1351 · unverified · axioms unavailable

```lean
theorem sp378 : smallValid 378 54
```

- `sp432` · line 1353 · unverified · axioms unavailable

```lean
theorem sp432 : smallValid 432 54
```

- `sp486` · line 1355 · unverified · axioms unavailable

```lean
theorem sp486 : smallValid 486 54
```

- `sp540` · line 1357 · unverified · axioms unavailable

```lean
theorem sp540 : smallValid 540 54
```

- `sp594` · line 1359 · unverified · axioms unavailable

```lean
theorem sp594 : smallValid 594 54
```

- `sp648` · line 1361 · unverified · axioms unavailable

```lean
theorem sp648 : smallValid 648 54
```

- `sp702` · line 1363 · unverified · axioms unavailable

```lean
theorem sp702 : smallValid 702 54
```

- `sp756` · line 1365 · unverified · axioms unavailable

```lean
theorem sp756 : smallValid 756 54
```

- `sp810` · line 1367 · unverified · axioms unavailable

```lean
theorem sp810 : smallValid 810 54
```

- `smallPrimeDvd` · line 1369 · unverified · axioms unavailable

```lean
theorem smallPrimeDvd (p : ℕ) (bound : p≤863) (hp : p.Prime) : p ∣ radical
```

- `quick_ok` · line 1378 · unverified · axioms unavailable

```lean
theorem quick_ok {n : ℕ} (hn : n ≤ 745089) : quick n=true ↔ n.Prime
```

- `rawQuickAgree` · line 1411 · unverified · axioms unavailable

```lean
lemma rawQuickAgree {n : Nat} : SmallOracleRaw.quick n = quick n
```

- `rawStepAgree` · line 1417 · unverified · axioms unavailable

```lean
private theorem rawStepAgree (j : Nat) : SmallOracleRaw.test j = step j
```

- `allrowsFrom` · line 1421 · unverified · axioms unavailable

```lean
theorem allrowsFrom (rawOK : ∀ j,0≤j → j<198704 → SmallOracleRaw.test j=true) : covered 0 198704
```

- `fast_correct_of` · line 1425 · unverified · axioms unavailable

```lean
theorem fast_correct_of (allrows : covered 0 198704) (n : ℕ) (bound : n ≤ 745089) : fast n = Nat.primeCounting n
```

- `sameWheelCount` · line 1450 · unverified · axioms unavailable

```lean
private theorem sameWheelCount (n : ℕ) : WheelTableA590.fast n = HonestPi.fast n
```

- `smallPi_of` · line 1458 · unverified · axioms unavailable

```lean
theorem smallPi_of (rawOK : ∀ j,0≤j → j<198704 → SmallOracleRaw.test j=true) (n : Nat) (h : n≤745089) :
    WheelTableA590.fast n=Nat.primeCounting n
```

- `purePrimeList` · line 1466 · unverified · axioms unavailable

```lean
theorem purePrimeList : (List.range 801).filter SmallOracleRaw.quick = primes
```

- `factorsOK` · line 1470 · unverified · axioms unavailable

```lean
theorem factorsOK : FactorListOk
```

- `groupedAux` · line 1485 · unverified · axioms unavailable

```lean
theorem groupedAux {x f r : Nat} {ps : List Nat} (ok : tags f r ps = true) :
    FastGroupBench.sumOne x ps r = (ps.map (pairTerm WheelTableA590.fast x)).sum
```

- `groupSmall` · line 1494 · unverified · axioms unavailable

```lean
theorem groupSmall (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n=Nat.primeCounting n) {x f r : Nat} {ps : List Nat} (ok : tags f r ps = true) (sx : x < f*f) :
    (ps.map (pairTerm WheelTableA590.fast x)).sum=0
```

- `groupCorrect` · line 1507 · unverified · axioms unavailable

```lean
theorem groupCorrect (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n=Nat.primeCounting n) (x f r : Nat) (ps : List Nat) (ok : tags f r ps = true) :
    (if x<f*f then 0 else FastGroupBench.sumOne x ps r) = (ps.map (pairTerm WheelTableA590.fast x)).sum
```

- `allPairTags` · line 1518 · unverified · axioms unavailable

```lean
private theorem allPairTags {i : ℕ} (hi : i < 57) :
    tags ((primeGroup i).headD 0) (139 + 40 * i) (primeGroup i) = true
```

- `bigNodup` · line 1522 · unverified · axioms unavailable

```lean
theorem bigNodup : bigPrimes.Nodup
```

- `bigSet` · line 1526 · unverified · axioms unavailable

```lean
theorem bigSet (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) :
    bigPrimes.toFinset = (Nat.primesLE 21220).filter (800 < ·)
```

- `sumGroups` · line 1555 · unverified · axioms unavailable

```lean
private theorem sumGroups (f w : ℕ → ℕ) (g : ℕ → List ℕ) (groups : List ℕ)
    (check : ∀ i ∈ groups, f i = ((g i).map w).sum) :
    (groups.map f).sum = ((groups.flatMap g).map w).sum
```

- `pairSum` · line 1564 · unverified · axioms unavailable

```lean
theorem pairSum (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n)
    (x : ℕ) : FastGroupBench.allS x = (bigPrimes.map (pairTerm WheelTableA590.fast x)).sum
```

- `rawEdge_step` · line 1577 · unverified · axioms unavailable

```lean
private theorem rawEdge_step (k : ℕ) : 1≤rawEdge k ∧ rawEdge k≤rawEdge (k+1)
```

- `knotStepAt` · line 1606 · unverified · axioms unavailable

```lean
private theorem knotStepAt : ∀ i : Fin last, knotIndex i ≤ knotIndex (i+1:ℕ)
```

- `knotStep` · line 1609 · unverified · axioms unavailable

```lean
private theorem knotStep (i : ℕ) :
    knotIndex (min i last) ≤ knotIndex (min (i+1) last)
```

- `edge_step` · line 1616 · unverified · axioms unavailable

```lean
theorem edge_step (i : ℕ) : 1 ≤ edge i ∧ edge i ≤ edge (i+1)
```

- `edge_ceiling` · line 1620 · unverified · axioms unavailable

```lean
theorem edge_ceiling {k : ℕ} (h : k≤last) : edge k≤450232320
```

- `log_seven_bounds_aux` · line 1632 · unverified · axioms unavailable

```lean
private lemma log_seven_bounds_aux :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150
```

- `two_mul_div_add_le_log_one_add` · line 1646 · unverified · axioms unavailable

```lean
theorem two_mul_div_add_le_log_one_add {d : ℝ} (hd : 0 ≤ d) :
    2 * d / (2 + d) ≤ Real.log (1 + d)
```

- `log_one_add_le_mul_div` · line 1680 · unverified · axioms unavailable

```lean
theorem log_one_add_le_mul_div {d : ℝ} (hd : 0 ≤ d) :
    Real.log (1 + d) ≤ d * (2 + d) / (2 * (1 + d))
```

- `logAnchors_valid` · line 1740 · unverified · axioms unavailable

```lean
private lemma logAnchors_valid :
    ∀ x ∈ logAnchors, 0 < x.1 ∧ 0 < x.2.1 ∧
      (x.2.2.1 : ℝ) / logScale ≤ Real.log ((x.1 : ℝ) / x.2.1) ∧
      Real.log ((x.1 : ℝ) / x.2.1) ≤ (x.2.2.2 : ℝ) / logScale
```

- `pickAnchorAux_spec` · line 1854 · unverified · axioms unavailable

```lean
private lemma pickAnchorAux_spec (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat)
    (L : List (Nat × Nat × Nat × Nat))
    (hcur_mem : cur ∈ logAnchors) (hcur_le : cur.1 * bp2 ≤ a * cur.2.1)
    (hL : ∀ x ∈ L, x ∈ logAnchors) :
    let res
```

- `logRatBounds_correct` · line 1890 · unverified · axioms unavailable

```lean
theorem logRatBounds_correct {a b : Nat} (hb : 1 ≤ b) (hab : b ≤ a) :
    ((logRatLo a b : ℝ) / logScale) ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ ((logRatHi a b : ℝ) / logScale)
```

- `intLogs` · line 1999 · unverified · axioms unavailable

```lean
theorem intLogs {n : Nat} (hn : 1≤n) : ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*log n ∧ (logScale:ℝ)*log n ≤ (logRatBounds n 1).2
```

- `theta_increment` · line 2013 · unverified · axioms unavailable

```lean
theorem theta_increment {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) :
    (Nat.primeCounting b - Nat.primeCounting a : ℝ) * log a ≤ theta b - theta a ∧
    theta b - theta a ≤ (Nat.primeCounting b - Nat.primeCounting a : ℝ)*log b
```

- `mark_step` · line 2053 · unverified · axioms unavailable

```lean
theorem mark_step (scale : ℕ) {a b : Mark} {L U : ℕ} (hs : a.Sound scale)
    (ha : 1 ≤ a.n) (hab : a.n ≤ b.n) (hc : b.count = Nat.primeCounting b.n)
    (hL : (L:ℝ) ≤ scale * log a.n) (hU : (scale:ℝ) * log b.n ≤ U)
    (hl : b.lower ≤ a.lower + (b.count-a.count)*L)
    (hu : a.upper + (b.count-a.count)*U ≤ b.upper) : b.Sound scale
```

- `theta_between` · line 2075 · unverified · axioms unavailable

```lean
theorem theta_between {scale : ℕ} (sc : 0 < scale) {a b : Mark} (sa : a.Sound scale) (sb : b.Sound scale)
    (hl : 199*scale*b.n ≤ 200*a.lower) (hh : 200*b.upper ≤ 201*scale*a.n) {x : ℝ}
    (ha : a.n ≤ x) (hb : x ≤ b.n) : (199/200:ℝ)*x ≤ theta x ∧ theta x ≤ (201/200:ℝ)*x
```

- `scan_sound` · line 2100 · unverified · axioms unavailable

```lean
theorem scan_sound
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (logs : ∀ {n : Nat}, 1≤n → ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*log n ∧
      (logScale:ℝ)*log n ≤ (logRatBounds n 1).2)
    (edges : ∀ k<last, 1≤edge k ∧ edge k≤edge (k+1)) {j len l u v w : Nat}
    (start : (mark j l u).Sound logScale) (hi : j+len≤last)
    (done : scan j len l u = (v,w,true)) :
    (mark (j+len) v w).Sound logScale ∧ ∀ x : ℝ, edge j < x → x ≤ edge (j+len) →
      500000 ≤ x → (199/200:ℝ)*x ≤ theta x ∧ theta x ≤ (201/200:ℝ)*x
```

- `finite_theta_of_counts` · line 2155 · unverified · axioms unavailable

```lean
theorem finite_theta_of_counts
    (weights : ∀ i < 124, weightOK i = true)
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (logs : ∀ {n : Nat}, 1≤n → ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*Real.log n ∧
      (logScale:ℝ)*Real.log n ≤ (logRatBounds n 1).2)
    (edges : ∀ k<last, 1≤edge k ∧ edge k≤edge (k+1)) {x : ℝ}
    (hx : 500000≤x) (hh : x≤450000000) : (199/200:ℝ)*x≤theta x ∧ theta x≤(201/200:ℝ)*x
```

- `recoveredCount` · line 2198 · unverified · axioms unavailable

```lean
theorem recoveredCount
    (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) {n : Nat} (ha : 800≤n) (hb : n≤450232320) :
    Nat.primeCounting n = A165660Meissel.rough n + 139 - 1 - FastGroupBench.allS n
```

- `undoPairSum` · line 2209 · unverified · axioms unavailable

```lean
private theorem undoPairSum {c pairs rough : Nat} (h : c+1+pairs=rough+139) :
    c = rough+139-1-pairs
```

- `grid_counts` · line 2213 · unverified · axioms unavailable

```lean
theorem grid_counts
    (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) (sift : ∀ k<last, sieveOK k=true) (pairs : ∀ k≤last, piFastOK k=true) :
    ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k)
```

- `smallPi` · line 2232 · unverified · axioms unavailable

```lean
theorem smallPi (n : ℕ) (hn : n ≤ 745089) : WheelTableA590.fast n = Nat.primeCounting n
```

- `certified_grid_counts` · line 2235 · unverified · axioms unavailable

```lean
theorem certified_grid_counts {k : ℕ} (hk : k ≤ last) :
    piCount k = Nat.primeCounting (edge k)
```

- `finite_theta` · line 2239 · unverified · axioms unavailable

```lean
theorem finite_theta {x : ℝ} (hx : 500000 ≤ x) (hh : x ≤ 450000000) :
    |Chebyshev.theta x - x| ≤ x / 200
```

- `pack_add_length` · line 2263 · unverified · axioms unavailable

```lean
private theorem pack_add_length (b m n : ℕ) (f : ℕ → ℕ) :
    pack b (m + n) f = pack b m f + b ^ m * pack b n (fun i ↦ f (m + i))
```

- `floorPrefix_mul` · line 2272 · unverified · axioms unavailable

```lean
theorem floorPrefix_mul {b d : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (b - 1) * pack b n (fun i ↦ i / d) +
      b ^ d * (∑ j ∈ range (n / d), (b ^ d) ^ j) = n / d * b ^ n
```

- `floorBlock_decompose` · line 2302 · unverified · axioms unavailable

```lean
theorem floorBlock_decompose {b d : ℕ} (hb : 0 < b) (hd : 0 < d) (lo n : ℕ) :
    pack b n (fun i ↦ (lo + i) / d) =
      lo / d * (∑ j ∈ range n, b ^ j) +
        pack b (lo % d + n) (fun i ↦ i / d) / b ^ (lo % d)
```

- `floorPrefix_correct` · line 2327 · unverified · axioms unavailable

```lean
theorem floorPrefix_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (n : ℕ) :
    floorPrefix b d n = pack b n (fun i ↦ i / d)
```

- `floorBlock_correct` · line 2338 · unverified · axioms unavailable

```lean
theorem floorBlock_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
    floorBlock b d lo n = pack b n (fun i ↦ (lo + i) / d)
```

- `floorBlock_mul` · line 2348 · unverified · axioms unavailable

```lean
theorem floorBlock_mul {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
    (b - 1) * pack b n (fun i ↦ (lo + i) / d) + lo / d + floorJumps b d lo n =
      (lo + n) / d * b ^ n
```

- `jumpWord_correct` · line 2391 · unverified · axioms unavailable

```lean
theorem jumpWord_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
    jumpWord w d lo n = floorJumps (2 ^ w) d lo n
```

- `signedPack_cons` · line 2410 · unverified · axioms unavailable

```lean
private theorem signedPack_cons (c : Kernel) (t : ℕ × ℤ) (b lo n : ℕ) :
    signedPack b n (fun i ↦ value (t :: c) (lo + i)) =
      t.2 * (pack b n (fun i ↦ (lo + i) / t.1) : ℤ) +
      signedPack b n (fun i ↦ value c (lo + i))
```

- `kernelBlock_mul` · line 2417 · unverified · axioms unavailable

```lean
theorem kernelBlock_mul (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w) (lo n : ℕ) :
    (((2 : ℤ) ^ w) - 1) * signedPack (2 ^ w) n (fun i ↦ value c (lo + i)) +
      value c lo + jumps c w lo n = value c (lo + n) * (2 : ℤ) ^ (w * n)
```

- `kernelWord_correct` · line 2442 · unverified · axioms unavailable

```lean
theorem kernelWord_correct (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ}
    (hw : 0 < w) (lo n : ℕ) :
    kernelWord c w lo n = signedPack (2 ^ w) n (fun i ↦ value c (lo + i))
```

- `value_bounds` · line 2461 · unverified · axioms unavailable

```lean
theorem value_bounds (c : Kernel) (k : ℕ) :
    -(mass c * k : ℤ) ≤ value c k ∧ value c k ≤ mass c * k
```

- `signedPack_add_length` · line 2477 · unverified · axioms unavailable

```lean
private theorem signedPack_add_length (b m n : ℕ) (f : ℕ → ℤ) :
    signedPack b (m+n) f =
      signedPack b m f + (b:ℤ)^m * signedPack b n (fun i ↦ f (m+i))
```

- `signedPack_bounds` · line 2486 · unverified · axioms unavailable

```lean
private theorem signedPack_bounds {b : ℕ} (hb : 0 < b) (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i < n, -((b : ℤ) - 1) ≤ 2 * f i ∧ 2 * f i ≤ (b : ℤ) - 1) :
    -((b:ℤ)^n - 1) ≤ 2 * signedPack b n f ∧ 2 * signedPack b n f ≤ (b:ℤ)^n - 1
```

- `geom_double` · line 2512 · unverified · axioms unavailable

```lean
private theorem geom_double (g n : ℕ) : (∑ j ∈ range (n+n), (2 ^ g : ℕ)^j) =
    (∑ j ∈ range n, (2 ^ g : ℕ)^j) + ((∑ j ∈ range n, (2 ^ g : ℕ)^j) <<< (g*n))
```

- `pulseAux_correct` · line 2520 · unverified · axioms unavailable

```lean
theorem pulseAux_correct (g fuel n : ℕ) (h : n < 2^fuel) :
    pulseAux g fuel n = ∑ j ∈ range n, (2 ^ g : ℕ)^j
```

- `quickJump_correct` · line 2548 · unverified · axioms unavailable

```lean
theorem quickJump_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
    quickJump w d lo n = jumpWord w d lo n
```

- `fastWord_correct` · line 2561 · unverified · axioms unavailable

```lean
theorem fastWord_correct (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w)
    (lo n : ℕ) : fastWord c w lo n = signedPack (2^w) n (fun i ↦ value c (lo+i))
```

- `floor_cross_le` · line 2576 · unverified · axioms unavailable

```lean
private theorem floor_cross_le (a b d : ℕ) (hd : 0 < d) :
    a * (b / d) ≤ b * (a / d + 1)
```

- `cross_error` · line 2585 · unverified · axioms unavailable

```lean
theorem cross_error (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) (k q : ℕ) :
    |(q:ℤ)*value c k - (k:ℤ)*value c q| ≤ mass c * ((q:ℤ)+k)
```

- `log_seven_bounds` · line 2626 · unverified · axioms unavailable

```lean
private lemma log_seven_bounds :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150
```

- `T_nat_bounds` · line 2642 · unverified · axioms unavailable

```lean
private lemma T_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n ∧
    T n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n
```

- `T_stirling` · line 2674 · unverified · axioms unavailable

```lean
private lemma T_stirling {x : ℝ} (hx : 1 ≤ x) :
    |T x - (x * Real.log x - x + 1)| ≤ Real.log x
```

- `floor_div_natCast_eq` · line 2714 · unverified · axioms unavailable

```lean
private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k
```

- `T_eq_sum_psi` · line 2733 · unverified · axioms unavailable

```lean
private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ k ∈ Icc 1 ⌊x⌋₊, ψ (x / k)
```

- `T_div_eq_sum_dvd` · line 2787 · unverified · axioms unavailable

```lean
private lemma T_div_eq_sum_dvd {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T (x / d) = ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => d ∣ k), ψ (x / k)
```

- `abel_sum_Icc` · line 2812 · unverified · axioms unavailable

```lean
private lemma abel_sum_Icc (h a : ℕ → ℝ) (N : ℕ) (h0 : h 0 = 0) (ha : a (N + 1) = 0) :
    ∑ k ∈ Icc 1 N, (h k - h (k - 1)) * a k =
      ∑ k ∈ Icc 1 N, h k * (a k - a (k + 1))
```

- `evalH_cons_aux` · line 2833 · unverified · axioms unavailable

```lean
private lemma evalH_cons_aux (L : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
    L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) init =
      init + L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) 0
```

- `evalH_eq_sum` · line 2843 · unverified · axioms unavailable

```lean
private lemma evalH_eq_sum (L : List (ℕ × ℤ)) (k : ℕ) :
    evalH L k = (L.map (fun p => p.2 * ((k / p.1 : ℕ) : ℤ))).sum
```

- `evalH_zero` · line 2852 · unverified · axioms unavailable

```lean
private lemma evalH_zero (L : List (ℕ × ℤ)) : evalH L 0 = 0
```

- `evalH_sub_pred` · line 2858 · unverified · axioms unavailable

```lean
private lemma evalH_sub_pred (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {k : ℕ} (hk : 1 ≤ k) :
    evalH L k - evalH L (k - 1) =
      (L.map (fun p => if p.1 ∣ k then p.2 else 0)).sum
```

- `evalH_add` · line 2901 · unverified · axioms unavailable

```lean
private lemma evalH_add (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (k : ℕ) :
    evalH L (k + D) = evalH L k + evalH L D
```

- `evalH_periodic` · line 2918 · unverified · axioms unavailable

```lean
private lemma evalH_periodic (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L (k + D) = evalH L k
```

- `evalH_mod` · line 2923 · unverified · axioms unavailable

```lean
private lemma evalH_mod (L : List (ℕ × ℤ)) (D : ℕ) (_hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L k = evalH L (k % D)
```

- `list_sum_T_eq_abel` · line 2938 · unverified · axioms unavailable

```lean
private lemma list_sum_T_eq_abel (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {x : ℝ} (hx : 0 ≤ x) :
    (L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum =
      ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH L k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))))
```

- `list_mul_bal_aux` · line 2993 · unverified · axioms unavailable

```lean
private lemma list_mul_bal_aux (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) :
    (D : ℝ) * (L.map (fun p => (p.2 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * ((D / p.1 : ℕ) : ℤ))).sum : ℝ)
```

- `list_sum_T_stirling` · line 3012 · unverified · axioms unavailable

```lean
private lemma list_sum_T_stirling (L : List (ℕ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0)
    {x : ℝ} (hx : (D : ℝ) ≤ x) :
    |(L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
      ((-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x + (sumC L : ℝ))| ≤
      (l1C L : ℝ) * Real.log x
```

- `upList_dvd` · line 3101 · unverified · axioms unavailable

```lean
private lemma upList_dvd : ∀ p ∈ upList, 0 < p.1 ∧ p.1 ∣ 2520
```

- `upList_bal` · line 3102 · unverified · axioms unavailable

```lean
private lemma upList_bal : evalH upList 2520 = 0
```

- `upList_sumC` · line 3103 · unverified · axioms unavailable

```lean
private lemma upList_sumC : sumC upList = -34
```

- `upList_l1C` · line 3104 · unverified · axioms unavailable

```lean
private lemma upList_l1C : l1C upList = 250
```

- `upList_h_nonneg` · line 3107 · unverified · axioms unavailable

```lean
private lemma upList_h_nonneg : ∀ k : Fin 2520, 0 ≤ evalH upList k.val
```

- `upList_h_ge_7` · line 3110 · unverified · axioms unavailable

```lean
private lemma upList_h_ge_7 : ∀ k : Fin 36, 1 ≤ k.val → 7 ≤ evalH upList k.val
```

- `log_eq_2357` · line 3122 · unverified · axioms unavailable

```lean
private lemma log_eq_2357 {d : ℕ} (h : d = 2 ^ v2 d * 3 ^ v3 d * 5 ^ v5 d * 7 ^ v7 d) :
    Real.log (d : ℝ) = (v2 d : ℝ) * Real.log 2 + (v3 d : ℝ) * Real.log 3 +
      (v5 d : ℝ) * Real.log 5 + (v7 d : ℝ) * Real.log 7
```

- `coeff_decomp` · line 3132 · unverified · axioms unavailable

```lean
private lemma coeff_decomp (L : List (ℕ × ℤ))
    (hfac : ∀ p ∈ L, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1) :
    (-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) =
      (-(L.map (fun p => (p.2 : ℝ) * (v2 p.1 : ℝ) / p.1)).sum) * Real.log 2 +
      (-(L.map (fun p => (p.2 : ℝ) * (v3 p.1 : ℝ) / p.1)).sum) * Real.log 3 +
      (-(L.map (fun p => (p.2 : ℝ) * (v5 p.1 : ℝ) / p.1)).sum) * Real.log 5 +
      (-(L.map (fun p => (p.2 : ℝ) * (v7 p.1 : ℝ) / p.1)).sum) * Real.log 7
```

- `upList_fac` · line 3157 · unverified · axioms unavailable

```lean
private lemma upList_fac :
    ∀ p ∈ upList, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1
```

- `sum_rat_mul_aux` · line 3161 · unverified · axioms unavailable

```lean
private lemma sum_rat_mul_aux (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) :
    (2520 : ℝ) * (L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum : ℝ)
```

- `sum_rat_eq` · line 3180 · unverified · axioms unavailable

```lean
private lemma sum_rat_eq (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) (val : ℤ)
    (hcheck : (L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum = val) :
    (-(L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum) = -(val : ℝ) / 2520
```

- `upList_A_le` · line 3188 · unverified · axioms unavailable

```lean
private lemma upList_A_le :
    -(upList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum ≤ (7.18550 : ℝ)
```

- `psi_div_diff_nonneg` · line 3203 · unverified · axioms unavailable

```lean
private lemma psi_div_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ψ (x / k) - ψ (x / (k + 1 : ℕ))
```

- `sum_psi_diff_telescope` · line 3210 · unverified · axioms unavailable

```lean
private lemma sum_psi_diff_telescope (x : ℝ) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (ψ (x / k) - ψ (x / (k + 1 : ℕ))) = ψ x - ψ (x / (M + 1 : ℕ))
```

- `psi_step_upper` · line 3218 · unverified · axioms unavailable

```lean
private lemma psi_step_upper {x : ℝ} (hx : 2520 ≤ x) :
    ψ x - ψ (x / 36) ≤ 1.02650 * x + 36 * Real.log x
```

- `psi_upper` · line 3258 · unverified · axioms unavailable

```lean
theorem psi_upper {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ 1.05583 * x + 7 * (Real.log x) ^ 2 + 1700
```

- `dividesBlock_sound` · line 3359 · unverified · axioms unavailable

```lean
private theorem dividesBlock_sound {v a k m : ℕ} (hc : dividesBlock v a k = true)
    (hm : a < m) (hk : m ≤ a + k) : m ∣ v
```

- `valid_sound` · line 3447 · unverified · axioms unavailable

```lean
private theorem valid_sound {rs : List (ℕ × ℕ)} {a u m : ℕ} (hc : valid a u rs = true)
    (prev : ∀ k, 1 ≤ k → k ≤ a → k ∣ u) (hm : a < m) (hmax : m ≤ 8192) :
    ∃ v : ℕ, 0 < v ∧ Nat.lcmUpto m ∣ v ∧ 694 * (v.log2 + 1) ≤ 1100 * m
```

- `checked` · line 3471 · unverified · axioms unavailable

```lean
private theorem checked : valid 0 1 rows = true
```

- `finite_cap` · line 3473 · unverified · axioms unavailable

```lean
private theorem finite_cap {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8192) :
    psi x ≤ 11 / 10 * x
```

- `psi_le_eleven_tenths` · line 3497 · unverified · axioms unavailable

```lean
theorem psi_le_eleven_tenths {x : ℝ} (hx : 0 ≤ x) : psi x ≤ 11 / 10 * x
```

- `telescope_from` · line 3544 · unverified · axioms unavailable

```lean
private theorem telescope_from (x : ℝ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    ∑ k ∈ Icc 1 m, (if l≤k then psi (x/k) - psi (x/(k+1:ℕ)) else 0) =
      (if l ≤ m then psi (x/l) - psi (x/(m+1:ℕ)) else 0)
```

- `weighted_level` · line 3557 · unverified · axioms unavailable

```lean
theorem weighted_level (s : Steps) (hs : ∀ a ∈ s, 1≤a.1) {x : ℝ} (hx : 0≤x)
    (C : ℝ) (hc : ∀ y : ℝ, 0≤y → psi y ≤ C*y) (m : ℕ) :
    ∑ k ∈ Icc 1 m, ((level s k : ℝ) * (psi (x/k)-psi (x/(k+1:ℕ)))) ≤
      C*x*(cost s : ℝ)
```

- `divCast_bounds` · line 3596 · unverified · axioms unavailable

```lean
private theorem divCast_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1
```

- `sum16_bounds` · line 3606 · unverified · axioms unavailable

```lean
theorem sum16_bounds {a b : ℕ} (hb : 0 < b) (hab : 3*a ≤ b) :
    (sum16 a b : ℝ) ≤ scale * log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ∧
    (scale:ℝ) * log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ≤ sum16 a b + 21
```

- `log_bounds` · line 3663 · unverified · axioms unavailable

```lean
theorem log_bounds {n : ℕ} (hn : 0 < n) :
    (logLow n : ℝ) ≤ scale * log n ∧ (scale : ℝ) * log n ≤ logHigh n
```

- `point_stirling` · line 3706 · unverified · axioms unavailable

```lean
private theorem point_stirling {d : ℕ} {x : ℝ} (hd : 0<d) (hx : d≤x) :
    |T (x/d) - ((x*log x-x)/d - x * (log d/d))| ≤ 1 + log x
```

- `kernel_stirling` · line 3721 · unverified · axioms unavailable

```lean
theorem kernel_stirling (c : Kernel) (x : ℝ) (hc : ∀ t∈c, 0<t.1 ∧ (t.1:ℝ)≤x) :
    |factorialKernel c x - ((x*log x-x)*reciprocal c - x*logMoment c)| ≤
      mass c * (1+log x)
```

- `abel_kernel` · line 3741 · unverified · axioms unavailable

```lean
theorem abel_kernel (c : Kernel) (hc : ∀ t∈c, 0<t.1) {x : ℝ} (hx : 0≤x) :
    factorialKernel c x = ∑ k∈Icc 1 ⌊x⌋₊, (value c k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ)))
```

- `total_mass` · line 3745 · unverified · axioms unavailable

```lean
theorem total_mass {x : ℝ} (_hx : 0≤x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (psi (x/k)-psi (x/(k+1:ℕ))) = psi x
```

- `frac_center` · line 3755 · unverified · axioms unavailable

```lean
private theorem frac_center (k : ℕ) {d : ℕ} (hd : 0<d) :
    |((k/d:ℕ):ℝ)-(k:ℝ)/d+1/2| ≤ 1/2
```

- `centered_bound` · line 3764 · unverified · axioms unavailable

```lean
private theorem centered_bound (c : Kernel) (hc : ∀ t ∈ c, 0<t.1) (k : ℕ) :
    |(value c k:ℝ) - k*reciprocal c + (totalCoeff c:ℝ)/2| ≤ mass c/2
```

- `log_cost` · line 3784 · unverified · axioms unavailable

```lean
private theorem log_cost {x : ℝ} (hx : 450000000 ≤ x) :
    1 + log x ≤ 22*x/450000000
```

- `zdiv_bounds` · line 3806 · unverified · axioms unavailable

```lean
private theorem zdiv_bounds (a : ℤ) {d : ℕ} (hd : 0<d) :
    ((a/(d:ℤ):ℤ):ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d ≤ ((a/(d:ℤ):ℤ):ℝ)+1
```

- `s_bounds` · line 3816 · unverified · axioms unavailable

```lean
private theorem s_bounds (c : Kernel) (hc : ∀ t∈c, 0<t.1) :
    (lowerS c : ℝ) ≤ (10000000000000000:ℝ)*reciprocal c ∧
       (10000000000000000:ℝ)*reciprocal c ≤ lowerS c + (c.length:ℝ)
```

- `signedBounds_correct` · line 3831 · unverified · axioms unavailable

```lean
private theorem signedBounds_correct (c : Kernel) (hc : ∀ t∈c, 0<t.1)
    (l u : ℕ → ℤ) (v : ℕ → ℝ) (hv : ∀ t∈c, (l t.1 : ℝ) ≤ v t.1 ∧ v t.1 ≤ u t.1) :
    ((signedBounds c l u).1:ℝ) ≤ (c.map (fun t ↦ (t.2:ℝ)*v t.1/t.1)).sum ∧
      (c.map (fun t ↦ (t.2:ℝ)*v t.1/t.1)).sum ≤ ((signedBounds c l u).2:ℝ)
```

- `pulseCast` · line 3869 · unverified · axioms unavailable

```lean
private theorem pulseCast (n : ℕ) :
    (pulses 12 n : ℤ) = ∑ i ∈ range n, (4096 : ℤ) ^ i
```

- `digitMask_bit` · line 3878 · unverified · axioms unavailable

```lean
private theorem digitMask_bit {n i : ℕ} (hi : i < n) :
    (digitMask n).testBit (12 * i + 11) = true
```

- `packLanes` · line 3886 · unverified · axioms unavailable

```lean
private theorem packLanes (n : ℕ) (g : ℕ → ℤ) (hg : ∀ j < n, 0 ≤ g j) :
    (signedPack 4096 n g).toNat = laneSum 12 n (fun j ↦ (g j).toNat)
```

- `digitLower` · line 3897 · unverified · axioms unavailable

```lean
private theorem digitLower {n : ℕ} {g : ℕ → ℤ}
    (hg : ∀ i < n, 0 ≤ g i ∧ g i < 4096)
    (h : (signedPack 4096 n g).toNat &&& digitMask n = digitMask n) {i : ℕ} (hi : i < n) :
    2048 ≤ g i
```

- `affPack` · line 3918 · unverified · axioms unavailable

```lean
private theorem affPack (n : ℕ) (f : ℕ → ℤ) (a b : ℤ) :
    signedPack 4096 n (fun i ↦ a + b * f i) =
      a * (pulses 12 n : ℤ) + b * signedPack 4096 n f
```

- `bitBand_sound` · line 3934 · unverified · axioms unavailable

```lean
theorem bitBand_sound (lower upper : ℤ) (n : ℕ) (f : ℕ → ℤ)
    (hl : -64 ≤ lower ∧ lower ≤ 63) (hu : -64 ≤ upper ∧ upper ≤ 63)
    (hf : ∀ i < n, -1000 ≤ f i ∧ f i ≤ 1000)
    (checked : bitBand lower upper n (signedPack 4096 n f) = true) (i : ℕ) (hi : i < n) :
    lower ≤ f i ∧ f i ≤ upper
```

- `coeffs_pos` · line 3972 · unverified · axioms unavailable

```lean
theorem coeffs_pos : ∀ t ∈ coeffs, 0<t.1
```

- `coeffs_le_D` · line 3975 · unverified · axioms unavailable

```lean
theorem coeffs_le_D : ∀ t ∈ coeffs, t.1 ≤ D
```

- `coeffs_mass` · line 3978 · unverified · axioms unavailable

```lean
theorem coeffs_mass : mass coeffs = 562
```

- `coeffs_sum` · line 3981 · unverified · axioms unavailable

```lean
theorem coeffs_sum : totalCoeff coeffs = -2
```

- `trueKernel_stirling` · line 3986 · unverified · axioms unavailable

```lean
theorem trueKernel_stirling {x : ℝ} (hx : (D:ℝ)≤x) :
    |trueKernel x - x*slope| ≤ ((mass coeffs:ℝ)+|correction|)*(1+log x)
```

- `trueKernel_abel` · line 4002 · unverified · axioms unavailable

```lean
theorem trueKernel_abel {x : ℝ} (hx : 0≤x) :
    trueKernel x = ∑ k∈Icc 1 ⌊x⌋₊, floorReal k*(psi (x/k)-psi (x/(k+1:ℕ)))
```

- `diff_bound` · line 4017 · unverified · axioms unavailable

```lean
private theorem diff_bound {d : ℕ} (hd : 0<d) :
    (lowDiff d : ℝ) ≤ scale*(log D-log d) ∧ scale*(log D-log d) ≤ highDiff d
```

- `slope_expand` · line 4024 · unverified · axioms unavailable

```lean
private theorem slope_expand (c : Kernel) :
    (c.map (fun t ↦ (t.2:ℝ)*((scale:ℝ)*(log D-log t.1))/t.1)).sum =
      scale*(reciprocal c*log D - logMoment c)
```

- `log2_scaled` · line 4034 · unverified · axioms unavailable

```lean
private theorem log2_scaled : sum16 1 3 = 6931471805599446
```

- `logD_scaled` · line 4035 · unverified · axioms unavailable

```lean
private theorem logD_scaled : logLow D = 68232861223556799
```

- `logD_scaled_hi` · line 4036 · unverified · axioms unavailable

```lean
private theorem logD_scaled_hi : logHigh D = 68232861223557009
```

- `litLow_correct` · line 4045 · unverified · axioms unavailable

```lean
private theorem litLow_correct (d : ℕ) : logLow d = litLow d
```

- `diffLo_eq` · line 4049 · unverified · axioms unavailable

```lean
private theorem diffLo_eq : lowDiff = fastDiffLo
```

- `diffHi_eq` · line 4055 · unverified · axioms unavailable

```lean
private theorem diffHi_eq : highDiff = fastDiffHi
```

- `kernel_slope_sum` · line 4063 · unverified · axioms unavailable

```lean
private theorem kernel_slope_sum : lowerS coeffs = -2840896594
```

- `kernel_len` · line 4066 · unverified · axioms unavailable

```lean
private theorem kernel_len : coeffs.length = 560
```

- `correction_bounds` · line 4068 · unverified · axioms unavailable

```lean
theorem correction_bounds : 0 ≤ correction ∧ correction ≤ (1/3000:ℝ)
```

- `log_certificate` · line 4078 · unverified · axioms unavailable

```lean
private theorem log_certificate : signedBounds coeffs fastDiffLo fastDiffHi =
    (9999761970906975,9999761970909131)
```

- `slope_bounds` · line 4080 · unverified · axioms unavailable

```lean
theorem slope_bounds : (0.999975:ℝ) ≤ slope ∧ slope ≤ 0.999978
```

- `all_floor_bound` · line 4088 · unverified · axioms unavailable

```lean
theorem all_floor_bound (hcor : |correction| ≤ 1) (k : ℕ) :
    |floorReal k-1| ≤ 285
```

- `up_good` · line 4164 · unverified · axioms unavailable

```lean
theorem up_good : GoodIndices upS
```

- `down_good` · line 4167 · unverified · axioms unavailable

```lean
theorem down_good : GoodIndices downS
```

- `up_zero` · line 4170 · unverified · axioms unavailable

```lean
theorem up_zero : (upS.map Prod.snd).sum = 0
```

- `down_zero` · line 4173 · unverified · axioms unavailable

```lean
theorem down_zero : (downS.map Prod.snd).sum = 0
```

- `up_price` · line 4176 · unverified · axioms unavailable

```lean
theorem up_price : price upS ≤ 384000000
```

- `down_price` · line 4179 · unverified · axioms unavailable

```lean
theorem down_price : price downS ≤ 389000000
```

- `extra_cost` · line 4180 · unverified · axioms unavailable

```lean
theorem extra_cost : A165660Envelope.cost extra / 3000 < 717/1000000
```

- `tier_mem` · line 4190 · unverified · axioms unavailable

```lean
theorem tier_mem (d : ℕ) : tier d ∈ tiers
```

- `tier_lower` · line 4192 · unverified · axioms unavailable

```lean
theorem tier_lower (d : ℕ) : 50 ≤ (tier d).2
```

- `tier_size` · line 4194 · unverified · axioms unavailable

```lean
theorem tier_size {d : ℕ} (hd : d≤U+1) : (tier d).1*d ≤ 450000000
```

- `signed_moment` · line 4210 · unverified · axioms unavailable

```lean
theorem signed_moment (L : Kernel) (hg : GoodIndices L) {x : ℝ} (hx : 450000000 ≤ x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) =
      (L.map (fun t ↦ (t.2:ℝ)*psi (x/t.1))).sum
```

- `local_price` · line 4239 · unverified · axioms unavailable

```lean
private theorem local_price (t : ℕ × ℤ) {x : ℝ} (hx : 0≤x) (hq : Placewise x)
    (hd : 2≤t.1 ∧ t.1≤U+1) :
    (t.2:ℝ)*psi (x/t.1) ≤ (priceTerm t:ℝ)*x/100000000000
```

- `charged` · line 4266 · unverified · axioms unavailable

```lean
theorem charged (L : Kernel) (hg : GoodIndices L) {x : ℝ} (hx : 450000000≤x)
    (hq : Placewise x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) ≤
      (price L:ℝ)*x/100000000000
```

- `level_zero_after` · line 4279 · unverified · axioms unavailable

```lean
private theorem level_zero_after (L : Kernel) (hg : GoodIndices L)
    (h0 : (L.map Prod.snd).sum=0) {k : ℕ} (hk : U<k) : signedLevel L k = 0
```

- `extra_finite` · line 4288 · unverified · axioms unavailable

```lean
private theorem extra_finite (k : ℕ) (hk : k≤U) : k/D ≤ A165660Envelope.level extra k
```

- `extra_large` · line 4310 · unverified · axioms unavailable

```lean
private theorem extra_large (k : ℕ) (hk : U<k) : 855000 ≤ A165660Envelope.level extra k
```

- `point_bounds` · line 4316 · unverified · axioms unavailable

```lean
theorem point_bounds (hw : SmallWindows) {k : ℕ} (hk : 1≤k) :
    -((signedLevel downS k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000) ≤ floorReal k-1 ∧
    floorReal k-1 ≤ (signedLevel upS k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000
```

- `boundary_first` · line 4346 · unverified · axioms unavailable

```lean
theorem boundary_first : boundary 0=1
```

- `boundary_last` · line 4347 · unverified · axioms unavailable

```lean
theorem boundary_last : boundary blockCount=U+1
```

- `at_scale` · line 4349 · unverified · axioms unavailable

```lean
private theorem at_scale : value coeffs 100000000 = -22
```

- `small_digits` · line 4351 · unverified · axioms unavailable

```lean
theorem small_digits {k : ℕ} (hk : k≤U) : -(1000:ℤ) ≤ value coeffs k ∧ value coeffs k ≤ 1000
```

- `stamp_up` · line 4358 · unverified · axioms unavailable

```lean
theorem stamp_up : stamps hiVal (blockCount+1) = upS
```

- `stamp_down` · line 4359 · unverified · axioms unavailable

```lean
theorem stamp_down : stamps loVal (blockCount+1) = downS
```

- `stamp_succ` · line 4361 · unverified · axioms unavailable

```lean
private theorem stamp_succ (f : ℕ → ℤ) (n k : ℕ) :
    signedLevel (stamps f (n+1)) k =
      signedLevel (stamps f n) k + if boundary n ≤ k then stepAt f n else 0
```

- `boundaries_ordered` · line 4372 · unverified · axioms unavailable

```lean
private theorem boundaries_ordered : ∀ i : Fin blockCount, boundary i < boundary (i+1:ℕ)
```

- `boundary_mono` · line 4375 · unverified · axioms unavailable

```lean
private theorem boundary_mono (a b : ℕ) (h : a≤b) (hB : b≤blockCount) :
    boundary a ≤ boundary b
```

- `stamp_level` · line 4389 · unverified · axioms unavailable

```lean
private theorem stamp_level (f : ℕ → ℤ) {i k : ℕ} (hi : i<blockCount)
    (ha : boundary i≤k) (hb : k<boundary (i+1)) :
    signedLevel (stamps f (blockCount+1)) k = f i
```

- `testBlock_sound` · line 4432 · unverified · axioms unavailable

```lean
theorem testBlock_sound {i k : ℕ} (hi : i<blockCount) (ha : boundary i ≤ k)
    (hb : k<boundary (i+1)) (hr : testBlock i = true) :
    -signedLevel downS k ≤ value coeffs k-1 ∧ value coeffs k-1 ≤ signedLevel upS k
```

- `find_boundary` · line 4455 · unverified · axioms unavailable

```lean
private theorem find_boundary (n k : ℕ) (hl : boundary 0≤k) (hh : k<boundary n) :
    ∃ i<n, boundary i≤k ∧ k<boundary (i+1)
```

- `windows_from_tests` · line 4465 · unverified · axioms unavailable

```lean
theorem windows_from_tests (h : ∀ i<blockCount, testBlock i=true) :
    SmallWindows
```

- `difference` · line 4480 · unverified · axioms unavailable

```lean
private theorem difference {x : ℝ} (hx : 0≤x) :
    trueKernel x-psi x = ∑ k∈Icc 1 ⌊x⌋₊, (floorReal k-1)*(psi (x/k)-psi (x/(k+1:ℕ)))
```

- `extra_charge` · line 4487 · unverified · axioms unavailable

```lean
private theorem extra_charge {x : ℝ} (hx : 0≤x) :
    ∑ k∈Icc 1 ⌊x⌋₊, ((A165660Envelope.level extra k:ℝ)/3000)*
      (psi (x/k)-psi (x/(k+1:ℕ))) ≤ (11/10)*x*(717/1000000)
```

- `psi_step` · line 4504 · unverified · axioms unavailable

```lean
theorem psi_step (hw : SmallWindows) {x : ℝ} (hx : 450000000≤x) (hq : Placewise x) :
    0.99510*x ≤ psi x ∧ psi x ≤ 1.00485*x
```

- `compact_psi` · line 4540 · unverified · axioms unavailable

```lean
theorem compact_psi (hw : SmallWindows) (hf : FiniteSupport) {x : ℝ} (hx : 450000000≤x) :
    0.99510*x ≤ psi x ∧ psi x ≤ 1.00485*x
```

- `compact_theta` · line 4582 · unverified · axioms unavailable

```lean
theorem compact_theta (hw : SmallWindows) (hf : FiniteSupport) {x:ℝ} (hx : 450000000≤x) :
    (199/200:ℝ)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (201/200:ℝ)*x
```

- `split_word` · line 4631 · unverified · axioms unavailable

```lean
private theorem split_word (m n : ℕ) (hm : m ≤ n) (f : ℕ → ℤ)
    (hf : ∀ j < m, -(4095 : ℤ) ≤ 2 * f j ∧ 2 * f j ≤ 4095) :
    let base
```

- `chunk_step` · line 4674 · unverified · axioms unavailable

```lean
private theorem chunk_step {i n : ℕ} (hi : i + (n + 1) ≤ blockCount)
    (h : testChunk i (n + 1) = true) : testBlock i = true ∧ testChunk (i + 1) n = true
```

- `testChunk_sound` · line 4725 · unverified · axioms unavailable

```lean
theorem testChunk_sound {i n j : ℕ} (hi : i + n ≤ blockCount)
    (h : testChunk i n = true) (ha : i ≤ j) (hb : j < i + n) : testBlock j = true
```

- `psi_le_theta_two_sqrt` · line 4744 · unverified · axioms unavailable

```lean
theorem psi_le_theta_two_sqrt {x:ℝ} (hx : 1000≤x) : psi x ≤ theta x+2*sqrt x
```

- `tiers_meta` · line 4776 · unverified · axioms unavailable

```lean
theorem tiers_meta : ∀ t∈tiers, 1000≤t.1 ∧ t.2≤10000
```

- `bin_band` · line 4778 · unverified · axioms unavailable

```lean
private theorem bin_band {a b : Mark} (sa : a.Sound logScale) (sb : b.Sound logScale)
    (hOK : tierOK a.n b.n a.lower b.upper = true) {t : ℕ×ℕ} (ht : t∈tiers)
    {y:ℝ} (hT : t.1≤y) (ha : a.n≤y) (hb : y≤b.n) :
    (10000-(t.2:ℝ))*y ≤ 10000*psi y ∧ 10000*psi y ≤ (10000+(t.2:ℝ))*y
```

- `scan_sound` · line 4815 · unverified · axioms unavailable

```lean
private theorem scan_sound
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    {j n l u v w : ℕ} (initial : (mark j l u).Sound logScale) (hEnd : j+n≤last)
    (hDone : supportScan j n l u = (v,w,true)) :
    (mark (j+n) v w).Sound logScale ∧ ∀ t∈tiers, ∀ y:ℝ, t.1≤y →
      edge j<y → y≤edge (j+n) → (10000-(t.2:ℝ))*y≤10000*psi y ∧
        10000*psi y≤(10000+(t.2:ℝ))*y
```

- `support_from_grid` · line 4853 · unverified · axioms unavailable

```lean
theorem support_from_grid (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (checks : ∀ i<124, supportOK i=true) : FiniteSupport
```

- `checkedAt` · line 4899 · unverified · axioms unavailable

```lean
private theorem checkedAt {f : ℕ → Bool} {a b i : ℕ} (h : Checked f a b)
    (ha : a ≤ i) (hb : i < b) : f i = true
```

- `checkedJoin` · line 4903 · unverified · axioms unavailable

```lean
private theorem checkedJoin {f : ℕ → Bool} {a m b : ℕ} (left : Checked f a m)
    (right : Checked f m b) : Checked f a b
```

- `Window_0` · line 4918 · unverified · axioms unavailable

```lean
private theorem Window_0 : Checked checkWindowGroup 0 2
```

- `Window_2` · line 4924 · unverified · axioms unavailable

```lean
private theorem Window_2 : Checked checkWindowGroup 2 4
```

- `Window_4` · line 4930 · unverified · axioms unavailable

```lean
private theorem Window_4 : Checked checkWindowGroup 4 6
```

- `Window_6` · line 4936 · unverified · axioms unavailable

```lean
private theorem Window_6 : Checked checkWindowGroup 6 8
```

- `Window_8` · line 4942 · unverified · axioms unavailable

```lean
private theorem Window_8 : Checked checkWindowGroup 8 10
```

- `Window_10` · line 4948 · unverified · axioms unavailable

```lean
private theorem Window_10 : Checked checkWindowGroup 10 12
```

- `Window_12` · line 4954 · unverified · axioms unavailable

```lean
private theorem Window_12 : Checked checkWindowGroup 12 14
```

- `Window_14` · line 4960 · unverified · axioms unavailable

```lean
private theorem Window_14 : Checked checkWindowGroup 14 16
```

- `Window_16` · line 4966 · unverified · axioms unavailable

```lean
private theorem Window_16 : Checked checkWindowGroup 16 18
```

- `Window_18` · line 4972 · unverified · axioms unavailable

```lean
private theorem Window_18 : Checked checkWindowGroup 18 20
```

- `Window_20` · line 4978 · unverified · axioms unavailable

```lean
private theorem Window_20 : Checked checkWindowGroup 20 22
```

- `Window_22` · line 4984 · unverified · axioms unavailable

```lean
private theorem Window_22 : Checked checkWindowGroup 22 24
```

- `Window_24` · line 4990 · unverified · axioms unavailable

```lean
private theorem Window_24 : Checked checkWindowGroup 24 26
```

- `Window_26` · line 4996 · unverified · axioms unavailable

```lean
private theorem Window_26 : Checked checkWindowGroup 26 28
```

- `Window_28` · line 5002 · unverified · axioms unavailable

```lean
private theorem Window_28 : Checked checkWindowGroup 28 30
```

- `Window_30` · line 5008 · unverified · axioms unavailable

```lean
private theorem Window_30 : Checked checkWindowGroup 30 32
```

- `Window_32` · line 5014 · unverified · axioms unavailable

```lean
private theorem Window_32 : Checked checkWindowGroup 32 34
```

- `Window_34` · line 5020 · unverified · axioms unavailable

```lean
private theorem Window_34 : Checked checkWindowGroup 34 36
```

- `Window_36` · line 5026 · unverified · axioms unavailable

```lean
private theorem Window_36 : Checked checkWindowGroup 36 38
```

- `Window_38` · line 5032 · unverified · axioms unavailable

```lean
private theorem Window_38 : Checked checkWindowGroup 38 40
```

- `Window_40` · line 5038 · unverified · axioms unavailable

```lean
private theorem Window_40 : Checked checkWindowGroup 40 42
```

- `Window_42` · line 5044 · unverified · axioms unavailable

```lean
private theorem Window_42 : Checked checkWindowGroup 42 44
```

- `Window_44` · line 5050 · unverified · axioms unavailable

```lean
private theorem Window_44 : Checked checkWindowGroup 44 46
```

- `Window_46` · line 5056 · unverified · axioms unavailable

```lean
private theorem Window_46 : Checked checkWindowGroup 46 48
```

- `Window_48` · line 5062 · unverified · axioms unavailable

```lean
private theorem Window_48 : Checked checkWindowGroup 48 50
```

- `Window_50` · line 5068 · unverified · axioms unavailable

```lean
private theorem Window_50 : Checked checkWindowGroup 50 52
```

- `Window_52` · line 5074 · unverified · axioms unavailable

```lean
private theorem Window_52 : Checked checkWindowGroup 52 54
```

- `Window_54` · line 5080 · unverified · axioms unavailable

```lean
private theorem Window_54 : Checked checkWindowGroup 54 56
```

- `Window_56` · line 5086 · unverified · axioms unavailable

```lean
private theorem Window_56 : Checked checkWindowGroup 56 58
```

- `Window_58` · line 5092 · unverified · axioms unavailable

```lean
private theorem Window_58 : Checked checkWindowGroup 58 60
```

- `allWindowChecks` · line 5096 · unverified · axioms unavailable

```lean
private theorem allWindowChecks : Checked checkWindowGroup 0 60
```

- `Support_0` · line 5101 · unverified · axioms unavailable

```lean
private theorem Support_0 : Checked supportOK 0 8
```

- `Support_8` · line 5107 · unverified · axioms unavailable

```lean
private theorem Support_8 : Checked supportOK 8 16
```

- `Support_16` · line 5113 · unverified · axioms unavailable

```lean
private theorem Support_16 : Checked supportOK 16 24
```

- `Support_24` · line 5119 · unverified · axioms unavailable

```lean
private theorem Support_24 : Checked supportOK 24 32
```

- `Support_32` · line 5125 · unverified · axioms unavailable

```lean
private theorem Support_32 : Checked supportOK 32 40
```

- `Support_40` · line 5131 · unverified · axioms unavailable

```lean
private theorem Support_40 : Checked supportOK 40 48
```

- `Support_48` · line 5137 · unverified · axioms unavailable

```lean
private theorem Support_48 : Checked supportOK 48 56
```

- `Support_56` · line 5143 · unverified · axioms unavailable

```lean
private theorem Support_56 : Checked supportOK 56 64
```

- `Support_64` · line 5149 · unverified · axioms unavailable

```lean
private theorem Support_64 : Checked supportOK 64 72
```

- `Support_72` · line 5155 · unverified · axioms unavailable

```lean
private theorem Support_72 : Checked supportOK 72 80
```

- `Support_80` · line 5161 · unverified · axioms unavailable

```lean
private theorem Support_80 : Checked supportOK 80 88
```

- `Support_88` · line 5167 · unverified · axioms unavailable

```lean
private theorem Support_88 : Checked supportOK 88 96
```

- `Support_96` · line 5173 · unverified · axioms unavailable

```lean
private theorem Support_96 : Checked supportOK 96 104
```

- `Support_104` · line 5179 · unverified · axioms unavailable

```lean
private theorem Support_104 : Checked supportOK 104 112
```

- `Support_112` · line 5185 · unverified · axioms unavailable

```lean
private theorem Support_112 : Checked supportOK 112 120
```

- `Support_120` · line 5191 · unverified · axioms unavailable

```lean
private theorem Support_120 : Checked supportOK 120 124
```

- `allSupportChecks` · line 5195 · unverified · axioms unavailable

```lean
private theorem allSupportChecks : Checked supportOK 0 124
```

- `small_windows_certified` · line 5198 · unverified · axioms unavailable

```lean
theorem small_windows_certified : SmallWindows
```

- `support_checks_certified` · line 5206 · unverified · axioms unavailable

```lean
theorem support_checks_certified : ∀ i < 124, supportOK i = true
```

- `finite_support_of_grid` · line 5209 · unverified · axioms unavailable

```lean
theorem finite_support_of_grid
    (counts : ∀ {k : ℕ}, k ≤ last → piCount k = Nat.primeCounting (edge k)) : FiniteSupport
```

- `theta_large_of_grid` · line 5213 · unverified · axioms unavailable

```lean
theorem theta_large_of_grid
    (counts : ∀ {k : ℕ}, k ≤ last → piCount k = Nat.primeCounting (edge k)) :
    ∀ x : ℝ, 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200
```

- `theta_large` · line 5226 · unverified · axioms unavailable

```lean
theorem theta_large : ∀ x : ℝ, 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200
```

- `sum_interval_neg_one_pow` · line 5263 · unverified · axioms unavailable

```lean
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `hFun_pos` · line 5303 · unverified · axioms unavailable

```lean
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p
```

- `prod_hFun_pos` · line 5306 · unverified · axioms unavailable

```lean
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p
```

- `one_le_selbergG` · line 5311 · unverified · axioms unavailable

```lean
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D
```

- `selbergWeight_mul_prod` · line 5318 · unverified · axioms unavailable

```lean
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p
```

- `selbergY` · line 5330 · unverified · axioms unavailable

```lean
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0
```

- `prod_union_eq` · line 5369 · unverified · axioms unavailable

```lean
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0
```

- `selberg_mainTerm` · line 5396 · unverified · axioms unavailable

```lean
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D
```

- `abs_selbergWeight_le` · line 5442 · unverified · axioms unavailable

```lean
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1
```

- `selbergWeight_empty` · line 5499 · unverified · axioms unavailable

```lean
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1
```

- `selberg_sieve_abstract` · line 5516 · unverified · axioms unavailable

```lean
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `count_periodic_mul` · line 5586 · unverified · axioms unavailable

```lean
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m
```

- `card_filter_range_periodic` · line 5601 · unverified · axioms unavailable

```lean
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card
```

- `card_filter_range_mul` · line 5632 · unverified · axioms unavailable

```lean
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card
```

- `card_filter_range_shift` · line 5660 · unverified · axioms unavailable

```lean
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card
```

- `card_filter_range_prod` · line 5696 · unverified · axioms unavailable

```lean
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card
```

- `card_residue_error` · line 5738 · unverified · axioms unavailable

```lean
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ)
```

- `selberg_residue` · line 5763 · unverified · axioms unavailable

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

- `levelFamily_subset` · line 5808 · unverified · axioms unavailable

```lean
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q
```

- `levelFamily_down` · line 5811 · unverified · axioms unavailable

```lean
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z
```

- `empty_mem_levelFamily` · line 5818 · unverified · axioms unavailable

```lean
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z
```

- `prod_injOn` · line 5822 · unverified · axioms unavailable

```lean
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `card_levelFamily_le` · line 5835 · unverified · axioms unavailable

```lean
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z
```

- `selberg_residue_level` · line 5850 · unverified · axioms unavailable

```lean
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4
```

- `selbergG_congr` · line 5890 · unverified · axioms unavailable

```lean
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D
```

- `hFun_inv_nonneg` · line 5897 · unverified · axioms unavailable

```lean
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `geom_le_hFun` · line 5904 · unverified · axioms unavailable

```lean
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `sum_fiber_le_prod` · line 5913 · unverified · axioms unavailable

```lean
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `harmonic_le_selbergG` · line 5970 · unverified · axioms unavailable

```lean
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `log_le_sum_Ico_inv` · line 5990 · unverified · axioms unavailable

```lean
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ)
```

- `log_le_selbergG` · line 6001 · unverified · axioms unavailable

```lean
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `selbergG_le_prod_mul` · line 6008 · unverified · axioms unavailable

```lean
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `prod_one_add_hFun_mul_totient` · line 6056 · unverified · axioms unavailable

```lean
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1
```

- `totient_mul_log_le_selbergG` · line 6072 · unverified · axioms unavailable

```lean
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `selberg_residue_level_one` · line 6102 · unverified · axioms unavailable

```lean
theorem selberg_residue_level_one (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω : ∀ p ∈ Q, omega C p = 1) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 2
```

- `sifted_count_sharp` · line 6130 · unverified · axioms unavailable

```lean
theorem sifted_count_sharp (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 2
```

- `gs_mul` · line 6203 · unverified · axioms unavailable

```lean
lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k)
```

- `gsF_eq` · line 6213 · unverified · axioms unavailable

```lean
lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k
```

- `testBit_gs` · line 6219 · unverified · axioms unavailable

```lean
lemma testBit_gs {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (gs p k).testBit i = decide (p ∣ i ∧ i < p * k)
```

- `mskR_eq` · line 6253 · unverified · axioms unavailable

```lean
lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n
```

- `land_mskR` · line 6262 · unverified · axioms unavailable

```lean
lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n)
```

- `laneSum_step` · line 6278 · unverified · axioms unavailable

```lean
lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x
```

- `laneSum_popL` · line 6315 · unverified · axioms unavailable

```lean
lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x
```

- `laneSum_one_count` · line 6325 · unverified · axioms unavailable

```lean
lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n
```

- `pcnt_eq` · line 6337 · unverified · axioms unavailable

```lean
lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d)
```

- `repeat_bits` · line 6348 · unverified · axioms unavailable

```lean
lemma repeat_bits {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) (k i : ℕ)
    (hi : i < p*k) :
    (gs p k * (2^r - 1)).testBit i = decide (i % p < r)
```

- `test_runs` · line 6367 · unverified · axioms unavailable

```lean
lemma test_runs {S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (runs S p r).testBit i = decide (i % p < r)
```

- `test_band` · line 6379 · unverified · axioms unavailable

```lean
lemma test_band {a S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (band a S p r).testBit i = decide ((a+i) % p < r)
```

- `test_crosses` · line 6399 · unverified · axioms unavailable

```lean
theorem test_crosses {a S p i : ℕ} (hp : 0 < p) (hi : i < S) :
    (crosses a S p).testBit i = true ↔ p ∣ a+i
```

- `test_survivors` · line 6418 · unverified · axioms unavailable

```lean
theorem test_survivors {l : List ℕ} {a S i : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hi : i < S) :
    (survivors l a S).testBit i = true ↔ avoided l (a+i)
```

- `atLeast_eq` · line 6446 · unverified · axioms unavailable

```lean
theorem atLeast_eq (d a m : ℕ) {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) :
    atLeast d a m p r = ∑ i ∈ range (2^d),
        if m.testBit i then (if r ≤ (a+i) % p then 1 else 0) else 0
```

- `contribution_eq` · line 6457 · unverified · axioms unavailable

```lean
theorem contribution_eq (d a m : ℕ) {q : ℕ} (hq : 0 < q) :
    contribution d a m q = ∑ i ∈ range (2^d),
      if m.testBit i then (a+i) / q % 3 else 0
```

- `score_eq` · line 6474 · unverified · axioms unavailable

```lean
theorem score_eq (d a m w : ℕ) :
    score d a m w = ∑ i ∈ range (2^d), if m.testBit i then
      ∑ j ∈ range w, (a+i) / 3^j % 3 else 0
```

- `sum_trits` · line 6486 · unverified · axioms unavailable

```lean
theorem sum_trits (w n : ℕ) (hn : n < 3^w) :
    ∑ j ∈ range w, n / 3^j % 3 = (Nat.digits 3 n).sum
```

- `segment_eq` · line 6507 · unverified · axioms unavailable

```lean
lemma segment_eq {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) :
    segment l w d a = ∑ i ∈ range (2^d), rough l (a+i)
```

- `s_le` · line 6516 · unverified · axioms unavailable

```lean
lemma s_le {w n : ℕ} (h : n < 3^w) : (Nat.digits 3 n).sum ≤ 2*w
```

- `missed` · line 6522 · unverified · axioms unavailable

```lean
lemma missed {l : List ℕ} {n : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hn : n.Prime)
    (h : ¬avoided l n) : n ∈ l
```

- `segment_upper` · line 6532 · unverified · axioms unavailable

```lean
lemma segment_upper {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) (ha : ∀ p ∈ l, p < a) :
    digitSumPrimesBelow (a+2^d) ≤ digitSumPrimesBelow a + segment l w d a
```

- `initial_upper` · line 6548 · unverified · axioms unavailable

```lean
lemma initial_upper {l : List ℕ} {w d : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : 2^d ≤ 3^w) :
    digitSumPrimesBelow (2^d) ≤ segment l w d 0 + l.length*(2*w)
```

- `certify_bound` · line 6584 · unverified · axioms unavailable

```lean
theorem certify_bound {l : List ℕ} {w d stop k a v : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a + k*2^d ≤ 3^w)
    (hc : certify l w d stop k a v = true) (hv : digitSumPrimesBelow a ≤ v) :
    covered d a k ∧ digitSumPrimesBelow (a + k*2^d) ≤ stop
```

- `checkBatch` · line 6611 · unverified · axioms unavailable

```lean
theorem checkBatch {l : List ℕ} {w d a k v z : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a+k*2^d ≤ 3^w)
    (hc : certify l w d z k a v = true) : Batch d a k v z
```

- `Batch.join` · line 6617 · unverified · axioms unavailable

```lean
theorem Batch.join {d a k v y j z : ℕ} (b : Batch d a k v y)
    (c : Batch d (a+k*2^d) j y z) : Batch d a (k+j) v z
```

- `at_octave` · line 6630 · unverified · axioms unavailable

```lean
theorem at_octave {d : ℕ} (h : covered d (2^(d+8)) 256) (hd : 16 ≤ d) :
    ∀ part < 256, digitSumPrimesBelow ((257+part)*2^d) < (256+part)*2^d
```

- `top14` · line 6651 · unverified · axioms unavailable

```lean
theorem top14 : digitSumPrimesBelow 262144 ≤ 264773
```

- `low15` · line 6666 · unverified · axioms unavailable

```lean
theorem low15 : ∀ p ∈ list15, 2 ≤ p
```

- `high15` · line 6672 · unverified · axioms unavailable

```lean
theorem high15 : ∀ p ∈ list15, p < 262144
```

- `cert15_0` · line 6678 · unverified · axioms unavailable

```lean
theorem cert15_0 : Batch 18 262144 8 264773 2331861
```

- `cert15_8` · line 6684 · unverified · axioms unavailable

```lean
theorem cert15_8 : Batch 18 2359296 8 2331861 4454218
```

- `cert15_16` · line 6690 · unverified · axioms unavailable

```lean
theorem cert15_16 : Batch 18 4456448 8 4454218 6459015
```

- `cert15_24` · line 6696 · unverified · axioms unavailable

```lean
theorem cert15_24 : Batch 18 6553600 8 6459015 8529520
```

- `cert15_32` · line 6702 · unverified · axioms unavailable

```lean
theorem cert15_32 : Batch 18 8650752 8 8529520 10615941
```

- `cert15_40` · line 6708 · unverified · axioms unavailable

```lean
theorem cert15_40 : Batch 18 10747904 8 10615941 12742008
```

- `cert15_48` · line 6714 · unverified · axioms unavailable

```lean
theorem cert15_48 : Batch 18 12845056 8 12742008 14839179
```

- `cert15_56` · line 6720 · unverified · axioms unavailable

```lean
theorem cert15_56 : Batch 18 14942208 7 14839179 16487970
```

- `full15` · line 6726 · unverified · axioms unavailable

```lean
theorem full15 : Batch 18 262144 63 264773 16487970
```

- `top15` · line 6730 · unverified · axioms unavailable

```lean
theorem top15 : digitSumPrimesBelow 16777216 ≤ 16487970
```

- `low16` · line 6742 · unverified · axioms unavailable

```lean
theorem low16 : ∀ p ∈ list16, 2 ≤ p
```

- `high16` · line 6748 · unverified · axioms unavailable

```lean
theorem high16 : ∀ p ∈ list16, p < 262144
```

- `cert16_0` · line 6754 · unverified · axioms unavailable

```lean
theorem cert16_0 : Batch 16 16777216 16 16487970 17495834
```

- `cert16_16` · line 6760 · unverified · axioms unavailable

```lean
theorem cert16_16 : Batch 16 17825792 16 17495834 18531362
```

- `cert16_32` · line 6766 · unverified · axioms unavailable

```lean
theorem cert16_32 : Batch 16 18874368 16 18531362 19497500
```

- `cert16_48` · line 6772 · unverified · axioms unavailable

```lean
theorem cert16_48 : Batch 16 19922944 16 19497500 20494177
```

- `cert16_64` · line 6778 · unverified · axioms unavailable

```lean
theorem cert16_64 : Batch 16 20971520 16 20494177 21517646
```

- `cert16_80` · line 6784 · unverified · axioms unavailable

```lean
theorem cert16_80 : Batch 16 22020096 16 21517646 22569280
```

- `cert16_96` · line 6790 · unverified · axioms unavailable

```lean
theorem cert16_96 : Batch 16 23068672 16 22569280 23657055
```

- `cert16_112` · line 6796 · unverified · axioms unavailable

```lean
theorem cert16_112 : Batch 16 24117248 16 23657055 24667350
```

- `cert16_128` · line 6802 · unverified · axioms unavailable

```lean
theorem cert16_128 : Batch 16 25165824 16 24667350 25711775
```

- `cert16_144` · line 6808 · unverified · axioms unavailable

```lean
theorem cert16_144 : Batch 16 26214400 16 25711775 26816181
```

- `cert16_160` · line 6814 · unverified · axioms unavailable

```lean
theorem cert16_160 : Batch 16 27262976 16 26816181 27935144
```

- `cert16_176` · line 6820 · unverified · axioms unavailable

```lean
theorem cert16_176 : Batch 16 28311552 16 27935144 28940022
```

- `cert16_192` · line 6826 · unverified · axioms unavailable

```lean
theorem cert16_192 : Batch 16 29360128 16 28940022 29918059
```

- `cert16_208` · line 6832 · unverified · axioms unavailable

```lean
theorem cert16_208 : Batch 16 30408704 16 29918059 30901077
```

- `cert16_224` · line 6838 · unverified · axioms unavailable

```lean
theorem cert16_224 : Batch 16 31457280 16 30901077 31933894
```

- `cert16_240` · line 6844 · unverified · axioms unavailable

```lean
theorem cert16_240 : Batch 16 32505856 16 31933894 33017598
```

- `full16` · line 6850 · unverified · axioms unavailable

```lean
theorem full16 : Batch 16 16777216 256 16487970 33017598
```

- `top16` · line 6854 · unverified · axioms unavailable

```lean
theorem top16 : digitSumPrimesBelow 33554432 ≤ 33017598
```

- `octave16` · line 6858 · unverified · axioms unavailable

```lean
theorem octave16 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^16) < (256+part)*2^16
```

- `low17` · line 6871 · unverified · axioms unavailable

```lean
theorem low17 : ∀ p ∈ list17, 2 ≤ p
```

- `high17` · line 6877 · unverified · axioms unavailable

```lean
theorem high17 : ∀ p ∈ list17, p < 262144
```

- `cert17_0` · line 6883 · unverified · axioms unavailable

```lean
theorem cert17_0 : Batch 17 33554432 8 33017598 33991077
```

- `cert17_8` · line 6889 · unverified · axioms unavailable

```lean
theorem cert17_8 : Batch 17 34603008 8 33991077 35016578
```

- `cert17_16` · line 6895 · unverified · axioms unavailable

```lean
theorem cert17_16 : Batch 17 35651584 8 35016578 36102658
```

- `cert17_24` · line 6901 · unverified · axioms unavailable

```lean
theorem cert17_24 : Batch 17 36700160 8 36102658 37190634
```

- `cert17_32` · line 6907 · unverified · axioms unavailable

```lean
theorem cert17_32 : Batch 17 37748736 8 37190634 38274144
```

- `cert17_40` · line 6913 · unverified · axioms unavailable

```lean
theorem cert17_40 : Batch 17 38797312 8 38274144 39354398
```

- `cert17_48` · line 6919 · unverified · axioms unavailable

```lean
theorem cert17_48 : Batch 17 39845888 8 39354398 40430542
```

- `cert17_56` · line 6925 · unverified · axioms unavailable

```lean
theorem cert17_56 : Batch 17 40894464 8 40430542 41561948
```

- `cert17_64` · line 6931 · unverified · axioms unavailable

```lean
theorem cert17_64 : Batch 17 41943040 8 41561948 42749056
```

- `cert17_72` · line 6937 · unverified · axioms unavailable

```lean
theorem cert17_72 : Batch 17 42991616 8 42749056 43600166
```

- `cert17_80` · line 6943 · unverified · axioms unavailable

```lean
theorem cert17_80 : Batch 17 44040192 8 43600166 44494185
```

- `cert17_88` · line 6949 · unverified · axioms unavailable

```lean
theorem cert17_88 : Batch 17 45088768 8 44494185 45435912
```

- `cert17_96` · line 6955 · unverified · axioms unavailable

```lean
theorem cert17_96 : Batch 17 46137344 8 45435912 46385212
```

- `cert17_104` · line 6961 · unverified · axioms unavailable

```lean
theorem cert17_104 : Batch 17 47185920 8 46385212 47344796
```

- `cert17_112` · line 6967 · unverified · axioms unavailable

```lean
theorem cert17_112 : Batch 17 48234496 8 47344796 48277075
```

- `cert17_120` · line 6973 · unverified · axioms unavailable

```lean
theorem cert17_120 : Batch 17 49283072 8 48277075 49225330
```

- `cert17_128` · line 6979 · unverified · axioms unavailable

```lean
theorem cert17_128 : Batch 17 50331648 8 49225330 50230751
```

- `cert17_136` · line 6985 · unverified · axioms unavailable

```lean
theorem cert17_136 : Batch 17 51380224 8 50230751 51273141
```

- `cert17_144` · line 6991 · unverified · axioms unavailable

```lean
theorem cert17_144 : Batch 17 52428800 8 51273141 52235428
```

- `cert17_152` · line 6997 · unverified · axioms unavailable

```lean
theorem cert17_152 : Batch 17 53477376 8 52235428 53232515
```

- `cert17_160` · line 7003 · unverified · axioms unavailable

```lean
theorem cert17_160 : Batch 17 54525952 8 53232515 54266978
```

- `cert17_168` · line 7009 · unverified · axioms unavailable

```lean
theorem cert17_168 : Batch 17 55574528 8 54266978 55325590
```

- `cert17_176` · line 7015 · unverified · axioms unavailable

```lean
theorem cert17_176 : Batch 17 56623104 8 55325590 56382098
```

- `cert17_184` · line 7021 · unverified · axioms unavailable

```lean
theorem cert17_184 : Batch 17 57671680 8 56382098 57290489
```

- `cert17_192` · line 7027 · unverified · axioms unavailable

```lean
theorem cert17_192 : Batch 17 58720256 8 57290489 58227746
```

- `cert17_200` · line 7033 · unverified · axioms unavailable

```lean
theorem cert17_200 : Batch 17 59768832 8 58227746 59224548
```

- `cert17_208` · line 7039 · unverified · axioms unavailable

```lean
theorem cert17_208 : Batch 17 60817408 8 59224548 60241764
```

- `cert17_216` · line 7045 · unverified · axioms unavailable

```lean
theorem cert17_216 : Batch 17 61865984 8 60241764 61211619
```

- `cert17_224` · line 7051 · unverified · axioms unavailable

```lean
theorem cert17_224 : Batch 17 62914560 8 61211619 62206677
```

- `cert17_232` · line 7057 · unverified · axioms unavailable

```lean
theorem cert17_232 : Batch 17 63963136 8 62206677 63216410
```

- `cert17_240` · line 7063 · unverified · axioms unavailable

```lean
theorem cert17_240 : Batch 17 65011712 8 63216410 64264550
```

- `cert17_248` · line 7069 · unverified · axioms unavailable

```lean
theorem cert17_248 : Batch 17 66060288 8 64264550 65356068
```

- `full17` · line 7075 · unverified · axioms unavailable

```lean
theorem full17 : Batch 17 33554432 256 33017598 65356068
```

- `top17` · line 7079 · unverified · axioms unavailable

```lean
theorem top17 : digitSumPrimesBelow 67108864 ≤ 65356068
```

- `octave17` · line 7083 · unverified · axioms unavailable

```lean
theorem octave17 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^17) < (256+part)*2^17
```

- `low18` · line 7096 · unverified · axioms unavailable

```lean
theorem low18 : ∀ p ∈ list18, 2 ≤ p
```

- `high18` · line 7102 · unverified · axioms unavailable

```lean
theorem high18 : ∀ p ∈ list18, p < 262144
```

- `cert18_0` · line 7108 · unverified · axioms unavailable

```lean
theorem cert18_0 : Batch 18 67108864 4 65356068 66361408
```

- `cert18_4` · line 7114 · unverified · axioms unavailable

```lean
theorem cert18_4 : Batch 18 68157440 4 66361408 67406088
```

- `cert18_8` · line 7120 · unverified · axioms unavailable

```lean
theorem cert18_8 : Batch 18 69206016 4 67406088 68509961
```

- `cert18_12` · line 7126 · unverified · axioms unavailable

```lean
theorem cert18_12 : Batch 18 70254592 4 68509961 69622514
```

- `cert18_16` · line 7132 · unverified · axioms unavailable

```lean
theorem cert18_16 : Batch 18 71303168 4 69622514 70650806
```

- `cert18_20` · line 7138 · unverified · axioms unavailable

```lean
theorem cert18_20 : Batch 18 72351744 4 70650806 71636986
```

- `cert18_24` · line 7144 · unverified · axioms unavailable

```lean
theorem cert18_24 : Batch 18 73400320 4 71636986 72626335
```

- `cert18_28` · line 7150 · unverified · axioms unavailable

```lean
theorem cert18_28 : Batch 18 74448896 4 72626335 73668891
```

- `cert18_32` · line 7156 · unverified · axioms unavailable

```lean
theorem cert18_32 : Batch 18 75497472 4 73668891 74766561
```

- `cert18_36` · line 7162 · unverified · axioms unavailable

```lean
theorem cert18_36 : Batch 18 76546048 4 74766561 75750285
```

- `cert18_40` · line 7168 · unverified · axioms unavailable

```lean
theorem cert18_40 : Batch 18 77594624 4 75750285 76785648
```

- `cert18_44` · line 7174 · unverified · axioms unavailable

```lean
theorem cert18_44 : Batch 18 78643200 4 76785648 77877429
```

- `cert18_48` · line 7180 · unverified · axioms unavailable

```lean
theorem cert18_48 : Batch 18 79691776 4 77877429 78969570
```

- `cert18_52` · line 7186 · unverified · axioms unavailable

```lean
theorem cert18_52 : Batch 18 80740352 4 78969570 80070863
```

- `cert18_56` · line 7192 · unverified · axioms unavailable

```lean
theorem cert18_56 : Batch 18 81788928 4 80070863 81157287
```

- `cert18_60` · line 7198 · unverified · axioms unavailable

```lean
theorem cert18_60 : Batch 18 82837504 4 81157287 82247709
```

- `cert18_64` · line 7204 · unverified · axioms unavailable

```lean
theorem cert18_64 : Batch 18 83886080 4 82247709 83394512
```

- `cert18_68` · line 7210 · unverified · axioms unavailable

```lean
theorem cert18_68 : Batch 18 84934656 4 83394512 84589911
```

- `cert18_72` · line 7216 · unverified · axioms unavailable

```lean
theorem cert18_72 : Batch 18 85983232 4 84589911 85486769
```

- `cert18_76` · line 7222 · unverified · axioms unavailable

```lean
theorem cert18_76 : Batch 18 87031808 4 85486769 86403283
```

- `cert18_80` · line 7228 · unverified · axioms unavailable

```lean
theorem cert18_80 : Batch 18 88080384 4 86403283 87361458
```

- `cert18_84` · line 7234 · unverified · axioms unavailable

```lean
theorem cert18_84 : Batch 18 89128960 4 87361458 88332897
```

- `cert18_88` · line 7240 · unverified · axioms unavailable

```lean
theorem cert18_88 : Batch 18 90177536 4 88332897 89326089
```

- `cert18_92` · line 7246 · unverified · axioms unavailable

```lean
theorem cert18_92 : Batch 18 91226112 4 89326089 90275609
```

- `cert18_96` · line 7252 · unverified · axioms unavailable

```lean
theorem cert18_96 : Batch 18 92274688 4 90275609 91244115
```

- `cert18_100` · line 7258 · unverified · axioms unavailable

```lean
theorem cert18_100 : Batch 18 93323264 4 91244115 92273078
```

- `cert18_104` · line 7264 · unverified · axioms unavailable

```lean
theorem cert18_104 : Batch 18 94371840 4 92273078 93335210
```

- `cert18_108` · line 7270 · unverified · axioms unavailable

```lean
theorem cert18_108 : Batch 18 95420416 4 93335210 94329677
```

- `cert18_112` · line 7276 · unverified · axioms unavailable

```lean
theorem cert18_112 : Batch 18 96468992 4 94329677 95356634
```

- `cert18_116` · line 7282 · unverified · axioms unavailable

```lean
theorem cert18_116 : Batch 18 97517568 4 95356634 96411513
```

- `cert18_120` · line 7288 · unverified · axioms unavailable

```lean
theorem cert18_120 : Batch 18 98566144 4 96411513 97492491
```

- `cert18_124` · line 7294 · unverified · axioms unavailable

```lean
theorem cert18_124 : Batch 18 99614720 4 97492491 98581497
```

- `cert18_128` · line 7300 · unverified · axioms unavailable

```lean
theorem cert18_128 : Batch 18 100663296 4 98581497 99515179
```

- `cert18_132` · line 7306 · unverified · axioms unavailable

```lean
theorem cert18_132 : Batch 18 101711872 4 99515179 100486073
```

- `cert18_136` · line 7312 · unverified · axioms unavailable

```lean
theorem cert18_136 : Batch 18 102760448 4 100486073 101510436
```

- `cert18_140` · line 7318 · unverified · axioms unavailable

```lean
theorem cert18_140 : Batch 18 103809024 4 101510436 102552570
```

- `cert18_144` · line 7324 · unverified · axioms unavailable

```lean
theorem cert18_144 : Batch 18 104857600 4 102552570 103555706
```

- `cert18_148` · line 7330 · unverified · axioms unavailable

```lean
theorem cert18_148 : Batch 18 105906176 4 103555706 104575088
```

- `cert18_152` · line 7336 · unverified · axioms unavailable

```lean
theorem cert18_152 : Batch 18 106954752 4 104575088 105611453
```

- `cert18_156` · line 7342 · unverified · axioms unavailable

```lean
theorem cert18_156 : Batch 18 108003328 4 105611453 106690750
```

- `cert18_160` · line 7348 · unverified · axioms unavailable

```lean
theorem cert18_160 : Batch 18 109051904 4 106690750 107818634
```

- `cert18_164` · line 7354 · unverified · axioms unavailable

```lean
theorem cert18_164 : Batch 18 110100480 4 107818634 108843174
```

- `cert18_168` · line 7360 · unverified · axioms unavailable

```lean
theorem cert18_168 : Batch 18 111149056 4 108843174 109920646
```

- `cert18_172` · line 7366 · unverified · axioms unavailable

```lean
theorem cert18_172 : Batch 18 112197632 4 109920646 111052549
```

- `cert18_176` · line 7372 · unverified · axioms unavailable

```lean
theorem cert18_176 : Batch 18 113246208 4 111052549 112184732
```

- `cert18_180` · line 7378 · unverified · axioms unavailable

```lean
theorem cert18_180 : Batch 18 114294784 4 112184732 113251168
```

- `cert18_184` · line 7384 · unverified · axioms unavailable

```lean
theorem cert18_184 : Batch 18 115343360 4 113251168 114271888
```

- `cert18_188` · line 7390 · unverified · axioms unavailable

```lean
theorem cert18_188 : Batch 18 116391936 4 114271888 115285908
```

- `cert18_192` · line 7396 · unverified · axioms unavailable

```lean
theorem cert18_192 : Batch 18 117440512 4 115285908 116356994
```

- `cert18_196` · line 7402 · unverified · axioms unavailable

```lean
theorem cert18_196 : Batch 18 118489088 4 116356994 117476660
```

- `cert18_200` · line 7408 · unverified · axioms unavailable

```lean
theorem cert18_200 : Batch 18 119537664 4 117476660 118493729
```

- `cert18_204` · line 7414 · unverified · axioms unavailable

```lean
theorem cert18_204 : Batch 18 120586240 4 118493729 119563200
```

- `cert18_208` · line 7420 · unverified · axioms unavailable

```lean
theorem cert18_208 : Batch 18 121634816 4 119563200 120678294
```

- `cert18_212` · line 7426 · unverified · axioms unavailable

```lean
theorem cert18_212 : Batch 18 122683392 4 120678294 121805600
```

- `cert18_216` · line 7432 · unverified · axioms unavailable

```lean
theorem cert18_216 : Batch 18 123731968 4 121805600 122943515
```

- `cert18_220` · line 7438 · unverified · axioms unavailable

```lean
theorem cert18_220 : Batch 18 124780544 4 122943515 124056025
```

- `cert18_224` · line 7444 · unverified · axioms unavailable

```lean
theorem cert18_224 : Batch 18 125829120 4 124056025 125180472
```

- `cert18_228` · line 7450 · unverified · axioms unavailable

```lean
theorem cert18_228 : Batch 18 126877696 4 125180472 126359345
```

- `cert18_232` · line 7456 · unverified · axioms unavailable

```lean
theorem cert18_232 : Batch 18 127926272 4 126359345 127581823
```

- `cert18_236` · line 7462 · unverified · axioms unavailable

```lean
theorem cert18_236 : Batch 18 128974848 4 127581823 128437509
```

- `cert18_240` · line 7468 · unverified · axioms unavailable

```lean
theorem cert18_240 : Batch 18 130023424 4 128437509 129279812
```

- `cert18_244` · line 7474 · unverified · axioms unavailable

```lean
theorem cert18_244 : Batch 18 131072000 4 129279812 130153679
```

- `cert18_248` · line 7480 · unverified · axioms unavailable

```lean
theorem cert18_248 : Batch 18 132120576 4 130153679 131050559
```

- `cert18_252` · line 7486 · unverified · axioms unavailable

```lean
theorem cert18_252 : Batch 18 133169152 4 131050559 131969464
```

- `full18` · line 7492 · unverified · axioms unavailable

```lean
theorem full18 : Batch 18 67108864 256 65356068 131969464
```

- `top18` · line 7496 · unverified · axioms unavailable

```lean
theorem top18 : digitSumPrimesBelow 134217728 ≤ 131969464
```

- `octave18` · line 7500 · unverified · axioms unavailable

```lean
theorem octave18 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^18) < (256+part)*2^18
```

- `integral_cap` · line 7512 · unverified · axioms unavailable

```lean
lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c
```

- `count_wide` · line 7523 · unverified · axioms unavailable

```lean
lemma count_wide (ht : ThetaBound) {x w : ℝ} (hw : 900 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0973*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.917*x
```

- `card_wide` · line 7586 · unverified · axioms unavailable

```lean
lemma card_wide (ht : ThetaBound) {w n : ℕ} (hw : 900 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 917/1000*n
```

- `wt_pos` · line 7622 · unverified · axioms unavailable

```lean
lemma wt_pos (n : ℕ) : 0 < wt n
```

- `wt_append` · line 7624 · unverified · axioms unavailable

```lean
lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n
```

- `mass_step` · line 7627 · unverified · axioms unavailable

```lean
lemma mass_step (n : ℕ) : mass (n+1) = mass n + wt n
```

- `mass_triple` · line 7629 · unverified · axioms unavailable

```lean
lemma mass_triple (n : ℕ) : mass (3*n) = 169/49 * mass n
```

- `mass_prefix` · line 7638 · unverified · axioms unavailable

```lean
lemma mass_prefix (w n : ℕ) (hn : n ≤ 3^w) :
    mass n ≤ n * (169/147 : ℚ)^w
```

- `test_low` · line 7681 · unverified · axioms unavailable

```lean
theorem test_low : (List.range 70).all (fun a => decide (4*lowSum a ≤ 169^6)) = true
```

- `low_period` · line 7684 · unverified · axioms unavailable

```lean
theorem low_period (a i : ℕ) : lowTerm a i = lowTerm (a%70) i
```

- `low_bound` · line 7689 · unverified · axioms unavailable

```lean
theorem low_bound (a : ℕ) : 4*(∑ i ∈ range 729, lowTerm a i) ≤ 169^6
```

- `wt_block` · line 7696 · unverified · axioms unavailable

```lean
lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i
```

- `excess` · line 7715 · unverified · axioms unavailable

```lean
lemma excess (k : ℕ) : (k : ℚ) ≤ 3 * (8/7 : ℚ)^k
```

- `linear_major` · line 7726 · unverified · axioms unavailable

```lean
lemma linear_major (s c : ℕ) :
    (s : ℚ) ≤ c + 3 / (8/7 : ℚ)^c * (8/7 : ℚ)^s
```

- `decay` · line 7735 · unverified · axioms unavailable

```lean
lemma decay {w : ℕ} (hw : 1066 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 11/1000
```

- `kept_nonneg` · line 7761 · unverified · axioms unavailable

```lean
lemma kept_nonneg (n : ℕ) : 0 ≤ kept n
```

- `kept_block` · line 7767 · unverified · axioms unavailable

```lean
lemma kept_block (a i : ℕ) (hi : i < 729) :
    kept (729*a+i) = wt a * (lowTerm a i : ℚ) / 7^12
```

- `kept_sum` · line 7785 · unverified · axioms unavailable

```lean
lemma kept_sum (m : ℕ) :
    ∑ i ∈ range (729*m), kept i ≤ (169/49 : ℚ)^6 / 4 * mass m
```

- `kept_prefix` · line 7801 · unverified · axioms unavailable

```lean
lemma kept_prefix {w n : ℕ} (hw : 6 ≤ w) (hn : n ≤ 3^w) :
    ∑ i ∈ range n, kept i ≤ (n+729 : ℚ) / 4 * (169/147 : ℚ)^w
```

- `prime_major` · line 7826 · unverified · axioms unavailable

```lean
lemma prime_major {p c : ℕ} (hp : p.Prime) (hc : 10 ≤ c) :
    ((Nat.digits 3 p).sum : ℚ) ≤ c + 3 / (8/7 : ℚ)^c * kept p
```

- `moment_major` · line 7837 · unverified · axioms unavailable

```lean
theorem moment_major {w n c : ℕ} (hw : 6 ≤ w) (hc : 10 ≤ c) (hn : n ≤ 3^w) :
    (digitSumPrimesBelow n : ℚ) ≤
      ((range n).filter Nat.Prime).card * (c : ℚ) +
      (3 / (8/7 : ℚ)^c) * ((n+729 : ℚ) / 4 * (169/147 : ℚ)^w)
```

- `ratio_wide` · line 7855 · unverified · axioms unavailable

```lean
theorem ratio_wide (ht : ThetaBound) {w n : ℕ} (hw : 1066 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `large_blocks` · line 7883 · unverified · axioms unavailable

```lean
theorem large_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^1065 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `lane_zero` · line 7918 · unverified · axioms unavailable

```lean
lemma lane_zero (b z : ℕ) : lane b z 0 = z % b
```

- `lane_succ` · line 7919 · unverified · axioms unavailable

```lean
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j
```

- `lane_add` · line 7922 · unverified · axioms unavailable

```lean
lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n
```

- `lane_mul` · line 7939 · unverified · axioms unavailable

```lean
lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1)
```

- `small_seed` · line 7949 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 1800) : seed i ≤ 310000
```

- `lane_pack` · line 7955 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 1801)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `valid_record` · line 7981 · unverified · axioms unavailable

```lean
lemma valid_record : (List.range 1801).all check_record = true
```

- `trinum_zero` · line 7987 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 7992 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 1800) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 8004 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 744) (i : ℕ) (hi : i ≤ 1800) :
    lane rad (table k) i = trinum k i
```

- `record_ok` · line 8049 · unverified · axioms unavailable

```lean
lemma record_ok {x : ℕ} (hx : x ≤ 1800) :
    100 * trinum 744 x * 8^1500 * 7^x ≤ 23 * 169^750 * 8^x
```

- `as_rational` · line 8058 · unverified · axioms unavailable

```lean
lemma as_rational {u x k : ℕ}
    (h : 100 * u * 8^(2*k) * 7^x ≤ 23 * 169^k * 8^x) :
    (u:ℚ) * (8/7 : ℚ)^(2*k) ≤ (23/100 : ℚ)*(169/49 : ℚ)^k * (8/7 : ℚ)^x
```

- `trinum_rat` · line 8066 · unverified · axioms unavailable

```lean
lemma trinum_rat {v c : ℕ} (hi : v+1500-c ≤ 1800) :
    (trinum 744 (v+1500-c) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (8/7 : ℚ)^v
```

- `smallRows` · line 8099 · unverified · axioms unavailable

```lean
theorem smallRows : (List.range 70).all smallRow = true
```

- `base_le` · line 8106 · unverified · axioms unavailable

```lean
theorem base_le (a x : ℕ) : (∑ i ∈ range 729, baseTerm a x i) ≤ seed x
```

- `window_base` · line 8135 · unverified · axioms unavailable

```lean
lemma window_base (c a : ℕ) : window c 729 a ≤ seed ((Nat.digits 3 a).sum + 12 - c)
```

- `window_next` · line 8149 · unverified · axioms unavailable

```lean
lemma window_next (c b a : ℕ) :
    window c (b*3) a = window c b (3*a) + window c b (3*a+1) + window c b (3*a+2)
```

- `window_le` · line 8159 · unverified · axioms unavailable

```lean
theorem window_le (j c a : ℕ) :
    window c (3^(6+j)) a ≤ trinum j ((Nat.digits 3 a).sum + 2*(6+j) - c)
```

- `excess_sum` · line 8186 · unverified · axioms unavailable

```lean
lemma excess_sum {m w c : ℕ} (hw : w ≤ 1800) (hw' : 750 ≤ w)
    (hc : w ≤ c) (hm : m ≤ 3^(w-750)) :
    ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * mass m
```

- `rounded` · line 8200 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `recombine` · line 8210 · unverified · axioms unavailable

```lean
lemma recombine (w k m c : ℕ) (hk : k ≤ w) :
    23/100 * (169/49 : ℚ)^k / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-k)) =
    23/100 * (3^k*m : ℚ) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c)
```

- `smooth_prefix` · line 8218 · unverified · axioms unavailable

```lean
lemma smooth_prefix {w n c : ℕ} (hw : 750 ≤ w) (hu : w ≤ 1800)
    (hc : w ≤ c) (hn : n ≤ 3^w) :
    ((∑ i ∈ range n, extraDigit c i : ℕ) : ℚ) ≤
      23/100 * ((n:ℚ)+3^750) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c)
```

- `primes_excess` · line 8234 · unverified · axioms unavailable

```lean
theorem primes_excess (n c : ℕ) (hc : 10 ≤ c) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card*c +
    ∑ i ∈ range n, extraDigit c i
```

- `count_medium` · line 8258 · unverified · axioms unavailable

```lean
lemma count_medium (ht : ThetaBound) {x w : ℝ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0972*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.918*x
```

- `card_medium` · line 8321 · unverified · axioms unavailable

```lean
lemma card_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 918/1000*n
```

- `medium_decay` · line 8353 · unverified · axioms unavailable

```lean
lemma medium_decay {w : ℕ} (hw : 819 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 31/1000
```

- `ratio_medium` · line 8373 · unverified · axioms unavailable

```lean
theorem ratio_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `medium_blocks` · line 8404 · unverified · axioms unavailable

```lean
theorem medium_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^818 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `low_octaves` · line 8429 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `high_octaves` · line 8436 · unverified · axioms unavailable

```lean
theorem high_octaves (o p : ℕ) (lo : 3^818 ≤ (257+p)*2^o)
    (hi : (256+p)*2^o < 3^1760) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `close` · line 8446 · unverified · axioms unavailable

```lean
theorem close (mid : Middle) : H2
```

- `pcAP_bound` · line 8470 · unverified · axioms unavailable

```lean
theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2
```

- `sieve_level` · line 8491 · unverified · axioms unavailable

```lean
lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 500) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100
```

- `progression_estimate` · line 8513 · unverified · axioms unavailable

```lean
lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 500)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N
```

- `sum_rect` · line 8533 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 8539 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 8546 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 8581 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 500) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 8588 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 500)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

- `total_step` · line 8607 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 8610 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 8622 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

- `small_seed` · line 8670 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 410) : seed i ≤ 310000
```

- `lane_pack` · line 8672 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 411)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 8687 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 8692 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 410) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 8704 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 410) (i : ℕ) (hi : i ≤ 410) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 8752 · unverified · axioms unavailable

```lean
lemma tested : (List.range 176).all (fun i => test (i+235)) = true
```

- `computed` · line 8754 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 410) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 1000 * trinum d (d-13) ≤ 5*d*3^d
```

- `extra_exact` · line 8769 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 8790 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 8806 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 8812 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.005*w*(3:ℝ)^w
```

- `count_short` · line 8823 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 8886 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

- `rows` · line 8918 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 410) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 8942 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 410) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0151*(3:ℝ)^k*M
```

- `bulk_short` · line 8964 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

- `ratio_short` · line 8984 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `large_ratio` · line 9017 · unverified · axioms unavailable

```lean
theorem large_ratio {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 9025 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 9050 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

- `integral_cap` · line 9076 · unverified · axioms unavailable

```lean
lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c
```

- `count_short` · line 9090 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 9153 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

- `lane_zero` · line 9185 · unverified · axioms unavailable

```lean
lemma lane_zero (b z : ℕ) : lane b z 0 = z % b
```

- `lane_succ` · line 9186 · unverified · axioms unavailable

```lean
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j
```

- `lane_add` · line 9189 · unverified · axioms unavailable

```lean
lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n
```

- `lane_mul` · line 9206 · unverified · axioms unavailable

```lean
lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1)
```

- `wt_append` · line 9217 · unverified · axioms unavailable

```lean
lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n
```

- `wt_block` · line 9220 · unverified · axioms unavailable

```lean
lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i
```

- `rounded` · line 9236 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `pcAP_bound` · line 9252 · unverified · axioms unavailable

```lean
theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2
```

- `sieve_level` · line 9273 · unverified · axioms unavailable

```lean
lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 881) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100
```

- `progression_estimate` · line 9295 · unverified · axioms unavailable

```lean
lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 881)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N
```

- `sum_rect` · line 9315 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 9321 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 9328 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 9363 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 881) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 9370 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

- `total_step` · line 9389 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 9392 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 9404 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

- `small_seed` · line 9452 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 881) : seed i ≤ 310000
```

- `lane_pack` · line 9454 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 882)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 9469 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 9474 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 881) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 9486 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 881) (i : ℕ) (hi : i ≤ 881) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 9534 · unverified · axioms unavailable

```lean
lemma tested : (List.range 647).all (fun i => test (i+235)) = true
```

- `computed` · line 9536 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 881) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 10000 * trinum d (d-13) ≤ 52*d*3^d
```

- `extra_exact` · line 9551 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 9572 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 9588 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 9594 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.0052*w*(3:ℝ)^w
```

- `rows` · line 9606 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 881) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 9630 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 881) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0157*(3:ℝ)^k*M
```

- `bulk_short` · line 9652 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

- `low_octaves` · line 9672 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `ratio_short` · line 9683 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 9717 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 9742 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

- `omit_zero` · line 9768 · unverified · axioms unavailable

```lean
theorem omit_zero {k j v M : ℕ} (hk : 0 < k) (hj : 3 ∣ j) (hv : 2 ≤ v) :
    pcAP j (3^k) M * digitExtra v j = 0
```

- `eligible_exact` · line 9783 · unverified · axioms unavailable

```lean
theorem eligible_exact {k v : ℕ} (hv : 2 ≤ v) (hv' : v ≤ 2*k+1) :
    ∑ j ∈ range (3^(k+1)), eligible v j =
    Short.trinum k (2*k+1-v) + Short.trinum k (2*k+2-v)
```

- `col_eligible` · line 9804 · unverified · axioms unavailable

```lean
theorem col_eligible {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (v : ℕ) (hv : 2 ≤ v) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j : ℕ):ℝ) * h ≤
      3.01*(M:ℝ) * (∑ j ∈ range (3^k), eligible v j : ℕ)
```

- `col_eligible_bound` · line 9820 · unverified · axioms unavailable

```lean
theorem col_eligible_bound {h M k t : ℕ} (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (ht : 1 ≤ t) (ht' : t ≤ k) :
    ((∑ j ∈ range (3^(k+1)), pcAP j (3^(k+1)) M * digitExtra (k+1+t) j : ℕ):ℝ) * h ≤
      3.01*(M:ℝ) * ((Short.trinum k (k-t) + Short.trinum k (k+1-t) : ℕ) : ℝ)
```

- `scalar_verified` · line 9839 · unverified · axioms unavailable

```lean
theorem scalar_verified : (List.range 100).all (fun i => scalar (370+i)) = true
```

- `value_eq` · line 9846 · unverified · axioms unavailable

```lean
lemma value_eq {d x : ℕ} (hd : d ≤ 881) (hx : x ≤ 881) :
    Short.value d x = Short.trinum d x
```

- `scalar_at` · line 9851 · unverified · axioms unavailable

```lean
lemma scalar_at {w : ℕ} (hw : 370 ≤ w) (hu : w < 470) : scalar w = true
```

### [`scout-oeis-a240886.R1.H2.lean`](lean/unverified/scout-oeis-a240886.R1.H2.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `rankIndex_eq` · line 17 · unverified · axioms unavailable

```lean
theorem rankIndex_eq (j : Nat) (f : Nat → Nat) : rankIndex j f = f j
```

- `indexNat_eq` · line 32 · unverified · axioms unavailable

```lean
theorem indexNat_eq (n : Nat) : indexNat n = index n
```

- `batchJoin` · line 217 · unverified · axioms unavailable

```lean
theorem batchJoin {f : ℕ → Bool} {a m b : ℕ}
    (left : Batch f a m) (right : Batch f m b) : Batch f a b
```

- `findRange` · line 224 · unverified · axioms unavailable

```lean
private theorem findRange (e : ℕ → ℕ) (n j : ℕ) (lo : e 0 ≤ j) (hi : j < e n) :
    ∃ i < n, e i ≤ j ∧ j < e (i + 1)
```

- `coveredByRanges` · line 234 · unverified · axioms unavailable

```lean
theorem coveredByRanges {f : ℕ → Bool} {e : ℕ → ℕ} {n limit : ℕ}
    (start : e 0 = 0) (stop : e n = limit)
    (checks : Batch (checkRange f e) 0 n) : ∀ j < limit, f j = true
```

- `pairGroupChecked` · line 252 · unverified · axioms unavailable

```lean
theorem pairGroupChecked (i : ℕ) (hi : i < 57) : pairGroupCheck i = true
```

- `bigChain` · line 258 · unverified · axioms unavailable

```lean
theorem bigChain : bigPrimes.IsChain (· < ·)
```

- `bigLength` · line 262 · unverified · axioms unavailable

```lean
theorem bigLength : bigPrimes.length = 2246
```

- `oracleBatch0` · line 273 · unverified · axioms unavailable

```lean
private theorem oracleBatch0 : Batch oracleCheck 0 24
```

- `oracleBatch24` · line 280 · unverified · axioms unavailable

```lean
private theorem oracleBatch24 : Batch oracleCheck 24 48
```

- `oracleBatch48` · line 287 · unverified · axioms unavailable

```lean
private theorem oracleBatch48 : Batch oracleCheck 48 72
```

- `oracleBatch72` · line 294 · unverified · axioms unavailable

```lean
private theorem oracleBatch72 : Batch oracleCheck 72 96
```

- `oracleBatch96` · line 301 · unverified · axioms unavailable

```lean
private theorem oracleBatch96 : Batch oracleCheck 96 120
```

- `oracleBatch120` · line 308 · unverified · axioms unavailable

```lean
private theorem oracleBatch120 : Batch oracleCheck 120 144
```

- `oracleBatch144` · line 315 · unverified · axioms unavailable

```lean
private theorem oracleBatch144 : Batch oracleCheck 144 168
```

- `oracleBatch168` · line 322 · unverified · axioms unavailable

```lean
private theorem oracleBatch168 : Batch oracleCheck 168 192
```

- `oracleBatch192` · line 329 · unverified · axioms unavailable

```lean
private theorem oracleBatch192 : Batch oracleCheck 192 195
```

- `oracleClosed` · line 334 · unverified · axioms unavailable

```lean
theorem oracleClosed : ∀ j < 198704, SmallOracleRaw.test j = true
```

- `siftBatch0` · line 355 · unverified · axioms unavailable

```lean
private theorem siftBatch0 : Batch siftCheck 0 24
```

- `siftBatch24` · line 362 · unverified · axioms unavailable

```lean
private theorem siftBatch24 : Batch siftCheck 24 48
```

- `siftBatch48` · line 369 · unverified · axioms unavailable

```lean
private theorem siftBatch48 : Batch siftCheck 48 72
```

- `siftBatch72` · line 376 · unverified · axioms unavailable

```lean
private theorem siftBatch72 : Batch siftCheck 72 96
```

- `siftBatch96` · line 383 · unverified · axioms unavailable

```lean
private theorem siftBatch96 : Batch siftCheck 96 120
```

- `siftBatch120` · line 390 · unverified · axioms unavailable

```lean
private theorem siftBatch120 : Batch siftCheck 120 144
```

- `siftBatch144` · line 397 · unverified · axioms unavailable

```lean
private theorem siftBatch144 : Batch siftCheck 144 168
```

- `siftBatch168` · line 404 · unverified · axioms unavailable

```lean
private theorem siftBatch168 : Batch siftCheck 168 192
```

- `siftBatch192` · line 411 · unverified · axioms unavailable

```lean
private theorem siftBatch192 : Batch siftCheck 192 216
```

- `siftBatch216` · line 418 · unverified · axioms unavailable

```lean
private theorem siftBatch216 : Batch siftCheck 216 240
```

- `siftBatch240` · line 425 · unverified · axioms unavailable

```lean
private theorem siftBatch240 : Batch siftCheck 240 264
```

- `siftBatch264` · line 432 · unverified · axioms unavailable

```lean
private theorem siftBatch264 : Batch siftCheck 264 288
```

- `siftBatch288` · line 439 · unverified · axioms unavailable

```lean
private theorem siftBatch288 : Batch siftCheck 288 312
```

- `siftBatch312` · line 446 · unverified · axioms unavailable

```lean
private theorem siftBatch312 : Batch siftCheck 312 336
```

- `siftBatch336` · line 453 · unverified · axioms unavailable

```lean
private theorem siftBatch336 : Batch siftCheck 336 360
```

- `siftBatch360` · line 460 · unverified · axioms unavailable

```lean
private theorem siftBatch360 : Batch siftCheck 360 380
```

- `siftClosed` · line 465 · unverified · axioms unavailable

```lean
theorem siftClosed : ∀ j < 3949, sieveOK j = true
```

- `pairBatch0` · line 493 · unverified · axioms unavailable

```lean
private theorem pairBatch0 : Batch pairCheck 0 24
```

- `pairBatch24` · line 500 · unverified · axioms unavailable

```lean
private theorem pairBatch24 : Batch pairCheck 24 48
```

- `pairBatch48` · line 507 · unverified · axioms unavailable

```lean
private theorem pairBatch48 : Batch pairCheck 48 72
```

- `pairBatch72` · line 514 · unverified · axioms unavailable

```lean
private theorem pairBatch72 : Batch pairCheck 72 96
```

- `pairBatch96` · line 521 · unverified · axioms unavailable

```lean
private theorem pairBatch96 : Batch pairCheck 96 120
```

- `pairBatch120` · line 528 · unverified · axioms unavailable

```lean
private theorem pairBatch120 : Batch pairCheck 120 121
```

- `pairClosed` · line 533 · unverified · axioms unavailable

```lean
theorem pairClosed : ∀ j < 3950, piFastOK j = true
```

- `weightBatch0` · line 551 · unverified · axioms unavailable

```lean
private theorem weightBatch0 : Batch weightCheck 0 16
```

- `weightClosed` · line 556 · unverified · axioms unavailable

```lean
theorem weightClosed : ∀ j < 124, weightOK j = true
```

- `pulses_succ` · line 568 · unverified · axioms unavailable

```lean
lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1
```

- `pulses_bit` · line 577 · unverified · axioms unavailable

```lean
theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j
```

- `phase_bounds` · line 600 · unverified · axioms unavailable

```lean
lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p
```

- `divides_phase` · line 610 · unverified · axioms unavailable

```lean
lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j
```

- `progression_bit` · line 632 · unverified · axioms unavailable

```lean
lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i
```

- `pulses_lt` · line 650 · unverified · axioms unavailable

```lean
private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len)
```

- `laneSum_lt` · line 658 · unverified · axioms unavailable

```lean
private lemma laneSum_lt {w len : Nat} {f : Nat → Nat} (hf : ∀ i < len, f i < 2 ^ w) :
    laneSum w len f < 2 ^ (w * len)
```

- `laneSum_testBit` · line 676 · unverified · axioms unavailable

```lean
private lemma laneSum_testBit {w len : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < len, f i < 2 ^ w) (k : Nat) :
    (laneSum w len f).testBit k = (if k / w < len then (f (k / w)).testBit (k % w) else false)
```

- `laneMask_testBit` · line 713 · unverified · axioms unavailable

```lean
private lemma laneMask_testBit {w len : Nat} (hw : 0 < w) (k : Nat) :
    ((2 ^ w - 1) * pulses (2 * w) len).testBit k = decide (k / (2 * w) < len ∧ k % (2 * w) < w)
```

- `swarStep` · line 731 · unverified · axioms unavailable

```lean
private lemma swarStep {w len : Nat} (hw : 0 < w) {f : Nat → Nat}
    (hf : ∀ i < 2 * len, f i < 2 ^ w) :
    let x
```

- `laneSum_mod_eq` · line 789 · unverified · axioms unavailable

```lean
private lemma laneSum_mod_eq (len : Nat) (f : Nat → Nat) :
    laneSum 16 len f ≡ ∑ i ∈ range len, f i [MOD 65535]
```

- `laneSum_mod` · line 801 · unverified · axioms unavailable

```lean
private lemma laneSum_mod {len : Nat} {f : Nat → Nat}
    (hsum : ∑ i ∈ range len, f i < 65535) :
    laneSum 16 len f % 65535 = ∑ i ∈ range len, f i
```

- `eq_laneSum_one` · line 808 · unverified · axioms unavailable

```lean
private lemma eq_laneSum_one {len word : Nat} (hword : word < 2 ^ len) :
    word = laneSum 1 len (fun i => (word.testBit i).toNat)
```

- `swarPop_eq` · line 832 · unverified · axioms unavailable

```lean
theorem swarPop_eq {m w : Nat} (hm : 16 * m < 65535) (hw : w < 2 ^ (16 * m)) :
    swarPop m w = ∑ i ∈ range (16 * m), (w.testBit i).toNat
```

- `psPos` · line 901 · unverified · axioms unavailable

```lean
theorem psPos {p : Nat} (hp : p ∈ primes) : 0<p
```

- `bitHits` · line 908 · unverified · axioms unavailable

```lean
theorem bitHits {p : Nat} (hp : 0 < p) (b i : Nat) (hi : i<width) :
    ((pattern p) <<< phase b p).testBit i = true ↔ p∣b+i
```

- `bitsFold` · line 913 · unverified · axioms unavailable

```lean
theorem bitsFold (ps : List Nat) (hp : ∀ p ∈ ps, 0<p) (b i acc : Nat) (hi : i<width) :
    ((ps.foldl (fun v p => v ||| (pattern p <<< phase b p)) acc).testBit i = true) ↔
      acc.testBit i = true ∨ ∃ p ∈ ps, p∣b+i
```

- `sieveBit` · line 927 · unverified · axioms unavailable

```lean
theorem sieveBit (b i : Nat) (hi : i < width) : (sieve b).testBit i = survives (b+i)
```

- `sieveSmall` · line 932 · unverified · axioms unavailable

```lean
theorem sieveSmall (b : Nat) : sieve b < 2^width
```

- `popCorrect` · line 941 · unverified · axioms unavailable

```lean
theorem popCorrect {w : Nat} (hw : w < 2^width) :
    pop w = ∑ i ∈ range width, (w.testBit i).toNat
```

- `fullCount` · line 960 · unverified · axioms unavailable

```lean
theorem fullCount (b : Nat) : pop (sieve b) = countLen b width
```

- `partCount` · line 964 · unverified · axioms unavailable

```lean
theorem partCount (b n : Nat) (hn : n ≤ width) : pop (sieve b % 2^n) = countLen b n
```

- `countSplit` · line 975 · unverified · axioms unavailable

```lean
theorem countSplit (b u v : Nat) : countLen b (u+v) = countLen b u + countLen (b+u) v
```

- `fullBlocks` · line 982 · unverified · axioms unavailable

```lean
theorem fullBlocks (b k : Nat) :
    ((List.range k).map (fun j => pop (sieve (b+j*width)))).sum = countLen b (k*width)
```

- `segment_sound` · line 996 · unverified · axioms unavailable

```lean
theorem segment_sound (b n : Nat) : segment b n = countLen b n
```

- `meissel` · line 1009 · unverified · axioms unavailable

```lean
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card
```

- `prime_row` · line 1126 · unverified · axioms unavailable

```lean
lemma prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
    ((Nat.primesLE t).filter (p ≤ ·)).card = Nat.primeCounting t - Nat.primeCounting (p-1)
```

- `row_all` · line 1142 · unverified · axioms unavailable

```lean
private lemma row_all {p n : ℕ} (hp : 0 < p) :
    ((Nat.primesLE n).filter (p ≤ ·)).card = Nat.primeCounting n - Nat.primeCounting (p-1)
```

- `primeCount_of_rough` · line 1154 · unverified · axioms unavailable

```lean
theorem primeCount_of_rough (tab : ℕ → ℕ) (htab : ∀ n ≤ 745089, tab n=Nat.primeCounting n)
    {x : ℕ} (hx : 800 ≤ x) (hh : x ≤ 450232320)
    {big : List ℕ} (hn : big.Nodup) (he : big.toFinset = (Nat.primesLE 21220).filter (800 < ·)) :
    Nat.primeCounting x = rough x + tab 800 - 1 - (big.map (pairTerm tab x)).sum
```

- `isRough` · line 1181 · unverified · axioms unavailable

```lean
theorem isRough (hps : FactorListOk) (n : Nat) : survives n=true ↔ ∀ p∈Nat.primesLE 800, ¬p∣n
```

- `rough_range` · line 1188 · unverified · axioms unavailable

```lean
theorem rough_range (hps : FactorListOk) (n : Nat) : rough n = countLen 1 n
```

- `rough_delta` · line 1211 · unverified · axioms unavailable

```lean
theorem rough_delta (hps : FactorListOk) {a b : Nat} (ab : a ≤ b) : rough b = rough a + segment (a+1) (b-a)
```

- `rough_correct` · line 1221 · unverified · axioms unavailable

```lean
theorem rough_correct (hps : FactorListOk) (edges : ∀ j<last, edge j≤edge (j+1)) (cells : ∀ j<last, sieveOK j=true) :
    ∀ j ≤ last, phi j = rough (edge j)
```

- `shift_index` · line 1246 · unverified · axioms unavailable

```lean
theorem shift_index (q r : ℕ) : index (30*q+r) = 8*q+index r
```

- `shift_number` · line 1251 · unverified · axioms unavailable

```lean
theorem shift_number (q j : ℕ) : number (8*q+j) = 30*q+number j
```

- `wheel_step` · line 1256 · unverified · axioms unavailable

```lean
theorem wheel_step (n : ℕ) :
    (index (n+1) = index n ∧ (2 ∣ n+1 ∨ 3 ∣ n+1 ∨ 5 ∣ n+1)) ∨
    (index (n+1) = index n+1 ∧ number (index n) = n+1)
```

- `skips_composite` · line 1283 · unverified · axioms unavailable

```lean
theorem skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬ n.Prime
```

- `index_bound` · line 1288 · unverified · axioms unavailable

```lean
theorem index_bound {n b : ℕ} (h : n ≤ b) : index n < 8*(b/30+2)
```

- `light_ok` · line 1305 · unverified · axioms unavailable

```lean
theorem light_ok {n : ℕ} (hn : n≤863) : light n=true ↔ n.Prime
```

- `joinSmall` · line 1331 · unverified · axioms unavailable

```lean
theorem joinSmall {lo a b : ℕ} (h : smallValid lo a) (k : smallValid (lo+a) b) :
    smallValid lo (a+b)
```

- `sp0` · line 1337 · unverified · axioms unavailable

```lean
theorem sp0 : smallValid 0 54
```

- `sp54` · line 1339 · unverified · axioms unavailable

```lean
theorem sp54 : smallValid 54 54
```

- `sp108` · line 1341 · unverified · axioms unavailable

```lean
theorem sp108 : smallValid 108 54
```

- `sp162` · line 1343 · unverified · axioms unavailable

```lean
theorem sp162 : smallValid 162 54
```

- `sp216` · line 1345 · unverified · axioms unavailable

```lean
theorem sp216 : smallValid 216 54
```

- `sp270` · line 1347 · unverified · axioms unavailable

```lean
theorem sp270 : smallValid 270 54
```

- `sp324` · line 1349 · unverified · axioms unavailable

```lean
theorem sp324 : smallValid 324 54
```

- `sp378` · line 1351 · unverified · axioms unavailable

```lean
theorem sp378 : smallValid 378 54
```

- `sp432` · line 1353 · unverified · axioms unavailable

```lean
theorem sp432 : smallValid 432 54
```

- `sp486` · line 1355 · unverified · axioms unavailable

```lean
theorem sp486 : smallValid 486 54
```

- `sp540` · line 1357 · unverified · axioms unavailable

```lean
theorem sp540 : smallValid 540 54
```

- `sp594` · line 1359 · unverified · axioms unavailable

```lean
theorem sp594 : smallValid 594 54
```

- `sp648` · line 1361 · unverified · axioms unavailable

```lean
theorem sp648 : smallValid 648 54
```

- `sp702` · line 1363 · unverified · axioms unavailable

```lean
theorem sp702 : smallValid 702 54
```

- `sp756` · line 1365 · unverified · axioms unavailable

```lean
theorem sp756 : smallValid 756 54
```

- `sp810` · line 1367 · unverified · axioms unavailable

```lean
theorem sp810 : smallValid 810 54
```

- `smallPrimeDvd` · line 1369 · unverified · axioms unavailable

```lean
theorem smallPrimeDvd (p : ℕ) (bound : p≤863) (hp : p.Prime) : p ∣ radical
```

- `quick_ok` · line 1378 · unverified · axioms unavailable

```lean
theorem quick_ok {n : ℕ} (hn : n ≤ 745089) : quick n=true ↔ n.Prime
```

- `rawQuickAgree` · line 1411 · unverified · axioms unavailable

```lean
lemma rawQuickAgree {n : Nat} : SmallOracleRaw.quick n = quick n
```

- `rawStepAgree` · line 1417 · unverified · axioms unavailable

```lean
private theorem rawStepAgree (j : Nat) : SmallOracleRaw.test j = step j
```

- `allrowsFrom` · line 1421 · unverified · axioms unavailable

```lean
theorem allrowsFrom (rawOK : ∀ j,0≤j → j<198704 → SmallOracleRaw.test j=true) : covered 0 198704
```

- `fast_correct_of` · line 1425 · unverified · axioms unavailable

```lean
theorem fast_correct_of (allrows : covered 0 198704) (n : ℕ) (bound : n ≤ 745089) : fast n = Nat.primeCounting n
```

- `sameWheelCount` · line 1450 · unverified · axioms unavailable

```lean
private theorem sameWheelCount (n : ℕ) : WheelTableA590.fast n = HonestPi.fast n
```

- `smallPi_of` · line 1458 · unverified · axioms unavailable

```lean
theorem smallPi_of (rawOK : ∀ j,0≤j → j<198704 → SmallOracleRaw.test j=true) (n : Nat) (h : n≤745089) :
    WheelTableA590.fast n=Nat.primeCounting n
```

- `purePrimeList` · line 1466 · unverified · axioms unavailable

```lean
theorem purePrimeList : (List.range 801).filter SmallOracleRaw.quick = primes
```

- `factorsOK` · line 1470 · unverified · axioms unavailable

```lean
theorem factorsOK : FactorListOk
```

- `groupedAux` · line 1485 · unverified · axioms unavailable

```lean
theorem groupedAux {x f r : Nat} {ps : List Nat} (ok : tags f r ps = true) :
    FastGroupBench.sumOne x ps r = (ps.map (pairTerm WheelTableA590.fast x)).sum
```

- `groupSmall` · line 1494 · unverified · axioms unavailable

```lean
theorem groupSmall (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n=Nat.primeCounting n) {x f r : Nat} {ps : List Nat} (ok : tags f r ps = true) (sx : x < f*f) :
    (ps.map (pairTerm WheelTableA590.fast x)).sum=0
```

- `groupCorrect` · line 1507 · unverified · axioms unavailable

```lean
theorem groupCorrect (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n=Nat.primeCounting n) (x f r : Nat) (ps : List Nat) (ok : tags f r ps = true) :
    (if x<f*f then 0 else FastGroupBench.sumOne x ps r) = (ps.map (pairTerm WheelTableA590.fast x)).sum
```

- `allPairTags` · line 1518 · unverified · axioms unavailable

```lean
private theorem allPairTags {i : ℕ} (hi : i < 57) :
    tags ((primeGroup i).headD 0) (139 + 40 * i) (primeGroup i) = true
```

- `bigNodup` · line 1522 · unverified · axioms unavailable

```lean
theorem bigNodup : bigPrimes.Nodup
```

- `bigSet` · line 1526 · unverified · axioms unavailable

```lean
theorem bigSet (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) :
    bigPrimes.toFinset = (Nat.primesLE 21220).filter (800 < ·)
```

- `sumGroups` · line 1555 · unverified · axioms unavailable

```lean
private theorem sumGroups (f w : ℕ → ℕ) (g : ℕ → List ℕ) (groups : List ℕ)
    (check : ∀ i ∈ groups, f i = ((g i).map w).sum) :
    (groups.map f).sum = ((groups.flatMap g).map w).sum
```

- `pairSum` · line 1564 · unverified · axioms unavailable

```lean
theorem pairSum (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n)
    (x : ℕ) : FastGroupBench.allS x = (bigPrimes.map (pairTerm WheelTableA590.fast x)).sum
```

- `rawEdge_step` · line 1577 · unverified · axioms unavailable

```lean
private theorem rawEdge_step (k : ℕ) : 1≤rawEdge k ∧ rawEdge k≤rawEdge (k+1)
```

- `knotStepAt` · line 1606 · unverified · axioms unavailable

```lean
private theorem knotStepAt : ∀ i : Fin last, knotIndex i ≤ knotIndex (i+1:ℕ)
```

- `knotStep` · line 1609 · unverified · axioms unavailable

```lean
private theorem knotStep (i : ℕ) :
    knotIndex (min i last) ≤ knotIndex (min (i+1) last)
```

- `edge_step` · line 1616 · unverified · axioms unavailable

```lean
theorem edge_step (i : ℕ) : 1 ≤ edge i ∧ edge i ≤ edge (i+1)
```

- `edge_ceiling` · line 1620 · unverified · axioms unavailable

```lean
theorem edge_ceiling {k : ℕ} (h : k≤last) : edge k≤450232320
```

- `log_seven_bounds_aux` · line 1632 · unverified · axioms unavailable

```lean
private lemma log_seven_bounds_aux :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150
```

- `two_mul_div_add_le_log_one_add` · line 1646 · unverified · axioms unavailable

```lean
theorem two_mul_div_add_le_log_one_add {d : ℝ} (hd : 0 ≤ d) :
    2 * d / (2 + d) ≤ Real.log (1 + d)
```

- `log_one_add_le_mul_div` · line 1680 · unverified · axioms unavailable

```lean
theorem log_one_add_le_mul_div {d : ℝ} (hd : 0 ≤ d) :
    Real.log (1 + d) ≤ d * (2 + d) / (2 * (1 + d))
```

- `logAnchors_valid` · line 1740 · unverified · axioms unavailable

```lean
private lemma logAnchors_valid :
    ∀ x ∈ logAnchors, 0 < x.1 ∧ 0 < x.2.1 ∧
      (x.2.2.1 : ℝ) / logScale ≤ Real.log ((x.1 : ℝ) / x.2.1) ∧
      Real.log ((x.1 : ℝ) / x.2.1) ≤ (x.2.2.2 : ℝ) / logScale
```

- `pickAnchorAux_spec` · line 1854 · unverified · axioms unavailable

```lean
private lemma pickAnchorAux_spec (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat)
    (L : List (Nat × Nat × Nat × Nat))
    (hcur_mem : cur ∈ logAnchors) (hcur_le : cur.1 * bp2 ≤ a * cur.2.1)
    (hL : ∀ x ∈ L, x ∈ logAnchors) :
    let res
```

- `logRatBounds_correct` · line 1890 · unverified · axioms unavailable

```lean
theorem logRatBounds_correct {a b : Nat} (hb : 1 ≤ b) (hab : b ≤ a) :
    ((logRatLo a b : ℝ) / logScale) ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ ((logRatHi a b : ℝ) / logScale)
```

- `intLogs` · line 1999 · unverified · axioms unavailable

```lean
theorem intLogs {n : Nat} (hn : 1≤n) : ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*log n ∧ (logScale:ℝ)*log n ≤ (logRatBounds n 1).2
```

- `theta_increment` · line 2013 · unverified · axioms unavailable

```lean
theorem theta_increment {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) :
    (Nat.primeCounting b - Nat.primeCounting a : ℝ) * log a ≤ theta b - theta a ∧
    theta b - theta a ≤ (Nat.primeCounting b - Nat.primeCounting a : ℝ)*log b
```

- `mark_step` · line 2053 · unverified · axioms unavailable

```lean
theorem mark_step (scale : ℕ) {a b : Mark} {L U : ℕ} (hs : a.Sound scale)
    (ha : 1 ≤ a.n) (hab : a.n ≤ b.n) (hc : b.count = Nat.primeCounting b.n)
    (hL : (L:ℝ) ≤ scale * log a.n) (hU : (scale:ℝ) * log b.n ≤ U)
    (hl : b.lower ≤ a.lower + (b.count-a.count)*L)
    (hu : a.upper + (b.count-a.count)*U ≤ b.upper) : b.Sound scale
```

- `theta_between` · line 2075 · unverified · axioms unavailable

```lean
theorem theta_between {scale : ℕ} (sc : 0 < scale) {a b : Mark} (sa : a.Sound scale) (sb : b.Sound scale)
    (hl : 199*scale*b.n ≤ 200*a.lower) (hh : 200*b.upper ≤ 201*scale*a.n) {x : ℝ}
    (ha : a.n ≤ x) (hb : x ≤ b.n) : (199/200:ℝ)*x ≤ theta x ∧ theta x ≤ (201/200:ℝ)*x
```

- `scan_sound` · line 2100 · unverified · axioms unavailable

```lean
theorem scan_sound
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (logs : ∀ {n : Nat}, 1≤n → ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*log n ∧
      (logScale:ℝ)*log n ≤ (logRatBounds n 1).2)
    (edges : ∀ k<last, 1≤edge k ∧ edge k≤edge (k+1)) {j len l u v w : Nat}
    (start : (mark j l u).Sound logScale) (hi : j+len≤last)
    (done : scan j len l u = (v,w,true)) :
    (mark (j+len) v w).Sound logScale ∧ ∀ x : ℝ, edge j < x → x ≤ edge (j+len) →
      500000 ≤ x → (199/200:ℝ)*x ≤ theta x ∧ theta x ≤ (201/200:ℝ)*x
```

- `finite_theta_of_counts` · line 2155 · unverified · axioms unavailable

```lean
theorem finite_theta_of_counts
    (weights : ∀ i < 124, weightOK i = true)
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (logs : ∀ {n : Nat}, 1≤n → ((logRatBounds n 1).1:ℝ) ≤ (logScale:ℝ)*Real.log n ∧
      (logScale:ℝ)*Real.log n ≤ (logRatBounds n 1).2)
    (edges : ∀ k<last, 1≤edge k ∧ edge k≤edge (k+1)) {x : ℝ}
    (hx : 500000≤x) (hh : x≤450000000) : (199/200:ℝ)*x≤theta x ∧ theta x≤(201/200:ℝ)*x
```

- `recoveredCount` · line 2198 · unverified · axioms unavailable

```lean
theorem recoveredCount
    (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) {n : Nat} (ha : 800≤n) (hb : n≤450232320) :
    Nat.primeCounting n = A165660Meissel.rough n + 139 - 1 - FastGroupBench.allS n
```

- `undoPairSum` · line 2209 · unverified · axioms unavailable

```lean
private theorem undoPairSum {c pairs rough : Nat} (h : c+1+pairs=rough+139) :
    c = rough+139-1-pairs
```

- `grid_counts` · line 2213 · unverified · axioms unavailable

```lean
theorem grid_counts
    (smallPi : ∀ n ≤ 745089, WheelTableA590.fast n = Nat.primeCounting n) (sift : ∀ k<last, sieveOK k=true) (pairs : ∀ k≤last, piFastOK k=true) :
    ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k)
```

- `smallPi` · line 2232 · unverified · axioms unavailable

```lean
theorem smallPi (n : ℕ) (hn : n ≤ 745089) : WheelTableA590.fast n = Nat.primeCounting n
```

- `certified_grid_counts` · line 2235 · unverified · axioms unavailable

```lean
theorem certified_grid_counts {k : ℕ} (hk : k ≤ last) :
    piCount k = Nat.primeCounting (edge k)
```

- `finite_theta` · line 2239 · unverified · axioms unavailable

```lean
theorem finite_theta {x : ℝ} (hx : 500000 ≤ x) (hh : x ≤ 450000000) :
    |Chebyshev.theta x - x| ≤ x / 200
```

- `pack_add_length` · line 2263 · unverified · axioms unavailable

```lean
private theorem pack_add_length (b m n : ℕ) (f : ℕ → ℕ) :
    pack b (m + n) f = pack b m f + b ^ m * pack b n (fun i ↦ f (m + i))
```

- `floorPrefix_mul` · line 2272 · unverified · axioms unavailable

```lean
theorem floorPrefix_mul {b d : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (b - 1) * pack b n (fun i ↦ i / d) +
      b ^ d * (∑ j ∈ range (n / d), (b ^ d) ^ j) = n / d * b ^ n
```

- `floorBlock_decompose` · line 2302 · unverified · axioms unavailable

```lean
theorem floorBlock_decompose {b d : ℕ} (hb : 0 < b) (hd : 0 < d) (lo n : ℕ) :
    pack b n (fun i ↦ (lo + i) / d) =
      lo / d * (∑ j ∈ range n, b ^ j) +
        pack b (lo % d + n) (fun i ↦ i / d) / b ^ (lo % d)
```

- `floorPrefix_correct` · line 2327 · unverified · axioms unavailable

```lean
theorem floorPrefix_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (n : ℕ) :
    floorPrefix b d n = pack b n (fun i ↦ i / d)
```

- `floorBlock_correct` · line 2338 · unverified · axioms unavailable

```lean
theorem floorBlock_correct {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
    floorBlock b d lo n = pack b n (fun i ↦ (lo + i) / d)
```

- `floorBlock_mul` · line 2348 · unverified · axioms unavailable

```lean
theorem floorBlock_mul {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (lo n : ℕ) :
    (b - 1) * pack b n (fun i ↦ (lo + i) / d) + lo / d + floorJumps b d lo n =
      (lo + n) / d * b ^ n
```

- `jumpWord_correct` · line 2391 · unverified · axioms unavailable

```lean
theorem jumpWord_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
    jumpWord w d lo n = floorJumps (2 ^ w) d lo n
```

- `signedPack_cons` · line 2410 · unverified · axioms unavailable

```lean
private theorem signedPack_cons (c : Kernel) (t : ℕ × ℤ) (b lo n : ℕ) :
    signedPack b n (fun i ↦ value (t :: c) (lo + i)) =
      t.2 * (pack b n (fun i ↦ (lo + i) / t.1) : ℤ) +
      signedPack b n (fun i ↦ value c (lo + i))
```

- `kernelBlock_mul` · line 2417 · unverified · axioms unavailable

```lean
theorem kernelBlock_mul (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w) (lo n : ℕ) :
    (((2 : ℤ) ^ w) - 1) * signedPack (2 ^ w) n (fun i ↦ value c (lo + i)) +
      value c lo + jumps c w lo n = value c (lo + n) * (2 : ℤ) ^ (w * n)
```

- `kernelWord_correct` · line 2442 · unverified · axioms unavailable

```lean
theorem kernelWord_correct (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ}
    (hw : 0 < w) (lo n : ℕ) :
    kernelWord c w lo n = signedPack (2 ^ w) n (fun i ↦ value c (lo + i))
```

- `value_bounds` · line 2461 · unverified · axioms unavailable

```lean
theorem value_bounds (c : Kernel) (k : ℕ) :
    -(mass c * k : ℤ) ≤ value c k ∧ value c k ≤ mass c * k
```

- `signedPack_add_length` · line 2477 · unverified · axioms unavailable

```lean
private theorem signedPack_add_length (b m n : ℕ) (f : ℕ → ℤ) :
    signedPack b (m+n) f =
      signedPack b m f + (b:ℤ)^m * signedPack b n (fun i ↦ f (m+i))
```

- `signedPack_bounds` · line 2486 · unverified · axioms unavailable

```lean
private theorem signedPack_bounds {b : ℕ} (hb : 0 < b) (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i < n, -((b : ℤ) - 1) ≤ 2 * f i ∧ 2 * f i ≤ (b : ℤ) - 1) :
    -((b:ℤ)^n - 1) ≤ 2 * signedPack b n f ∧ 2 * signedPack b n f ≤ (b:ℤ)^n - 1
```

- `geom_double` · line 2512 · unverified · axioms unavailable

```lean
private theorem geom_double (g n : ℕ) : (∑ j ∈ range (n+n), (2 ^ g : ℕ)^j) =
    (∑ j ∈ range n, (2 ^ g : ℕ)^j) + ((∑ j ∈ range n, (2 ^ g : ℕ)^j) <<< (g*n))
```

- `pulseAux_correct` · line 2520 · unverified · axioms unavailable

```lean
theorem pulseAux_correct (g fuel n : ℕ) (h : n < 2^fuel) :
    pulseAux g fuel n = ∑ j ∈ range n, (2 ^ g : ℕ)^j
```

- `quickJump_correct` · line 2548 · unverified · axioms unavailable

```lean
theorem quickJump_correct {w d : ℕ} (hw : 0 < w) (hd : 0 < d) (lo n : ℕ) :
    quickJump w d lo n = jumpWord w d lo n
```

- `fastWord_correct` · line 2561 · unverified · axioms unavailable

```lean
theorem fastWord_correct (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) {w : ℕ} (hw : 0 < w)
    (lo n : ℕ) : fastWord c w lo n = signedPack (2^w) n (fun i ↦ value c (lo+i))
```

- `floor_cross_le` · line 2576 · unverified · axioms unavailable

```lean
private theorem floor_cross_le (a b d : ℕ) (hd : 0 < d) :
    a * (b / d) ≤ b * (a / d + 1)
```

- `cross_error` · line 2585 · unverified · axioms unavailable

```lean
theorem cross_error (c : Kernel) (hc : ∀ t ∈ c, 0 < t.1) (k q : ℕ) :
    |(q:ℤ)*value c k - (k:ℤ)*value c q| ≤ mass c * ((q:ℤ)+k)
```

- `log_seven_bounds` · line 2626 · unverified · axioms unavailable

```lean
private lemma log_seven_bounds :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150
```

- `T_nat_bounds` · line 2642 · unverified · axioms unavailable

```lean
private lemma T_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n ∧
    T n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n
```

- `T_stirling` · line 2674 · unverified · axioms unavailable

```lean
private lemma T_stirling {x : ℝ} (hx : 1 ≤ x) :
    |T x - (x * Real.log x - x + 1)| ≤ Real.log x
```

- `floor_div_natCast_eq` · line 2714 · unverified · axioms unavailable

```lean
private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k
```

- `T_eq_sum_psi` · line 2733 · unverified · axioms unavailable

```lean
private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ k ∈ Icc 1 ⌊x⌋₊, ψ (x / k)
```

- `T_div_eq_sum_dvd` · line 2787 · unverified · axioms unavailable

```lean
private lemma T_div_eq_sum_dvd {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T (x / d) = ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => d ∣ k), ψ (x / k)
```

- `abel_sum_Icc` · line 2812 · unverified · axioms unavailable

```lean
private lemma abel_sum_Icc (h a : ℕ → ℝ) (N : ℕ) (h0 : h 0 = 0) (ha : a (N + 1) = 0) :
    ∑ k ∈ Icc 1 N, (h k - h (k - 1)) * a k =
      ∑ k ∈ Icc 1 N, h k * (a k - a (k + 1))
```

- `evalH_cons_aux` · line 2833 · unverified · axioms unavailable

```lean
private lemma evalH_cons_aux (L : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
    L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) init =
      init + L.foldl (fun acc p => acc + p.2 * ((k / p.1 : ℕ) : ℤ)) 0
```

- `evalH_eq_sum` · line 2843 · unverified · axioms unavailable

```lean
private lemma evalH_eq_sum (L : List (ℕ × ℤ)) (k : ℕ) :
    evalH L k = (L.map (fun p => p.2 * ((k / p.1 : ℕ) : ℤ))).sum
```

- `evalH_zero` · line 2852 · unverified · axioms unavailable

```lean
private lemma evalH_zero (L : List (ℕ × ℤ)) : evalH L 0 = 0
```

- `evalH_sub_pred` · line 2858 · unverified · axioms unavailable

```lean
private lemma evalH_sub_pred (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {k : ℕ} (hk : 1 ≤ k) :
    evalH L k - evalH L (k - 1) =
      (L.map (fun p => if p.1 ∣ k then p.2 else 0)).sum
```

- `evalH_add` · line 2901 · unverified · axioms unavailable

```lean
private lemma evalH_add (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (k : ℕ) :
    evalH L (k + D) = evalH L k + evalH L D
```

- `evalH_periodic` · line 2918 · unverified · axioms unavailable

```lean
private lemma evalH_periodic (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L (k + D) = evalH L k
```

- `evalH_mod` · line 2923 · unverified · axioms unavailable

```lean
private lemma evalH_mod (L : List (ℕ × ℤ)) (D : ℕ) (_hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0) (k : ℕ) :
    evalH L k = evalH L (k % D)
```

- `list_sum_T_eq_abel` · line 2938 · unverified · axioms unavailable

```lean
private lemma list_sum_T_eq_abel (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    {x : ℝ} (hx : 0 ≤ x) :
    (L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum =
      ∑ k ∈ Icc 1 ⌊x⌋₊, ((evalH L k : ℝ) * (ψ (x / k) - ψ (x / (k + 1 : ℕ))))
```

- `list_mul_bal_aux` · line 2993 · unverified · axioms unavailable

```lean
private lemma list_mul_bal_aux (L : List (ℕ × ℤ)) (D : ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) :
    (D : ℝ) * (L.map (fun p => (p.2 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * ((D / p.1 : ℕ) : ℤ))).sum : ℝ)
```

- `list_sum_T_stirling` · line 3012 · unverified · axioms unavailable

```lean
private lemma list_sum_T_stirling (L : List (ℕ × ℤ)) (D : ℕ) (hD : 0 < D)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ D) (hbal : evalH L D = 0)
    {x : ℝ} (hx : (D : ℝ) ≤ x) :
    |(L.map (fun p => (p.2 : ℝ) * T (x / p.1))).sum -
      ((-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) * x + (sumC L : ℝ))| ≤
      (l1C L : ℝ) * Real.log x
```

- `upList_dvd` · line 3101 · unverified · axioms unavailable

```lean
private lemma upList_dvd : ∀ p ∈ upList, 0 < p.1 ∧ p.1 ∣ 2520
```

- `upList_bal` · line 3102 · unverified · axioms unavailable

```lean
private lemma upList_bal : evalH upList 2520 = 0
```

- `upList_sumC` · line 3103 · unverified · axioms unavailable

```lean
private lemma upList_sumC : sumC upList = -34
```

- `upList_l1C` · line 3104 · unverified · axioms unavailable

```lean
private lemma upList_l1C : l1C upList = 250
```

- `upList_h_nonneg` · line 3107 · unverified · axioms unavailable

```lean
private lemma upList_h_nonneg : ∀ k : Fin 2520, 0 ≤ evalH upList k.val
```

- `upList_h_ge_7` · line 3110 · unverified · axioms unavailable

```lean
private lemma upList_h_ge_7 : ∀ k : Fin 36, 1 ≤ k.val → 7 ≤ evalH upList k.val
```

- `log_eq_2357` · line 3122 · unverified · axioms unavailable

```lean
private lemma log_eq_2357 {d : ℕ} (h : d = 2 ^ v2 d * 3 ^ v3 d * 5 ^ v5 d * 7 ^ v7 d) :
    Real.log (d : ℝ) = (v2 d : ℝ) * Real.log 2 + (v3 d : ℝ) * Real.log 3 +
      (v5 d : ℝ) * Real.log 5 + (v7 d : ℝ) * Real.log 7
```

- `coeff_decomp` · line 3132 · unverified · axioms unavailable

```lean
private lemma coeff_decomp (L : List (ℕ × ℤ))
    (hfac : ∀ p ∈ L, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1) :
    (-(L.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum) =
      (-(L.map (fun p => (p.2 : ℝ) * (v2 p.1 : ℝ) / p.1)).sum) * Real.log 2 +
      (-(L.map (fun p => (p.2 : ℝ) * (v3 p.1 : ℝ) / p.1)).sum) * Real.log 3 +
      (-(L.map (fun p => (p.2 : ℝ) * (v5 p.1 : ℝ) / p.1)).sum) * Real.log 5 +
      (-(L.map (fun p => (p.2 : ℝ) * (v7 p.1 : ℝ) / p.1)).sum) * Real.log 7
```

- `upList_fac` · line 3157 · unverified · axioms unavailable

```lean
private lemma upList_fac :
    ∀ p ∈ upList, p.1 = 2 ^ v2 p.1 * 3 ^ v3 p.1 * 5 ^ v5 p.1 * 7 ^ v7 p.1
```

- `sum_rat_mul_aux` · line 3161 · unverified · axioms unavailable

```lean
private lemma sum_rat_mul_aux (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) :
    (2520 : ℝ) * (L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum =
      ((L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum : ℝ)
```

- `sum_rat_eq` · line 3180 · unverified · axioms unavailable

```lean
private lemma sum_rat_eq (L : List (ℕ × ℤ)) (f : ℕ → ℕ)
    (hdvd : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ 2520) (val : ℤ)
    (hcheck : (L.map (fun p => p.2 * (f p.1 : ℤ) * ((2520 / p.1 : ℕ) : ℤ))).sum = val) :
    (-(L.map (fun p => (p.2 : ℝ) * (f p.1 : ℝ) / p.1)).sum) = -(val : ℝ) / 2520
```

- `upList_A_le` · line 3188 · unverified · axioms unavailable

```lean
private lemma upList_A_le :
    -(upList.map (fun p => ((p.2 : ℝ) / p.1) * Real.log p.1)).sum ≤ (7.18550 : ℝ)
```

- `psi_div_diff_nonneg` · line 3203 · unverified · axioms unavailable

```lean
private lemma psi_div_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ψ (x / k) - ψ (x / (k + 1 : ℕ))
```

- `sum_psi_diff_telescope` · line 3210 · unverified · axioms unavailable

```lean
private lemma sum_psi_diff_telescope (x : ℝ) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (ψ (x / k) - ψ (x / (k + 1 : ℕ))) = ψ x - ψ (x / (M + 1 : ℕ))
```

- `psi_step_upper` · line 3218 · unverified · axioms unavailable

```lean
private lemma psi_step_upper {x : ℝ} (hx : 2520 ≤ x) :
    ψ x - ψ (x / 36) ≤ 1.02650 * x + 36 * Real.log x
```

- `psi_upper` · line 3258 · unverified · axioms unavailable

```lean
theorem psi_upper {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ 1.05583 * x + 7 * (Real.log x) ^ 2 + 1700
```

- `dividesBlock_sound` · line 3359 · unverified · axioms unavailable

```lean
private theorem dividesBlock_sound {v a k m : ℕ} (hc : dividesBlock v a k = true)
    (hm : a < m) (hk : m ≤ a + k) : m ∣ v
```

- `valid_sound` · line 3447 · unverified · axioms unavailable

```lean
private theorem valid_sound {rs : List (ℕ × ℕ)} {a u m : ℕ} (hc : valid a u rs = true)
    (prev : ∀ k, 1 ≤ k → k ≤ a → k ∣ u) (hm : a < m) (hmax : m ≤ 8192) :
    ∃ v : ℕ, 0 < v ∧ Nat.lcmUpto m ∣ v ∧ 694 * (v.log2 + 1) ≤ 1100 * m
```

- `checked` · line 3471 · unverified · axioms unavailable

```lean
private theorem checked : valid 0 1 rows = true
```

- `finite_cap` · line 3473 · unverified · axioms unavailable

```lean
private theorem finite_cap {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 8192) :
    psi x ≤ 11 / 10 * x
```

- `psi_le_eleven_tenths` · line 3497 · unverified · axioms unavailable

```lean
theorem psi_le_eleven_tenths {x : ℝ} (hx : 0 ≤ x) : psi x ≤ 11 / 10 * x
```

- `telescope_from` · line 3544 · unverified · axioms unavailable

```lean
private theorem telescope_from (x : ℝ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    ∑ k ∈ Icc 1 m, (if l≤k then psi (x/k) - psi (x/(k+1:ℕ)) else 0) =
      (if l ≤ m then psi (x/l) - psi (x/(m+1:ℕ)) else 0)
```

- `weighted_level` · line 3557 · unverified · axioms unavailable

```lean
theorem weighted_level (s : Steps) (hs : ∀ a ∈ s, 1≤a.1) {x : ℝ} (hx : 0≤x)
    (C : ℝ) (hc : ∀ y : ℝ, 0≤y → psi y ≤ C*y) (m : ℕ) :
    ∑ k ∈ Icc 1 m, ((level s k : ℝ) * (psi (x/k)-psi (x/(k+1:ℕ)))) ≤
      C*x*(cost s : ℝ)
```

- `divCast_bounds` · line 3596 · unverified · axioms unavailable

```lean
private theorem divCast_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1
```

- `sum16_bounds` · line 3606 · unverified · axioms unavailable

```lean
theorem sum16_bounds {a b : ℕ} (hb : 0 < b) (hab : 3*a ≤ b) :
    (sum16 a b : ℝ) ≤ scale * log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ∧
    (scale:ℝ) * log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ≤ sum16 a b + 21
```

- `log_bounds` · line 3663 · unverified · axioms unavailable

```lean
theorem log_bounds {n : ℕ} (hn : 0 < n) :
    (logLow n : ℝ) ≤ scale * log n ∧ (scale : ℝ) * log n ≤ logHigh n
```

- `point_stirling` · line 3706 · unverified · axioms unavailable

```lean
private theorem point_stirling {d : ℕ} {x : ℝ} (hd : 0<d) (hx : d≤x) :
    |T (x/d) - ((x*log x-x)/d - x * (log d/d))| ≤ 1 + log x
```

- `kernel_stirling` · line 3721 · unverified · axioms unavailable

```lean
theorem kernel_stirling (c : Kernel) (x : ℝ) (hc : ∀ t∈c, 0<t.1 ∧ (t.1:ℝ)≤x) :
    |factorialKernel c x - ((x*log x-x)*reciprocal c - x*logMoment c)| ≤
      mass c * (1+log x)
```

- `abel_kernel` · line 3741 · unverified · axioms unavailable

```lean
theorem abel_kernel (c : Kernel) (hc : ∀ t∈c, 0<t.1) {x : ℝ} (hx : 0≤x) :
    factorialKernel c x = ∑ k∈Icc 1 ⌊x⌋₊, (value c k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ)))
```

- `total_mass` · line 3745 · unverified · axioms unavailable

```lean
theorem total_mass {x : ℝ} (_hx : 0≤x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (psi (x/k)-psi (x/(k+1:ℕ))) = psi x
```

- `frac_center` · line 3755 · unverified · axioms unavailable

```lean
private theorem frac_center (k : ℕ) {d : ℕ} (hd : 0<d) :
    |((k/d:ℕ):ℝ)-(k:ℝ)/d+1/2| ≤ 1/2
```

- `centered_bound` · line 3764 · unverified · axioms unavailable

```lean
private theorem centered_bound (c : Kernel) (hc : ∀ t ∈ c, 0<t.1) (k : ℕ) :
    |(value c k:ℝ) - k*reciprocal c + (totalCoeff c:ℝ)/2| ≤ mass c/2
```

- `log_cost` · line 3784 · unverified · axioms unavailable

```lean
private theorem log_cost {x : ℝ} (hx : 450000000 ≤ x) :
    1 + log x ≤ 22*x/450000000
```

- `zdiv_bounds` · line 3806 · unverified · axioms unavailable

```lean
private theorem zdiv_bounds (a : ℤ) {d : ℕ} (hd : 0<d) :
    ((a/(d:ℤ):ℤ):ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d ≤ ((a/(d:ℤ):ℤ):ℝ)+1
```

- `s_bounds` · line 3816 · unverified · axioms unavailable

```lean
private theorem s_bounds (c : Kernel) (hc : ∀ t∈c, 0<t.1) :
    (lowerS c : ℝ) ≤ (10000000000000000:ℝ)*reciprocal c ∧
       (10000000000000000:ℝ)*reciprocal c ≤ lowerS c + (c.length:ℝ)
```

- `signedBounds_correct` · line 3831 · unverified · axioms unavailable

```lean
private theorem signedBounds_correct (c : Kernel) (hc : ∀ t∈c, 0<t.1)
    (l u : ℕ → ℤ) (v : ℕ → ℝ) (hv : ∀ t∈c, (l t.1 : ℝ) ≤ v t.1 ∧ v t.1 ≤ u t.1) :
    ((signedBounds c l u).1:ℝ) ≤ (c.map (fun t ↦ (t.2:ℝ)*v t.1/t.1)).sum ∧
      (c.map (fun t ↦ (t.2:ℝ)*v t.1/t.1)).sum ≤ ((signedBounds c l u).2:ℝ)
```

- `pulseCast` · line 3869 · unverified · axioms unavailable

```lean
private theorem pulseCast (n : ℕ) :
    (pulses 12 n : ℤ) = ∑ i ∈ range n, (4096 : ℤ) ^ i
```

- `digitMask_bit` · line 3878 · unverified · axioms unavailable

```lean
private theorem digitMask_bit {n i : ℕ} (hi : i < n) :
    (digitMask n).testBit (12 * i + 11) = true
```

- `packLanes` · line 3886 · unverified · axioms unavailable

```lean
private theorem packLanes (n : ℕ) (g : ℕ → ℤ) (hg : ∀ j < n, 0 ≤ g j) :
    (signedPack 4096 n g).toNat = laneSum 12 n (fun j ↦ (g j).toNat)
```

- `digitLower` · line 3897 · unverified · axioms unavailable

```lean
private theorem digitLower {n : ℕ} {g : ℕ → ℤ}
    (hg : ∀ i < n, 0 ≤ g i ∧ g i < 4096)
    (h : (signedPack 4096 n g).toNat &&& digitMask n = digitMask n) {i : ℕ} (hi : i < n) :
    2048 ≤ g i
```

- `affPack` · line 3918 · unverified · axioms unavailable

```lean
private theorem affPack (n : ℕ) (f : ℕ → ℤ) (a b : ℤ) :
    signedPack 4096 n (fun i ↦ a + b * f i) =
      a * (pulses 12 n : ℤ) + b * signedPack 4096 n f
```

- `bitBand_sound` · line 3934 · unverified · axioms unavailable

```lean
theorem bitBand_sound (lower upper : ℤ) (n : ℕ) (f : ℕ → ℤ)
    (hl : -64 ≤ lower ∧ lower ≤ 63) (hu : -64 ≤ upper ∧ upper ≤ 63)
    (hf : ∀ i < n, -1000 ≤ f i ∧ f i ≤ 1000)
    (checked : bitBand lower upper n (signedPack 4096 n f) = true) (i : ℕ) (hi : i < n) :
    lower ≤ f i ∧ f i ≤ upper
```

- `coeffs_pos` · line 3972 · unverified · axioms unavailable

```lean
theorem coeffs_pos : ∀ t ∈ coeffs, 0<t.1
```

- `coeffs_le_D` · line 3975 · unverified · axioms unavailable

```lean
theorem coeffs_le_D : ∀ t ∈ coeffs, t.1 ≤ D
```

- `coeffs_mass` · line 3978 · unverified · axioms unavailable

```lean
theorem coeffs_mass : mass coeffs = 562
```

- `coeffs_sum` · line 3981 · unverified · axioms unavailable

```lean
theorem coeffs_sum : totalCoeff coeffs = -2
```

- `trueKernel_stirling` · line 3986 · unverified · axioms unavailable

```lean
theorem trueKernel_stirling {x : ℝ} (hx : (D:ℝ)≤x) :
    |trueKernel x - x*slope| ≤ ((mass coeffs:ℝ)+|correction|)*(1+log x)
```

- `trueKernel_abel` · line 4002 · unverified · axioms unavailable

```lean
theorem trueKernel_abel {x : ℝ} (hx : 0≤x) :
    trueKernel x = ∑ k∈Icc 1 ⌊x⌋₊, floorReal k*(psi (x/k)-psi (x/(k+1:ℕ)))
```

- `diff_bound` · line 4017 · unverified · axioms unavailable

```lean
private theorem diff_bound {d : ℕ} (hd : 0<d) :
    (lowDiff d : ℝ) ≤ scale*(log D-log d) ∧ scale*(log D-log d) ≤ highDiff d
```

- `slope_expand` · line 4024 · unverified · axioms unavailable

```lean
private theorem slope_expand (c : Kernel) :
    (c.map (fun t ↦ (t.2:ℝ)*((scale:ℝ)*(log D-log t.1))/t.1)).sum =
      scale*(reciprocal c*log D - logMoment c)
```

- `log2_scaled` · line 4034 · unverified · axioms unavailable

```lean
private theorem log2_scaled : sum16 1 3 = 6931471805599446
```

- `logD_scaled` · line 4035 · unverified · axioms unavailable

```lean
private theorem logD_scaled : logLow D = 68232861223556799
```

- `logD_scaled_hi` · line 4036 · unverified · axioms unavailable

```lean
private theorem logD_scaled_hi : logHigh D = 68232861223557009
```

- `litLow_correct` · line 4045 · unverified · axioms unavailable

```lean
private theorem litLow_correct (d : ℕ) : logLow d = litLow d
```

- `diffLo_eq` · line 4049 · unverified · axioms unavailable

```lean
private theorem diffLo_eq : lowDiff = fastDiffLo
```

- `diffHi_eq` · line 4055 · unverified · axioms unavailable

```lean
private theorem diffHi_eq : highDiff = fastDiffHi
```

- `kernel_slope_sum` · line 4063 · unverified · axioms unavailable

```lean
private theorem kernel_slope_sum : lowerS coeffs = -2840896594
```

- `kernel_len` · line 4066 · unverified · axioms unavailable

```lean
private theorem kernel_len : coeffs.length = 560
```

- `correction_bounds` · line 4068 · unverified · axioms unavailable

```lean
theorem correction_bounds : 0 ≤ correction ∧ correction ≤ (1/3000:ℝ)
```

- `log_certificate` · line 4078 · unverified · axioms unavailable

```lean
private theorem log_certificate : signedBounds coeffs fastDiffLo fastDiffHi =
    (9999761970906975,9999761970909131)
```

- `slope_bounds` · line 4080 · unverified · axioms unavailable

```lean
theorem slope_bounds : (0.999975:ℝ) ≤ slope ∧ slope ≤ 0.999978
```

- `all_floor_bound` · line 4088 · unverified · axioms unavailable

```lean
theorem all_floor_bound (hcor : |correction| ≤ 1) (k : ℕ) :
    |floorReal k-1| ≤ 285
```

- `up_good` · line 4164 · unverified · axioms unavailable

```lean
theorem up_good : GoodIndices upS
```

- `down_good` · line 4167 · unverified · axioms unavailable

```lean
theorem down_good : GoodIndices downS
```

- `up_zero` · line 4170 · unverified · axioms unavailable

```lean
theorem up_zero : (upS.map Prod.snd).sum = 0
```

- `down_zero` · line 4173 · unverified · axioms unavailable

```lean
theorem down_zero : (downS.map Prod.snd).sum = 0
```

- `up_price` · line 4176 · unverified · axioms unavailable

```lean
theorem up_price : price upS ≤ 384000000
```

- `down_price` · line 4179 · unverified · axioms unavailable

```lean
theorem down_price : price downS ≤ 389000000
```

- `extra_cost` · line 4180 · unverified · axioms unavailable

```lean
theorem extra_cost : A165660Envelope.cost extra / 3000 < 717/1000000
```

- `tier_mem` · line 4190 · unverified · axioms unavailable

```lean
theorem tier_mem (d : ℕ) : tier d ∈ tiers
```

- `tier_lower` · line 4192 · unverified · axioms unavailable

```lean
theorem tier_lower (d : ℕ) : 50 ≤ (tier d).2
```

- `tier_size` · line 4194 · unverified · axioms unavailable

```lean
theorem tier_size {d : ℕ} (hd : d≤U+1) : (tier d).1*d ≤ 450000000
```

- `signed_moment` · line 4210 · unverified · axioms unavailable

```lean
theorem signed_moment (L : Kernel) (hg : GoodIndices L) {x : ℝ} (hx : 450000000 ≤ x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) =
      (L.map (fun t ↦ (t.2:ℝ)*psi (x/t.1))).sum
```

- `local_price` · line 4239 · unverified · axioms unavailable

```lean
private theorem local_price (t : ℕ × ℤ) {x : ℝ} (hx : 0≤x) (hq : Placewise x)
    (hd : 2≤t.1 ∧ t.1≤U+1) :
    (t.2:ℝ)*psi (x/t.1) ≤ (priceTerm t:ℝ)*x/100000000000
```

- `charged` · line 4266 · unverified · axioms unavailable

```lean
theorem charged (L : Kernel) (hg : GoodIndices L) {x : ℝ} (hx : 450000000≤x)
    (hq : Placewise x) :
    ∑ k∈Icc 1 ⌊x⌋₊, (signedLevel L k:ℝ)*(psi (x/k)-psi (x/(k+1:ℕ))) ≤
      (price L:ℝ)*x/100000000000
```

- `level_zero_after` · line 4279 · unverified · axioms unavailable

```lean
private theorem level_zero_after (L : Kernel) (hg : GoodIndices L)
    (h0 : (L.map Prod.snd).sum=0) {k : ℕ} (hk : U<k) : signedLevel L k = 0
```

- `extra_finite` · line 4288 · unverified · axioms unavailable

```lean
private theorem extra_finite (k : ℕ) (hk : k≤U) : k/D ≤ A165660Envelope.level extra k
```

- `extra_large` · line 4310 · unverified · axioms unavailable

```lean
private theorem extra_large (k : ℕ) (hk : U<k) : 855000 ≤ A165660Envelope.level extra k
```

- `point_bounds` · line 4316 · unverified · axioms unavailable

```lean
theorem point_bounds (hw : SmallWindows) {k : ℕ} (hk : 1≤k) :
    -((signedLevel downS k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000) ≤ floorReal k-1 ∧
    floorReal k-1 ≤ (signedLevel upS k:ℝ)+(A165660Envelope.level extra k:ℝ)/3000
```

- `boundary_first` · line 4346 · unverified · axioms unavailable

```lean
theorem boundary_first : boundary 0=1
```

- `boundary_last` · line 4347 · unverified · axioms unavailable

```lean
theorem boundary_last : boundary blockCount=U+1
```

- `at_scale` · line 4349 · unverified · axioms unavailable

```lean
private theorem at_scale : value coeffs 100000000 = -22
```

- `small_digits` · line 4351 · unverified · axioms unavailable

```lean
theorem small_digits {k : ℕ} (hk : k≤U) : -(1000:ℤ) ≤ value coeffs k ∧ value coeffs k ≤ 1000
```

- `stamp_up` · line 4358 · unverified · axioms unavailable

```lean
theorem stamp_up : stamps hiVal (blockCount+1) = upS
```

- `stamp_down` · line 4359 · unverified · axioms unavailable

```lean
theorem stamp_down : stamps loVal (blockCount+1) = downS
```

- `stamp_succ` · line 4361 · unverified · axioms unavailable

```lean
private theorem stamp_succ (f : ℕ → ℤ) (n k : ℕ) :
    signedLevel (stamps f (n+1)) k =
      signedLevel (stamps f n) k + if boundary n ≤ k then stepAt f n else 0
```

- `boundaries_ordered` · line 4372 · unverified · axioms unavailable

```lean
private theorem boundaries_ordered : ∀ i : Fin blockCount, boundary i < boundary (i+1:ℕ)
```

- `boundary_mono` · line 4375 · unverified · axioms unavailable

```lean
private theorem boundary_mono (a b : ℕ) (h : a≤b) (hB : b≤blockCount) :
    boundary a ≤ boundary b
```

- `stamp_level` · line 4389 · unverified · axioms unavailable

```lean
private theorem stamp_level (f : ℕ → ℤ) {i k : ℕ} (hi : i<blockCount)
    (ha : boundary i≤k) (hb : k<boundary (i+1)) :
    signedLevel (stamps f (blockCount+1)) k = f i
```

- `testBlock_sound` · line 4432 · unverified · axioms unavailable

```lean
theorem testBlock_sound {i k : ℕ} (hi : i<blockCount) (ha : boundary i ≤ k)
    (hb : k<boundary (i+1)) (hr : testBlock i = true) :
    -signedLevel downS k ≤ value coeffs k-1 ∧ value coeffs k-1 ≤ signedLevel upS k
```

- `find_boundary` · line 4455 · unverified · axioms unavailable

```lean
private theorem find_boundary (n k : ℕ) (hl : boundary 0≤k) (hh : k<boundary n) :
    ∃ i<n, boundary i≤k ∧ k<boundary (i+1)
```

- `windows_from_tests` · line 4465 · unverified · axioms unavailable

```lean
theorem windows_from_tests (h : ∀ i<blockCount, testBlock i=true) :
    SmallWindows
```

- `difference` · line 4480 · unverified · axioms unavailable

```lean
private theorem difference {x : ℝ} (hx : 0≤x) :
    trueKernel x-psi x = ∑ k∈Icc 1 ⌊x⌋₊, (floorReal k-1)*(psi (x/k)-psi (x/(k+1:ℕ)))
```

- `extra_charge` · line 4487 · unverified · axioms unavailable

```lean
private theorem extra_charge {x : ℝ} (hx : 0≤x) :
    ∑ k∈Icc 1 ⌊x⌋₊, ((A165660Envelope.level extra k:ℝ)/3000)*
      (psi (x/k)-psi (x/(k+1:ℕ))) ≤ (11/10)*x*(717/1000000)
```

- `psi_step` · line 4504 · unverified · axioms unavailable

```lean
theorem psi_step (hw : SmallWindows) {x : ℝ} (hx : 450000000≤x) (hq : Placewise x) :
    0.99510*x ≤ psi x ∧ psi x ≤ 1.00485*x
```

- `compact_psi` · line 4540 · unverified · axioms unavailable

```lean
theorem compact_psi (hw : SmallWindows) (hf : FiniteSupport) {x : ℝ} (hx : 450000000≤x) :
    0.99510*x ≤ psi x ∧ psi x ≤ 1.00485*x
```

- `compact_theta` · line 4582 · unverified · axioms unavailable

```lean
theorem compact_theta (hw : SmallWindows) (hf : FiniteSupport) {x:ℝ} (hx : 450000000≤x) :
    (199/200:ℝ)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (201/200:ℝ)*x
```

- `split_word` · line 4631 · unverified · axioms unavailable

```lean
private theorem split_word (m n : ℕ) (hm : m ≤ n) (f : ℕ → ℤ)
    (hf : ∀ j < m, -(4095 : ℤ) ≤ 2 * f j ∧ 2 * f j ≤ 4095) :
    let base
```

- `chunk_step` · line 4674 · unverified · axioms unavailable

```lean
private theorem chunk_step {i n : ℕ} (hi : i + (n + 1) ≤ blockCount)
    (h : testChunk i (n + 1) = true) : testBlock i = true ∧ testChunk (i + 1) n = true
```

- `testChunk_sound` · line 4725 · unverified · axioms unavailable

```lean
theorem testChunk_sound {i n j : ℕ} (hi : i + n ≤ blockCount)
    (h : testChunk i n = true) (ha : i ≤ j) (hb : j < i + n) : testBlock j = true
```

- `psi_le_theta_two_sqrt` · line 4744 · unverified · axioms unavailable

```lean
theorem psi_le_theta_two_sqrt {x:ℝ} (hx : 1000≤x) : psi x ≤ theta x+2*sqrt x
```

- `tiers_meta` · line 4776 · unverified · axioms unavailable

```lean
theorem tiers_meta : ∀ t∈tiers, 1000≤t.1 ∧ t.2≤10000
```

- `bin_band` · line 4778 · unverified · axioms unavailable

```lean
private theorem bin_band {a b : Mark} (sa : a.Sound logScale) (sb : b.Sound logScale)
    (hOK : tierOK a.n b.n a.lower b.upper = true) {t : ℕ×ℕ} (ht : t∈tiers)
    {y:ℝ} (hT : t.1≤y) (ha : a.n≤y) (hb : y≤b.n) :
    (10000-(t.2:ℝ))*y ≤ 10000*psi y ∧ 10000*psi y ≤ (10000+(t.2:ℝ))*y
```

- `scan_sound` · line 4815 · unverified · axioms unavailable

```lean
private theorem scan_sound
    (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    {j n l u v w : ℕ} (initial : (mark j l u).Sound logScale) (hEnd : j+n≤last)
    (hDone : supportScan j n l u = (v,w,true)) :
    (mark (j+n) v w).Sound logScale ∧ ∀ t∈tiers, ∀ y:ℝ, t.1≤y →
      edge j<y → y≤edge (j+n) → (10000-(t.2:ℝ))*y≤10000*psi y ∧
        10000*psi y≤(10000+(t.2:ℝ))*y
```

- `support_from_grid` · line 4853 · unverified · axioms unavailable

```lean
theorem support_from_grid (scores : ∀ {k}, k≤last → piCount k=Nat.primeCounting (edge k))
    (checks : ∀ i<124, supportOK i=true) : FiniteSupport
```

- `checkedAt` · line 4899 · unverified · axioms unavailable

```lean
private theorem checkedAt {f : ℕ → Bool} {a b i : ℕ} (h : Checked f a b)
    (ha : a ≤ i) (hb : i < b) : f i = true
```

- `checkedJoin` · line 4903 · unverified · axioms unavailable

```lean
private theorem checkedJoin {f : ℕ → Bool} {a m b : ℕ} (left : Checked f a m)
    (right : Checked f m b) : Checked f a b
```

- `Window_0` · line 4918 · unverified · axioms unavailable

```lean
private theorem Window_0 : Checked checkWindowGroup 0 2
```

- `Window_2` · line 4924 · unverified · axioms unavailable

```lean
private theorem Window_2 : Checked checkWindowGroup 2 4
```

- `Window_4` · line 4930 · unverified · axioms unavailable

```lean
private theorem Window_4 : Checked checkWindowGroup 4 6
```

- `Window_6` · line 4936 · unverified · axioms unavailable

```lean
private theorem Window_6 : Checked checkWindowGroup 6 8
```

- `Window_8` · line 4942 · unverified · axioms unavailable

```lean
private theorem Window_8 : Checked checkWindowGroup 8 10
```

- `Window_10` · line 4948 · unverified · axioms unavailable

```lean
private theorem Window_10 : Checked checkWindowGroup 10 12
```

- `Window_12` · line 4954 · unverified · axioms unavailable

```lean
private theorem Window_12 : Checked checkWindowGroup 12 14
```

- `Window_14` · line 4960 · unverified · axioms unavailable

```lean
private theorem Window_14 : Checked checkWindowGroup 14 16
```

- `Window_16` · line 4966 · unverified · axioms unavailable

```lean
private theorem Window_16 : Checked checkWindowGroup 16 18
```

- `Window_18` · line 4972 · unverified · axioms unavailable

```lean
private theorem Window_18 : Checked checkWindowGroup 18 20
```

- `Window_20` · line 4978 · unverified · axioms unavailable

```lean
private theorem Window_20 : Checked checkWindowGroup 20 22
```

- `Window_22` · line 4984 · unverified · axioms unavailable

```lean
private theorem Window_22 : Checked checkWindowGroup 22 24
```

- `Window_24` · line 4990 · unverified · axioms unavailable

```lean
private theorem Window_24 : Checked checkWindowGroup 24 26
```

- `Window_26` · line 4996 · unverified · axioms unavailable

```lean
private theorem Window_26 : Checked checkWindowGroup 26 28
```

- `Window_28` · line 5002 · unverified · axioms unavailable

```lean
private theorem Window_28 : Checked checkWindowGroup 28 30
```

- `Window_30` · line 5008 · unverified · axioms unavailable

```lean
private theorem Window_30 : Checked checkWindowGroup 30 32
```

- `Window_32` · line 5014 · unverified · axioms unavailable

```lean
private theorem Window_32 : Checked checkWindowGroup 32 34
```

- `Window_34` · line 5020 · unverified · axioms unavailable

```lean
private theorem Window_34 : Checked checkWindowGroup 34 36
```

- `Window_36` · line 5026 · unverified · axioms unavailable

```lean
private theorem Window_36 : Checked checkWindowGroup 36 38
```

- `Window_38` · line 5032 · unverified · axioms unavailable

```lean
private theorem Window_38 : Checked checkWindowGroup 38 40
```

- `Window_40` · line 5038 · unverified · axioms unavailable

```lean
private theorem Window_40 : Checked checkWindowGroup 40 42
```

- `Window_42` · line 5044 · unverified · axioms unavailable

```lean
private theorem Window_42 : Checked checkWindowGroup 42 44
```

- `Window_44` · line 5050 · unverified · axioms unavailable

```lean
private theorem Window_44 : Checked checkWindowGroup 44 46
```

- `Window_46` · line 5056 · unverified · axioms unavailable

```lean
private theorem Window_46 : Checked checkWindowGroup 46 48
```

- `Window_48` · line 5062 · unverified · axioms unavailable

```lean
private theorem Window_48 : Checked checkWindowGroup 48 50
```

- `Window_50` · line 5068 · unverified · axioms unavailable

```lean
private theorem Window_50 : Checked checkWindowGroup 50 52
```

- `Window_52` · line 5074 · unverified · axioms unavailable

```lean
private theorem Window_52 : Checked checkWindowGroup 52 54
```

- `Window_54` · line 5080 · unverified · axioms unavailable

```lean
private theorem Window_54 : Checked checkWindowGroup 54 56
```

- `Window_56` · line 5086 · unverified · axioms unavailable

```lean
private theorem Window_56 : Checked checkWindowGroup 56 58
```

- `Window_58` · line 5092 · unverified · axioms unavailable

```lean
private theorem Window_58 : Checked checkWindowGroup 58 60
```

- `allWindowChecks` · line 5096 · unverified · axioms unavailable

```lean
private theorem allWindowChecks : Checked checkWindowGroup 0 60
```

- `Support_0` · line 5101 · unverified · axioms unavailable

```lean
private theorem Support_0 : Checked supportOK 0 8
```

- `Support_8` · line 5107 · unverified · axioms unavailable

```lean
private theorem Support_8 : Checked supportOK 8 16
```

- `Support_16` · line 5113 · unverified · axioms unavailable

```lean
private theorem Support_16 : Checked supportOK 16 24
```

- `Support_24` · line 5119 · unverified · axioms unavailable

```lean
private theorem Support_24 : Checked supportOK 24 32
```

- `Support_32` · line 5125 · unverified · axioms unavailable

```lean
private theorem Support_32 : Checked supportOK 32 40
```

- `Support_40` · line 5131 · unverified · axioms unavailable

```lean
private theorem Support_40 : Checked supportOK 40 48
```

- `Support_48` · line 5137 · unverified · axioms unavailable

```lean
private theorem Support_48 : Checked supportOK 48 56
```

- `Support_56` · line 5143 · unverified · axioms unavailable

```lean
private theorem Support_56 : Checked supportOK 56 64
```

- `Support_64` · line 5149 · unverified · axioms unavailable

```lean
private theorem Support_64 : Checked supportOK 64 72
```

- `Support_72` · line 5155 · unverified · axioms unavailable

```lean
private theorem Support_72 : Checked supportOK 72 80
```

- `Support_80` · line 5161 · unverified · axioms unavailable

```lean
private theorem Support_80 : Checked supportOK 80 88
```

- `Support_88` · line 5167 · unverified · axioms unavailable

```lean
private theorem Support_88 : Checked supportOK 88 96
```

- `Support_96` · line 5173 · unverified · axioms unavailable

```lean
private theorem Support_96 : Checked supportOK 96 104
```

- `Support_104` · line 5179 · unverified · axioms unavailable

```lean
private theorem Support_104 : Checked supportOK 104 112
```

- `Support_112` · line 5185 · unverified · axioms unavailable

```lean
private theorem Support_112 : Checked supportOK 112 120
```

- `Support_120` · line 5191 · unverified · axioms unavailable

```lean
private theorem Support_120 : Checked supportOK 120 124
```

- `allSupportChecks` · line 5195 · unverified · axioms unavailable

```lean
private theorem allSupportChecks : Checked supportOK 0 124
```

- `small_windows_certified` · line 5198 · unverified · axioms unavailable

```lean
theorem small_windows_certified : SmallWindows
```

- `support_checks_certified` · line 5206 · unverified · axioms unavailable

```lean
theorem support_checks_certified : ∀ i < 124, supportOK i = true
```

- `finite_support_of_grid` · line 5209 · unverified · axioms unavailable

```lean
theorem finite_support_of_grid
    (counts : ∀ {k : ℕ}, k ≤ last → piCount k = Nat.primeCounting (edge k)) : FiniteSupport
```

- `theta_large_of_grid` · line 5213 · unverified · axioms unavailable

```lean
theorem theta_large_of_grid
    (counts : ∀ {k : ℕ}, k ≤ last → piCount k = Nat.primeCounting (edge k)) :
    ∀ x : ℝ, 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200
```

- `theta_large` · line 5226 · unverified · axioms unavailable

```lean
theorem theta_large : ∀ x : ℝ, 450000000 ≤ x → |Chebyshev.theta x - x| ≤ x / 200
```

- `sum_interval_neg_one_pow` · line 5263 · unverified · axioms unavailable

```lean
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0
```

- `hFun_pos` · line 5303 · unverified · axioms unavailable

```lean
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p
```

- `prod_hFun_pos` · line 5306 · unverified · axioms unavailable

```lean
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p
```

- `one_le_selbergG` · line 5311 · unverified · axioms unavailable

```lean
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D
```

- `selbergWeight_mul_prod` · line 5318 · unverified · axioms unavailable

```lean
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p
```

- `selbergY` · line 5330 · unverified · axioms unavailable

```lean
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0
```

- `prod_union_eq` · line 5369 · unverified · axioms unavailable

```lean
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0
```

- `selberg_mainTerm` · line 5396 · unverified · axioms unavailable

```lean
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D
```

- `abs_selbergWeight_le` · line 5442 · unverified · axioms unavailable

```lean
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1
```

- `selbergWeight_empty` · line 5499 · unverified · axioms unavailable

```lean
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1
```

- `selberg_sieve_abstract` · line 5516 · unverified · axioms unavailable

```lean
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
```

- `count_periodic_mul` · line 5586 · unverified · axioms unavailable

```lean
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m
```

- `card_filter_range_periodic` · line 5601 · unverified · axioms unavailable

```lean
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card
```

- `card_filter_range_mul` · line 5632 · unverified · axioms unavailable

```lean
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card
```

- `card_filter_range_shift` · line 5660 · unverified · axioms unavailable

```lean
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card
```

- `card_filter_range_prod` · line 5696 · unverified · axioms unavailable

```lean
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card
```

- `card_residue_error` · line 5738 · unverified · axioms unavailable

```lean
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ)
```

- `selberg_residue` · line 5763 · unverified · axioms unavailable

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

- `levelFamily_subset` · line 5808 · unverified · axioms unavailable

```lean
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q
```

- `levelFamily_down` · line 5811 · unverified · axioms unavailable

```lean
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z
```

- `empty_mem_levelFamily` · line 5818 · unverified · axioms unavailable

```lean
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z
```

- `prod_injOn` · line 5822 · unverified · axioms unavailable

```lean
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T
```

- `card_levelFamily_le` · line 5835 · unverified · axioms unavailable

```lean
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z
```

- `selberg_residue_level` · line 5850 · unverified · axioms unavailable

```lean
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4
```

- `selbergG_congr` · line 5890 · unverified · axioms unavailable

```lean
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D
```

- `hFun_inv_nonneg` · line 5897 · unverified · axioms unavailable

```lean
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `geom_le_hFun` · line 5904 · unverified · axioms unavailable

```lean
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `sum_fiber_le_prod` · line 5913 · unverified · axioms unavailable

```lean
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p
```

- `harmonic_le_selbergG` · line 5970 · unverified · axioms unavailable

```lean
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `log_le_sum_Ico_inv` · line 5990 · unverified · axioms unavailable

```lean
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ)
```

- `log_le_selbergG` · line 6001 · unverified · axioms unavailable

```lean
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z)
```

- `selbergG_le_prod_mul` · line 6008 · unverified · axioms unavailable

```lean
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `prod_one_add_hFun_mul_totient` · line 6056 · unverified · axioms unavailable

```lean
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1
```

- `totient_mul_log_le_selbergG` · line 6072 · unverified · axioms unavailable

```lean
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
```

- `selberg_residue_level_one` · line 6102 · unverified · axioms unavailable

```lean
theorem selberg_residue_level_one (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω : ∀ p ∈ Q, omega C p = 1) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 2
```

- `sifted_count_sharp` · line 6130 · unverified · axioms unavailable

```lean
theorem sifted_count_sharp (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 2
```

- `gs_mul` · line 6203 · unverified · axioms unavailable

```lean
lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k)
```

- `gsF_eq` · line 6213 · unverified · axioms unavailable

```lean
lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k
```

- `testBit_gs` · line 6219 · unverified · axioms unavailable

```lean
lemma testBit_gs {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (gs p k).testBit i = decide (p ∣ i ∧ i < p * k)
```

- `mskR_eq` · line 6253 · unverified · axioms unavailable

```lean
lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n
```

- `land_mskR` · line 6262 · unverified · axioms unavailable

```lean
lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n)
```

- `laneSum_step` · line 6278 · unverified · axioms unavailable

```lean
lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x
```

- `laneSum_popL` · line 6315 · unverified · axioms unavailable

```lean
lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x
```

- `laneSum_one_count` · line 6325 · unverified · axioms unavailable

```lean
lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n
```

- `pcnt_eq` · line 6337 · unverified · axioms unavailable

```lean
lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d)
```

- `repeat_bits` · line 6348 · unverified · axioms unavailable

```lean
lemma repeat_bits {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) (k i : ℕ)
    (hi : i < p*k) :
    (gs p k * (2^r - 1)).testBit i = decide (i % p < r)
```

- `test_runs` · line 6367 · unverified · axioms unavailable

```lean
lemma test_runs {S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (runs S p r).testBit i = decide (i % p < r)
```

- `test_band` · line 6379 · unverified · axioms unavailable

```lean
lemma test_band {a S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (band a S p r).testBit i = decide ((a+i) % p < r)
```

- `test_crosses` · line 6399 · unverified · axioms unavailable

```lean
theorem test_crosses {a S p i : ℕ} (hp : 0 < p) (hi : i < S) :
    (crosses a S p).testBit i = true ↔ p ∣ a+i
```

- `test_survivors` · line 6418 · unverified · axioms unavailable

```lean
theorem test_survivors {l : List ℕ} {a S i : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hi : i < S) :
    (survivors l a S).testBit i = true ↔ avoided l (a+i)
```

- `atLeast_eq` · line 6446 · unverified · axioms unavailable

```lean
theorem atLeast_eq (d a m : ℕ) {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) :
    atLeast d a m p r = ∑ i ∈ range (2^d),
        if m.testBit i then (if r ≤ (a+i) % p then 1 else 0) else 0
```

- `contribution_eq` · line 6457 · unverified · axioms unavailable

```lean
theorem contribution_eq (d a m : ℕ) {q : ℕ} (hq : 0 < q) :
    contribution d a m q = ∑ i ∈ range (2^d),
      if m.testBit i then (a+i) / q % 3 else 0
```

- `score_eq` · line 6474 · unverified · axioms unavailable

```lean
theorem score_eq (d a m w : ℕ) :
    score d a m w = ∑ i ∈ range (2^d), if m.testBit i then
      ∑ j ∈ range w, (a+i) / 3^j % 3 else 0
```

- `sum_trits` · line 6486 · unverified · axioms unavailable

```lean
theorem sum_trits (w n : ℕ) (hn : n < 3^w) :
    ∑ j ∈ range w, n / 3^j % 3 = (Nat.digits 3 n).sum
```

- `segment_eq` · line 6507 · unverified · axioms unavailable

```lean
lemma segment_eq {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) :
    segment l w d a = ∑ i ∈ range (2^d), rough l (a+i)
```

- `s_le` · line 6516 · unverified · axioms unavailable

```lean
lemma s_le {w n : ℕ} (h : n < 3^w) : (Nat.digits 3 n).sum ≤ 2*w
```

- `missed` · line 6522 · unverified · axioms unavailable

```lean
lemma missed {l : List ℕ} {n : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hn : n.Prime)
    (h : ¬avoided l n) : n ∈ l
```

- `segment_upper` · line 6532 · unverified · axioms unavailable

```lean
lemma segment_upper {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) (ha : ∀ p ∈ l, p < a) :
    digitSumPrimesBelow (a+2^d) ≤ digitSumPrimesBelow a + segment l w d a
```

- `initial_upper` · line 6548 · unverified · axioms unavailable

```lean
lemma initial_upper {l : List ℕ} {w d : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : 2^d ≤ 3^w) :
    digitSumPrimesBelow (2^d) ≤ segment l w d 0 + l.length*(2*w)
```

- `certify_bound` · line 6584 · unverified · axioms unavailable

```lean
theorem certify_bound {l : List ℕ} {w d stop k a v : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a + k*2^d ≤ 3^w)
    (hc : certify l w d stop k a v = true) (hv : digitSumPrimesBelow a ≤ v) :
    covered d a k ∧ digitSumPrimesBelow (a + k*2^d) ≤ stop
```

- `checkBatch` · line 6611 · unverified · axioms unavailable

```lean
theorem checkBatch {l : List ℕ} {w d a k v z : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a+k*2^d ≤ 3^w)
    (hc : certify l w d z k a v = true) : Batch d a k v z
```

- `Batch.join` · line 6617 · unverified · axioms unavailable

```lean
theorem Batch.join {d a k v y j z : ℕ} (b : Batch d a k v y)
    (c : Batch d (a+k*2^d) j y z) : Batch d a (k+j) v z
```

- `at_octave` · line 6630 · unverified · axioms unavailable

```lean
theorem at_octave {d : ℕ} (h : covered d (2^(d+8)) 256) (hd : 16 ≤ d) :
    ∀ part < 256, digitSumPrimesBelow ((257+part)*2^d) < (256+part)*2^d
```

- `top14` · line 6651 · unverified · axioms unavailable

```lean
theorem top14 : digitSumPrimesBelow 262144 ≤ 264773
```

- `low15` · line 6666 · unverified · axioms unavailable

```lean
theorem low15 : ∀ p ∈ list15, 2 ≤ p
```

- `high15` · line 6672 · unverified · axioms unavailable

```lean
theorem high15 : ∀ p ∈ list15, p < 262144
```

- `cert15_0` · line 6678 · unverified · axioms unavailable

```lean
theorem cert15_0 : Batch 18 262144 8 264773 2331861
```

- `cert15_8` · line 6684 · unverified · axioms unavailable

```lean
theorem cert15_8 : Batch 18 2359296 8 2331861 4454218
```

- `cert15_16` · line 6690 · unverified · axioms unavailable

```lean
theorem cert15_16 : Batch 18 4456448 8 4454218 6459015
```

- `cert15_24` · line 6696 · unverified · axioms unavailable

```lean
theorem cert15_24 : Batch 18 6553600 8 6459015 8529520
```

- `cert15_32` · line 6702 · unverified · axioms unavailable

```lean
theorem cert15_32 : Batch 18 8650752 8 8529520 10615941
```

- `cert15_40` · line 6708 · unverified · axioms unavailable

```lean
theorem cert15_40 : Batch 18 10747904 8 10615941 12742008
```

- `cert15_48` · line 6714 · unverified · axioms unavailable

```lean
theorem cert15_48 : Batch 18 12845056 8 12742008 14839179
```

- `cert15_56` · line 6720 · unverified · axioms unavailable

```lean
theorem cert15_56 : Batch 18 14942208 7 14839179 16487970
```

- `full15` · line 6726 · unverified · axioms unavailable

```lean
theorem full15 : Batch 18 262144 63 264773 16487970
```

- `top15` · line 6730 · unverified · axioms unavailable

```lean
theorem top15 : digitSumPrimesBelow 16777216 ≤ 16487970
```

- `low16` · line 6742 · unverified · axioms unavailable

```lean
theorem low16 : ∀ p ∈ list16, 2 ≤ p
```

- `high16` · line 6748 · unverified · axioms unavailable

```lean
theorem high16 : ∀ p ∈ list16, p < 262144
```

- `cert16_0` · line 6754 · unverified · axioms unavailable

```lean
theorem cert16_0 : Batch 16 16777216 16 16487970 17495834
```

- `cert16_16` · line 6760 · unverified · axioms unavailable

```lean
theorem cert16_16 : Batch 16 17825792 16 17495834 18531362
```

- `cert16_32` · line 6766 · unverified · axioms unavailable

```lean
theorem cert16_32 : Batch 16 18874368 16 18531362 19497500
```

- `cert16_48` · line 6772 · unverified · axioms unavailable

```lean
theorem cert16_48 : Batch 16 19922944 16 19497500 20494177
```

- `cert16_64` · line 6778 · unverified · axioms unavailable

```lean
theorem cert16_64 : Batch 16 20971520 16 20494177 21517646
```

- `cert16_80` · line 6784 · unverified · axioms unavailable

```lean
theorem cert16_80 : Batch 16 22020096 16 21517646 22569280
```

- `cert16_96` · line 6790 · unverified · axioms unavailable

```lean
theorem cert16_96 : Batch 16 23068672 16 22569280 23657055
```

- `cert16_112` · line 6796 · unverified · axioms unavailable

```lean
theorem cert16_112 : Batch 16 24117248 16 23657055 24667350
```

- `cert16_128` · line 6802 · unverified · axioms unavailable

```lean
theorem cert16_128 : Batch 16 25165824 16 24667350 25711775
```

- `cert16_144` · line 6808 · unverified · axioms unavailable

```lean
theorem cert16_144 : Batch 16 26214400 16 25711775 26816181
```

- `cert16_160` · line 6814 · unverified · axioms unavailable

```lean
theorem cert16_160 : Batch 16 27262976 16 26816181 27935144
```

- `cert16_176` · line 6820 · unverified · axioms unavailable

```lean
theorem cert16_176 : Batch 16 28311552 16 27935144 28940022
```

- `cert16_192` · line 6826 · unverified · axioms unavailable

```lean
theorem cert16_192 : Batch 16 29360128 16 28940022 29918059
```

- `cert16_208` · line 6832 · unverified · axioms unavailable

```lean
theorem cert16_208 : Batch 16 30408704 16 29918059 30901077
```

- `cert16_224` · line 6838 · unverified · axioms unavailable

```lean
theorem cert16_224 : Batch 16 31457280 16 30901077 31933894
```

- `cert16_240` · line 6844 · unverified · axioms unavailable

```lean
theorem cert16_240 : Batch 16 32505856 16 31933894 33017598
```

- `full16` · line 6850 · unverified · axioms unavailable

```lean
theorem full16 : Batch 16 16777216 256 16487970 33017598
```

- `top16` · line 6854 · unverified · axioms unavailable

```lean
theorem top16 : digitSumPrimesBelow 33554432 ≤ 33017598
```

- `octave16` · line 6858 · unverified · axioms unavailable

```lean
theorem octave16 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^16) < (256+part)*2^16
```

- `low17` · line 6871 · unverified · axioms unavailable

```lean
theorem low17 : ∀ p ∈ list17, 2 ≤ p
```

- `high17` · line 6877 · unverified · axioms unavailable

```lean
theorem high17 : ∀ p ∈ list17, p < 262144
```

- `cert17_0` · line 6883 · unverified · axioms unavailable

```lean
theorem cert17_0 : Batch 17 33554432 8 33017598 33991077
```

- `cert17_8` · line 6889 · unverified · axioms unavailable

```lean
theorem cert17_8 : Batch 17 34603008 8 33991077 35016578
```

- `cert17_16` · line 6895 · unverified · axioms unavailable

```lean
theorem cert17_16 : Batch 17 35651584 8 35016578 36102658
```

- `cert17_24` · line 6901 · unverified · axioms unavailable

```lean
theorem cert17_24 : Batch 17 36700160 8 36102658 37190634
```

- `cert17_32` · line 6907 · unverified · axioms unavailable

```lean
theorem cert17_32 : Batch 17 37748736 8 37190634 38274144
```

- `cert17_40` · line 6913 · unverified · axioms unavailable

```lean
theorem cert17_40 : Batch 17 38797312 8 38274144 39354398
```

- `cert17_48` · line 6919 · unverified · axioms unavailable

```lean
theorem cert17_48 : Batch 17 39845888 8 39354398 40430542
```

- `cert17_56` · line 6925 · unverified · axioms unavailable

```lean
theorem cert17_56 : Batch 17 40894464 8 40430542 41561948
```

- `cert17_64` · line 6931 · unverified · axioms unavailable

```lean
theorem cert17_64 : Batch 17 41943040 8 41561948 42749056
```

- `cert17_72` · line 6937 · unverified · axioms unavailable

```lean
theorem cert17_72 : Batch 17 42991616 8 42749056 43600166
```

- `cert17_80` · line 6943 · unverified · axioms unavailable

```lean
theorem cert17_80 : Batch 17 44040192 8 43600166 44494185
```

- `cert17_88` · line 6949 · unverified · axioms unavailable

```lean
theorem cert17_88 : Batch 17 45088768 8 44494185 45435912
```

- `cert17_96` · line 6955 · unverified · axioms unavailable

```lean
theorem cert17_96 : Batch 17 46137344 8 45435912 46385212
```

- `cert17_104` · line 6961 · unverified · axioms unavailable

```lean
theorem cert17_104 : Batch 17 47185920 8 46385212 47344796
```

- `cert17_112` · line 6967 · unverified · axioms unavailable

```lean
theorem cert17_112 : Batch 17 48234496 8 47344796 48277075
```

- `cert17_120` · line 6973 · unverified · axioms unavailable

```lean
theorem cert17_120 : Batch 17 49283072 8 48277075 49225330
```

- `cert17_128` · line 6979 · unverified · axioms unavailable

```lean
theorem cert17_128 : Batch 17 50331648 8 49225330 50230751
```

- `cert17_136` · line 6985 · unverified · axioms unavailable

```lean
theorem cert17_136 : Batch 17 51380224 8 50230751 51273141
```

- `cert17_144` · line 6991 · unverified · axioms unavailable

```lean
theorem cert17_144 : Batch 17 52428800 8 51273141 52235428
```

- `cert17_152` · line 6997 · unverified · axioms unavailable

```lean
theorem cert17_152 : Batch 17 53477376 8 52235428 53232515
```

- `cert17_160` · line 7003 · unverified · axioms unavailable

```lean
theorem cert17_160 : Batch 17 54525952 8 53232515 54266978
```

- `cert17_168` · line 7009 · unverified · axioms unavailable

```lean
theorem cert17_168 : Batch 17 55574528 8 54266978 55325590
```

- `cert17_176` · line 7015 · unverified · axioms unavailable

```lean
theorem cert17_176 : Batch 17 56623104 8 55325590 56382098
```

- `cert17_184` · line 7021 · unverified · axioms unavailable

```lean
theorem cert17_184 : Batch 17 57671680 8 56382098 57290489
```

- `cert17_192` · line 7027 · unverified · axioms unavailable

```lean
theorem cert17_192 : Batch 17 58720256 8 57290489 58227746
```

- `cert17_200` · line 7033 · unverified · axioms unavailable

```lean
theorem cert17_200 : Batch 17 59768832 8 58227746 59224548
```

- `cert17_208` · line 7039 · unverified · axioms unavailable

```lean
theorem cert17_208 : Batch 17 60817408 8 59224548 60241764
```

- `cert17_216` · line 7045 · unverified · axioms unavailable

```lean
theorem cert17_216 : Batch 17 61865984 8 60241764 61211619
```

- `cert17_224` · line 7051 · unverified · axioms unavailable

```lean
theorem cert17_224 : Batch 17 62914560 8 61211619 62206677
```

- `cert17_232` · line 7057 · unverified · axioms unavailable

```lean
theorem cert17_232 : Batch 17 63963136 8 62206677 63216410
```

- `cert17_240` · line 7063 · unverified · axioms unavailable

```lean
theorem cert17_240 : Batch 17 65011712 8 63216410 64264550
```

- `cert17_248` · line 7069 · unverified · axioms unavailable

```lean
theorem cert17_248 : Batch 17 66060288 8 64264550 65356068
```

- `full17` · line 7075 · unverified · axioms unavailable

```lean
theorem full17 : Batch 17 33554432 256 33017598 65356068
```

- `top17` · line 7079 · unverified · axioms unavailable

```lean
theorem top17 : digitSumPrimesBelow 67108864 ≤ 65356068
```

- `octave17` · line 7083 · unverified · axioms unavailable

```lean
theorem octave17 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^17) < (256+part)*2^17
```

- `low18` · line 7096 · unverified · axioms unavailable

```lean
theorem low18 : ∀ p ∈ list18, 2 ≤ p
```

- `high18` · line 7102 · unverified · axioms unavailable

```lean
theorem high18 : ∀ p ∈ list18, p < 262144
```

- `cert18_0` · line 7108 · unverified · axioms unavailable

```lean
theorem cert18_0 : Batch 18 67108864 4 65356068 66361408
```

- `cert18_4` · line 7114 · unverified · axioms unavailable

```lean
theorem cert18_4 : Batch 18 68157440 4 66361408 67406088
```

- `cert18_8` · line 7120 · unverified · axioms unavailable

```lean
theorem cert18_8 : Batch 18 69206016 4 67406088 68509961
```

- `cert18_12` · line 7126 · unverified · axioms unavailable

```lean
theorem cert18_12 : Batch 18 70254592 4 68509961 69622514
```

- `cert18_16` · line 7132 · unverified · axioms unavailable

```lean
theorem cert18_16 : Batch 18 71303168 4 69622514 70650806
```

- `cert18_20` · line 7138 · unverified · axioms unavailable

```lean
theorem cert18_20 : Batch 18 72351744 4 70650806 71636986
```

- `cert18_24` · line 7144 · unverified · axioms unavailable

```lean
theorem cert18_24 : Batch 18 73400320 4 71636986 72626335
```

- `cert18_28` · line 7150 · unverified · axioms unavailable

```lean
theorem cert18_28 : Batch 18 74448896 4 72626335 73668891
```

- `cert18_32` · line 7156 · unverified · axioms unavailable

```lean
theorem cert18_32 : Batch 18 75497472 4 73668891 74766561
```

- `cert18_36` · line 7162 · unverified · axioms unavailable

```lean
theorem cert18_36 : Batch 18 76546048 4 74766561 75750285
```

- `cert18_40` · line 7168 · unverified · axioms unavailable

```lean
theorem cert18_40 : Batch 18 77594624 4 75750285 76785648
```

- `cert18_44` · line 7174 · unverified · axioms unavailable

```lean
theorem cert18_44 : Batch 18 78643200 4 76785648 77877429
```

- `cert18_48` · line 7180 · unverified · axioms unavailable

```lean
theorem cert18_48 : Batch 18 79691776 4 77877429 78969570
```

- `cert18_52` · line 7186 · unverified · axioms unavailable

```lean
theorem cert18_52 : Batch 18 80740352 4 78969570 80070863
```

- `cert18_56` · line 7192 · unverified · axioms unavailable

```lean
theorem cert18_56 : Batch 18 81788928 4 80070863 81157287
```

- `cert18_60` · line 7198 · unverified · axioms unavailable

```lean
theorem cert18_60 : Batch 18 82837504 4 81157287 82247709
```

- `cert18_64` · line 7204 · unverified · axioms unavailable

```lean
theorem cert18_64 : Batch 18 83886080 4 82247709 83394512
```

- `cert18_68` · line 7210 · unverified · axioms unavailable

```lean
theorem cert18_68 : Batch 18 84934656 4 83394512 84589911
```

- `cert18_72` · line 7216 · unverified · axioms unavailable

```lean
theorem cert18_72 : Batch 18 85983232 4 84589911 85486769
```

- `cert18_76` · line 7222 · unverified · axioms unavailable

```lean
theorem cert18_76 : Batch 18 87031808 4 85486769 86403283
```

- `cert18_80` · line 7228 · unverified · axioms unavailable

```lean
theorem cert18_80 : Batch 18 88080384 4 86403283 87361458
```

- `cert18_84` · line 7234 · unverified · axioms unavailable

```lean
theorem cert18_84 : Batch 18 89128960 4 87361458 88332897
```

- `cert18_88` · line 7240 · unverified · axioms unavailable

```lean
theorem cert18_88 : Batch 18 90177536 4 88332897 89326089
```

- `cert18_92` · line 7246 · unverified · axioms unavailable

```lean
theorem cert18_92 : Batch 18 91226112 4 89326089 90275609
```

- `cert18_96` · line 7252 · unverified · axioms unavailable

```lean
theorem cert18_96 : Batch 18 92274688 4 90275609 91244115
```

- `cert18_100` · line 7258 · unverified · axioms unavailable

```lean
theorem cert18_100 : Batch 18 93323264 4 91244115 92273078
```

- `cert18_104` · line 7264 · unverified · axioms unavailable

```lean
theorem cert18_104 : Batch 18 94371840 4 92273078 93335210
```

- `cert18_108` · line 7270 · unverified · axioms unavailable

```lean
theorem cert18_108 : Batch 18 95420416 4 93335210 94329677
```

- `cert18_112` · line 7276 · unverified · axioms unavailable

```lean
theorem cert18_112 : Batch 18 96468992 4 94329677 95356634
```

- `cert18_116` · line 7282 · unverified · axioms unavailable

```lean
theorem cert18_116 : Batch 18 97517568 4 95356634 96411513
```

- `cert18_120` · line 7288 · unverified · axioms unavailable

```lean
theorem cert18_120 : Batch 18 98566144 4 96411513 97492491
```

- `cert18_124` · line 7294 · unverified · axioms unavailable

```lean
theorem cert18_124 : Batch 18 99614720 4 97492491 98581497
```

- `cert18_128` · line 7300 · unverified · axioms unavailable

```lean
theorem cert18_128 : Batch 18 100663296 4 98581497 99515179
```

- `cert18_132` · line 7306 · unverified · axioms unavailable

```lean
theorem cert18_132 : Batch 18 101711872 4 99515179 100486073
```

- `cert18_136` · line 7312 · unverified · axioms unavailable

```lean
theorem cert18_136 : Batch 18 102760448 4 100486073 101510436
```

- `cert18_140` · line 7318 · unverified · axioms unavailable

```lean
theorem cert18_140 : Batch 18 103809024 4 101510436 102552570
```

- `cert18_144` · line 7324 · unverified · axioms unavailable

```lean
theorem cert18_144 : Batch 18 104857600 4 102552570 103555706
```

- `cert18_148` · line 7330 · unverified · axioms unavailable

```lean
theorem cert18_148 : Batch 18 105906176 4 103555706 104575088
```

- `cert18_152` · line 7336 · unverified · axioms unavailable

```lean
theorem cert18_152 : Batch 18 106954752 4 104575088 105611453
```

- `cert18_156` · line 7342 · unverified · axioms unavailable

```lean
theorem cert18_156 : Batch 18 108003328 4 105611453 106690750
```

- `cert18_160` · line 7348 · unverified · axioms unavailable

```lean
theorem cert18_160 : Batch 18 109051904 4 106690750 107818634
```

- `cert18_164` · line 7354 · unverified · axioms unavailable

```lean
theorem cert18_164 : Batch 18 110100480 4 107818634 108843174
```

- `cert18_168` · line 7360 · unverified · axioms unavailable

```lean
theorem cert18_168 : Batch 18 111149056 4 108843174 109920646
```

- `cert18_172` · line 7366 · unverified · axioms unavailable

```lean
theorem cert18_172 : Batch 18 112197632 4 109920646 111052549
```

- `cert18_176` · line 7372 · unverified · axioms unavailable

```lean
theorem cert18_176 : Batch 18 113246208 4 111052549 112184732
```

- `cert18_180` · line 7378 · unverified · axioms unavailable

```lean
theorem cert18_180 : Batch 18 114294784 4 112184732 113251168
```

- `cert18_184` · line 7384 · unverified · axioms unavailable

```lean
theorem cert18_184 : Batch 18 115343360 4 113251168 114271888
```

- `cert18_188` · line 7390 · unverified · axioms unavailable

```lean
theorem cert18_188 : Batch 18 116391936 4 114271888 115285908
```

- `cert18_192` · line 7396 · unverified · axioms unavailable

```lean
theorem cert18_192 : Batch 18 117440512 4 115285908 116356994
```

- `cert18_196` · line 7402 · unverified · axioms unavailable

```lean
theorem cert18_196 : Batch 18 118489088 4 116356994 117476660
```

- `cert18_200` · line 7408 · unverified · axioms unavailable

```lean
theorem cert18_200 : Batch 18 119537664 4 117476660 118493729
```

- `cert18_204` · line 7414 · unverified · axioms unavailable

```lean
theorem cert18_204 : Batch 18 120586240 4 118493729 119563200
```

- `cert18_208` · line 7420 · unverified · axioms unavailable

```lean
theorem cert18_208 : Batch 18 121634816 4 119563200 120678294
```

- `cert18_212` · line 7426 · unverified · axioms unavailable

```lean
theorem cert18_212 : Batch 18 122683392 4 120678294 121805600
```

- `cert18_216` · line 7432 · unverified · axioms unavailable

```lean
theorem cert18_216 : Batch 18 123731968 4 121805600 122943515
```

- `cert18_220` · line 7438 · unverified · axioms unavailable

```lean
theorem cert18_220 : Batch 18 124780544 4 122943515 124056025
```

- `cert18_224` · line 7444 · unverified · axioms unavailable

```lean
theorem cert18_224 : Batch 18 125829120 4 124056025 125180472
```

- `cert18_228` · line 7450 · unverified · axioms unavailable

```lean
theorem cert18_228 : Batch 18 126877696 4 125180472 126359345
```

- `cert18_232` · line 7456 · unverified · axioms unavailable

```lean
theorem cert18_232 : Batch 18 127926272 4 126359345 127581823
```

- `cert18_236` · line 7462 · unverified · axioms unavailable

```lean
theorem cert18_236 : Batch 18 128974848 4 127581823 128437509
```

- `cert18_240` · line 7468 · unverified · axioms unavailable

```lean
theorem cert18_240 : Batch 18 130023424 4 128437509 129279812
```

- `cert18_244` · line 7474 · unverified · axioms unavailable

```lean
theorem cert18_244 : Batch 18 131072000 4 129279812 130153679
```

- `cert18_248` · line 7480 · unverified · axioms unavailable

```lean
theorem cert18_248 : Batch 18 132120576 4 130153679 131050559
```

- `cert18_252` · line 7486 · unverified · axioms unavailable

```lean
theorem cert18_252 : Batch 18 133169152 4 131050559 131969464
```

- `full18` · line 7492 · unverified · axioms unavailable

```lean
theorem full18 : Batch 18 67108864 256 65356068 131969464
```

- `top18` · line 7496 · unverified · axioms unavailable

```lean
theorem top18 : digitSumPrimesBelow 134217728 ≤ 131969464
```

- `octave18` · line 7500 · unverified · axioms unavailable

```lean
theorem octave18 : ∀ part < 256,
    digitSumPrimesBelow ((257+part)*2^18) < (256+part)*2^18
```

- `integral_cap` · line 7512 · unverified · axioms unavailable

```lean
lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c
```

- `count_short` · line 7526 · unverified · axioms unavailable

```lean
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x
```

- `card_short` · line 7589 · unverified · axioms unavailable

```lean
lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n
```

- `lane_zero` · line 7621 · unverified · axioms unavailable

```lean
lemma lane_zero (b z : ℕ) : lane b z 0 = z % b
```

- `lane_succ` · line 7622 · unverified · axioms unavailable

```lean
lemma lane_succ (b z j : ℕ) : lane b z (j+1) = lane b (z/b) j
```

- `lane_add` · line 7625 · unverified · axioms unavailable

```lean
lemma lane_add {b x y n : ℕ} (h : ∀ i ≤ n, lane b x i + lane b y i < b) :
    lane b (x+y) n = lane b x n + lane b y n
```

- `lane_mul` · line 7642 · unverified · axioms unavailable

```lean
lemma lane_mul {b x : ℕ} (hb : 0 < b) (h : lane b x 0 = 0) (i : ℕ) :
    lane b (b*x) i = lane b x (i-1)
```

- `wt_append` · line 7653 · unverified · axioms unavailable

```lean
lemma wt_append (n d : ℕ) (hd : d < 3) : wt (3*n+d) = (8/7 : ℚ)^d * wt n
```

- `wt_block` · line 7656 · unverified · axioms unavailable

```lean
lemma wt_block (k a i : ℕ) (hi : i < 3^k) :
    wt (3^k*a+i) = wt a * wt i
```

- `rounded` · line 7672 · unverified · axioms unavailable

```lean
lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t
```

- `pcAP_bound` · line 7688 · unverified · axioms unavailable

```lean
theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2
```

- `sieve_level` · line 7709 · unverified · axioms unavailable

```lean
lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 881) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100
```

- `progression_estimate` · line 7731 · unverified · axioms unavailable

```lean
lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 881)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N
```

- `sum_rect` · line 7751 · unverified · axioms unavailable

```lean
theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j)
```

- `digit_sep` · line 7757 · unverified · axioms unavailable

```lean
theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum
```

- `sep_core` · line 7764 · unverified · axioms unavailable

```lean
theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j)
```

- `row_bound` · line 7799 · unverified · axioms unavailable

```lean
theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 881) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k
```

- `col_bound` · line 7806 · unverified · axioms unavailable

```lean
theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 881)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ)
```

- `total_step` · line 7825 · unverified · axioms unavailable

```lean
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum
```

- `total_three` · line 7828 · unverified · axioms unavailable

```lean
lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q
```

- `mean_prefix` · line 7840 · unverified · axioms unavailable

```lean
lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w)
```

- `small_seed` · line 7888 · unverified · axioms unavailable

```lean
lemma small_seed {i : ℕ} (hi : i ≤ 881) : seed i ≤ 310000
```

- `lane_pack` · line 7890 · unverified · axioms unavailable

```lean
lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 882)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j)
```

- `trinum_zero` · line 7905 · unverified · axioms unavailable

```lean
lemma trinum_zero (k : ℕ) : trinum k 0 = 0
```

- `trinum_bound` · line 7910 · unverified · axioms unavailable

```lean
lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 881) :
    trinum k i ≤ 310000 * 3^k
```

- `table_lane` · line 7922 · unverified · axioms unavailable

```lean
lemma table_lane {k : ℕ} (hk : k ≤ 881) (i : ℕ) (hi : i ≤ 881) :
    lane rad (table k) i = trinum k i
```

- `tested` · line 7970 · unverified · axioms unavailable

```lean
lemma tested : (List.range 647).all (fun i => test (i+235)) = true
```

- `computed` · line 7972 · unverified · axioms unavailable

```lean
theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 881) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 10000 * trinum d (d-13) ≤ 52*d*3^d
```

- `extra_exact` · line 7987 · unverified · axioms unavailable

```lean
theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x
```

- `digit_mean` · line 8008 · unverified · axioms unavailable

```lean
lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n
```

- `mean_high` · line 8024 · unverified · axioms unavailable

```lean
lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n
```

- `mean_low` · line 8030 · unverified · axioms unavailable

```lean
lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 881) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.0052*w*(3:ℝ)^w
```

- `rows` · line 8042 · unverified · axioms unavailable

```lean
lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 881) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M
```

- `cols` · line 8066 · unverified · axioms unavailable

```lean
lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 881) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0157*(3:ℝ)^k*M
```

- `bulk_short` · line 8088 · unverified · axioms unavailable

```lean
lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n
```

- `low_octaves` · line 8108 · unverified · axioms unavailable

```lean
theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o
```

- `ratio_short` · line 8119 · unverified · axioms unavailable

```lean
theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1761)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n
```

- `upper_blocks` · line 8153 · unverified · axioms unavailable

```lean
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave
```

- `close_remaining` · line 8178 · unverified · axioms unavailable

```lean
theorem close_remaining (mid : Remaining) : H2
```

- `OMA.solution` · line 8198 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a240886_R1.H2
```
