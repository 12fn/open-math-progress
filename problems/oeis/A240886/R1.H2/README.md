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

14 more declarations are in [`Light.lean`](lean/unverified/Light.lean).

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

29 more declarations are in [`Oct18.lean`](lean/unverified/Oct18.lean).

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

296 more declarations are in [`Theta.lean`](lean/Theta.lean).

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

631 more declarations are in [`Salvage.lean`](lean/unverified/Salvage.lean).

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

540 more declarations are in [`scout-oeis-a240886.R1.H2.lean`](lean/unverified/scout-oeis-a240886.R1.H2.lean).
