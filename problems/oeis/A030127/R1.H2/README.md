# oeis-a030127.R1.H2

[Left to Solve](https://lefttosolve.com/p/oeis-a030127.R1.H2) · [OEIS A030127](https://oeis.org/A030127)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:35:52Z
- Time spent · 30 min
- Outcome · checkpoint → promoted

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 26/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T13:35:52Z · checkpoint · round 1 · closeness 26 · new-lemmas 92 · continue 1 · stall 0 · 29m
- 2026-12-14T13:36:19Z · promoted · 30m · closeness 26 · lemmas 92

**Lean files.** [`combined.lean`](lean/combined.lean), [`five.lean`](lean/five.lean), [`kernel.lean`](lean/unverified/kernel.lean), [`memo.lean`](lean/memo.lean), [`part.lean`](lean/part.lean), [`power.lean`](lean/power.lean), [`previous.lean`](lean/previous.lean), [`queries.lean`](lean/unverified/queries.lean), [`Salvage.lean`](lean/Salvage.lean), [`scout-oeis-a030127.R1.H2.lean`](lean/unverified/scout-oeis-a030127.R1.H2.lean), [`step.lean`](lean/unverified/step.lean), [`tri.lean`](lean/tri.lean)

## Lemma index

### [`combined.lean`](lean/combined.lean)

**verified.**

- `OddSomos.bit_zero` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_zero : OddSomos.bitSign 0 = 0
```

- `OddSomos.bit_even` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_even (n : ℕ) : OddSomos.bitSign (2 * n) = OddSomos.bitSign n
```

- `OddSomos.bit_odd` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_odd (n : ℕ) : OddSomos.bitSign (2 * n + 1) = 1 - OddSomos.bitSign n
```

- `OddSomos.bit_cases` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_cases (n : ℕ) : OddSomos.bitSign n = 0 ∨ OddSomos.bitSign n = 1
```

- `OddSomos.wt_pairs` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_pairs (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.wt (2 * i) + OddSomos.wt (2 * i - 1) = OddSomos.wt i ∧
    OddSomos.wt (2 * i + 1) + OddSomos.wt (2 * i) = -OddSomos.wt i
```

- `OddSomos.wt_sum` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_sum (n : ℕ) : ∑ i ∈ Icc 1 n, OddSomos.wt i = OddSomos.bitSign n
```

- `OddSomos.wt_dual` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_dual (X : ℕ → ZMod 3) (m : ℕ) :
  ∑ i ∈ Icc 1 (2 * m + 1), OddSomos.wt i * (X i + X (i + 1)) =
    X 1 + ∑ i ∈ Icc 1 m, OddSomos.wt i * (X (2 * i) - X (2 * i + 1)) + OddSomos.wt (2 * m + 1) * X (2 * m + 2)
```

- `OddSomos.recover` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.recover (h : ℕ) (X : ℕ → ZMod 3) (hz : ∀ (i : ℕ), h < i → X i = 0)
  (hr : ∀ (i : ℕ), 1 ≤ i → i ≤ h → X i + X (i + 1) = -1 + X (2 * i) - X (2 * i + 1)) : X 1 = -OddSomos.bitSign h
```

- `OddSomos.slide.{u_1}` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.slide.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
  ∑ i ∈ Icc 1 h, f i - ∑ i ∈ Icc 1 h, g i = ∑ i ∈ Icc 1 h, (f i - g (i - 1)) + g 0 - g h
```

- `OddSomos.early.{u_1}` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.early.{u_1} {R : Type u_1} [CommRing R] {n h : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (a : ℕ → R)
  (init : ∀ i < n, a i = 1) (rec : ∀ k < n, a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i) (k : ℕ) (hk : k ≤ h) :
  a (n + k) = 1 + (↑h - 1) * 2 ^ k
```

- `OddSomos.Data.hn` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hn {h n : ℕ} (self : OddSomos.Data h n) : n = 2 * h + 1
```

- `OddSomos.Data.hh` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hh {h n : ℕ} (self : OddSomos.Data h n) : 4 ≤ h
```

- `OddSomos.Data.hm` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hm {h n : ℕ} (self : OddSomos.Data h n) : h % 3 = 2
```

- `OddSomos.Data.init` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.init {h n : ℕ} (self : OddSomos.Data h n) (i : ℕ) : i < n → self.a i = 1
```

- `OddSomos.Data.rule` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.rule {h n : ℕ} (self : OddSomos.Data h n) (k : ℕ) :
  k < n → self.a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n self.a k i
```

- `OddSomos.Data.row_sum` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_sum {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ h + 1) :
  d.x j = ∑ i ∈ Icc 1 h, d.row j i
```

- `OddSomos.Data.small` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k ≤ h) : d.a (n + k) = 1 + (-1) ^ k
```

- `OddSomos.Data.small_pair` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small_pair {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k + 1 ≤ h) :
  d.a (n + k) + d.a (n + (k + 1)) = 2 ∧ d.a (n + k) * d.a (n + (k + 1)) = 0
```

- `OddSomos.Data.row_diff` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_diff {h n : ℕ} (d : OddSomos.Data h n) (j i : ℕ) (hj : j ≤ h) (hi : i ∈ Icc 1 h) :
  d.row j i - d.row (j + 1) (i - 1) = (if i = j then d.x (2 * j) else 0) - if i = j + 1 then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.end_row` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.end_row {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  d.row (j + 1) h = if j = h then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.transition` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.transition {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, d.row j i + d.x (j + 1) = (if 1 ≤ j then d.x (2 * j) else 0) - d.x (2 * j + 1)
```

- `OddSomos.Data.doubled` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.doubled {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (ju : j ≤ h) :
  d.x j + d.x (j + 1) = d.x (2 * j) - d.x (2 * j + 1)
```

- `OddSomos.Data.first_row` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.first_row {h n : ℕ} (d : OddSomos.Data h n) : ∑ i ∈ Icc 1 h, d.row 0 i = d.x 1
```

- `OddSomos.Data.x_high` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.x_high {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : h < j) (ju : j ≤ 2 * h + 1) : d.x j = 1 - (-1) ^ j
```

- `OddSomos.Data.nonzero` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.nonzero {h n : ℕ} (d : OddSomos.Data h n) : d.x 1 ≠ 0
```

- `OddSomos.Data.boundary` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.boundary {h n : ℕ} (d : OddSomos.Data h n) : d.x (h - 1) * d.a (n + (h + 1)) = d.row 0 (h - 1) + d.row 0 h
```

- `OddSomos.Data.shift_sum.{u_1}` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.shift_sum.{u_1} {R : Type u_1} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
  ∑ i ∈ Icc 2 (m + 1), f i = ∑ i ∈ Icc 1 m, f (i + 1)
```

- `OddSomos.Data.tail_eq` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.tail_eq {h n : ℕ} (d : OddSomos.Data h n) :
  ∑ i ∈ Icc 2 h, d.a (2 * n + 1 - i) * d.a (n + 1 + i) = ∑ i ∈ Icc 1 h, d.row 0 i
```

- `OddSomos.mod_three` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.mod_three (half : ℕ) (hh : 4 ≤ half) (hm : half % 3 = 2) :
  have order := 2 * half + 1;
  ∀ (block : ℕ → ℤ),
    (∀ i < order, block i = 1) →
      (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
        have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
        have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
        ¬2 * ↑half - 1 ∣ tail - 2 * first
```

- `OddSomos.powSum.{u_1}` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.powSum.{u_1} {R : Type u_1} [CommRing R] (l u : ℕ) (hl : l ≤ u) : ∑ i ∈ Ico l u, 2 ^ i = 2 ^ u - 2 ^ l
```

- `OddSomos.linSum.{u_1}` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.linSum.{u_1} {R : Type u_1} [CommRing R] (h n j : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) = 2 ^ (n - j) - 1 - if j = 0 then 1 else 0
```

- `OddSomos.quadSum.{u_1}` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.quadSum.{u_1} {R : Type u_1} [CommRing R] (h j : ℕ) (hj : j ≤ h) (v : R) :
  (∑ i ∈ Icc 1 h, if j ≤ i then v else 0) = (↑h + 1 - ↑j - if j = 0 then 1 else 0) * v
```

- `OddSomos.System.hn.{u_1}` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) :
  n = 2 * h + 1
```

- `OddSomos.System.hh.{u_1}` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hh.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) : 4 ≤ h
```

- `OddSomos.System.init.{u_1}` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.init.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) (i : ℕ) :
  i < n → a i = 1
```

- `OddSomos.System.rule.{u_1}` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.rule.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) (k : ℕ) :
  k < n → a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i
```

- `OddSomos.System.factor.{u_1}` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.factor.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j i : ℕ)
  (hj : j ≤ h) (hi : i ≤ h) : a (n - j + i) = OddSomos.A (↑h - 1) j (j + i)
```

- `OddSomos.expand.{u_1}` · line 435 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.expand.{u_1} {R : Type u_1} [CommRing R] (d c : R) (h n j i : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h)
  (hi : i ≤ h) :
  (1 + d * 2 ^ (n - (j + i)) + c) * OddSomos.A d j (j + i) =
    (1 + d * (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) + if j ≤ i then d ^ 2 * 2 ^ (n - 2 * j) else 0) +
      OddSomos.A d j (j + i) * c
```

- `OddSomos.System.zero_above.{u_1}` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.zero_above.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (k : ℕ)
  (hk : h < k) (kn : k ≤ n) : OddSomos.C n a (↑h - 1) k = 0
```

- `OddSomos.translate.{u_1}` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.translate.{u_1} {R : Type u_1} [CommRing R] (v : ℕ → R) (h j : ℕ)
  (z : ∀ (k : ℕ), h < k → k ≤ h + j → v k = 0) : ∑ i ∈ Icc 1 h, v (j + i) = ∑ k ∈ Icc 1 h, if j < k then v k else 0
```

- `OddSomos.System.linear.{u_1}` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.linear.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j : ℕ)
  (hj : j ≤ h) :
  have d := ↑h - 1;
  OddSomos.L h n a j =
    ↑h + d * (2 ^ (n - j) - 1 - if j = 0 then 1 else 0) +
        (↑h + 1 - ↑j - if j = 0 then 1 else 0) * (d ^ 2 * 2 ^ (n - 2 * j)) +
      ∑ k ∈ Icc 1 h, OddSomos.B d j k * OddSomos.C n a d k
```

- `OddSomos.System.eqn.{u_1}` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.eqn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j : ℕ)
  (hj : j ∈ Icc 1 h) :
  have d := ↑h - 1;
  OddSomos.C n a d j = OddSomos.U h n d j + ∑ k ∈ Icc 1 h, OddSomos.B d j k * OddSomos.C n a d k
```

- `OddSomos.W_zero.{u_1}` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_zero.{u_1} {R : Type u_1} [CommRing R] (d : R) : OddSomos.W d 0 = 1
```

- `OddSomos.W_eq.{u_1}` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 0 < k) :
  OddSomos.W d k = ∑ j ∈ range k, OddSomos.W d j * OddSomos.A d j k
```

- `OddSomos.W_cut.{u_1}` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  OddSomos.W d k = OddSomos.A d 0 k + ∑ j ∈ Icc 1 h, OddSomos.W d j * OddSomos.B d j k
```

- `OddSomos.resolve.{u_1}` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.resolve.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (d : R) (c u g w : ℕ → R)
  (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, OddSomos.B d j k * c k)
  (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * OddSomos.B d j k) :
  ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k
```

- `OddSomos.System.first.{u_1}` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.first.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  OddSomos.L h n a 0 = ↑h + d * (2 ^ n - 2) + ↑h * (d ^ 2 * 2 ^ n) + ∑ k ∈ Icc 1 h, OddSomos.W d k * OddSomos.U h n d k
```

- `OddSomos.A_step.{u_1}` · line 583 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.A_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (j k : ℕ) :
  OddSomos.A d j (k + 1) - 2 * OddSomos.A d j k = -1 + if 2 * j = k + 1 then d else 0
```

- `OddSomos.W_step.{u_1}` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.W d (k + 1) - 2 * OddSomos.W d k =
    OddSomos.W d k - ∑ j ∈ range k, OddSomos.W d j + OddSomos.impulse d (k + 1)
```

- `OddSomos.W_recur.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.W d (k + 2) - 4 * OddSomos.W d (k + 1) + 4 * OddSomos.W d k =
    OddSomos.impulse d (k + 2) - OddSomos.impulse d (k + 1)
```

- `OddSomos.cast_system` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cast_system {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (m : ℕ) :
  OddSomos.System h n fun i => ↑(b i)
```

- `OddSomos.first_mod` · line 646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : m ∣ h) :
  OddSomos.L h n a 0 = 2 - 2 ^ n + ∑ k ∈ Icc 1 h, OddSomos.W (-1) k * ((1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.tiny_mod` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : m ∣ h) (hm' : m ∣ 16) :
  OddSomos.L h n a 0 = 2 + 2 * OddSomos.W (-1) h
```

- `OddSomos.W_initial.{u_1}` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_initial.{u_1} {R : Type u_1} [CommRing R] :
  OddSomos.W (-1) 1 = -1 ∧ OddSomos.W (-1) 2 = -3 ∧ OddSomos.W (-1) 3 = -9
```

- `OddSomos.W_digit` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) :
  2 * OddSomos.W (-1) k = 2 * ↑(OddSomos.digit k) ∧ 8 * OddSomos.W (-1) k = 8
```

- `OddSomos.binary_obstruction` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.binary_obstruction {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j))
  (hf : ↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)) (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) :
  ↑m ∣ 2 + 2 * OddSomos.digit h
```

- `OddSomos.leading` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading (r k : ℕ) (hl : 2 * 2 ^ r ≤ k) (hu : k < 3 * 2 ^ r) : OddSomos.digit k = 3 ∨ OddSomos.digit k = -3
```

- `OddSomos.leading_ten` · line 750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading_ten {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (hm : 16 ∣ h) (r : ℕ)
  (hl : 2 * 2 ^ r ≤ h) (hu : h < 3 * 2 ^ r) : ¬↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)
```

- `OddSomos.System.last.{u_1}` · line 767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.last.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  a (2 * n - h) = 1 + d * 2 ^ (h + 1) + 2 * d ^ 2 ∧ a (2 * n - (h - 1)) = 1 + d * 2 ^ (h + 2) + 18 * d ^ 2
```

- `OddSomos.System.tail_sum.{u_1}` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.tail_sum.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  OddSomos.T h n a =
    4 * OddSomos.L h n a 0 - 3 * ∑ i ∈ Icc 1 h, a (2 * n - i) - a (2 * n - h) * (1 + 4 * d * 2 ^ h) +
      2 * d ^ 2 * a (2 * n - (h - 1))
```

- `OddSomos.System.total.{u_1}` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.total.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  ∑ i ∈ Icc 1 h, a (2 * n - i) = ↑h + (↑h - 1) * (2 ^ n - 2 ^ (h + 1)) + ∑ i ∈ Icc 1 h, OddSomos.C n a (↑h - 1) i
```

- `OddSomos.base_calc.{u_1}` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.base_calc.{u_1} {R : Type u_1} [CommRing R] (y e : R) (hy : 2 * y = 1) :
  have d := y - 1;
  4 *
      (2 * (y + d * (2 * e ^ 2 - 2) + y * (d ^ 2 * (2 * e ^ 2))) - 3 * (y + d * (2 * e ^ 2 - e * 2)) -
          (1 + d * (e * 2) + 2 * d ^ 2) * (1 + 4 * d * e) +
        2 * d ^ 2 * (1 + d * (e * 2 ^ 2) + 18 * d ^ 2)) =
    11 - 2 * e ^ 2
```

- `OddSomos.V_cut.{u_1}` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  OddSomos.V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 h, OddSomos.V d j * OddSomos.B d j k
```

- `OddSomos.System.second.{u_1}` · line 877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.second.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a)
  (hm : 2 * ↑h = 1) :
  have d := ↑h - 1;
  4 * (OddSomos.T h n a - 2 * OddSomos.L h n a 0) =
    11 - 2 ^ n + ∑ k ∈ Icc 1 h, OddSomos.V d k * ((↑h + 1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.V_eq.{u_1}` · line 921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 1 ≤ k) :
  OddSomos.V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 (k - 1), OddSomos.V d j * OddSomos.A d j k
```

- `OddSomos.V_step.{u_1}` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.V d (k + 1) - 2 * OddSomos.V d k =
    1 + OddSomos.V d k - ∑ j ∈ Icc 1 (k - 1), OddSomos.V d j + OddSomos.VI d (k + 1)
```

- `OddSomos.V_recur.{u_1}` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.V d (k + 2) - 4 * OddSomos.V d (k + 1) + 4 * OddSomos.V d k = OddSomos.VI d (k + 2) - OddSomos.VI d (k + 1)
```

- `OddSomos.V_initial.{u_1}` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_initial.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) :
  OddSomos.V d 1 = -3 ∧ 2 * OddSomos.V d 2 = -13 ∧ 2 * OddSomos.V d 3 = -31
```

- `OddSomos.W_cast.{u_1}` · line 1002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cast.{u_1} {R : Type u_1} [CommRing R] (k : ℕ) (hk : 1 ≤ k) : ↑(OddSomos.P k) = OddSomos.W (-1) k
```

- `OddSomos.V_cast.{u_1}` · line 1026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cast.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) (k : ℕ) (hk : 1 ≤ k) :
  ↑(OddSomos.Q k) = 2 ^ k * OddSomos.V d k
```

- `OddSomos.acc_succ.{u_1}` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.acc_succ.{u_1} {R : Type u_1} [CommRing R] (f : ℕ → R) (h : ℕ) :
  OddSomos.accum f (h + 1) = 4 * OddSomos.accum f h + f (h + 1) * 2
```

- `OddSomos.A_eval.{u_1}` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_eval.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) :
  ↑(OddSomos.testA h) = 2 - 2 ^ (2 * h + 1) + OddSomos.accum (fun k => OddSomos.W (-1) k * (1 - ↑k)) h
```

- `OddSomos.D_eval.{u_1}` · line 1082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.D_eval.{u_1} {R : Type u_1} [CommRing R] (y : R) (hy : 2 * y = 1) (h : ℕ) :
  ↑(OddSomos.testD h) = 2 ^ h * (11 - 2 ^ (2 * h + 1) + OddSomos.accum (fun k => OddSomos.V (y - 1) k * (y + 1 - ↑k)) h)
```

- `OddSomos.exact_first` · line 1095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : OddSomos.System h n a) : ↑(OddSomos.testA h) = OddSomos.L h n a 0
```

- `OddSomos.exact_second` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : 2 * ↑h = 1) :
  ↑(OddSomos.testD h) = 2 ^ h * (4 * (OddSomos.T h n a - 2 * OddSomos.L h n a 0))
```

- `OddSomos.tests` · line 1106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tests {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) :
  have F := ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j);
  have G := ∑ j ∈ Icc 2 h, b (2 * n + 1 - j) * b (n + 1 + j);
  ↑h ∣ F ∧ 2 * ↑h - 1 ∣ G - 2 * F ↔ ↑h ∣ OddSomos.testA h ∧ 2 * ↑h - 1 ∣ OddSomos.testD h
```

- `OddSomos.cp` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cp (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : OddSomos.cached OddSomos.nextP n k = OddSomos.P k
```

- `OddSomos.cq` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cq (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : OddSomos.cached OddSomos.nextQ n k = OddSomos.Q k
```

- `OddSomos.ca_correct` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.ca_correct (h : ℕ) : OddSomos.ca h = OddSomos.testA h
```

- `OddSomos.cd_correct` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cd_correct (h : ℕ) : OddSomos.cdv h = OddSomos.testD h
```

- `OddSomos.checked` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.checked {n h : ℕ} (e : OddSomos.clearTo n = true) (lo : 4 ≤ h) (hi : h ≤ n) :
  ¬(↑h ∣ OddSomos.testA h ∧ 2 * ↑h - 1 ∣ OddSomos.testD h)
```

- `OddSomos.finite_part` · line 1228 · verified · axioms `propext`

```lean
OddSomos.finite_part : OddSomos.clearTo 256 = true
```

- `OddSomos.P_odd` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_odd (k : ℕ) : OddSomos.P k % 2 = 1
```

- `OddSomos.P_even` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_even (i : ℕ) (hi : 2 ≤ i) :
  OddSomos.P (2 * i) = 4 * OddSomos.P (2 * i - 1) - 4 * OddSomos.P (2 * i - 2) - OddSomos.P i
```

- `OddSomos.P_pair` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_pair (i : ℕ) (hi : 2 ≤ i) :
  (OddSomos.P (2 * i) + OddSomos.P i) % 8 = 0 ∧ (OddSomos.P (2 * i + 1) - OddSomos.P i) % 8 = 0
```

- `OddSomos.P_prev` · line 1257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_prev (i : ℕ) (hi : 3 ≤ i) :
  (OddSomos.P (2 * i - 2) + OddSomos.P (i - 1)) % 8 = 0 ∧ (OddSomos.P (2 * i - 1) - OddSomos.P (i - 1)) % 8 = 0
```

- `OddSomos.P_four` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_four (i : ℕ) (hi : 3 ≤ i) : (OddSomos.P (4 * i) - OddSomos.P i) % 32 = 0
```

- `OddSomos.P_strip` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_strip (i r : ℕ) (hi : 3 ≤ i) : (OddSomos.P (i * 4 ^ r) - OddSomos.P i) % 32 = 0
```

- `OddSomos.A_three` · line 1280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_three (h : ℕ) (hh : 3 ≤ h) :
  OddSomos.testA h =
    64 * OddSomos.testA (h - 3) - 126 + 2 * (1 - ↑h) * OddSomos.P h + 8 * (2 - ↑h) * OddSomos.P (h - 1) +
      32 * (3 - ↑h) * OddSomos.P (h - 2)
```

- `OddSomos.strip_four` · line 1290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.strip_four (i r : ℕ) (hi : 3 ≤ i) (h : ℕ) (he : h = 2 * (i * 4 ^ r)) (m : ℤ) (hm : m ∣ 64) (mh : m ∣ ↑h)
  (ha : ↑h ∣ OddSomos.testA h) : m ∣ 2 - 2 * OddSomos.P i
```

- `OddSomos.thrice_power` · line 1313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.thrice_power {h k : ℕ} (he : h = 3 * 2 ^ k) (hl : 256 < h) (ha : ↑h ∣ OddSomos.testA h) : False
```

- `OddSomos.H_even` · line 1342 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.H_even (i : ℕ) (hi : 1 ≤ i) : OddSomos.H (2 * i) = OddSomos.row5 (2 * i) - OddSomos.H i
```

- `OddSomos.H_odd` · line 1345 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.H_odd (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.H (2 * i + 1) = OddSomos.row5 (2 * i + 1) - 3 * OddSomos.H i - OddSomos.H (i - 1)
```

- `OddSomos.row_filter` · line 1352 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.row_filter (i : ℕ) : OddSomos.filter5 OddSomos.row5 i = 0
```

- `OddSomos.H_decimate` · line 1358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.H_decimate (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.filter5 OddSomos.H (2 * i) = -(OddSomos.H (i + 3) - 2 * OddSomos.H (i + 1) + OddSomos.H (i - 1)) ∧
    OddSomos.filter5 OddSomos.H (2 * i + 1) = OddSomos.H (i + 3) - 2 * OddSomos.H (i + 1) + OddSomos.H (i - 1)
```

- `OddSomos.P5` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P5 (j : ℕ) : ↑(OddSomos.P (j + 4)) = OddSomos.extract5 j
```

- `OddSomos.A5` · line 1406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A5 (j : ℕ) : ↑(OddSomos.testA (j + 4)) = OddSomos.read5 (j + 4)
```

- `OddSomos.st_step` · line 1426 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.st_step (n : ℕ) (hn : 4 ≤ n) : OddSomos.st (2 * n) = OddSomos.advance (OddSomos.st n)
```

- `OddSomos.st_cycle` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.st_cycle (r : ℕ) : OddSomos.cycle5 (OddSomos.st (16 ^ (r + 1)))
```

- `OddSomos.sixteen_minus_one` · line 1455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.sixteen_minus_one {h r : ℕ} (he : h + 1 = 16 ^ (r + 1)) (_hh : 4 ≤ h) (ha : ↑h ∣ OddSomos.testA h) : False
```

- `OddSomos.Candidate.large` · line 1480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.large {h : ℕ} (self : OddSomos.Candidate h) : 256 < h
```

- `OddSomos.Candidate.third` · line 1481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.third {h : ℕ} (self : OddSomos.Candidate h) : h % 3 ≠ 2
```

- `OddSomos.Candidate.bits` · line 1482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.bits {h : ℕ} (self : OddSomos.Candidate h) (m : ℕ) : m ∣ h → m ∣ 16 → ↑m ∣ 2 + 2 * OddSomos.digit h
```

- `OddSomos.Candidate.leading` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.leading {h : ℕ} (self : OddSomos.Candidate h) : 16 ∣ h → ∀ (r : ℕ), 2 * 2 ^ r ≤ h → 3 * 2 ^ r ≤ h
```

- `OddSomos.Candidate.strip` · line 1484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.strip {h : ℕ} (self : OddSomos.Candidate h) (i r : ℕ) :
  3 ≤ i → h = 2 * (i * 4 ^ r) → ∀ (m : ℤ), m ∣ 64 → m ∣ ↑h → m ∣ 2 - 2 * OddSomos.P i
```

- `OddSomos.Candidate.triple` · line 1486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.triple {h : ℕ} (self : OddSomos.Candidate h) (k : ℕ) : h ≠ 3 * 2 ^ k
```

- `OddSomos.Candidate.fifth` · line 1487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.fifth {h : ℕ} (self : OddSomos.Candidate h) : 5 ∣ h → OddSomos.read5 h = 0
```

- `OddSomos.Candidate.power16` · line 1488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.power16 {h : ℕ} (self : OddSomos.Candidate h) (r : ℕ) : h + 1 ≠ 16 ^ (r + 1)
```

- `OddSomos.reduce` · line 1490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.reduce
  (remaining : ∀ (h : ℕ), OddSomos.Candidate h → ↑h ∣ OddSomos.testA h → 2 * ↑h - 1 ∣ OddSomos.testD h → False)
  (half : ℕ) :
  4 ≤ half →
    have order := 2 * half + 1;
    ∀ (block : ℕ → ℤ),
      (∀ i < order, block i = 1) →
        (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
          have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
          have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
          ¬(↑half ∣ first ∧ 2 * ↑half - 1 ∣ tail - 2 * first)
```

### [`five.lean`](lean/five.lean)

**verified.**

- `OddSomos.H_even` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.H_even (i : ℕ) (hi : 1 ≤ i) : H (2 * i) = row5 (2 * i) - H i
```

- `OddSomos.H_odd` · line 24 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.H_odd (i : ℕ) (hi : 1 ≤ i) : H (2 * i + 1) = row5 (2 * i + 1) - 3 * H i - H (i - 1)
```

- `OddSomos.row_filter` · line 31 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.row_filter (i : ℕ) : filter5 row5 i = 0
```

- `OddSomos.H_decimate` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.H_decimate (i : ℕ) (hi : 1 ≤ i) :
  filter5 H (2 * i) = -(H (i + 3) - 2 * H (i + 1) + H (i - 1)) ∧
    filter5 H (2 * i + 1) = H (i + 3) - 2 * H (i + 1) + H (i - 1)
```

- `OddSomos.P5` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P5 (j : ℕ) : ↑(P (j + 4)) = extract5 j
```

- `OddSomos.A5` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A5 (j : ℕ) : ↑(testA (j + 4)) = read5 (j + 4)
```

- `OddSomos.st_step` · line 105 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.st_step (n : ℕ) (hn : 4 ≤ n) : st (2 * n) = advance (st n)
```

- `OddSomos.st_cycle` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.st_cycle (r : ℕ) : cycle5 (st (16 ^ (r + 1)))
```

- `OddSomos.sixteen_minus_one` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.sixteen_minus_one {h r : ℕ} (he : h + 1 = 16 ^ (r + 1)) (hh : 4 ≤ h) (ha : ↑h ∣ testA h) : False
```

### [`kernel.lean`](lean/unverified/kernel.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `finite_part` · line 29 · unverified · axioms unavailable

```lean
theorem finite_part : clearTo 64 = true
```

### [`memo.lean`](lean/memo.lean)

**verified.**

- `finite_part` · line 31 · verified · axioms none

```lean
finite_part : clearTo 512 = true
```

### [`part.lean`](lean/part.lean)

**verified.**

- `OddSomos.bit_zero` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_zero : OddSomos.bitSign 0 = 0
```

- `OddSomos.bit_even` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_even (n : ℕ) : OddSomos.bitSign (2 * n) = OddSomos.bitSign n
```

- `OddSomos.bit_odd` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_odd (n : ℕ) : OddSomos.bitSign (2 * n + 1) = 1 - OddSomos.bitSign n
```

- `OddSomos.bit_cases` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_cases (n : ℕ) : OddSomos.bitSign n = 0 ∨ OddSomos.bitSign n = 1
```

- `OddSomos.wt_pairs` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_pairs (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.wt (2 * i) + OddSomos.wt (2 * i - 1) = OddSomos.wt i ∧
    OddSomos.wt (2 * i + 1) + OddSomos.wt (2 * i) = -OddSomos.wt i
```

- `OddSomos.wt_sum` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_sum (n : ℕ) : ∑ i ∈ Icc 1 n, OddSomos.wt i = OddSomos.bitSign n
```

- `OddSomos.wt_dual` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_dual (X : ℕ → ZMod 3) (m : ℕ) :
  ∑ i ∈ Icc 1 (2 * m + 1), OddSomos.wt i * (X i + X (i + 1)) =
    X 1 + ∑ i ∈ Icc 1 m, OddSomos.wt i * (X (2 * i) - X (2 * i + 1)) + OddSomos.wt (2 * m + 1) * X (2 * m + 2)
```

- `OddSomos.recover` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.recover (h : ℕ) (X : ℕ → ZMod 3) (hz : ∀ (i : ℕ), h < i → X i = 0)
  (hr : ∀ (i : ℕ), 1 ≤ i → i ≤ h → X i + X (i + 1) = -1 + X (2 * i) - X (2 * i + 1)) : X 1 = -OddSomos.bitSign h
```

- `OddSomos.slide.{u_1}` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.slide.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
  ∑ i ∈ Icc 1 h, f i - ∑ i ∈ Icc 1 h, g i = ∑ i ∈ Icc 1 h, (f i - g (i - 1)) + g 0 - g h
```

- `OddSomos.early.{u_1}` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.early.{u_1} {R : Type u_1} [CommRing R] {n h : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (a : ℕ → R)
  (init : ∀ i < n, a i = 1) (rec : ∀ k < n, a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i) (k : ℕ) (hk : k ≤ h) :
  a (n + k) = 1 + (↑h - 1) * 2 ^ k
```

- `OddSomos.Data.hn` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hn {h n : ℕ} (self : OddSomos.Data h n) : n = 2 * h + 1
```

- `OddSomos.Data.hh` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hh {h n : ℕ} (self : OddSomos.Data h n) : 4 ≤ h
```

- `OddSomos.Data.hm` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hm {h n : ℕ} (self : OddSomos.Data h n) : h % 3 = 2
```

- `OddSomos.Data.init` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.init {h n : ℕ} (self : OddSomos.Data h n) (i : ℕ) : i < n → self.a i = 1
```

- `OddSomos.Data.rule` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.rule {h n : ℕ} (self : OddSomos.Data h n) (k : ℕ) :
  k < n → self.a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n self.a k i
```

- `OddSomos.Data.row_sum` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_sum {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ h + 1) :
  d.x j = ∑ i ∈ Icc 1 h, d.row j i
```

- `OddSomos.Data.small` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k ≤ h) : d.a (n + k) = 1 + (-1) ^ k
```

- `OddSomos.Data.small_pair` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small_pair {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k + 1 ≤ h) :
  d.a (n + k) + d.a (n + (k + 1)) = 2 ∧ d.a (n + k) * d.a (n + (k + 1)) = 0
```

- `OddSomos.Data.row_diff` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_diff {h n : ℕ} (d : OddSomos.Data h n) (j i : ℕ) (hj : j ≤ h) (hi : i ∈ Icc 1 h) :
  d.row j i - d.row (j + 1) (i - 1) = (if i = j then d.x (2 * j) else 0) - if i = j + 1 then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.end_row` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.end_row {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  d.row (j + 1) h = if j = h then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.transition` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.transition {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, d.row j i + d.x (j + 1) = (if 1 ≤ j then d.x (2 * j) else 0) - d.x (2 * j + 1)
```

- `OddSomos.Data.doubled` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.doubled {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (ju : j ≤ h) :
  d.x j + d.x (j + 1) = d.x (2 * j) - d.x (2 * j + 1)
```

- `OddSomos.Data.first_row` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.first_row {h n : ℕ} (d : OddSomos.Data h n) : ∑ i ∈ Icc 1 h, d.row 0 i = d.x 1
```

- `OddSomos.Data.x_high` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.x_high {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : h < j) (ju : j ≤ 2 * h + 1) : d.x j = 1 - (-1) ^ j
```

- `OddSomos.Data.nonzero` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.nonzero {h n : ℕ} (d : OddSomos.Data h n) : d.x 1 ≠ 0
```

- `OddSomos.Data.boundary` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.boundary {h n : ℕ} (d : OddSomos.Data h n) : d.x (h - 1) * d.a (n + (h + 1)) = d.row 0 (h - 1) + d.row 0 h
```

- `OddSomos.Data.shift_sum.{u_1}` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.shift_sum.{u_1} {R : Type u_1} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
  ∑ i ∈ Icc 2 (m + 1), f i = ∑ i ∈ Icc 1 m, f (i + 1)
```

- `OddSomos.Data.tail_eq` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.tail_eq {h n : ℕ} (d : OddSomos.Data h n) :
  ∑ i ∈ Icc 2 h, d.a (2 * n + 1 - i) * d.a (n + 1 + i) = ∑ i ∈ Icc 1 h, d.row 0 i
```

- `OddSomos.mod_three` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.mod_three (half : ℕ) (hh : 4 ≤ half) (hm : half % 3 = 2) :
  have order := 2 * half + 1;
  ∀ (block : ℕ → ℤ),
    (∀ i < order, block i = 1) →
      (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
        have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
        have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
        ¬2 * ↑half - 1 ∣ tail - 2 * first
```

### [`power.lean`](lean/power.lean)

**verified.**

- `OddSomos.P_odd` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_odd (k : ℕ) : P k % 2 = 1
```

- `OddSomos.P_even` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_even (i : ℕ) (hi : 2 ≤ i) : P (2 * i) = 4 * P (2 * i - 1) - 4 * P (2 * i - 2) - P i
```

- `OddSomos.P_pair` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_pair (i : ℕ) (hi : 2 ≤ i) : (P (2 * i) + P i) % 8 = 0 ∧ (P (2 * i + 1) - P i) % 8 = 0
```

- `OddSomos.P_prev` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_prev (i : ℕ) (hi : 3 ≤ i) : (P (2 * i - 2) + P (i - 1)) % 8 = 0 ∧ (P (2 * i - 1) - P (i - 1)) % 8 = 0
```

- `OddSomos.P_four` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_four (i : ℕ) (hi : 3 ≤ i) : (P (4 * i) - P i) % 32 = 0
```

- `OddSomos.P_strip` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_strip (i r : ℕ) (hi : 3 ≤ i) : (P (i * 4 ^ r) - P i) % 32 = 0
```

- `OddSomos.A_three` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_three (h : ℕ) (hh : 3 ≤ h) :
  testA h = 64 * testA (h - 3) - 126 + 2 * (1 - ↑h) * P h + 8 * (2 - ↑h) * P (h - 1) + 32 * (3 - ↑h) * P (h - 2)
```

- `OddSomos.strip_four` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.strip_four (i r : ℕ) (hi : 3 ≤ i) (h : ℕ) (he : h = 2 * (i * 4 ^ r)) (m : ℤ) (hm : m ∣ 64) (mh : m ∣ ↑h)
  (ha : ↑h ∣ testA h) : m ∣ 2 - 2 * P i
```

- `OddSomos.thrice_power` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.thrice_power {h k : ℕ} (he : h = 3 * 2 ^ k) (hl : 256 < h) (ha : ↑h ∣ testA h) : False
```

### [`previous.lean`](lean/previous.lean)

**verified.**

- `OddSomos.bit_zero` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_zero : OddSomos.bitSign 0 = 0
```

- `OddSomos.bit_even` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_even (n : ℕ) : OddSomos.bitSign (2 * n) = OddSomos.bitSign n
```

- `OddSomos.bit_odd` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_odd (n : ℕ) : OddSomos.bitSign (2 * n + 1) = 1 - OddSomos.bitSign n
```

- `OddSomos.bit_cases` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_cases (n : ℕ) : OddSomos.bitSign n = 0 ∨ OddSomos.bitSign n = 1
```

- `OddSomos.wt_pairs` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_pairs (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.wt (2 * i) + OddSomos.wt (2 * i - 1) = OddSomos.wt i ∧
    OddSomos.wt (2 * i + 1) + OddSomos.wt (2 * i) = -OddSomos.wt i
```

- `OddSomos.wt_sum` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_sum (n : ℕ) : ∑ i ∈ Icc 1 n, OddSomos.wt i = OddSomos.bitSign n
```

- `OddSomos.wt_dual` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_dual (X : ℕ → ZMod 3) (m : ℕ) :
  ∑ i ∈ Icc 1 (2 * m + 1), OddSomos.wt i * (X i + X (i + 1)) =
    X 1 + ∑ i ∈ Icc 1 m, OddSomos.wt i * (X (2 * i) - X (2 * i + 1)) + OddSomos.wt (2 * m + 1) * X (2 * m + 2)
```

- `OddSomos.recover` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.recover (h : ℕ) (X : ℕ → ZMod 3) (hz : ∀ (i : ℕ), h < i → X i = 0)
  (hr : ∀ (i : ℕ), 1 ≤ i → i ≤ h → X i + X (i + 1) = -1 + X (2 * i) - X (2 * i + 1)) : X 1 = -OddSomos.bitSign h
```

- `OddSomos.slide.{u_1}` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.slide.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
  ∑ i ∈ Icc 1 h, f i - ∑ i ∈ Icc 1 h, g i = ∑ i ∈ Icc 1 h, (f i - g (i - 1)) + g 0 - g h
```

- `OddSomos.early.{u_1}` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.early.{u_1} {R : Type u_1} [CommRing R] {n h : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (a : ℕ → R)
  (init : ∀ i < n, a i = 1) (rec : ∀ k < n, a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i) (k : ℕ) (hk : k ≤ h) :
  a (n + k) = 1 + (↑h - 1) * 2 ^ k
```

- `OddSomos.Data.hn` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hn {h n : ℕ} (self : OddSomos.Data h n) : n = 2 * h + 1
```

- `OddSomos.Data.hh` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hh {h n : ℕ} (self : OddSomos.Data h n) : 4 ≤ h
```

- `OddSomos.Data.hm` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hm {h n : ℕ} (self : OddSomos.Data h n) : h % 3 = 2
```

- `OddSomos.Data.init` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.init {h n : ℕ} (self : OddSomos.Data h n) (i : ℕ) : i < n → self.a i = 1
```

- `OddSomos.Data.rule` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.rule {h n : ℕ} (self : OddSomos.Data h n) (k : ℕ) :
  k < n → self.a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n self.a k i
```

- `OddSomos.Data.row_sum` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_sum {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ h + 1) :
  d.x j = ∑ i ∈ Icc 1 h, d.row j i
```

- `OddSomos.Data.small` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k ≤ h) : d.a (n + k) = 1 + (-1) ^ k
```

- `OddSomos.Data.small_pair` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small_pair {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k + 1 ≤ h) :
  d.a (n + k) + d.a (n + (k + 1)) = 2 ∧ d.a (n + k) * d.a (n + (k + 1)) = 0
```

- `OddSomos.Data.row_diff` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_diff {h n : ℕ} (d : OddSomos.Data h n) (j i : ℕ) (hj : j ≤ h) (hi : i ∈ Icc 1 h) :
  d.row j i - d.row (j + 1) (i - 1) = (if i = j then d.x (2 * j) else 0) - if i = j + 1 then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.end_row` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.end_row {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  d.row (j + 1) h = if j = h then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.transition` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.transition {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, d.row j i + d.x (j + 1) = (if 1 ≤ j then d.x (2 * j) else 0) - d.x (2 * j + 1)
```

- `OddSomos.Data.doubled` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.doubled {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (ju : j ≤ h) :
  d.x j + d.x (j + 1) = d.x (2 * j) - d.x (2 * j + 1)
```

- `OddSomos.Data.first_row` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.first_row {h n : ℕ} (d : OddSomos.Data h n) : ∑ i ∈ Icc 1 h, d.row 0 i = d.x 1
```

- `OddSomos.Data.x_high` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.x_high {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : h < j) (ju : j ≤ 2 * h + 1) : d.x j = 1 - (-1) ^ j
```

- `OddSomos.Data.nonzero` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.nonzero {h n : ℕ} (d : OddSomos.Data h n) : d.x 1 ≠ 0
```

- `OddSomos.Data.boundary` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.boundary {h n : ℕ} (d : OddSomos.Data h n) : d.x (h - 1) * d.a (n + (h + 1)) = d.row 0 (h - 1) + d.row 0 h
```

- `OddSomos.Data.shift_sum.{u_1}` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.shift_sum.{u_1} {R : Type u_1} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
  ∑ i ∈ Icc 2 (m + 1), f i = ∑ i ∈ Icc 1 m, f (i + 1)
```

- `OddSomos.Data.tail_eq` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.tail_eq {h n : ℕ} (d : OddSomos.Data h n) :
  ∑ i ∈ Icc 2 h, d.a (2 * n + 1 - i) * d.a (n + 1 + i) = ∑ i ∈ Icc 1 h, d.row 0 i
```

- `OddSomos.mod_three` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.mod_three (half : ℕ) (hh : 4 ≤ half) (hm : half % 3 = 2) :
  have order := 2 * half + 1;
  ∀ (block : ℕ → ℤ),
    (∀ i < order, block i = 1) →
      (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
        have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
        have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
        ¬2 * ↑half - 1 ∣ tail - 2 * first
```

- `OddSomos.powSum.{u_1}` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.powSum.{u_1} {R : Type u_1} [CommRing R] (l u : ℕ) (hl : l ≤ u) : ∑ i ∈ Ico l u, 2 ^ i = 2 ^ u - 2 ^ l
```

- `OddSomos.linSum.{u_1}` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.linSum.{u_1} {R : Type u_1} [CommRing R] (h n j : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) = 2 ^ (n - j) - 1 - if j = 0 then 1 else 0
```

- `OddSomos.quadSum.{u_1}` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.quadSum.{u_1} {R : Type u_1} [CommRing R] (h j : ℕ) (hj : j ≤ h) (v : R) :
  (∑ i ∈ Icc 1 h, if j ≤ i then v else 0) = (↑h + 1 - ↑j - if j = 0 then 1 else 0) * v
```

- `OddSomos.System.hn.{u_1}` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) :
  n = 2 * h + 1
```

- `OddSomos.System.hh.{u_1}` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hh.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) : 4 ≤ h
```

- `OddSomos.System.init.{u_1}` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.init.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) (i : ℕ) :
  i < n → a i = 1
```

- `OddSomos.System.rule.{u_1}` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.rule.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) (k : ℕ) :
  k < n → a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i
```

- `OddSomos.System.factor.{u_1}` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.factor.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j i : ℕ)
  (hj : j ≤ h) (hi : i ≤ h) : a (n - j + i) = OddSomos.A (↑h - 1) j (j + i)
```

- `OddSomos.expand.{u_1}` · line 435 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.expand.{u_1} {R : Type u_1} [CommRing R] (d c : R) (h n j i : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h)
  (hi : i ≤ h) :
  (1 + d * 2 ^ (n - (j + i)) + c) * OddSomos.A d j (j + i) =
    (1 + d * (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) + if j ≤ i then d ^ 2 * 2 ^ (n - 2 * j) else 0) +
      OddSomos.A d j (j + i) * c
```

- `OddSomos.System.zero_above.{u_1}` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.zero_above.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (k : ℕ)
  (hk : h < k) (kn : k ≤ n) : OddSomos.C n a (↑h - 1) k = 0
```

- `OddSomos.translate.{u_1}` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.translate.{u_1} {R : Type u_1} [CommRing R] (v : ℕ → R) (h j : ℕ)
  (z : ∀ (k : ℕ), h < k → k ≤ h + j → v k = 0) : ∑ i ∈ Icc 1 h, v (j + i) = ∑ k ∈ Icc 1 h, if j < k then v k else 0
```

- `OddSomos.System.linear.{u_1}` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.linear.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j : ℕ)
  (hj : j ≤ h) :
  have d := ↑h - 1;
  OddSomos.L h n a j =
    ↑h + d * (2 ^ (n - j) - 1 - if j = 0 then 1 else 0) +
        (↑h + 1 - ↑j - if j = 0 then 1 else 0) * (d ^ 2 * 2 ^ (n - 2 * j)) +
      ∑ k ∈ Icc 1 h, OddSomos.B d j k * OddSomos.C n a d k
```

- `OddSomos.System.eqn.{u_1}` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.eqn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j : ℕ)
  (hj : j ∈ Icc 1 h) :
  have d := ↑h - 1;
  OddSomos.C n a d j = OddSomos.U h n d j + ∑ k ∈ Icc 1 h, OddSomos.B d j k * OddSomos.C n a d k
```

- `OddSomos.W_zero.{u_1}` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_zero.{u_1} {R : Type u_1} [CommRing R] (d : R) : OddSomos.W d 0 = 1
```

- `OddSomos.W_eq.{u_1}` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 0 < k) :
  OddSomos.W d k = ∑ j ∈ range k, OddSomos.W d j * OddSomos.A d j k
```

- `OddSomos.W_cut.{u_1}` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  OddSomos.W d k = OddSomos.A d 0 k + ∑ j ∈ Icc 1 h, OddSomos.W d j * OddSomos.B d j k
```

- `OddSomos.resolve.{u_1}` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.resolve.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (d : R) (c u g w : ℕ → R)
  (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, OddSomos.B d j k * c k)
  (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * OddSomos.B d j k) :
  ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k
```

- `OddSomos.System.first.{u_1}` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.first.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  OddSomos.L h n a 0 = ↑h + d * (2 ^ n - 2) + ↑h * (d ^ 2 * 2 ^ n) + ∑ k ∈ Icc 1 h, OddSomos.W d k * OddSomos.U h n d k
```

- `OddSomos.A_step.{u_1}` · line 583 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.A_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (j k : ℕ) :
  OddSomos.A d j (k + 1) - 2 * OddSomos.A d j k = -1 + if 2 * j = k + 1 then d else 0
```

- `OddSomos.W_step.{u_1}` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.W d (k + 1) - 2 * OddSomos.W d k =
    OddSomos.W d k - ∑ j ∈ range k, OddSomos.W d j + OddSomos.impulse d (k + 1)
```

- `OddSomos.W_recur.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.W d (k + 2) - 4 * OddSomos.W d (k + 1) + 4 * OddSomos.W d k =
    OddSomos.impulse d (k + 2) - OddSomos.impulse d (k + 1)
```

- `OddSomos.cast_system` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cast_system {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (m : ℕ) :
  OddSomos.System h n fun i => ↑(b i)
```

- `OddSomos.first_mod` · line 646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : m ∣ h) :
  OddSomos.L h n a 0 = 2 - 2 ^ n + ∑ k ∈ Icc 1 h, OddSomos.W (-1) k * ((1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.tiny_mod` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : m ∣ h) (hm' : m ∣ 16) :
  OddSomos.L h n a 0 = 2 + 2 * OddSomos.W (-1) h
```

- `OddSomos.W_initial.{u_1}` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_initial.{u_1} {R : Type u_1} [CommRing R] :
  OddSomos.W (-1) 1 = -1 ∧ OddSomos.W (-1) 2 = -3 ∧ OddSomos.W (-1) 3 = -9
```

- `OddSomos.W_digit` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) :
  2 * OddSomos.W (-1) k = 2 * ↑(OddSomos.digit k) ∧ 8 * OddSomos.W (-1) k = 8
```

- `OddSomos.binary_obstruction` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.binary_obstruction {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j))
  (hf : ↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)) (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) :
  ↑m ∣ 2 + 2 * OddSomos.digit h
```

- `OddSomos.leading` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading (r k : ℕ) (hl : 2 * 2 ^ r ≤ k) (hu : k < 3 * 2 ^ r) : OddSomos.digit k = 3 ∨ OddSomos.digit k = -3
```

- `OddSomos.leading_ten` · line 750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading_ten {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (hm : 16 ∣ h) (r : ℕ)
  (hl : 2 * 2 ^ r ≤ h) (hu : h < 3 * 2 ^ r) : ¬↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)
```

- `OddSomos.System.last.{u_1}` · line 767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.last.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  a (2 * n - h) = 1 + d * 2 ^ (h + 1) + 2 * d ^ 2 ∧ a (2 * n - (h - 1)) = 1 + d * 2 ^ (h + 2) + 18 * d ^ 2
```

- `OddSomos.System.tail_sum.{u_1}` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.tail_sum.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  OddSomos.T h n a =
    4 * OddSomos.L h n a 0 - 3 * ∑ i ∈ Icc 1 h, a (2 * n - i) - a (2 * n - h) * (1 + 4 * d * 2 ^ h) +
      2 * d ^ 2 * a (2 * n - (h - 1))
```

- `OddSomos.System.total.{u_1}` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.total.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  ∑ i ∈ Icc 1 h, a (2 * n - i) = ↑h + (↑h - 1) * (2 ^ n - 2 ^ (h + 1)) + ∑ i ∈ Icc 1 h, OddSomos.C n a (↑h - 1) i
```

- `OddSomos.base_calc.{u_1}` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.base_calc.{u_1} {R : Type u_1} [CommRing R] (y e : R) (hy : 2 * y = 1) :
  have d := y - 1;
  4 *
      (2 * (y + d * (2 * e ^ 2 - 2) + y * (d ^ 2 * (2 * e ^ 2))) - 3 * (y + d * (2 * e ^ 2 - e * 2)) -
          (1 + d * (e * 2) + 2 * d ^ 2) * (1 + 4 * d * e) +
        2 * d ^ 2 * (1 + d * (e * 2 ^ 2) + 18 * d ^ 2)) =
    11 - 2 * e ^ 2
```

- `OddSomos.V_cut.{u_1}` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  OddSomos.V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 h, OddSomos.V d j * OddSomos.B d j k
```

- `OddSomos.System.second.{u_1}` · line 877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.second.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a)
  (hm : 2 * ↑h = 1) :
  have d := ↑h - 1;
  4 * (OddSomos.T h n a - 2 * OddSomos.L h n a 0) =
    11 - 2 ^ n + ∑ k ∈ Icc 1 h, OddSomos.V d k * ((↑h + 1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.V_eq.{u_1}` · line 921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 1 ≤ k) :
  OddSomos.V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 (k - 1), OddSomos.V d j * OddSomos.A d j k
```

- `OddSomos.V_step.{u_1}` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.V d (k + 1) - 2 * OddSomos.V d k =
    1 + OddSomos.V d k - ∑ j ∈ Icc 1 (k - 1), OddSomos.V d j + OddSomos.VI d (k + 1)
```

- `OddSomos.V_recur.{u_1}` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.V d (k + 2) - 4 * OddSomos.V d (k + 1) + 4 * OddSomos.V d k = OddSomos.VI d (k + 2) - OddSomos.VI d (k + 1)
```

- `OddSomos.V_initial.{u_1}` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_initial.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) :
  OddSomos.V d 1 = -3 ∧ 2 * OddSomos.V d 2 = -13 ∧ 2 * OddSomos.V d 3 = -31
```

- `OddSomos.W_cast.{u_1}` · line 1002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cast.{u_1} {R : Type u_1} [CommRing R] (k : ℕ) (hk : 1 ≤ k) : ↑(OddSomos.P k) = OddSomos.W (-1) k
```

- `OddSomos.V_cast.{u_1}` · line 1026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cast.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) (k : ℕ) (hk : 1 ≤ k) :
  ↑(OddSomos.Q k) = 2 ^ k * OddSomos.V d k
```

- `OddSomos.acc_succ.{u_1}` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.acc_succ.{u_1} {R : Type u_1} [CommRing R] (f : ℕ → R) (h : ℕ) :
  OddSomos.accum f (h + 1) = 4 * OddSomos.accum f h + f (h + 1) * 2
```

- `OddSomos.A_eval.{u_1}` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_eval.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) :
  ↑(OddSomos.testA h) = 2 - 2 ^ (2 * h + 1) + OddSomos.accum (fun k => OddSomos.W (-1) k * (1 - ↑k)) h
```

- `OddSomos.D_eval.{u_1}` · line 1082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.D_eval.{u_1} {R : Type u_1} [CommRing R] (y : R) (hy : 2 * y = 1) (h : ℕ) :
  ↑(OddSomos.testD h) = 2 ^ h * (11 - 2 ^ (2 * h + 1) + OddSomos.accum (fun k => OddSomos.V (y - 1) k * (y + 1 - ↑k)) h)
```

- `OddSomos.exact_first` · line 1095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : OddSomos.System h n a) : ↑(OddSomos.testA h) = OddSomos.L h n a 0
```

- `OddSomos.exact_second` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : 2 * ↑h = 1) :
  ↑(OddSomos.testD h) = 2 ^ h * (4 * (OddSomos.T h n a - 2 * OddSomos.L h n a 0))
```

- `OddSomos.tests` · line 1106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tests {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) :
  have F := ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j);
  have G := ∑ j ∈ Icc 2 h, b (2 * n + 1 - j) * b (n + 1 + j);
  ↑h ∣ F ∧ 2 * ↑h - 1 ∣ G - 2 * F ↔ ↑h ∣ OddSomos.testA h ∧ 2 * ↑h - 1 ∣ OddSomos.testD h
```

- `OddSomos.cp` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cp (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : OddSomos.cached OddSomos.nextP n k = OddSomos.P k
```

- `OddSomos.cq` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cq (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : OddSomos.cached OddSomos.nextQ n k = OddSomos.Q k
```

- `OddSomos.ca_correct` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.ca_correct (h : ℕ) : OddSomos.ca h = OddSomos.testA h
```

- `OddSomos.cd_correct` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cd_correct (h : ℕ) : OddSomos.cdv h = OddSomos.testD h
```

- `OddSomos.checked` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.checked {n h : ℕ} (e : OddSomos.clearTo n = true) (lo : 4 ≤ h) (hi : h ≤ n) :
  ¬(↑h ∣ OddSomos.testA h ∧ 2 * ↑h - 1 ∣ OddSomos.testD h)
```

- `OddSomos.finite_part` · line 1228 · verified · axioms `propext`

```lean
OddSomos.finite_part : OddSomos.clearTo 256 = true
```

- `OddSomos.P_odd` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_odd (k : ℕ) : OddSomos.P k % 2 = 1
```

- `OddSomos.P_even` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_even (i : ℕ) (hi : 2 ≤ i) :
  OddSomos.P (2 * i) = 4 * OddSomos.P (2 * i - 1) - 4 * OddSomos.P (2 * i - 2) - OddSomos.P i
```

- `OddSomos.P_pair` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_pair (i : ℕ) (hi : 2 ≤ i) :
  (OddSomos.P (2 * i) + OddSomos.P i) % 8 = 0 ∧ (OddSomos.P (2 * i + 1) - OddSomos.P i) % 8 = 0
```

- `OddSomos.P_prev` · line 1257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_prev (i : ℕ) (hi : 3 ≤ i) :
  (OddSomos.P (2 * i - 2) + OddSomos.P (i - 1)) % 8 = 0 ∧ (OddSomos.P (2 * i - 1) - OddSomos.P (i - 1)) % 8 = 0
```

- `OddSomos.P_four` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_four (i : ℕ) (hi : 3 ≤ i) : (OddSomos.P (4 * i) - OddSomos.P i) % 32 = 0
```

- `OddSomos.P_strip` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_strip (i r : ℕ) (hi : 3 ≤ i) : (OddSomos.P (i * 4 ^ r) - OddSomos.P i) % 32 = 0
```

- `OddSomos.A_three` · line 1280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_three (h : ℕ) (hh : 3 ≤ h) :
  OddSomos.testA h =
    64 * OddSomos.testA (h - 3) - 126 + 2 * (1 - ↑h) * OddSomos.P h + 8 * (2 - ↑h) * OddSomos.P (h - 1) +
      32 * (3 - ↑h) * OddSomos.P (h - 2)
```

- `OddSomos.strip_four` · line 1290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.strip_four (i r : ℕ) (hi : 3 ≤ i) (h : ℕ) (he : h = 2 * (i * 4 ^ r)) (m : ℤ) (hm : m ∣ 64) (mh : m ∣ ↑h)
  (ha : ↑h ∣ OddSomos.testA h) : m ∣ 2 - 2 * OddSomos.P i
```

- `OddSomos.thrice_power` · line 1313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.thrice_power {h k : ℕ} (he : h = 3 * 2 ^ k) (hl : 256 < h) (ha : ↑h ∣ OddSomos.testA h) : False
```

- `OddSomos.Candidate.large` · line 1336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.large {h : ℕ} (self : OddSomos.Candidate h) : 256 < h
```

- `OddSomos.Candidate.third` · line 1337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.third {h : ℕ} (self : OddSomos.Candidate h) : h % 3 ≠ 2
```

- `OddSomos.Candidate.bits` · line 1338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.bits {h : ℕ} (self : OddSomos.Candidate h) (m : ℕ) : m ∣ h → m ∣ 16 → ↑m ∣ 2 + 2 * OddSomos.digit h
```

- `OddSomos.Candidate.leading` · line 1339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.leading {h : ℕ} (self : OddSomos.Candidate h) : 16 ∣ h → ∀ (r : ℕ), 2 * 2 ^ r ≤ h → 3 * 2 ^ r ≤ h
```

- `OddSomos.Candidate.strip` · line 1340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.strip {h : ℕ} (self : OddSomos.Candidate h) (i r : ℕ) :
  3 ≤ i → h = 2 * (i * 4 ^ r) → ∀ (m : ℤ), m ∣ 64 → m ∣ ↑h → m ∣ 2 - 2 * OddSomos.P i
```

- `OddSomos.Candidate.triple` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.triple {h : ℕ} (self : OddSomos.Candidate h) (k : ℕ) : h ≠ 3 * 2 ^ k
```

- `OddSomos.reduce` · line 1344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.reduce
  (remaining : ∀ (h : ℕ), OddSomos.Candidate h → ↑h ∣ OddSomos.testA h → 2 * ↑h - 1 ∣ OddSomos.testD h → False)
  (half : ℕ) :
  4 ≤ half →
    have order := 2 * half + 1;
    ∀ (block : ℕ → ℤ),
      (∀ i < order, block i = 1) →
        (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
          have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
          have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
          ¬(↑half ∣ first ∧ 2 * ↑half - 1 ∣ tail - 2 * first)
```

### [`queries.lean`](lean/unverified/queries.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.sum_Icc_add`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OddSomos.bit_zero` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_zero : OddSomos.bitSign 0 = 0
```

- `OddSomos.bit_even` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_even (n : ℕ) : OddSomos.bitSign (2 * n) = OddSomos.bitSign n
```

- `OddSomos.bit_odd` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_odd (n : ℕ) : OddSomos.bitSign (2 * n + 1) = 1 - OddSomos.bitSign n
```

- `OddSomos.bit_cases` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.bit_cases (n : ℕ) : OddSomos.bitSign n = 0 ∨ OddSomos.bitSign n = 1
```

- `OddSomos.wt_pairs` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_pairs (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.wt (2 * i) + OddSomos.wt (2 * i - 1) = OddSomos.wt i ∧
    OddSomos.wt (2 * i + 1) + OddSomos.wt (2 * i) = -OddSomos.wt i
```

- `OddSomos.wt_sum` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_sum (n : ℕ) : ∑ i ∈ Icc 1 n, OddSomos.wt i = OddSomos.bitSign n
```

- `OddSomos.wt_dual` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.wt_dual (X : ℕ → ZMod 3) (m : ℕ) :
  ∑ i ∈ Icc 1 (2 * m + 1), OddSomos.wt i * (X i + X (i + 1)) =
    X 1 + ∑ i ∈ Icc 1 m, OddSomos.wt i * (X (2 * i) - X (2 * i + 1)) + OddSomos.wt (2 * m + 1) * X (2 * m + 2)
```

- `OddSomos.recover` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.recover (h : ℕ) (X : ℕ → ZMod 3) (hz : ∀ (i : ℕ), h < i → X i = 0)
  (hr : ∀ (i : ℕ), 1 ≤ i → i ≤ h → X i + X (i + 1) = -1 + X (2 * i) - X (2 * i + 1)) : X 1 = -OddSomos.bitSign h
```

- `OddSomos.slide.{u_1}` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.slide.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
  ∑ i ∈ Icc 1 h, f i - ∑ i ∈ Icc 1 h, g i = ∑ i ∈ Icc 1 h, (f i - g (i - 1)) + g 0 - g h
```

- `OddSomos.early.{u_1}` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.early.{u_1} {R : Type u_1} [CommRing R] {n h : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (a : ℕ → R)
  (init : ∀ i < n, a i = 1) (rec : ∀ k < n, a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i) (k : ℕ) (hk : k ≤ h) :
  a (n + k) = 1 + (↑h - 1) * 2 ^ k
```

- `OddSomos.Data.hn` · line 138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hn {h n : ℕ} (self : OddSomos.Data h n) : n = 2 * h + 1
```

- `OddSomos.Data.hh` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hh {h n : ℕ} (self : OddSomos.Data h n) : 4 ≤ h
```

- `OddSomos.Data.hm` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.hm {h n : ℕ} (self : OddSomos.Data h n) : h % 3 = 2
```

- `OddSomos.Data.init` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.init {h n : ℕ} (self : OddSomos.Data h n) (i : ℕ) : i < n → self.a i = 1
```

- `OddSomos.Data.rule` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.rule {h n : ℕ} (self : OddSomos.Data h n) (k : ℕ) :
  k < n → self.a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n self.a k i
```

- `OddSomos.Data.row_sum` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_sum {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ h + 1) :
  d.x j = ∑ i ∈ Icc 1 h, d.row j i
```

- `OddSomos.Data.small` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k ≤ h) : d.a (n + k) = 1 + (-1) ^ k
```

- `OddSomos.Data.small_pair` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.small_pair {h n : ℕ} (d : OddSomos.Data h n) (k : ℕ) (hk : k + 1 ≤ h) :
  d.a (n + k) + d.a (n + (k + 1)) = 2 ∧ d.a (n + k) * d.a (n + (k + 1)) = 0
```

- `OddSomos.Data.row_diff` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.row_diff {h n : ℕ} (d : OddSomos.Data h n) (j i : ℕ) (hj : j ≤ h) (hi : i ∈ Icc 1 h) :
  d.row j i - d.row (j + 1) (i - 1) = (if i = j then d.x (2 * j) else 0) - if i = j + 1 then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.end_row` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.end_row {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  d.row (j + 1) h = if j = h then d.x (2 * j + 1) else 0
```

- `OddSomos.Data.transition` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.transition {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, d.row j i + d.x (j + 1) = (if 1 ≤ j then d.x (2 * j) else 0) - d.x (2 * j + 1)
```

- `OddSomos.Data.doubled` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.doubled {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : 1 ≤ j) (ju : j ≤ h) :
  d.x j + d.x (j + 1) = d.x (2 * j) - d.x (2 * j + 1)
```

- `OddSomos.Data.first_row` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.first_row {h n : ℕ} (d : OddSomos.Data h n) : ∑ i ∈ Icc 1 h, d.row 0 i = d.x 1
```

- `OddSomos.Data.x_high` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.x_high {h n : ℕ} (d : OddSomos.Data h n) (j : ℕ) (hj : h < j) (ju : j ≤ 2 * h + 1) : d.x j = 1 - (-1) ^ j
```

- `OddSomos.Data.nonzero` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.nonzero {h n : ℕ} (d : OddSomos.Data h n) : d.x 1 ≠ 0
```

- `OddSomos.Data.boundary` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.boundary {h n : ℕ} (d : OddSomos.Data h n) : d.x (h - 1) * d.a (n + (h + 1)) = d.row 0 (h - 1) + d.row 0 h
```

- `OddSomos.Data.shift_sum.{u_1}` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.shift_sum.{u_1} {R : Type u_1} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
  ∑ i ∈ Icc 2 (m + 1), f i = ∑ i ∈ Icc 1 m, f (i + 1)
```

- `OddSomos.Data.tail_eq` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Data.tail_eq {h n : ℕ} (d : OddSomos.Data h n) :
  ∑ i ∈ Icc 2 h, d.a (2 * n + 1 - i) * d.a (n + 1 + i) = ∑ i ∈ Icc 1 h, d.row 0 i
```

- `OddSomos.mod_three` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.mod_three (half : ℕ) (hh : 4 ≤ half) (hm : half % 3 = 2) :
  have order := 2 * half + 1;
  ∀ (block : ℕ → ℤ),
    (∀ i < order, block i = 1) →
      (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
        have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
        have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
        ¬2 * ↑half - 1 ∣ tail - 2 * first
```

- `OddSomos.powSum.{u_1}` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.powSum.{u_1} {R : Type u_1} [CommRing R] (l u : ℕ) (hl : l ≤ u) : ∑ i ∈ Ico l u, 2 ^ i = 2 ^ u - 2 ^ l
```

- `OddSomos.linSum.{u_1}` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.linSum.{u_1} {R : Type u_1} [CommRing R] (h n j : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) = 2 ^ (n - j) - 1 - if j = 0 then 1 else 0
```

- `OddSomos.quadSum.{u_1}` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.quadSum.{u_1} {R : Type u_1} [CommRing R] (h j : ℕ) (hj : j ≤ h) (v : R) :
  (∑ i ∈ Icc 1 h, if j ≤ i then v else 0) = (↑h + 1 - ↑j - if j = 0 then 1 else 0) * v
```

- `OddSomos.System.hn.{u_1}` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) :
  n = 2 * h + 1
```

- `OddSomos.System.hh.{u_1}` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hh.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) : 4 ≤ h
```

- `OddSomos.System.init.{u_1}` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.init.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) (i : ℕ) :
  i < n → a i = 1
```

- `OddSomos.System.rule.{u_1}` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.rule.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : OddSomos.System h n a) (k : ℕ) :
  k < n → a (n + k) = ∑ i ∈ Icc 1 h, OddSomos.Row n a k i
```

- `OddSomos.System.factor.{u_1}` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.factor.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j i : ℕ)
  (hj : j ≤ h) (hi : i ≤ h) : a (n - j + i) = OddSomos.A (↑h - 1) j (j + i)
```

- `OddSomos.expand.{u_1}` · line 435 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.expand.{u_1} {R : Type u_1} [CommRing R] (d c : R) (h n j i : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h)
  (hi : i ≤ h) :
  (1 + d * 2 ^ (n - (j + i)) + c) * OddSomos.A d j (j + i) =
    (1 + d * (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) + if j ≤ i then d ^ 2 * 2 ^ (n - 2 * j) else 0) +
      OddSomos.A d j (j + i) * c
```

- `OddSomos.System.zero_above.{u_1}` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.zero_above.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (k : ℕ)
  (hk : h < k) (kn : k ≤ n) : OddSomos.C n a (↑h - 1) k = 0
```

- `OddSomos.translate.{u_1}` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.translate.{u_1} {R : Type u_1} [CommRing R] (v : ℕ → R) (h j : ℕ)
  (z : ∀ (k : ℕ), h < k → k ≤ h + j → v k = 0) : ∑ i ∈ Icc 1 h, v (j + i) = ∑ k ∈ Icc 1 h, if j < k then v k else 0
```

- `OddSomos.System.linear.{u_1}` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.linear.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j : ℕ)
  (hj : j ≤ h) :
  have d := ↑h - 1;
  OddSomos.L h n a j =
    ↑h + d * (2 ^ (n - j) - 1 - if j = 0 then 1 else 0) +
        (↑h + 1 - ↑j - if j = 0 then 1 else 0) * (d ^ 2 * 2 ^ (n - 2 * j)) +
      ∑ k ∈ Icc 1 h, OddSomos.B d j k * OddSomos.C n a d k
```

- `OddSomos.System.eqn.{u_1}` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.eqn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) (j : ℕ)
  (hj : j ∈ Icc 1 h) :
  have d := ↑h - 1;
  OddSomos.C n a d j = OddSomos.U h n d j + ∑ k ∈ Icc 1 h, OddSomos.B d j k * OddSomos.C n a d k
```

- `OddSomos.W_zero.{u_1}` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_zero.{u_1} {R : Type u_1} [CommRing R] (d : R) : OddSomos.W d 0 = 1
```

- `OddSomos.W_eq.{u_1}` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 0 < k) :
  OddSomos.W d k = ∑ j ∈ range k, OddSomos.W d j * OddSomos.A d j k
```

- `OddSomos.W_cut.{u_1}` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  OddSomos.W d k = OddSomos.A d 0 k + ∑ j ∈ Icc 1 h, OddSomos.W d j * OddSomos.B d j k
```

- `OddSomos.resolve.{u_1}` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.resolve.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (d : R) (c u g w : ℕ → R)
  (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, OddSomos.B d j k * c k)
  (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * OddSomos.B d j k) :
  ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k
```

- `OddSomos.System.first.{u_1}` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.first.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  OddSomos.L h n a 0 = ↑h + d * (2 ^ n - 2) + ↑h * (d ^ 2 * 2 ^ n) + ∑ k ∈ Icc 1 h, OddSomos.W d k * OddSomos.U h n d k
```

- `OddSomos.A_step.{u_1}` · line 583 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.A_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (j k : ℕ) :
  OddSomos.A d j (k + 1) - 2 * OddSomos.A d j k = -1 + if 2 * j = k + 1 then d else 0
```

- `OddSomos.W_step.{u_1}` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.W d (k + 1) - 2 * OddSomos.W d k =
    OddSomos.W d k - ∑ j ∈ range k, OddSomos.W d j + OddSomos.impulse d (k + 1)
```

- `OddSomos.W_recur.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.W d (k + 2) - 4 * OddSomos.W d (k + 1) + 4 * OddSomos.W d k =
    OddSomos.impulse d (k + 2) - OddSomos.impulse d (k + 1)
```

- `OddSomos.cast_system` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cast_system {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (m : ℕ) :
  OddSomos.System h n fun i => ↑(b i)
```

- `OddSomos.first_mod` · line 646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : m ∣ h) :
  OddSomos.L h n a 0 = 2 - 2 ^ n + ∑ k ∈ Icc 1 h, OddSomos.W (-1) k * ((1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.tiny_mod` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : m ∣ h) (hm' : m ∣ 16) :
  OddSomos.L h n a 0 = 2 + 2 * OddSomos.W (-1) h
```

- `OddSomos.W_initial.{u_1}` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_initial.{u_1} {R : Type u_1} [CommRing R] :
  OddSomos.W (-1) 1 = -1 ∧ OddSomos.W (-1) 2 = -3 ∧ OddSomos.W (-1) 3 = -9
```

- `OddSomos.W_digit` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) :
  2 * OddSomos.W (-1) k = 2 * ↑(OddSomos.digit k) ∧ 8 * OddSomos.W (-1) k = 8
```

- `OddSomos.binary_obstruction` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.binary_obstruction {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j))
  (hf : ↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)) (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) :
  ↑m ∣ 2 + 2 * OddSomos.digit h
```

- `OddSomos.leading` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading (r k : ℕ) (hl : 2 * 2 ^ r ≤ k) (hu : k < 3 * 2 ^ r) : OddSomos.digit k = 3 ∨ OddSomos.digit k = -3
```

- `OddSomos.leading_ten` · line 750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading_ten {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (hm : 16 ∣ h) (r : ℕ)
  (hl : 2 * 2 ^ r ≤ h) (hu : h < 3 * 2 ^ r) : ¬↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)
```

- `OddSomos.System.last.{u_1}` · line 767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.last.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  a (2 * n - h) = 1 + d * 2 ^ (h + 1) + 2 * d ^ 2 ∧ a (2 * n - (h - 1)) = 1 + d * 2 ^ (h + 2) + 18 * d ^ 2
```

- `OddSomos.System.tail_sum.{u_1}` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.tail_sum.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  have d := ↑h - 1;
  OddSomos.T h n a =
    4 * OddSomos.L h n a 0 - 3 * ∑ i ∈ Icc 1 h, a (2 * n - i) - a (2 * n - h) * (1 + 4 * d * 2 ^ h) +
      2 * d ^ 2 * a (2 * n - (h - 1))
```

- `OddSomos.System.total.{u_1}` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.total.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a) :
  ∑ i ∈ Icc 1 h, a (2 * n - i) = ↑h + (↑h - 1) * (2 ^ n - 2 ^ (h + 1)) + ∑ i ∈ Icc 1 h, OddSomos.C n a (↑h - 1) i
```

- `OddSomos.base_calc.{u_1}` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.base_calc.{u_1} {R : Type u_1} [CommRing R] (y e : R) (hy : 2 * y = 1) :
  have d := y - 1;
  4 *
      (2 * (y + d * (2 * e ^ 2 - 2) + y * (d ^ 2 * (2 * e ^ 2))) - 3 * (y + d * (2 * e ^ 2 - e * 2)) -
          (1 + d * (e * 2) + 2 * d ^ 2) * (1 + 4 * d * e) +
        2 * d ^ 2 * (1 + d * (e * 2 ^ 2) + 18 * d ^ 2)) =
    11 - 2 * e ^ 2
```

- `OddSomos.V_cut.{u_1}` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  OddSomos.V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 h, OddSomos.V d j * OddSomos.B d j k
```

- `OddSomos.System.second.{u_1}` · line 877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.second.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : OddSomos.System h n a)
  (hm : 2 * ↑h = 1) :
  have d := ↑h - 1;
  4 * (OddSomos.T h n a - 2 * OddSomos.L h n a 0) =
    11 - 2 ^ n + ∑ k ∈ Icc 1 h, OddSomos.V d k * ((↑h + 1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.V_eq.{u_1}` · line 921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 1 ≤ k) :
  OddSomos.V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 (k - 1), OddSomos.V d j * OddSomos.A d j k
```

- `OddSomos.V_step.{u_1}` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.V d (k + 1) - 2 * OddSomos.V d k =
    1 + OddSomos.V d k - ∑ j ∈ Icc 1 (k - 1), OddSomos.V d j + OddSomos.VI d (k + 1)
```

- `OddSomos.V_recur.{u_1}` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  OddSomos.V d (k + 2) - 4 * OddSomos.V d (k + 1) + 4 * OddSomos.V d k = OddSomos.VI d (k + 2) - OddSomos.VI d (k + 1)
```

- `OddSomos.V_initial.{u_1}` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_initial.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) :
  OddSomos.V d 1 = -3 ∧ 2 * OddSomos.V d 2 = -13 ∧ 2 * OddSomos.V d 3 = -31
```

- `OddSomos.W_cast.{u_1}` · line 1002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cast.{u_1} {R : Type u_1} [CommRing R] (k : ℕ) (hk : 1 ≤ k) : ↑(OddSomos.P k) = OddSomos.W (-1) k
```

- `OddSomos.V_cast.{u_1}` · line 1026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cast.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) (k : ℕ) (hk : 1 ≤ k) :
  ↑(OddSomos.Q k) = 2 ^ k * OddSomos.V d k
```

- `OddSomos.acc_succ.{u_1}` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.acc_succ.{u_1} {R : Type u_1} [CommRing R] (f : ℕ → R) (h : ℕ) :
  OddSomos.accum f (h + 1) = 4 * OddSomos.accum f h + f (h + 1) * 2
```

- `OddSomos.A_eval.{u_1}` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_eval.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) :
  ↑(OddSomos.testA h) = 2 - 2 ^ (2 * h + 1) + OddSomos.accum (fun k => OddSomos.W (-1) k * (1 - ↑k)) h
```

- `OddSomos.D_eval.{u_1}` · line 1082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.D_eval.{u_1} {R : Type u_1} [CommRing R] (y : R) (hy : 2 * y = 1) (h : ℕ) :
  ↑(OddSomos.testD h) = 2 ^ h * (11 - 2 ^ (2 * h + 1) + OddSomos.accum (fun k => OddSomos.V (y - 1) k * (y + 1 - ↑k)) h)
```

- `OddSomos.exact_first` · line 1095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : OddSomos.System h n a) : ↑(OddSomos.testA h) = OddSomos.L h n a 0
```

- `OddSomos.exact_second` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : OddSomos.System h n a) (hm : 2 * ↑h = 1) :
  ↑(OddSomos.testD h) = 2 ^ h * (4 * (OddSomos.T h n a - 2 * OddSomos.L h n a 0))
```

- `OddSomos.tests` · line 1106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tests {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) :
  have F := ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j);
  have G := ∑ j ∈ Icc 2 h, b (2 * n + 1 - j) * b (n + 1 + j);
  ↑h ∣ F ∧ 2 * ↑h - 1 ∣ G - 2 * F ↔ ↑h ∣ OddSomos.testA h ∧ 2 * ↑h - 1 ∣ OddSomos.testD h
```

- `OddSomos.cp` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cp (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : OddSomos.cached OddSomos.nextP n k = OddSomos.P k
```

- `OddSomos.cq` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cq (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : OddSomos.cached OddSomos.nextQ n k = OddSomos.Q k
```

- `OddSomos.ca_correct` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.ca_correct (h : ℕ) : OddSomos.ca h = OddSomos.testA h
```

- `OddSomos.cd_correct` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cd_correct (h : ℕ) : OddSomos.cdv h = OddSomos.testD h
```

- `OddSomos.checked` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.checked {n h : ℕ} (e : OddSomos.clearTo n = true) (lo : 4 ≤ h) (hi : h ≤ n) :
  ¬(↑h ∣ OddSomos.testA h ∧ 2 * ↑h - 1 ∣ OddSomos.testD h)
```

- `OddSomos.finite_part` · line 1228 · verified · axioms `propext`

```lean
OddSomos.finite_part : OddSomos.clearTo 256 = true
```

- `OddSomos.P_odd` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_odd (k : ℕ) : OddSomos.P k % 2 = 1
```

- `OddSomos.P_even` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_even (i : ℕ) (hi : 2 ≤ i) :
  OddSomos.P (2 * i) = 4 * OddSomos.P (2 * i - 1) - 4 * OddSomos.P (2 * i - 2) - OddSomos.P i
```

- `OddSomos.P_pair` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_pair (i : ℕ) (hi : 2 ≤ i) :
  (OddSomos.P (2 * i) + OddSomos.P i) % 8 = 0 ∧ (OddSomos.P (2 * i + 1) - OddSomos.P i) % 8 = 0
```

- `OddSomos.P_prev` · line 1257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_prev (i : ℕ) (hi : 3 ≤ i) :
  (OddSomos.P (2 * i - 2) + OddSomos.P (i - 1)) % 8 = 0 ∧ (OddSomos.P (2 * i - 1) - OddSomos.P (i - 1)) % 8 = 0
```

- `OddSomos.P_four` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_four (i : ℕ) (hi : 3 ≤ i) : (OddSomos.P (4 * i) - OddSomos.P i) % 32 = 0
```

- `OddSomos.P_strip` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P_strip (i r : ℕ) (hi : 3 ≤ i) : (OddSomos.P (i * 4 ^ r) - OddSomos.P i) % 32 = 0
```

- `OddSomos.A_three` · line 1280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_three (h : ℕ) (hh : 3 ≤ h) :
  OddSomos.testA h =
    64 * OddSomos.testA (h - 3) - 126 + 2 * (1 - ↑h) * OddSomos.P h + 8 * (2 - ↑h) * OddSomos.P (h - 1) +
      32 * (3 - ↑h) * OddSomos.P (h - 2)
```

- `OddSomos.strip_four` · line 1290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.strip_four (i r : ℕ) (hi : 3 ≤ i) (h : ℕ) (he : h = 2 * (i * 4 ^ r)) (m : ℤ) (hm : m ∣ 64) (mh : m ∣ ↑h)
  (ha : ↑h ∣ OddSomos.testA h) : m ∣ 2 - 2 * OddSomos.P i
```

- `OddSomos.thrice_power` · line 1313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.thrice_power {h k : ℕ} (he : h = 3 * 2 ^ k) (hl : 256 < h) (ha : ↑h ∣ OddSomos.testA h) : False
```

- `OddSomos.H_even` · line 1342 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.H_even (i : ℕ) (hi : 1 ≤ i) : OddSomos.H (2 * i) = OddSomos.row5 (2 * i) - OddSomos.H i
```

- `OddSomos.H_odd` · line 1345 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.H_odd (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.H (2 * i + 1) = OddSomos.row5 (2 * i + 1) - 3 * OddSomos.H i - OddSomos.H (i - 1)
```

- `OddSomos.row_filter` · line 1352 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.row_filter (i : ℕ) : OddSomos.filter5 OddSomos.row5 i = 0
```

- `OddSomos.H_decimate` · line 1358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.H_decimate (i : ℕ) (hi : 1 ≤ i) :
  OddSomos.filter5 OddSomos.H (2 * i) = -(OddSomos.H (i + 3) - 2 * OddSomos.H (i + 1) + OddSomos.H (i - 1)) ∧
    OddSomos.filter5 OddSomos.H (2 * i + 1) = OddSomos.H (i + 3) - 2 * OddSomos.H (i + 1) + OddSomos.H (i - 1)
```

- `OddSomos.P5` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.P5 (j : ℕ) : ↑(OddSomos.P (j + 4)) = OddSomos.extract5 j
```

- `OddSomos.A5` · line 1406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A5 (j : ℕ) : ↑(OddSomos.testA (j + 4)) = OddSomos.read5 (j + 4)
```

- `OddSomos.st_step` · line 1426 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.st_step (n : ℕ) (hn : 4 ≤ n) : OddSomos.st (2 * n) = OddSomos.advance (OddSomos.st n)
```

- `OddSomos.st_cycle` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.st_cycle (r : ℕ) : OddSomos.cycle5 (OddSomos.st (16 ^ (r + 1)))
```

- `OddSomos.sixteen_minus_one` · line 1455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.sixteen_minus_one {h r : ℕ} (he : h + 1 = 16 ^ (r + 1)) (_hh : 4 ≤ h) (ha : ↑h ∣ OddSomos.testA h) : False
```

- `OddSomos.Candidate.large` · line 1480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.large {h : ℕ} (self : OddSomos.Candidate h) : 256 < h
```

- `OddSomos.Candidate.third` · line 1481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.third {h : ℕ} (self : OddSomos.Candidate h) : h % 3 ≠ 2
```

- `OddSomos.Candidate.bits` · line 1482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.bits {h : ℕ} (self : OddSomos.Candidate h) (m : ℕ) : m ∣ h → m ∣ 16 → ↑m ∣ 2 + 2 * OddSomos.digit h
```

- `OddSomos.Candidate.leading` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.leading {h : ℕ} (self : OddSomos.Candidate h) : 16 ∣ h → ∀ (r : ℕ), 2 * 2 ^ r ≤ h → 3 * 2 ^ r ≤ h
```

- `OddSomos.Candidate.strip` · line 1484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.strip {h : ℕ} (self : OddSomos.Candidate h) (i r : ℕ) :
  3 ≤ i → h = 2 * (i * 4 ^ r) → ∀ (m : ℤ), m ∣ 64 → m ∣ ↑h → m ∣ 2 - 2 * OddSomos.P i
```

- `OddSomos.Candidate.triple` · line 1486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.triple {h : ℕ} (self : OddSomos.Candidate h) (k : ℕ) : h ≠ 3 * 2 ^ k
```

- `OddSomos.Candidate.fifth` · line 1487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.fifth {h : ℕ} (self : OddSomos.Candidate h) : 5 ∣ h → OddSomos.read5 h = 0
```

- `OddSomos.Candidate.power16` · line 1488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.Candidate.power16 {h : ℕ} (self : OddSomos.Candidate h) (r : ℕ) : h + 1 ≠ 16 ^ (r + 1)
```

- `OddSomos.reduce` · line 1490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.reduce
  (remaining : ∀ (h : ℕ), OddSomos.Candidate h → ↑h ∣ OddSomos.testA h → 2 * ↑h - 1 ∣ OddSomos.testD h → False)
  (half : ℕ) :
  4 ≤ half →
    have order := 2 * half + 1;
    ∀ (block : ℕ → ℤ),
      (∀ i < order, block i = 1) →
        (∀ (i : ℕ), order ≤ i → i < 2 * order → block i = ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
          have first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j);
          have tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j);
          ¬(↑half ∣ first ∧ 2 * ↑half - 1 ∣ tail - 2 * first)
```

### [`scout-oeis-a030127.R1.H2.lean`](lean/unverified/scout-oeis-a030127.R1.H2.lean)

**unverified — fails.**

First error

> unsolved goals
> h : ℕ
> candidate : OddSomos.Candidate h
> first : ↑h ∣ OddSomos.testA h
> second : 2 * ↑h - 1 ∣ OddSomos.testD h
> ⊢ False

- `bit_zero` · line 11 · unverified · axioms unavailable

```lean
private lemma bit_zero : bitSign 0 = 0
```

- `bit_even` · line 13 · unverified · axioms unavailable

```lean
private lemma bit_even (n : ℕ) : bitSign (2*n) = bitSign n
```

- `bit_odd` · line 19 · unverified · axioms unavailable

```lean
private lemma bit_odd (n : ℕ) : bitSign (2*n+1) = 1 - bitSign n
```

- `bit_cases` · line 23 · unverified · axioms unavailable

```lean
private lemma bit_cases (n : ℕ) : bitSign n = 0 ∨ bitSign n = 1
```

- `wt_pairs` · line 33 · unverified · axioms unavailable

```lean
private lemma wt_pairs (i : ℕ) (hi : 1 ≤ i) :
    wt (2*i) + wt (2*i-1) = wt i ∧
    wt (2*i+1) + wt (2*i) = -wt i
```

- `wt_sum` · line 41 · unverified · axioms unavailable

```lean
private lemma wt_sum (n : ℕ) : ∑ i ∈ Icc 1 n, wt i = bitSign n
```

- `wt_dual` · line 48 · unverified · axioms unavailable

```lean
private lemma wt_dual (X : ℕ → ZMod 3) (m : ℕ) :
    ∑ i ∈ Icc 1 (2*m+1), wt i * (X i + X (i+1)) =
      X 1 + ∑ i ∈ Icc 1 m, wt i * (X (2*i) - X (2*i+1)) +
      wt (2*m+1) * X (2*m+2)
```

- `recover` · line 67 · unverified · axioms unavailable

```lean
private lemma recover (h : ℕ) (X : ℕ → ZMod 3)
    (hz : ∀ i, h < i → X i = 0)
    (hr : ∀ i, 1 ≤ i → i ≤ h → X i + X (i+1) = -1 + X (2*i) - X (2*i+1)) :
    X 1 = -bitSign h
```

- `slide` · line 92 · unverified · axioms unavailable

```lean
private lemma slide {R : Type*} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
    (∑ i ∈ Icc 1 h, f i) - (∑ i ∈ Icc 1 h, g i) =
    (∑ i ∈ Icc 1 h, (f i - g (i-1))) + g 0 - g h
```

- `early` · line 104 · unverified · axioms unavailable

```lean
private lemma early {R : Type*} [CommRing R] {n h : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (a : ℕ → R) (init : ∀ i < n, a i = 1)
    (rec : ∀ k < n, a (n+k) = ∑ i ∈ Icc 1 h, Row n a k i) (k : ℕ) (hk : k ≤ h) :
    a (n+k) = 1 + ((h : R)-1)*2^k
```

- `row_sum` · line 151 · unverified · axioms unavailable

```lean
private lemma row_sum (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ h+1) :
    d.x j = ∑ i ∈ Icc 1 h, d.row j i
```

- `small` · line 162 · unverified · axioms unavailable

```lean
private lemma small (k : ℕ) (hk : k ≤ h) :
    d.a (n+k) = 1 + (-1)^k
```

- `small_pair` · line 168 · unverified · axioms unavailable

```lean
private lemma small_pair (k : ℕ) (hk : k+1 ≤ h) :
    d.a (n+k) + d.a (n+(k+1)) = 2 ∧ d.a (n+k) * d.a (n+(k+1)) = 0
```

- `row_diff` · line 176 · unverified · axioms unavailable

```lean
private lemma row_diff (j i : ℕ) (hj : j ≤ h) (hi : i ∈ Icc 1 h) :
    d.row j i - d.row (j+1) (i-1) =
      (if i = j then d.x (2*j) else 0) - (if i = j+1 then d.x (2*j+1) else 0)
```

- `end_row` · line 202 · unverified · axioms unavailable

```lean
private lemma end_row (j : ℕ) (hj : j ≤ h) :
    d.row (j+1) h = if j = h then d.x (2*j+1) else 0
```

- `transition` · line 217 · unverified · axioms unavailable

```lean
private lemma transition (j : ℕ) (hj : j ≤ h) :
    (∑ i ∈ Icc 1 h, d.row j i) + d.x (j+1) =
      (if 1 ≤ j then d.x (2*j) else 0) - d.x (2*j+1)
```

- `doubled` · line 235 · unverified · axioms unavailable

```lean
private lemma doubled (j : ℕ) (hj : 1 ≤ j) (ju : j ≤ h) :
    d.x j + d.x (j+1) = d.x (2*j) - d.x (2*j+1)
```

- `first_row` · line 239 · unverified · axioms unavailable

```lean
private lemma first_row : (∑ i ∈ Icc 1 h, d.row 0 i) = d.x 1
```

- `x_high` · line 244 · unverified · axioms unavailable

```lean
private lemma x_high (j : ℕ) (hj : h < j) (ju : j ≤ 2*h+1) :
    d.x j = 1 - (-1)^j
```

- `nonzero` · line 255 · unverified · axioms unavailable

```lean
private lemma nonzero : d.x 1 ≠ 0
```

- `boundary` · line 277 · unverified · axioms unavailable

```lean
private lemma boundary :
    d.x (h-1) * d.a (n+(h+1)) =
      d.row 0 (h-1) + d.row 0 h
```

- `shift_sum` · line 296 · unverified · axioms unavailable

```lean
private lemma shift_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ Icc 2 (m+1), f i) = ∑ i ∈ Icc 1 m, f (i+1)
```

- `tail_eq` · line 303 · unverified · axioms unavailable

```lean
private lemma tail_eq :
    (∑ i ∈ Icc 2 h, d.a (2*n+1-i) * d.a (n+1+i)) = ∑ i ∈ Icc 1 h, d.row 0 i
```

- `mod_three` · line 327 · unverified · axioms unavailable

```lean
theorem mod_three (half : ℕ) (hh : 4 ≤ half) (hm : half % 3 = 2) :
  let order
```

- `powSum` · line 374 · unverified · axioms unavailable

```lean
private lemma powSum (l u : ℕ) (hl : l ≤ u) :
    (∑ i ∈ Ico l u, (2:R)^i) = 2^u - 2^l
```

- `linSum` · line 382 · unverified · axioms unavailable

```lean
private lemma linSum (h n j : ℕ) (hn : n = 2*h+1) (hj : j ≤ h) :
    ∑ i ∈ Icc 1 h, ((2:R)^(n-j-i) + if j ≤ i then 2^(i-j) else 0) =
      2^(n-j) - 1 - if j=0 then 1 else 0
```

- `quadSum` · line 401 · unverified · axioms unavailable

```lean
private lemma quadSum (h j : ℕ) (hj : j ≤ h) (v : R) :
    ∑ i ∈ Icc 1 h, (if j ≤ i then v else 0) =
      ((h:R)+1-j-(if j=0 then 1 else 0))*v
```

- `System.factor` · line 427 · unverified · axioms unavailable

```lean
private lemma System.factor (s : System h n a) (j i : ℕ) (hj : j ≤ h) (hi : i ≤ h) :
    a (n-j+i) = A ((h:R)-1) j (j+i)
```

- `expand` · line 435 · unverified · axioms unavailable

```lean
private lemma expand (d c : R) (h n j i : ℕ) (hn : n = 2*h+1) (hj : j ≤ h) (hi : i ≤ h) :
    (1 + d*2^(n-(j+i)) + c) * A d j (j+i) =
    1 + d*(2^(n-j-i) + if j ≤ i then 2^(i-j) else 0) +
    (if j ≤ i then d^2*2^(n-2*j) else 0) + A d j (j+i) * c
```

- `System.zero_above` · line 448 · unverified · axioms unavailable

```lean
private lemma System.zero_above (s : System h n a) (k : ℕ) (hk : h < k) (kn : k ≤ n) :
    C n a ((h:R)-1) k = 0
```

- `translate` · line 455 · unverified · axioms unavailable

```lean
private lemma translate (v : ℕ → R) (h j : ℕ) (z : ∀ k, h < k → k ≤ h+j → v k = 0) :
    (∑ i ∈ Icc 1 h, v (j+i)) = ∑ k ∈ Icc 1 h, if j < k then v k else 0
```

- `System.linear` · line 475 · unverified · axioms unavailable

```lean
private lemma System.linear (s : System h n a) (j : ℕ) (hj : j ≤ h) :
    let d
```

- `System.eqn` · line 503 · unverified · axioms unavailable

```lean
private lemma System.eqn (s : System h n a) (j : ℕ) (hj : j ∈ Icc 1 h) :
    let d
```

- `W_zero` · line 526 · unverified · axioms unavailable

```lean
private lemma W_zero (d : R) : W d 0 = 1
```

- `W_eq` · line 528 · unverified · axioms unavailable

```lean
private lemma W_eq (d : R) (k : ℕ) (hk : 0 < k) :
    W d k = ∑ j ∈ range k, W d j * A d j k
```

- `W_cut` · line 535 · unverified · axioms unavailable

```lean
private lemma W_cut (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
    W d k = A d 0 k + ∑ j ∈ Icc 1 h, W d j * B d j k
```

- `resolve` · line 545 · unverified · axioms unavailable

```lean
private lemma resolve (h : ℕ) (d : R) (c u g w : ℕ → R)
    (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, B d j k * c k)
    (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * B d j k) :
    ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k
```

- `System.first` · line 567 · unverified · axioms unavailable

```lean
private lemma System.first (s : System h n a) :
    let d
```

- `A_step` · line 583 · unverified · axioms unavailable

```lean
private lemma A_step (d : R) (j k : ℕ) :
    A d j (k+1) - 2*A d j k = -1 + if 2*j = k+1 then d else 0
```

- `W_step` · line 598 · unverified · axioms unavailable

```lean
private lemma W_step (d : R) (k : ℕ) (hk : 2 ≤ k) :
    W d (k+1) - 2*W d k = W d k - ∑ j ∈ range k, W d j + impulse d (k+1)
```

- `W_recur` · line 624 · unverified · axioms unavailable

```lean
private lemma W_recur (d : R) (k : ℕ) (hk : 2 ≤ k) :
    W d (k+2) - 4*W d (k+1) + 4*W d k = impulse d (k+2) - impulse d (k+1)
```

- `cast_system` · line 632 · unverified · axioms unavailable

```lean
private lemma cast_system {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j)) (m : ℕ) :
    System h n (fun i => (b i : ZMod m))
```

- `first_mod` · line 646 · unverified · axioms unavailable

```lean
private lemma first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a) (hm : m ∣ h) :
    L h n a 0 = 2 - 2^n + ∑ k ∈ Icc 1 h,
      W (-1 : ZMod m) k * ((1-k : ZMod m)*2^(n-2*k))
```

- `tiny_mod` · line 654 · unverified · axioms unavailable

```lean
private lemma tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a)
    (hm : m ∣ h) (hm' : m ∣ 16) :
    L h n a 0 = 2 + 2*W (-1 : ZMod m) h
```

- `W_initial` · line 677 · unverified · axioms unavailable

```lean
private lemma W_initial {R : Type*} [CommRing R] :
    W (-1:R) 1 = -1 ∧ W (-1:R) 2 = -3 ∧ W (-1:R) 3 = -9
```

- `W_digit` · line 694 · unverified · axioms unavailable

```lean
private lemma W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) :
    2*W (-1:ZMod m) k = 2*(digit k : ZMod m) ∧ 8*W (-1:ZMod m) k = 8
```

- `binary_obstruction` · line 721 · unverified · axioms unavailable

```lean
theorem binary_obstruction {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j))
    (hf : (h:ℤ) ∣ ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j))
    (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) : (m:ℤ) ∣ 2+2*digit h
```

- `leading` · line 735 · unverified · axioms unavailable

```lean
private lemma leading (r k : ℕ) (hl : 2*2^r ≤ k) (hu : k < 3*2^r) :
    digit k = 3 ∨ digit k = -3
```

- `leading_ten` · line 750 · unverified · axioms unavailable

```lean
theorem leading_ten {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j))
    (hm : 16 ∣ h) (r : ℕ) (hl : 2*2^r ≤ h) (hu : h < 3*2^r) :
    ¬ (h:ℤ) ∣ ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j)
```

- `System.last` · line 767 · unverified · axioms unavailable

```lean
private lemma System.last (s : System h n a) :
    let d
```

- `System.tail_sum` · line 799 · unverified · axioms unavailable

```lean
private lemma System.tail_sum (s : System h n a) :
    let d
```

- `System.total` · line 839 · unverified · axioms unavailable

```lean
private lemma System.total (s : System h n a) :
    ∑ i ∈ Icc 1 h, a (2*n-i) =
      h + ((h:R)-1)*(2^n-2^(h+1)) + ∑ i ∈ Icc 1 h, C n a ((h:R)-1) i
```

- `base_calc` · line 851 · unverified · axioms unavailable

```lean
private lemma base_calc (y e : R) (hy : 2*y = 1) :
    let d
```

- `V_cut` · line 864 · unverified · axioms unavailable

```lean
private lemma V_cut (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
    V d k = -1 - 2^k + ∑ j ∈ Icc 1 h, V d j * B d j k
```

- `System.second` · line 877 · unverified · axioms unavailable

```lean
private lemma System.second (s : System h n a) (hm : 2*(h:R) = 1) :
    let d
```

- `V_eq` · line 921 · unverified · axioms unavailable

```lean
private lemma V_eq (d : R) (k : ℕ) (hk : 1 ≤ k) :
    V d k = -1-2^k + ∑ j ∈ Icc 1 (k-1), V d j * A d j k
```

- `V_step` · line 932 · unverified · axioms unavailable

```lean
private lemma V_step (d : R) (k : ℕ) (hk : 2 ≤ k) :
    V d (k+1) - 2*V d k = 1 + V d k - ∑ j ∈ Icc 1 (k-1), V d j + VI d (k+1)
```

- `V_recur` · line 960 · unverified · axioms unavailable

```lean
private lemma V_recur (d : R) (k : ℕ) (hk : 2 ≤ k) :
    V d (k+2) - 4*V d (k+1) + 4*V d k = VI d (k+2) - VI d (k+1)
```

- `V_initial` · line 968 · unverified · axioms unavailable

```lean
private lemma V_initial (d : R) (hd : 2*d = -1) :
    V d 1 = -3 ∧ 2*V d 2 = -13 ∧ 2*V d 3 = -31
```

- `W_cast` · line 1002 · unverified · axioms unavailable

```lean
private lemma W_cast (k : ℕ) (hk : 1 ≤ k) : (P k : R) = W (-1:R) k
```

- `V_cast` · line 1026 · unverified · axioms unavailable

```lean
private lemma V_cast (d : R) (hd : 2*d = -1) (k : ℕ) (hk : 1 ≤ k) :
    (Q k : R) = 2^k * V d k
```

- `acc_succ` · line 1061 · unverified · axioms unavailable

```lean
private lemma acc_succ (f : ℕ → R) (h : ℕ) :
    accum f (h+1) = 4*accum f h + f (h+1)*2
```

- `A_eval` · line 1072 · unverified · axioms unavailable

```lean
private lemma A_eval (h : ℕ) : (testA h : R) =
    2-2^(2*h+1) + accum (fun k => W (-1:R) k * (1-k)) h
```

- `D_eval` · line 1082 · unverified · axioms unavailable

```lean
private lemma D_eval (y : R) (hy : 2*y=1) (h : ℕ) : (testD h : R) =
    2^h*(11-2^(2*h+1) + accum (fun k => V (y-1) k * (y+1-k)) h)
```

- `exact_first` · line 1095 · unverified · axioms unavailable

```lean
private lemma exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : System h n a) :
    (testA h : ZMod h) = L h n a 0
```

- `exact_second` · line 1100 · unverified · axioms unavailable

```lean
private lemma exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a)
    (hm : 2*(h:ZMod m) = 1) :
    (testD h : ZMod m) = 2^h*(4*(T h n a-2*L h n a 0))
```

- `tests` · line 1106 · unverified · axioms unavailable

```lean
theorem tests {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j)) :
    let F
```

- `cp` · line 1175 · unverified · axioms unavailable

```lean
private lemma cp (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : cached nextP n k = P k
```

- `cq` · line 1188 · unverified · axioms unavailable

```lean
private lemma cq (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : cached nextQ n k = Q k
```

- `ca_correct` · line 1201 · unverified · axioms unavailable

```lean
private lemma ca_correct (h : ℕ) : ca h = testA h
```

- `cd_correct` · line 1206 · unverified · axioms unavailable

```lean
private lemma cd_correct (h : ℕ) : cdv h = testD h
```

- `checked` · line 1211 · unverified · axioms unavailable

```lean
theorem checked {n h : ℕ} (e : clearTo n = true) (lo : 4 ≤ h) (hi : h ≤ n) :
    ¬ ((h:ℤ) ∣ testA h ∧ (2*(h:ℤ)-1) ∣ testD h)
```

- `finite_part` · line 1228 · unverified · axioms unavailable

```lean
theorem finite_part : clearTo 256 = true
```

- `P_odd` · line 1230 · unverified · axioms unavailable

```lean
private lemma P_odd (k : ℕ) : P k % 2 = 1
```

- `P_even` · line 1241 · unverified · axioms unavailable

```lean
private lemma P_even (i : ℕ) (hi : 2 ≤ i) :
    P (2*i) = 4*P (2*i-1) - 4*P (2*i-2) - P i
```

- `P_pair` · line 1246 · unverified · axioms unavailable

```lean
private lemma P_pair (i : ℕ) (hi : 2 ≤ i) :
    (P (2*i)+P i)%8 = 0 ∧ (P (2*i+1)-P i)%8 = 0
```

- `P_prev` · line 1257 · unverified · axioms unavailable

```lean
private lemma P_prev (i : ℕ) (hi : 3 ≤ i) :
    (P (2*i-2)+P (i-1))%8 = 0 ∧ (P (2*i-1)-P (i-1))%8 = 0
```

- `P_four` · line 1263 · unverified · axioms unavailable

```lean
private lemma P_four (i : ℕ) (hi : 3 ≤ i) : (P (4*i) - P i)%32 = 0
```

- `P_strip` · line 1271 · unverified · axioms unavailable

```lean
private lemma P_strip (i r : ℕ) (hi : 3 ≤ i) : (P (i*4^r) - P i)%32 = 0
```

- `A_three` · line 1280 · unverified · axioms unavailable

```lean
private lemma A_three (h : ℕ) (hh : 3 ≤ h) :
    testA h = 64*testA (h-3) - 126 + 2*(1-(h:ℤ))*P h +
      8*(2-(h:ℤ))*P (h-1) + 32*(3-(h:ℤ))*P (h-2)
```

- `strip_four` · line 1290 · unverified · axioms unavailable

```lean
theorem strip_four (i r : ℕ) (hi : 3 ≤ i) (h : ℕ) (he : h = 2*(i*4^r))
    (m : ℤ) (hm : m ∣ 64) (mh : m ∣ (h:ℤ)) (ha : (h:ℤ) ∣ testA h) :
    m ∣ 2-2*P i
```

- `thrice_power` · line 1313 · unverified · axioms unavailable

```lean
theorem thrice_power {h k : ℕ} (he : h = 3 * 2^k) (hl : 256 < h)
    (ha : (h:ℤ) ∣ testA h) : False
```

- `H_even` · line 1342 · unverified · axioms unavailable

```lean
private lemma H_even (i : ℕ) (hi : 1 ≤ i) : H (2*i) = row5 (2*i)-H i
```

- `H_odd` · line 1345 · unverified · axioms unavailable

```lean
private lemma H_odd (i : ℕ) (hi : 1 ≤ i) :
    H (2*i+1) = row5 (2*i+1)-3*H i-H (i-1)
```

- `row_filter` · line 1352 · unverified · axioms unavailable

```lean
private lemma row_filter (i : ℕ) : filter5 row5 i = 0
```

- `H_decimate` · line 1358 · unverified · axioms unavailable

```lean
private lemma H_decimate (i : ℕ) (hi : 1 ≤ i) :
    filter5 H (2*i) = -(H (i+3)-2*H (i+1)+H (i-1)) ∧
    filter5 H (2*i+1) = H (i+3)-2*H (i+1)+H (i-1)
```

- `P5` · line 1376 · unverified · axioms unavailable

```lean
private lemma P5 (j : ℕ) : (P (j+4) : ZMod 5) = extract5 j
```

- `A5` · line 1406 · unverified · axioms unavailable

```lean
private lemma A5 (j : ℕ) : (testA (j+4) : ZMod 5) = read5 (j+4)
```

- `st_step` · line 1426 · unverified · axioms unavailable

```lean
private lemma st_step (n : ℕ) (hn : 4 ≤ n) : st (2*n) = advance (st n)
```

- `st_cycle` · line 1442 · unverified · axioms unavailable

```lean
private lemma st_cycle (r : ℕ) : cycle5 (st (16^(r+1)))
```

- `sixteen_minus_one` · line 1455 · unverified · axioms unavailable

```lean
theorem sixteen_minus_one {h r : ℕ} (he : h+1 = 16^(r+1)) (_hh : 4 ≤ h)
    (ha : (h:ℤ) ∣ testA h) : False
```

- `reduce` · line 1490 · unverified · axioms unavailable

```lean
theorem reduce (remaining : ∀ h, Candidate h →
    (h:ℤ) ∣ testA h → (2*(h:ℤ)-1) ∣ testD h → False) :
  ∀ half : ℕ, 4 ≤ half →
  let order
```

- `OMA.solution` · line 1526 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a030127_R1.H2
```

### [`step.lean`](lean/unverified/step.lean)

**unverified — fails.**

First error

> Tactic `split` failed: Could not split an `if` or `match` expression in the goal
> 
> Hint: Use `set_option trace.split.failure true` to display additional diagnostic information
> 
> case succ
> n : ℕ
> ih : ∀ (k : ℕ), 1 ≤ k → k ≤ n → cached nextP n k = P k
> k : ℕ
> hk : 1 ≤ k
> kn : k ≤ n + 1
> ⊢ (fun i => if i = n + 1 then nextP (cached nextP n) (n + 1) else cached nextP n i) k = P k

- `slide` · line 5 · unverified · axioms unavailable

```lean
private lemma slide {R : Type*} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
    (∑ i ∈ Icc 1 h, f i) - (∑ i ∈ Icc 1 h, g i) =
    (∑ i ∈ Icc 1 h, (f i - g (i-1))) + g 0 - g h
```

- `early` · line 17 · unverified · axioms unavailable

```lean
private lemma early {R : Type*} [CommRing R] {n h : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (a : ℕ → R) (init : ∀ i < n, a i = 1)
    (rec : ∀ k < n, a (n+k) = ∑ i ∈ Icc 1 h, Row n a k i) (k : ℕ) (hk : k ≤ h) :
    a (n+k) = 1 + ((h : R)-1)*2^k
```

- `powSum` · line 59 · unverified · axioms unavailable

```lean
private lemma powSum (l u : ℕ) (hl : l ≤ u) :
    (∑ i ∈ Ico l u, (2:R)^i) = 2^u - 2^l
```

- `linSum` · line 67 · unverified · axioms unavailable

```lean
private lemma linSum (h n j : ℕ) (hn : n = 2*h+1) (hj : j ≤ h) :
    ∑ i ∈ Icc 1 h, ((2:R)^(n-j-i) + if j ≤ i then 2^(i-j) else 0) =
      2^(n-j) - 1 - if j=0 then 1 else 0
```

- `quadSum` · line 86 · unverified · axioms unavailable

```lean
private lemma quadSum (h j : ℕ) (hj : j ≤ h) (v : R) :
    ∑ i ∈ Icc 1 h, (if j ≤ i then v else 0) =
      ((h:R)+1-j-(if j=0 then 1 else 0))*v
```

- `System.factor` · line 112 · unverified · axioms unavailable

```lean
private lemma System.factor (s : System h n a) (j i : ℕ) (hj : j ≤ h) (hi : i ≤ h) :
    a (n-j+i) = A ((h:R)-1) j (j+i)
```

- `expand` · line 120 · unverified · axioms unavailable

```lean
private lemma expand (d c : R) (h n j i : ℕ) (hn : n = 2*h+1) (hj : j ≤ h) (hi : i ≤ h) :
    (1 + d*2^(n-(j+i)) + c) * A d j (j+i) =
    1 + d*(2^(n-j-i) + if j ≤ i then 2^(i-j) else 0) +
    (if j ≤ i then d^2*2^(n-2*j) else 0) + A d j (j+i) * c
```

- `System.zero_above` · line 133 · unverified · axioms unavailable

```lean
private lemma System.zero_above (s : System h n a) (k : ℕ) (hk : h < k) (kn : k ≤ n) :
    C n a ((h:R)-1) k = 0
```

- `translate` · line 140 · unverified · axioms unavailable

```lean
private lemma translate (v : ℕ → R) (h j : ℕ) (z : ∀ k, h < k → k ≤ h+j → v k = 0) :
    (∑ i ∈ Icc 1 h, v (j+i)) = ∑ k ∈ Icc 1 h, if j < k then v k else 0
```

- `System.linear` · line 160 · unverified · axioms unavailable

```lean
private lemma System.linear (s : System h n a) (j : ℕ) (hj : j ≤ h) :
    let d
```

- `System.eqn` · line 188 · unverified · axioms unavailable

```lean
private lemma System.eqn (s : System h n a) (j : ℕ) (hj : j ∈ Icc 1 h) :
    let d
```

- `W_zero` · line 211 · unverified · axioms unavailable

```lean
private lemma W_zero (d : R) : W d 0 = 1
```

- `W_eq` · line 213 · unverified · axioms unavailable

```lean
private lemma W_eq (d : R) (k : ℕ) (hk : 0 < k) :
    W d k = ∑ j ∈ range k, W d j * A d j k
```

- `W_cut` · line 220 · unverified · axioms unavailable

```lean
private lemma W_cut (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
    W d k = A d 0 k + ∑ j ∈ Icc 1 h, W d j * B d j k
```

- `resolve` · line 230 · unverified · axioms unavailable

```lean
private lemma resolve (h : ℕ) (d : R) (c u g w : ℕ → R)
    (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, B d j k * c k)
    (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * B d j k) :
    ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k
```

- `System.first` · line 252 · unverified · axioms unavailable

```lean
private lemma System.first (s : System h n a) :
    let d
```

- `A_step` · line 268 · unverified · axioms unavailable

```lean
private lemma A_step (d : R) (j k : ℕ) :
    A d j (k+1) - 2*A d j k = -1 + if 2*j = k+1 then d else 0
```

- `W_step` · line 283 · unverified · axioms unavailable

```lean
private lemma W_step (d : R) (k : ℕ) (hk : 2 ≤ k) :
    W d (k+1) - 2*W d k = W d k - ∑ j ∈ range k, W d j + impulse d (k+1)
```

- `W_recur` · line 309 · unverified · axioms unavailable

```lean
private lemma W_recur (d : R) (k : ℕ) (hk : 2 ≤ k) :
    W d (k+2) - 4*W d (k+1) + 4*W d k = impulse d (k+2) - impulse d (k+1)
```

- `cast_system` · line 317 · unverified · axioms unavailable

```lean
private lemma cast_system {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j)) (m : ℕ) :
    System h n (fun i => (b i : ZMod m))
```

- `first_mod` · line 331 · unverified · axioms unavailable

```lean
private lemma first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a) (hm : m ∣ h) :
    L h n a 0 = 2 - 2^n + ∑ k ∈ Icc 1 h,
      W (-1 : ZMod m) k * ((1-k : ZMod m)*2^(n-2*k))
```

- `tiny_mod` · line 339 · unverified · axioms unavailable

```lean
private lemma tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a)
    (hm : m ∣ h) (hm' : m ∣ 16) :
    L h n a 0 = 2 + 2*W (-1 : ZMod m) h
```

- `W_initial` · line 362 · unverified · axioms unavailable

```lean
private lemma W_initial {R : Type*} [CommRing R] :
    W (-1:R) 1 = -1 ∧ W (-1:R) 2 = -3 ∧ W (-1:R) 3 = -9
```

- `W_digit` · line 379 · unverified · axioms unavailable

```lean
private lemma W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) :
    2*W (-1:ZMod m) k = 2*(digit k : ZMod m) ∧ 8*W (-1:ZMod m) k = 8
```

- `binary_obstruction` · line 406 · unverified · axioms unavailable

```lean
theorem binary_obstruction {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j))
    (hf : (h:ℤ) ∣ ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j))
    (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) : (m:ℤ) ∣ 2+2*digit h
```

- `leading` · line 420 · unverified · axioms unavailable

```lean
private lemma leading (r k : ℕ) (hl : 2*2^r ≤ k) (hu : k < 3*2^r) :
    digit k = 3 ∨ digit k = -3
```

- `leading_ten` · line 435 · unverified · axioms unavailable

```lean
theorem leading_ten {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j))
    (hm : 16 ∣ h) (r : ℕ) (hl : 2*2^r ≤ h) (hu : h < 3*2^r) :
    ¬ (h:ℤ) ∣ ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j)
```

- `shift_sum` · line 446 · unverified · axioms unavailable

```lean
private lemma shift_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ Icc 2 (m+1), f i) = ∑ i ∈ Icc 1 m, f (i+1)
```

- `System.last` · line 459 · unverified · axioms unavailable

```lean
private lemma System.last (s : System h n a) :
    let d
```

- `System.tail_sum` · line 491 · unverified · axioms unavailable

```lean
private lemma System.tail_sum (s : System h n a) :
    let d
```

- `System.total` · line 531 · unverified · axioms unavailable

```lean
private lemma System.total (s : System h n a) :
    ∑ i ∈ Icc 1 h, a (2*n-i) =
      h + ((h:R)-1)*(2^n-2^(h+1)) + ∑ i ∈ Icc 1 h, C n a ((h:R)-1) i
```

- `base_calc` · line 543 · unverified · axioms unavailable

```lean
private lemma base_calc (y e : R) (hy : 2*y = 1) :
    let d
```

- `V_cut` · line 556 · unverified · axioms unavailable

```lean
private lemma V_cut (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
    V d k = -1 - 2^k + ∑ j ∈ Icc 1 h, V d j * B d j k
```

- `System.second` · line 569 · unverified · axioms unavailable

```lean
private lemma System.second (s : System h n a) (hm : 2*(h:R) = 1) :
    let d
```

- `V_eq` · line 613 · unverified · axioms unavailable

```lean
private lemma V_eq (d : R) (k : ℕ) (hk : 1 ≤ k) :
    V d k = -1-2^k + ∑ j ∈ Icc 1 (k-1), V d j * A d j k
```

- `V_step` · line 624 · unverified · axioms unavailable

```lean
private lemma V_step (d : R) (k : ℕ) (hk : 2 ≤ k) :
    V d (k+1) - 2*V d k = 1 + V d k - ∑ j ∈ Icc 1 (k-1), V d j + VI d (k+1)
```

- `V_recur` · line 652 · unverified · axioms unavailable

```lean
private lemma V_recur (d : R) (k : ℕ) (hk : 2 ≤ k) :
    V d (k+2) - 4*V d (k+1) + 4*V d k = VI d (k+2) - VI d (k+1)
```

- `V_initial` · line 660 · unverified · axioms unavailable

```lean
private lemma V_initial (d : R) (hd : 2*d = -1) :
    V d 1 = -3 ∧ 2*V d 2 = -13 ∧ 2*V d 3 = -31
```

- `W_cast` · line 694 · unverified · axioms unavailable

```lean
private lemma W_cast (k : ℕ) (hk : 1 ≤ k) : (P k : R) = W (-1:R) k
```

- `V_cast` · line 718 · unverified · axioms unavailable

```lean
private lemma V_cast (d : R) (hd : 2*d = -1) (k : ℕ) (hk : 1 ≤ k) :
    (Q k : R) = 2^k * V d k
```

- `acc_succ` · line 753 · unverified · axioms unavailable

```lean
private lemma acc_succ (f : ℕ → R) (h : ℕ) :
    accum f (h+1) = 4*accum f h + f (h+1)*2
```

- `A_eval` · line 764 · unverified · axioms unavailable

```lean
private lemma A_eval (h : ℕ) : (testA h : R) =
    2-2^(2*h+1) + accum (fun k => W (-1:R) k * (1-k)) h
```

- `D_eval` · line 774 · unverified · axioms unavailable

```lean
private lemma D_eval (y : R) (hy : 2*y=1) (h : ℕ) : (testD h : R) =
    2^h*(11-2^(2*h+1) + accum (fun k => V (y-1) k * (y+1-k)) h)
```

- `exact_first` · line 787 · unverified · axioms unavailable

```lean
private lemma exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : System h n a) :
    (testA h : ZMod h) = L h n a 0
```

- `exact_second` · line 792 · unverified · axioms unavailable

```lean
private lemma exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a)
    (hm : 2*(h:ZMod m) = 1) :
    (testD h : ZMod m) = 2^h*(4*(T h n a-2*L h n a 0))
```

- `tests` · line 798 · unverified · axioms unavailable

```lean
theorem tests {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j)) :
    let F
```

- `cp` · line 867 · unverified · axioms unavailable

```lean
private lemma cp (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : cached nextP n k = P k
```

- `cq` · line 880 · unverified · axioms unavailable

```lean
private lemma cq (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : cached nextQ n k = Q k
```

- `ca_correct` · line 893 · unverified · axioms unavailable

```lean
private lemma ca_correct (h : ℕ) : ca h = testA h
```

- `cd_correct` · line 898 · unverified · axioms unavailable

```lean
private lemma cd_correct (h : ℕ) : cdv h = testD h
```

- `checked` · line 903 · unverified · axioms unavailable

```lean
theorem checked {n h : ℕ} (e : clearTo n = true) (lo : 4 ≤ h) (hi : h ≤ n) :
    ¬ ((h:ℤ) ∣ testA h ∧ (2*(h:ℤ)-1) ∣ testD h)
```

- `finite_part` · line 920 · unverified · axioms unavailable

```lean
theorem finite_part : clearTo 256 = true
```

### [`tri.lean`](lean/tri.lean)

**verified.**

- `OddSomos.slide.{u_1}` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.slide.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
  ∑ i ∈ Icc 1 h, f i - ∑ i ∈ Icc 1 h, g i = ∑ i ∈ Icc 1 h, (f i - g (i - 1)) + g 0 - g h
```

- `OddSomos.early.{u_1}` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.early.{u_1} {R : Type u_1} [CommRing R] {n h : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (a : ℕ → R)
  (init : ∀ i < n, a i = 1) (rec : ∀ k < n, a (n + k) = ∑ i ∈ Icc 1 h, Row n a k i) (k : ℕ) (hk : k ≤ h) :
  a (n + k) = 1 + (↑h - 1) * 2 ^ k
```

- `OddSomos.powSum.{u_1}` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.powSum.{u_1} {R : Type u_1} [CommRing R] (l u : ℕ) (hl : l ≤ u) : ∑ i ∈ Ico l u, 2 ^ i = 2 ^ u - 2 ^ l
```

- `OddSomos.linSum.{u_1}` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.linSum.{u_1} {R : Type u_1} [CommRing R] (h n j : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h) :
  ∑ i ∈ Icc 1 h, (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) = 2 ^ (n - j) - 1 - if j = 0 then 1 else 0
```

- `OddSomos.quadSum.{u_1}` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.quadSum.{u_1} {R : Type u_1} [CommRing R] (h j : ℕ) (hj : j ≤ h) (v : R) :
  (∑ i ∈ Icc 1 h, if j ≤ i then v else 0) = (↑h + 1 - ↑j - if j = 0 then 1 else 0) * v
```

- `OddSomos.System.hn.{u_1}` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : System h n a) : n = 2 * h + 1
```

- `OddSomos.System.hh.{u_1}` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.hh.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : System h n a) : 4 ≤ h
```

- `OddSomos.System.init.{u_1}` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.init.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : System h n a) (i : ℕ) :
  i < n → a i = 1
```

- `OddSomos.System.rule.{u_1}` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.rule.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (self : System h n a) (k : ℕ) :
  k < n → a (n + k) = ∑ i ∈ Icc 1 h, Row n a k i
```

- `OddSomos.System.factor.{u_1}` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.factor.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) (j i : ℕ) (hj : j ≤ h)
  (hi : i ≤ h) : a (n - j + i) = A (↑h - 1) j (j + i)
```

- `OddSomos.expand.{u_1}` · line 120 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.expand.{u_1} {R : Type u_1} [CommRing R] (d c : R) (h n j i : ℕ) (hn : n = 2 * h + 1) (hj : j ≤ h)
  (hi : i ≤ h) :
  (1 + d * 2 ^ (n - (j + i)) + c) * A d j (j + i) =
    (1 + d * (2 ^ (n - j - i) + if j ≤ i then 2 ^ (i - j) else 0) + if j ≤ i then d ^ 2 * 2 ^ (n - 2 * j) else 0) +
      A d j (j + i) * c
```

- `OddSomos.System.zero_above.{u_1}` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.zero_above.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) (k : ℕ)
  (hk : h < k) (kn : k ≤ n) : C n a (↑h - 1) k = 0
```

- `OddSomos.translate.{u_1}` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.translate.{u_1} {R : Type u_1} [CommRing R] (v : ℕ → R) (h j : ℕ)
  (z : ∀ (k : ℕ), h < k → k ≤ h + j → v k = 0) : ∑ i ∈ Icc 1 h, v (j + i) = ∑ k ∈ Icc 1 h, if j < k then v k else 0
```

- `OddSomos.System.linear.{u_1}` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.linear.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) (j : ℕ) (hj : j ≤ h) :
  have d := ↑h - 1;
  L h n a j =
    ↑h + d * (2 ^ (n - j) - 1 - if j = 0 then 1 else 0) +
        (↑h + 1 - ↑j - if j = 0 then 1 else 0) * (d ^ 2 * 2 ^ (n - 2 * j)) +
      ∑ k ∈ Icc 1 h, B d j k * C n a d k
```

- `OddSomos.System.eqn.{u_1}` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.eqn.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) (j : ℕ)
  (hj : j ∈ Icc 1 h) :
  have d := ↑h - 1;
  C n a d j = U h n d j + ∑ k ∈ Icc 1 h, B d j k * C n a d k
```

- `OddSomos.W_zero.{u_1}` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_zero.{u_1} {R : Type u_1} [CommRing R] (d : R) : W d 0 = 1
```

- `OddSomos.W_eq.{u_1}` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 0 < k) : W d k = ∑ j ∈ range k, W d j * A d j k
```

- `OddSomos.W_cut.{u_1}` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  W d k = A d 0 k + ∑ j ∈ Icc 1 h, W d j * B d j k
```

- `OddSomos.resolve.{u_1}` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.resolve.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) (d : R) (c u g w : ℕ → R)
  (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, B d j k * c k)
  (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * B d j k) : ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k
```

- `OddSomos.System.first.{u_1}` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.first.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) :
  have d := ↑h - 1;
  L h n a 0 = ↑h + d * (2 ^ n - 2) + ↑h * (d ^ 2 * 2 ^ n) + ∑ k ∈ Icc 1 h, W d k * U h n d k
```

- `OddSomos.A_step.{u_1}` · line 268 · verified · axioms `Quot.sound`, `propext`

```lean
OddSomos.A_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (j k : ℕ) :
  A d j (k + 1) - 2 * A d j k = -1 + if 2 * j = k + 1 then d else 0
```

- `OddSomos.W_step.{u_1}` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  W d (k + 1) - 2 * W d k = W d k - ∑ j ∈ range k, W d j + impulse d (k + 1)
```

- `OddSomos.W_recur.{u_1}` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  W d (k + 2) - 4 * W d (k + 1) + 4 * W d k = impulse d (k + 2) - impulse d (k + 1)
```

- `OddSomos.cast_system` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.cast_system {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (m : ℕ) :
  System h n fun i => ↑(b i)
```

- `OddSomos.first_mod` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a) (hm : m ∣ h) :
  L h n a 0 = 2 - 2 ^ n + ∑ k ∈ Icc 1 h, W (-1) k * ((1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.tiny_mod` · line 339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a) (hm : m ∣ h) (hm' : m ∣ 16) :
  L h n a 0 = 2 + 2 * W (-1) h
```

- `OddSomos.W_initial.{u_1}` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_initial.{u_1} {R : Type u_1} [CommRing R] : W (-1) 1 = -1 ∧ W (-1) 2 = -3 ∧ W (-1) 3 = -9
```

- `OddSomos.W_digit` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) : 2 * W (-1) k = 2 * ↑(digit k) ∧ 8 * W (-1) k = 8
```

- `OddSomos.binary_obstruction` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.binary_obstruction {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j))
  (hf : ↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)) (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) : ↑m ∣ 2 + 2 * digit h
```

- `OddSomos.leading` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading (r k : ℕ) (hl : 2 * 2 ^ r ≤ k) (hu : k < 3 * 2 ^ r) : digit k = 3 ∨ digit k = -3
```

- `OddSomos.leading_ten` · line 435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.leading_ten {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) (hm : 16 ∣ h) (r : ℕ)
  (hl : 2 * 2 ^ r ≤ h) (hu : h < 3 * 2 ^ r) : ¬↑h ∣ ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j)
```

- `OddSomos.shift_sum.{u_1}` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.shift_sum.{u_1} {R : Type u_1} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
  ∑ i ∈ Icc 2 (m + 1), f i = ∑ i ∈ Icc 1 m, f (i + 1)
```

- `OddSomos.System.last.{u_1}` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.last.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) :
  have d := ↑h - 1;
  a (2 * n - h) = 1 + d * 2 ^ (h + 1) + 2 * d ^ 2 ∧ a (2 * n - (h - 1)) = 1 + d * 2 ^ (h + 2) + 18 * d ^ 2
```

- `OddSomos.System.tail_sum.{u_1}` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.tail_sum.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) :
  have d := ↑h - 1;
  T h n a =
    4 * L h n a 0 - 3 * ∑ i ∈ Icc 1 h, a (2 * n - i) - a (2 * n - h) * (1 + 4 * d * 2 ^ h) +
      2 * d ^ 2 * a (2 * n - (h - 1))
```

- `OddSomos.System.total.{u_1}` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.total.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) :
  ∑ i ∈ Icc 1 h, a (2 * n - i) = ↑h + (↑h - 1) * (2 ^ n - 2 ^ (h + 1)) + ∑ i ∈ Icc 1 h, C n a (↑h - 1) i
```

- `OddSomos.base_calc.{u_1}` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.base_calc.{u_1} {R : Type u_1} [CommRing R] (y e : R) (hy : 2 * y = 1) :
  have d := y - 1;
  4 *
      (2 * (y + d * (2 * e ^ 2 - 2) + y * (d ^ 2 * (2 * e ^ 2))) - 3 * (y + d * (2 * e ^ 2 - e * 2)) -
          (1 + d * (e * 2) + 2 * d ^ 2) * (1 + 4 * d * e) +
        2 * d ^ 2 * (1 + d * (e * 2 ^ 2) + 18 * d ^ 2)) =
    11 - 2 * e ^ 2
```

- `OddSomos.V_cut.{u_1}` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cut.{u_1} {R : Type u_1} [CommRing R] (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
  V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 h, V d j * B d j k
```

- `OddSomos.System.second.{u_1}` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.System.second.{u_1} {R : Type u_1} [CommRing R] {h n : ℕ} {a : ℕ → R} (s : System h n a) (hm : 2 * ↑h = 1) :
  have d := ↑h - 1;
  4 * (T h n a - 2 * L h n a 0) = 11 - 2 ^ n + ∑ k ∈ Icc 1 h, V d k * ((↑h + 1 - ↑k) * 2 ^ (n - 2 * k))
```

- `OddSomos.V_eq.{u_1}` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_eq.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 1 ≤ k) :
  V d k = -1 - 2 ^ k + ∑ j ∈ Icc 1 (k - 1), V d j * A d j k
```

- `OddSomos.V_step.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_step.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  V d (k + 1) - 2 * V d k = 1 + V d k - ∑ j ∈ Icc 1 (k - 1), V d j + VI d (k + 1)
```

- `OddSomos.V_recur.{u_1}` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_recur.{u_1} {R : Type u_1} [CommRing R] (d : R) (k : ℕ) (hk : 2 ≤ k) :
  V d (k + 2) - 4 * V d (k + 1) + 4 * V d k = VI d (k + 2) - VI d (k + 1)
```

- `OddSomos.V_initial.{u_1}` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_initial.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) :
  V d 1 = -3 ∧ 2 * V d 2 = -13 ∧ 2 * V d 3 = -31
```

- `OddSomos.W_cast.{u_1}` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.W_cast.{u_1} {R : Type u_1} [CommRing R] (k : ℕ) (hk : 1 ≤ k) : ↑(P k) = W (-1) k
```

- `OddSomos.V_cast.{u_1}` · line 718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.V_cast.{u_1} {R : Type u_1} [CommRing R] (d : R) (hd : 2 * d = -1) (k : ℕ) (hk : 1 ≤ k) :
  ↑(Q k) = 2 ^ k * V d k
```

- `OddSomos.acc_succ.{u_1}` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.acc_succ.{u_1} {R : Type u_1} [CommRing R] (f : ℕ → R) (h : ℕ) :
  accum f (h + 1) = 4 * accum f h + f (h + 1) * 2
```

- `OddSomos.A_eval.{u_1}` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.A_eval.{u_1} {R : Type u_1} [CommRing R] (h : ℕ) :
  ↑(testA h) = 2 - 2 ^ (2 * h + 1) + accum (fun k => W (-1) k * (1 - ↑k)) h
```

- `OddSomos.D_eval.{u_1}` · line 774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.D_eval.{u_1} {R : Type u_1} [CommRing R] (y : R) (hy : 2 * y = 1) (h : ℕ) :
  ↑(testD h) = 2 ^ h * (11 - 2 ^ (2 * h + 1) + accum (fun k => V (y - 1) k * (y + 1 - ↑k)) h)
```

- `OddSomos.exact_first` · line 787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : System h n a) : ↑(testA h) = L h n a 0
```

- `OddSomos.exact_second` · line 792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a) (hm : 2 * ↑h = 1) :
  ↑(testD h) = 2 ^ h * (4 * (T h n a - 2 * L h n a 0))
```

- `OddSomos.tests` · line 798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OddSomos.tests {h n : ℕ} (hn : n = 2 * h + 1) (hh : 4 ≤ h) (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
  (hr : ∀ (i : ℕ), n ≤ i → i < 2 * n → b i = ∑ j ∈ Icc 1 h, b (i - j) * b (i - n + j)) :
  have F := ∑ j ∈ Icc 1 h, b (2 * n - j) * b (n + j);
  have G := ∑ j ∈ Icc 2 h, b (2 * n + 1 - j) * b (n + 1 + j);
  ↑h ∣ F ∧ 2 * ↑h - 1 ∣ G - 2 * F ↔ ↑h ∣ testA h ∧ 2 * ↑h - 1 ∣ testD h
```
