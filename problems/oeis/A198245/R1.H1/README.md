# oeis-a198245.R1.H1

[Left to Solve](https://lefttosolve.com/p/oeis-a198245.R1.H1) · [OEIS A198245](https://oeis.org/A198245)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T11:36:04Z
- Time spent · 29 min
- Outcome · checkpoint → promoted

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 32/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-15T11:36:04Z · checkpoint · round 1 · closeness 32 · new-lemmas 78 · continue 1 · stall 0 · 29m
- 2026-12-15T11:36:20Z · promoted · 29m · closeness 32 · lemmas 78

**Lean files.** [`q.lean`](lean/q.lean), [`queries.lean`](lean/unverified/queries.lean), [`Salvage.lean`](lean/Salvage.lean), [`scout-oeis-a198245.R1.H1.lean`](lean/unverified/scout-oeis-a198245.R1.H1.lean), [`test.lean`](lean/test.lean)

## Lemma index

### [`q.lean`](lean/q.lean)

**verified.**

No named theorems or lemmas found.

### [`queries.lean`](lean/unverified/queries.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.coprime_sub_self_left_iff`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `QuarterEuler.project_eq` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.project_eq {n p : ℕ} (hd : p ∣ n) :
  QuarterEuler.pref p n (n / 4) = (ZMod.castHom hd (ZMod p)) (QuarterEuler.total n)
```

- `QuarterEuler.project` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.project {n p : ℕ} (hd : p ∣ n) (hz : ∑ j ∈ Finset.Icc 1 (n / 4) with j.Coprime n, (↑j)⁻¹ ^ 2 = 0) :
  QuarterEuler.pref p n (n / 4) = 0
```

- `QuarterEuler.term_period` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.term_period {n p : ℕ} (hd : p ∣ n) (i : ℕ) : QuarterEuler.term p n (i + n) = QuarterEuler.term p n i
```

- `QuarterEuler.term_refl` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.term_refl {n p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) {i j : ℕ} (he : i + j = n) :
  QuarterEuler.term p n i = QuarterEuler.term p n j
```

- `QuarterEuler.pref_period` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.pref_period {n p : ℕ} (hd : p ∣ n) (hz : QuarterEuler.pref p n n = 0) (k t : ℕ) :
  QuarterEuler.pref p n (n * k + t) = QuarterEuler.pref p n t
```

- `QuarterEuler.mult_sum` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.mult_sum {n p q : ℕ} [Fact (Nat.Prime p)] (hq : 0 < q) (hc : q.Coprime n) (t : ℕ) :
  ∑ i ∈ Finset.range t with q ∣ i + 1, QuarterEuler.term p n (i + 1) = (↑q)⁻¹ ^ 2 * QuarterEuler.pref p n (t / q)
```

- `QuarterEuler.pref_split` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.pref_split {n p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) {a b : ℕ} (h : a + b + 1 = n) :
  QuarterEuler.pref p n (n - 1) = QuarterEuler.pref p n a + QuarterEuler.pref p n b
```

- `QuarterEuler.small_units` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.small_units {p : ℕ} (hp : 5 ≤ p) : 2 ≠ 0 ∧ 3 ≠ 0
```

- `QuarterEuler.halves` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.halves {n p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) (ho : Odd n) (hp : 5 ≤ p) :
  QuarterEuler.pref p n (n / 2) = 0 ∧ QuarterEuler.pref p n (n - 1) = 0 ∧ QuarterEuler.pref p n n = 0
```

- `QuarterEuler.blocks` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.blocks {n m p : ℕ} (hd : p ∣ n) (hz : QuarterEuler.pref p n n = 0) (ho : Odd m) :
  QuarterEuler.pref p n (n * m / 4) =
    if m % 4 = 1 then QuarterEuler.pref p n (n / 4) else QuarterEuler.pref p n (n * 3 / 4)
```

- `QuarterEuler.scale` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.scale {n q p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) (hp : 5 ≤ p) (ho : Odd n) (hq : Odd q) :
  QuarterEuler.pref p n (n * q / 4) = (if q % 4 = 1 then 1 else -1) * QuarterEuler.pref p n (n / 4)
```

- `QuarterEuler.peel` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.peel {n q p : ℕ} [Fact (Nat.Prime p)] (hq : Nat.Prime q) (t : ℕ) (hc : q.Coprime n) :
  QuarterEuler.pref p n t = (↑q)⁻¹ ^ 2 * QuarterEuler.pref p n (t / q) + QuarterEuler.pref p (n * q) t
```

- `QuarterEuler.peel_repeat` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.peel_repeat {n q p : ℕ} (hd : q ∣ n) (t : ℕ) : QuarterEuler.pref p (n * q) t = QuarterEuler.pref p n t
```

- `QuarterEuler.local_step` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.local_step {n q p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) (hp : 5 ≤ p) (ho : Odd n) (hq : Nat.Prime q)
  (hoq : Odd q) (hz : QuarterEuler.pref p (n * q) (n * q / 4) = 0) :
  QuarterEuler.pref p n (n / 4) = 0 ∨ QuarterEuler.edge p q
```

- `QuarterEuler.reduce_prime` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.reduce_prime {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (m : ℕ) (ho : Odd (p * m))
  (hz : QuarterEuler.pref p (p * m) (p * m / 4) = 0) :
  QuarterEuler.pref p p (p / 4) = 0 ∨ ∃ q, Nat.Prime q ∧ q ∣ p * m ∧ QuarterEuler.edge p q
```

- `QuarterEuler.table_len` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.table_len (k : ℕ) : (OMA.S_oeis_a198245.eulerTable k).length = k + 1
```

- `QuarterEuler.table_entry` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.table_entry {k i : ℕ} (hi : i ≤ k) :
  (OMA.S_oeis_a198245.eulerTable k).getD i 0 = OMA.S_oeis_a198245.eulerE i
```

- `QuarterEuler.euler_rec` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.euler_rec (k : ℕ) :
  OMA.S_oeis_a198245.eulerE (k + 1) =
    -∑ i ∈ Finset.range (k + 1), ↑((2 * (k + 1)).choose (2 * i)) * OMA.S_oeis_a198245.eulerE i
```

- `QuarterEuler.even_part` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.even_part {R : Type} [CommRing R] (f : ℕ → R) (k : ℕ) (h : ∀ j < k, f (2 * j + 1) = 0) :
  ∑ i ∈ Finset.range (2 * k + 1), f i = ∑ j ∈ Finset.range (k + 1), f (2 * j)
```

- `QuarterEuler.binom_even` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.binom_even {R : Type} [CommRing R] (x : R) (k : ℕ) :
  (x + 1) ^ (2 * k) + (x - 1) ^ (2 * k) = 2 * ∑ i ∈ Finset.range (k + 1), ↑((2 * k).choose (2 * i)) * x ^ (2 * i)
```

- `QuarterEuler.moment_zero` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.moment_zero {p : ℕ} (ho : Odd p) : QuarterEuler.moment p 0 = 1
```

- `QuarterEuler.moment_rel` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.moment_rel {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (k : ℕ) (hk : 0 < k) :
  ∑ i ∈ Finset.range (k + 1), ↑((2 * k).choose (2 * i)) * QuarterEuler.moment p i = 0
```

- `QuarterEuler.moment_euler` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.moment_euler {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p) (k : ℕ) :
  QuarterEuler.moment p k = ↑(OMA.S_oeis_a198245.eulerE k)
```

- `QuarterEuler.alt_zero` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.alt_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p) (hz : QuarterEuler.pref p p (p / 4) = 0) :
  ∑ i ∈ Finset.range (p / 2), (-1) ^ (i + 1) * QuarterEuler.term p p (i + 1) = 0
```

- `QuarterEuler.power_term` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.power_term {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p) {i : ℕ} (hi : i < p / 2) :
  (2 * (↑i + 1)) ^ (2 * ((p - 3) / 2)) = 2⁻¹ ^ 2 * QuarterEuler.term p p (i + 1)
```

- `QuarterEuler.sum_halves` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.sum_halves {R : Type} [CommRing R] (f : ℕ → R) {p : ℕ} (ho : Odd p) (hc : f (p / 2) = 0)
  (hr : ∀ i < p / 2, f (p / 2 - 1 - i) = f (p / 2 + (i + 1))) :
  ∑ j ∈ Finset.range p, f j = 2 * ∑ i ∈ Finset.range (p / 2), f (p / 2 + (i + 1))
```

- `QuarterEuler.lehmer_zero` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.lehmer_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p)
  (hz : QuarterEuler.pref p p (p / 4) = 0) : ↑p ∣ OMA.S_oeis_a198245.eulerE ((p - 3) / 2)
```

- `QuarterEuler.exclude` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.exclude {n d p : ℕ} (ho : Odd n) (hz : QuarterEuler.vanishes n) (hd : d ∣ n)
  (hs : ∀ (q : ℕ), Nat.Prime q → q ∣ n → q ∣ d) (hp : p ∣ d) (hper : QuarterEuler.pref p d d = 0)
  (h₁ : QuarterEuler.pref p d (d / 4) ≠ 0) (h₃ : QuarterEuler.pref p d (d * 3 / 4) ≠ 0) : False
```

- `QuarterEuler.extra` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.extra {n d : ℕ} (hd : d ∣ n) (hl : d < n) : ∃ q, Nat.Prime q ∧ q ∣ n ∧ d * q ∣ n
```

- `QuarterEuler.small_case` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.small_case {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : QuarterEuler.vanishes n)
  (hs : ∀ (q : ℕ), Nat.Prime q → q ∣ n → q = 3 ∨ q = 5) : False
```

- `QuarterEuler.odd_small` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.odd_small {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hl : p < 7) : p = 3 ∨ p = 5
```

- `QuarterEuler.edge_large` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_large {p q : ℕ} (hp : Nat.Prime p) (hl : 7 ≤ p) (hq : Nat.Prime q) (ho : Odd q)
  (he : QuarterEuler.edge p q) : 7 ≤ q
```

- `QuarterEuler.supported` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.supported {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : QuarterEuler.vanishes n)
  (hn : ∀ (p : ℕ), Nat.Prime p → 3 ≤ p → p ∣ n → ¬↑p ∣ OMA.S_oeis_a198245.eulerE ((p - 3) / 2)) :
  ∃ s, (∀ p ∈ s, p ∣ n) ∧ QuarterEuler.closed s
```

- `QuarterEuler.obstruction` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.obstruction (hc : ¬OMA.R_oeis_a198245_R1.H1) : ∃ s, QuarterEuler.closed s
```

- `QuarterEuler.regular.odd` · line 540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.regular.odd {p : ℕ} (h : QuarterEuler.regular p) : Odd p
```

- `QuarterEuler.linear_edge` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.linear_edge {p q : ℕ} (hp : QuarterEuler.regular p) (hq : QuarterEuler.regular q)
  (he : QuarterEuler.edge p q) (h : q % 4 = 1) : ∃ b, 2 ≤ b ∧ (q + 1 = b * p ∨ q = b * p + 1)
```

- `QuarterEuler.square_edge` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.square_edge {p q : ℕ} (hp : QuarterEuler.regular p) (hq : QuarterEuler.regular q)
  (he : QuarterEuler.edge p q) (h : q % 4 ≠ 1) : p % 4 = 1 ∧ q % 4 = 3 ∧ ∃ d, Even d ∧ 2 ≤ d ∧ q ^ 2 + 1 = d * p
```

- `QuarterEuler.chain.base` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain.base {x : ℕ} (hx : QuarterEuler.regular x) : QuarterEuler.chain x x
```

- `QuarterEuler.chain.step` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain.step {x p q b : ℕ} (hc : QuarterEuler.chain x p) (hx : QuarterEuler.regular x)
  (hq : QuarterEuler.regular q) (hb : 2 ≤ b) (he : q + 1 = b * p ∨ q = b * p + 1) : QuarterEuler.chain x q
```

- `QuarterEuler.offset.base` · line 628 · verified · axioms `propext`

```lean
QuarterEuler.offset.base (x : ℕ) : QuarterEuler.offset x x
```

- `QuarterEuler.offset.step` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.offset.step {x p q b : ℕ} (hc : QuarterEuler.offset x p) (hp : QuarterEuler.regular p)
  (hq : QuarterEuler.regular q) (hb : 2 ≤ b) (he : q + 1 = b * p ∨ q = b * p + 1) : QuarterEuler.offset x q
```

- `QuarterEuler.next_three` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.next_three {s : Finset ℕ} (hs : QuarterEuler.closed s) {x : ℕ} (hx : x ∈ s) :
  ∃ z ∈ s,
    ∃ y ∈ s,
      QuarterEuler.chain x z ∧ QuarterEuler.offset x z ∧ z % 4 = 1 ∧ y % 4 = 3 ∧ ∃ d, Even d ∧ 2 ≤ d ∧ y ^ 2 + 1 = d * z
```

- `QuarterEuler.chain_loop` · line 673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain_loop {x z d : ℕ} (hx : QuarterEuler.regular x) (hc : QuarterEuler.chain x z) (hd : Even d)
  (hl : 2 ≤ d) (he : x ^ 2 + 1 = d * z) : ∃ k, x + 1 = 2 ^ (k + 1) ∧ ∀ i ≤ k, Nat.Prime (2 ^ i * (x - 1) + 1)
```

- `QuarterEuler.no_chain_short` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.no_chain_short {x k : ℕ} (hx : QuarterEuler.regular x) (hk : k < 10) (he : x + 1 = 2 ^ (k + 1))
  (ht : ∀ i ≤ k, Nat.Prime (2 ^ i * (x - 1) + 1)) : False
```

- `QuarterEuler.chain_factor` · line 706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain_factor {x k i d : ℕ} (he : x + 1 = 2 ^ (k + 1)) (ht : ∀ j ≤ k, Nat.Prime (2 ^ j * (x - 1) + 1))
  (hi : i ≤ k) (hd : 1 < d) (hsmall : d < x) (hf : d ∣ 2 ^ i * (x - 1) + 1) : False
```

- `QuarterEuler.no_chain_five` · line 715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.no_chain_five {x s : ℕ} (hs : 2 ≤ s) (he : x + 1 = 2 ^ (5 * s + 1))
  (ht : ∀ i ≤ 5 * s, Nat.Prime (2 ^ i * (x - 1) + 1)) : False
```

- `QuarterEuler.no_loop` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.no_loop {x z d : ℕ} (hx : QuarterEuler.regular x) (hc : QuarterEuler.chain x z) (hd : Even d) (hl : 2 ≤ d)
  (he : x ^ 2 + 1 = d * z) : False
```

- `QuarterEuler.many_three` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.many_three (hc : ¬OMA.R_oeis_a198245_R1.H1) :
  ∃ s,
    QuarterEuler.closed s ∧
      {p ∈ s | p % 4 = 3}.Nonempty ∧
        ∀ x ∈ s, x % 4 = 3 → ∃ y ∈ s, y % 4 = 3 ∧ y ≠ x ∧ ∃ z ∈ s, QuarterEuler.chain x z ∧ z % 4 = 1 ∧ z ∣ y ^ 2 + 1
```

- `QuarterEuler.prod_divides` · line 786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.prod_divides {s : Finset ℕ} {m : ℕ} (h : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ m) : ∏ p ∈ s, p ∣ m
```

- `QuarterEuler.edge_ne` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_ne {p q : ℕ} (hp : Nat.Prime p) (he : QuarterEuler.edge p q) : p ≠ q
```

- `QuarterEuler.edge_vanish` · line 804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_vanish {s : Finset ℕ} (hs : QuarterEuler.closed s) {p : ℕ} (hp : p ∈ s) :
  QuarterEuler.pref p (∏ i ∈ s, i) ((∏ i ∈ s, i) / 4) = 0
```

- `QuarterEuler.converse` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.converse {s : Finset ℕ} (hs : QuarterEuler.closed s) : ¬OMA.R_oeis_a198245_R1.H1
```

- `QuarterEuler.characterization` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.characterization : OMA.R_oeis_a198245_R1.H1 ↔ ∀ (s : Finset ℕ), ¬QuarterEuler.closed s
```

- `QuarterEuler.minimal_core` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.minimal_core {t : Finset ℕ} (ht : QuarterEuler.closed t) :
  ∃ s ⊆ t, QuarterEuler.core s ∧ ∀ u ⊆ s, QuarterEuler.closed u → s ⊆ u
```

- `QuarterEuler.extract_core` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.extract_core {t : Finset ℕ} (ht : QuarterEuler.closed t) : ∃ s ⊆ t, QuarterEuler.core s
```

- `QuarterEuler.core_exists` · line 894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.core_exists (hc : ¬OMA.R_oeis_a198245_R1.H1) : ∃ s, QuarterEuler.core s
```

- `QuarterEuler.edge_factor` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_factor {p q : ℕ} (hq : QuarterEuler.regular q) (he : QuarterEuler.edge p q) :
  p ∣ QuarterEuler.factor q
```

- `QuarterEuler.seed` · line 914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.seed {s : Finset ℕ} (hs : QuarterEuler.core s) : QuarterEuler.avoids s 30
```

- `QuarterEuler.extend` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.extend {s : Finset ℕ} (hs : QuarterEuler.core s) {B q k : ℕ} (ha : QuarterEuler.avoids s B)
  (hq : Nat.Prime q) (hf : QuarterEuler.factor q ∣ B ^ k) : QuarterEuler.avoids s (B * q)
```

- `QuarterEuler.trial_prime` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.trial_prime {q : ℕ}
  (h : 2 ≤ q ∧ q < (QuarterEuler.trialBound q + 1) ^ 2 ∧ q.gcd (QuarterEuler.trialBound q).factorial = 1) : Nat.Prime q
```

- `QuarterEuler.certify_sound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.certify_sound {s : Finset ℕ} (hs : QuarterEuler.core s) (qs : List ℕ) {B : ℕ}
  (ha : QuarterEuler.avoids s B) (hn : QuarterEuler.certify B qs ≠ 0) :
  QuarterEuler.avoids s (QuarterEuler.certify B qs)
```

- `QuarterEuler.batch_ok` · line 984 · verified · axioms `propext`

```lean
QuarterEuler.batch_ok :
  QuarterEuler.certify 30 QuarterEuler.batch ≠ 0 ∧
    Nat.factorial 1000 ∣ QuarterEuler.certify 30 QuarterEuler.batch ^ 1000
```

- `QuarterEuler.lower` · line 987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.lower {s : Finset ℕ} (hs : QuarterEuler.core s) {p : ℕ} (hp : p ∈ s) : 1000 < p
```

- `QuarterEuler.narrow_estimate` · line 993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.narrow_estimate {x y D E T : ℕ} (ho : Odd x) (hd : Even D) (hl : (T + 2) ^ 3 < x) (h₁ : x < y + T)
  (h₂ : y < x + T) (he : y ^ 2 + 1 + D = D * x + E) (hu : y ^ 2 + 1 ≤ D * x + D) :
  D + x = 2 * y + 1 ∧ E ≤ (T + 1) ^ 2 + 1 ∧ T * ((T + 1) ^ 2 + 1) < D
```

- `QuarterEuler.close_step` · line 1018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.close_step {x y z d m : ℕ} (ho : Odd x) (hc : QuarterEuler.offset x z) (he : y ^ 2 + 1 = d * z)
  (hd : Even d) (hl : (2 ^ m + 2) ^ 3 < x) (h₁ : x < y + 2 ^ m) (h₂ : y < x + 2 ^ m) :
  ∃ D, 2 ^ m ∣ D ∧ D + (x + 1) = 2 * (y + 1)
```

- `QuarterEuler.has_jump` · line 1038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.has_jump {s : Finset ℕ} (hs : QuarterEuler.closed s) {x : ℕ} (hx : x ∈ s) : ∃ y, QuarterEuler.jump s x y
```

- `QuarterEuler.far_jump` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.far_jump {s : Finset ℕ} (hs : QuarterEuler.closed s) (m : ℕ)
  (hl : ∀ x ∈ s, x % 4 = 3 → (2 ^ m + 2) ^ 3 < x) :
  ∃ x ∈ s, x % 4 = 3 ∧ ∃ y, QuarterEuler.jump s x y ∧ (y + 2 ^ m ≤ x ∨ x + 2 ^ m ≤ y)
```

- `QuarterEuler.only_large` · line 1074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.only_large {m z r x : ℕ} (hz : Nat.Prime z) (hr : Nat.Prime r) (hx : x < z) (hy : x < r) (hm : 0 < m)
  (hb : m ≤ x ^ 2 + 1) (hd : z ∣ m) (hd' : r ∣ m) (hl : 1 ≤ x) : r = z
```

- `QuarterEuler.least_core` · line 1082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.least_core {s : Finset ℕ} (hs : QuarterEuler.core s) {x : ℕ} (hx : x ∈ s) (hm : ∀ p ∈ s, x ≤ p) :
  x % 4 = 3 ∧
    ∃ z ∈ s,
      QuarterEuler.edge z x ∧
        z % 4 = 1 ∧
          2 * x + 1 ≤ z ∧
            (∀ p ∈ s, QuarterEuler.edge p x → p = z) ∧
              (∀ r ∈ s, QuarterEuler.edge r z → x < r) ∧ ∃ d, 2 ≤ d ∧ 2 * d < x ∧ d % 8 = 2 ∧ x ^ 2 + 1 = d * z
```

- `QuarterEuler.square_cofactor` · line 1130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.square_cofactor {x z r d a : ℕ} (hx : QuarterEuler.regular x) (hr : QuarterEuler.regular r) (hxr : x < r)
  (hd : d % 8 = 2) (hsmall : 2 * d < x) (he : x ^ 2 + 1 = d * z) (ha : d = a ^ 2 + 1) : ¬r ∣ z - 1
```

- `QuarterEuler.unique_branch` · line 1157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.unique_branch {s : Finset ℕ} (hs : QuarterEuler.core s) {x z d a : ℕ} (hx : x ∈ s) (hz : z ∈ s)
  (hz' : z % 4 = 1) (hr : ∀ r ∈ s, QuarterEuler.edge r z → x < r) (hd : 2 ≤ d) (hl : 2 * d < x) (hmod : d % 8 = 2)
  (he : x ^ 2 + 1 = d * z) (ha : d = a ^ 2 + 1) :
  ∃ r ∈ s, r ∣ z + 1 ∧ r ∣ x ^ 2 + 1 + d ∧ ∀ u ∈ s, QuarterEuler.edge u z → u = r
```

- `QuarterEuler.four_primes` · line 1181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.four_primes {s : Finset ℕ} (hs : QuarterEuler.core s) :
  ∃ x ∈ s,
    ∃ y ∈ s,
      ∃ z ∈ s, ∃ w ∈ s, x % 4 = 3 ∧ y % 4 = 3 ∧ z % 4 = 1 ∧ w % 4 = 1 ∧ x < y ∧ z ≠ w ∧ 2 * x + 1 ≤ z ∧ 2 * x ≤ w + 1
```

- `QuarterEuler.core_bound` · line 1203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.core_bound {n : ℕ} {s : Finset ℕ} (hs : QuarterEuler.core s) (hn : 0 < n) (hd : ∀ p ∈ s, p ∣ n) :
  4000000000000 < n
```

- `QuarterEuler.bounded` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.bounded {n : ℕ} (hl : 45 < n) (hu : n ≤ 4000000000000) (ho : Odd n) (hz : QuarterEuler.vanishes n) :
  ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ n ∧ ↑p ∣ OMA.S_oeis_a198245.eulerE ((p - 3) / 2)
```

- `QuarterEuler.Route.cover` · line 1232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.Route.cover {x z : ℕ} (h : QuarterEuler.Route x z) :
  ∃ s, x ∈ s ∧ z ∈ s ∧ ∀ p ∈ s, QuarterEuler.regular p ∧ (p = z ∨ ∃ q ∈ s, QuarterEuler.edge p q)
```

- `QuarterEuler.first_return` · line 1254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.first_return :
  ¬OMA.R_oeis_a198245_R1.H1 ↔
    ∃ x z d,
      1000 < x ∧
        x % 4 = 3 ∧
          2 * x + 1 ≤ z ∧ z % 4 = 1 ∧ 2 ≤ d ∧ 2 * d < x ∧ d % 8 = 2 ∧ x ^ 2 + 1 = d * z ∧ QuarterEuler.Route x z
```

- `QuarterEuler.Route.last_three` · line 1294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.Route.last_three {x z : ℕ} (h : QuarterEuler.Route x z) (h3 : x % 4 = 3) :
  QuarterEuler.regular z ∧
    ∃ y,
      x ≤ y ∧
        y % 4 = 3 ∧
          QuarterEuler.regular y ∧
            QuarterEuler.Route x y ∧ QuarterEuler.chain y z ∧ QuarterEuler.offset y z ∧ (y = z ∨ 2 * y ≤ z + 1)
```

- `QuarterEuler.last_segment` · line 1311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.last_segment {x z d : ℕ} (h : QuarterEuler.Route x z) (h3 : x % 4 = 3) (hz : z % 4 = 1) (hd : 2 ≤ d)
  (hm : d % 8 = 2) (he : x ^ 2 + 1 = d * z) :
  ∃ y,
    x < y ∧
      y % 4 = 3 ∧
        QuarterEuler.regular y ∧
          QuarterEuler.Route x y ∧
            QuarterEuler.chain y z ∧ QuarterEuler.offset y z ∧ 2 * y ≤ z + 1 ∧ d * (2 * y) ≤ x ^ 2 + 1 + d
```

### [`scout-oeis-a198245.R1.H1.lean`](lean/unverified/scout-oeis-a198245.R1.H1.lean)

**unverified — fails.**

First error

> unsolved goals
> h : ¬R_oeis_a198245_R1.H1
> x z d : ℕ
> hx : 1000 < x
> h3 : x % 4 = 3
> hz : 2 * x + 1 ≤ z
> h1 : z % 4 = 1
> hd : 2 ≤ d
> hs : 2 * d < x
> hm : d % 8 = 2
> he : x ^ 2 + 1 = d * z
> hr : QuarterEuler.Route x z
> y : ℕ
> hxy : x < y
> hy3 : y % 4 = 3
> hy : QuarterEuler.regular y
> hpath : QuarterEuler.Route x y
> hchain : QuarterEuler.chain y z
> hoff : QuarterEuler.offset y z
> hb : 2 * y ≤ z + 1
> hbound : d * (2 * y) ≤ x ^ 2 + 1 + d
> ⊢ False

- `project_eq` · line 15 · unverified · axioms unavailable

```lean
theorem project_eq {n p : ℕ} (hd : p ∣ n) :
    pref p n (n/4) = ZMod.castHom hd (ZMod p) (total n)
```

- `project` · line 34 · unverified · axioms unavailable

```lean
theorem project {n p : ℕ} (hd : p ∣ n)
    (hz : (∑ j ∈ (Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0) : pref p n (n / 4) = 0
```

- `term_period` · line 39 · unverified · axioms unavailable

```lean
theorem term_period {n p : ℕ} (hd : p ∣ n) (i : ℕ) :
    term p n (i + n) = term p n i
```

- `term_refl` · line 43 · unverified · axioms unavailable

```lean
theorem term_refl {n p : ℕ} [Fact p.Prime] (hd : p ∣ n) {i j : ℕ} (he : i + j = n) :
    term p n i = term p n j
```

- `pref_period` · line 52 · unverified · axioms unavailable

```lean
theorem pref_period {n p : ℕ} (hd : p ∣ n) (hz : pref p n n = 0) (k t : ℕ) :
    pref p n (n * k + t) = pref p n t
```

- `mult_sum` · line 63 · unverified · axioms unavailable

```lean
theorem mult_sum {n p q : ℕ} [Fact p.Prime] (hq : 0 < q) (hc : q.Coprime n)
    (t : ℕ) :
    (∑ i ∈ (range t).filter (fun i => q ∣ i+1), term p n (i+1)) =
      (q : ZMod p)⁻¹ ^ 2 * pref p n (t/q)
```

- `pref_split` · line 97 · unverified · axioms unavailable

```lean
theorem pref_split {n p : ℕ} [Fact p.Prime] (hd : p ∣ n) {a b : ℕ}
    (h : a+b+1=n) : pref p n (n-1) = pref p n a + pref p n b
```

- `small_units` · line 107 · unverified · axioms unavailable

```lean
theorem small_units {p : ℕ} (hp : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0
```

- `halves` · line 117 · unverified · axioms unavailable

```lean
theorem halves {n p : ℕ} [Fact p.Prime] (hd : p ∣ n) (ho : Odd n) (hp : 5 ≤ p) :
    pref p n (n/2) = 0 ∧ pref p n (n-1) = 0 ∧ pref p n n = 0
```

- `blocks` · line 147 · unverified · axioms unavailable

```lean
theorem blocks {n m p : ℕ} (hd : p ∣ n) (hz : pref p n n = 0) (ho : Odd m) :
    pref p n (n*m/4) =
      if m%4 = 1 then pref p n (n/4) else pref p n (n*3/4)
```

- `scale` · line 158 · unverified · axioms unavailable

```lean
theorem scale {n q p : ℕ} [Fact p.Prime] (hd : p ∣ n) (hp : 5 ≤ p)
    (ho : Odd n) (hq : Odd q) :
    pref p n (n*q/4) =
      (if q%4=1 then (1 : ZMod p) else -1) * pref p n (n/4)
```

- `peel` · line 171 · unverified · axioms unavailable

```lean
theorem peel {n q p : ℕ} [Fact p.Prime] (hq : q.Prime)
    (t : ℕ) (hc : q.Coprime n) :
    pref p n t = (q : ZMod p)⁻¹ ^ 2 * pref p n (t/q) + pref p (n*q) t
```

- `peel_repeat` · line 183 · unverified · axioms unavailable

```lean
theorem peel_repeat {n q p : ℕ} (hd : q ∣ n) (t : ℕ) :
    pref p (n*q) t = pref p n t
```

- `local_step` · line 193 · unverified · axioms unavailable

```lean
theorem local_step {n q p : ℕ} [Fact p.Prime] (hd : p ∣ n) (hp : 5 ≤ p)
    (ho : Odd n) (hq : q.Prime) (hoq : Odd q)
    (hz : pref p (n*q) (n*q/4) = 0) : pref p n (n/4) = 0 ∨ edge p q
```

- `reduce_prime` · line 216 · unverified · axioms unavailable

```lean
theorem reduce_prime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (m : ℕ)
    (ho : Odd (p*m)) (hz : pref p (p*m) (p*m/4) = 0) :
    pref p p (p/4) = 0 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ p*m ∧ edge p q
```

- `table_len` · line 234 · unverified · axioms unavailable

```lean
theorem table_len (k : ℕ) : (eulerTable k).length = k+1
```

- `table_entry` · line 237 · unverified · axioms unavailable

```lean
theorem table_entry {k i : ℕ} (hi : i ≤ k) : (eulerTable k).getD i 0 = eulerE i
```

- `euler_rec` · line 243 · unverified · axioms unavailable

```lean
theorem euler_rec (k : ℕ) : eulerE (k+1) =
    -(∑ i ∈ range (k+1), (Nat.choose (2*(k+1)) (2*i) : ℤ) * eulerE i)
```

- `even_part` · line 252 · unverified · axioms unavailable

```lean
theorem even_part {R : Type} [CommRing R] (f : ℕ → R) (k : ℕ)
    (h : ∀ j, j < k → f (2*j+1) = 0) :
    ∑ i ∈ range (2*k+1), f i = ∑ j ∈ range (k+1), f (2*j)
```

- `binom_even` · line 262 · unverified · axioms unavailable

```lean
theorem binom_even {R : Type} [CommRing R] (x : R) (k : ℕ) :
    (x + 1)^(2*k) + (x - 1)^(2*k) =
      2 * ∑ i ∈ range (k+1), (Nat.choose (2*k) (2*i) : R) * x^(2*i)
```

- `moment_zero` · line 278 · unverified · axioms unavailable

```lean
theorem moment_zero {p : ℕ} (ho : Odd p) : moment p 0 = 1
```

- `moment_rel` · line 291 · unverified · axioms unavailable

```lean
theorem moment_rel {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range (k+1), (Nat.choose (2*k) (2*i) : ZMod p) * moment p i) = 0
```

- `moment_euler` · line 312 · unverified · axioms unavailable

```lean
theorem moment_euler {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p) (k : ℕ) :
    moment p k = (eulerE k : ZMod p)
```

- `alt_zero` · line 327 · unverified · axioms unavailable

```lean
theorem alt_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p)
    (hz : pref p p (p/4) = 0) :
    (∑ i ∈ range (p/2), (-1 : ZMod p)^(i+1) * term p p (i+1)) = 0
```

- `power_term` · line 344 · unverified · axioms unavailable

```lean
theorem power_term {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p)
    {i : ℕ} (hi : i < p/2) :
    ((2 : ZMod p) * (i+1))^(2*((p-3)/2)) =
      (2 : ZMod p)⁻¹ ^ 2 * term p p (i+1)
```

- `sum_halves` · line 362 · unverified · axioms unavailable

```lean
theorem sum_halves {R : Type} [CommRing R] (f : ℕ → R) {p : ℕ} (ho : Odd p)
    (hc : f (p/2) = 0) (hr : ∀ i, i < p/2 → f (p/2-1-i) = f (p/2+(i+1))) :
    ∑ j ∈ range p, f j = 2 * ∑ i ∈ range (p/2), f (p/2+(i+1))
```

- `lehmer_zero` · line 371 · unverified · axioms unavailable

```lean
theorem lehmer_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ho : Odd p)
    (hz : pref p p (p/4) = 0) : (p : ℤ) ∣ eulerE ((p-3)/2)
```

- `exclude` · line 404 · unverified · axioms unavailable

```lean
theorem exclude {n d p : ℕ} (ho : Odd n) (hz : vanishes n)
    (hd : d ∣ n) (hs : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ d)
    (hp : p ∣ d) (hper : pref p d d = 0)
    (h₁ : pref p d (d/4) ≠ 0) (h₃ : pref p d (d*3/4) ≠ 0) : False
```

- `extra` · line 420 · unverified · axioms unavailable

```lean
theorem extra {n d : ℕ} (hd : d ∣ n) (hl : d < n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ d*q ∣ n
```

- `small_case` · line 429 · unverified · axioms unavailable

```lean
theorem small_case {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : vanishes n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q = 3 ∨ q = 5) : False
```

- `odd_small` · line 471 · unverified · axioms unavailable

```lean
theorem odd_small {p : ℕ} (hp : p.Prime) (ho : Odd p) (hl : p < 7) :
    p = 3 ∨ p = 5
```

- `edge_large` · line 477 · unverified · axioms unavailable

```lean
theorem edge_large {p q : ℕ} (hp : p.Prime) (hl : 7 ≤ p) (hq : q.Prime)
    (ho : Odd q) (he : edge p q) : 7 ≤ q
```

- `supported` · line 505 · unverified · axioms unavailable

```lean
theorem supported {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : vanishes n)
    (hn : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ n → ¬ (p : ℤ) ∣ eulerE ((p-3)/2)) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p ∣ n) ∧ closed s
```

- `obstruction` · line 532 · unverified · axioms unavailable

```lean
theorem obstruction (hc : ¬ OMA.R_oeis_a198245_R1.H1) :
    ∃ s : Finset ℕ, closed s
```

- `regular.odd` · line 540 · unverified · axioms unavailable

```lean
theorem regular.odd {p : ℕ} (h : regular p) : Odd p
```

- `linear_edge` · line 543 · unverified · axioms unavailable

```lean
theorem linear_edge {p q : ℕ} (hp : regular p) (hq : regular q) (he : edge p q)
    (h : q%4 = 1) : ∃ b : ℕ, 2 ≤ b ∧ (q+1=b*p ∨ q=b*p+1)
```

- `square_edge` · line 562 · unverified · axioms unavailable

```lean
theorem square_edge {p q : ℕ} (hp : regular p) (hq : regular q) (he : edge p q)
    (h : q%4 ≠ 1) : p%4 = 1 ∧ q%4 = 3 ∧ ∃ d : ℕ, Even d ∧ 2 ≤ d ∧ q^2+1=d*p
```

- `chain.base` · line 591 · unverified · axioms unavailable

```lean
theorem chain.base {x : ℕ} (hx : regular x) : chain x x
```

- `chain.step` · line 598 · unverified · axioms unavailable

```lean
theorem chain.step {x p q b : ℕ} (hc : chain x p) (hx : regular x)
    (hq : regular q) (hb : 2 ≤ b) (he : q+1=b*p ∨ q=b*p+1) : chain x q
```

- `offset.base` · line 628 · unverified · axioms unavailable

```lean
theorem offset.base (x : ℕ) : offset x x
```

- `offset.step` · line 631 · unverified · axioms unavailable

```lean
theorem offset.step {x p q b : ℕ} (hc : offset x p) (hp : regular p) (hq : regular q)
    (hb : 2 ≤ b) (he : q+1=b*p ∨ q=b*p+1) : offset x q
```

- `next_three` · line 654 · unverified · axioms unavailable

```lean
theorem next_three {s : Finset ℕ} (hs : closed s) {x : ℕ} (hx : x ∈ s) :
    ∃ z ∈ s, ∃ y ∈ s, chain x z ∧ offset x z ∧ z%4=1 ∧ y%4=3 ∧
      ∃ d : ℕ, Even d ∧ 2 ≤ d ∧ y^2+1=d*z
```

- `chain_loop` · line 673 · unverified · axioms unavailable

```lean
theorem chain_loop {x z d : ℕ} (hx : regular x) (hc : chain x z)
    (hd : Even d) (hl : 2 ≤ d) (he : x^2+1=d*z) :
    ∃ k : ℕ, x+1=2^(k+1) ∧ ∀ i ≤ k, Nat.Prime (2^i*(x-1)+1)
```

- `no_chain_short` · line 695 · unverified · axioms unavailable

```lean
theorem no_chain_short {x k : ℕ} (hx : regular x) (hk : k < 10)
    (he : x+1=2^(k+1)) (ht : ∀ i ≤ k, Nat.Prime (2^i*(x-1)+1)) : False
```

- `chain_factor` · line 706 · unverified · axioms unavailable

```lean
theorem chain_factor {x k i d : ℕ} (he : x+1=2^(k+1))
    (ht : ∀ j ≤ k, Nat.Prime (2^j*(x-1)+1)) (hi : i ≤ k)
    (hd : 1 < d) (hsmall : d < x) (hf : d ∣ 2^i*(x-1)+1) : False
```

- `no_chain_five` · line 715 · unverified · axioms unavailable

```lean
theorem no_chain_five {x s : ℕ} (hs : 2 ≤ s) (he : x+1=2^(5*s+1))
    (ht : ∀ i ≤ 5*s, Nat.Prime (2^i*(x-1)+1)) : False
```

- `no_loop` · line 737 · unverified · axioms unavailable

```lean
theorem no_loop {x z d : ℕ} (hx : regular x) (hc : chain x z)
    (hd : Even d) (hl : 2 ≤ d) (he : x^2+1=d*z) : False
```

- `many_three` · line 771 · unverified · axioms unavailable

```lean
theorem many_three (hc : ¬ OMA.R_oeis_a198245_R1.H1) :
    ∃ s : Finset ℕ, closed s ∧ (s.filter (fun p => p%4=3)).Nonempty ∧
      ∀ x ∈ s, x%4=3 → ∃ y ∈ s, y%4=3 ∧ y ≠ x ∧
        ∃ z ∈ s, chain x z ∧ z%4=1 ∧ z ∣ y^2+1
```

- `prod_divides` · line 786 · unverified · axioms unavailable

```lean
theorem prod_divides {s : Finset ℕ} {m : ℕ} (h : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m
```

- `edge_ne` · line 797 · unverified · axioms unavailable

```lean
theorem edge_ne {p q : ℕ} (hp : p.Prime) (he : edge p q) : p ≠ q
```

- `edge_vanish` · line 804 · unverified · axioms unavailable

```lean
theorem edge_vanish {s : Finset ℕ} (hs : closed s) {p : ℕ} (hp : p ∈ s) :
    pref p (∏ i ∈ s, i) ((∏ i ∈ s, i)/4) = 0
```

- `converse` · line 823 · unverified · axioms unavailable

```lean
theorem converse {s : Finset ℕ} (hs : closed s) : ¬ OMA.R_oeis_a198245_R1.H1
```

- `characterization` · line 855 · unverified · axioms unavailable

```lean
theorem characterization :
    OMA.R_oeis_a198245_R1.H1 ↔ ∀ s : Finset ℕ, ¬ closed s
```

- `minimal_core` · line 865 · unverified · axioms unavailable

```lean
theorem minimal_core {t : Finset ℕ} (ht : closed t) :
    ∃ s : Finset ℕ, s ⊆ t ∧ core s ∧ ∀ u ⊆ s, closed u → s ⊆ u
```

- `extract_core` · line 889 · unverified · axioms unavailable

```lean
theorem extract_core {t : Finset ℕ} (ht : closed t) :
    ∃ s : Finset ℕ, s ⊆ t ∧ core s
```

- `core_exists` · line 894 · unverified · axioms unavailable

```lean
theorem core_exists (hc : ¬ OMA.R_oeis_a198245_R1.H1) :
    ∃ s : Finset ℕ, core s
```

- `edge_factor` · line 903 · unverified · axioms unavailable

```lean
theorem edge_factor {p q : ℕ} (hq : regular q) (he : edge p q) : p ∣ factor q
```

- `seed` · line 914 · unverified · axioms unavailable

```lean
theorem seed {s : Finset ℕ} (hs : core s) : avoids s 30
```

- `extend` · line 922 · unverified · axioms unavailable

```lean
theorem extend {s : Finset ℕ} (hs : core s) {B q k : ℕ} (ha : avoids s B)
    (hq : q.Prime) (hf : factor q ∣ B^k) : avoids s (B*q)
```

- `trial_prime` · line 935 · unverified · axioms unavailable

```lean
theorem trial_prime {q : ℕ} (h : 2 ≤ q ∧ q < (trialBound q + 1)^2 ∧
    q.gcd (trialBound q).factorial = 1) : q.Prime
```

- `certify_sound` · line 950 · unverified · axioms unavailable

```lean
theorem certify_sound {s : Finset ℕ} (hs : core s) (qs : List ℕ) {B : ℕ}
    (ha : avoids s B) (hn : certify B qs ≠ 0) : avoids s (certify B qs)
```

- `batch_ok` · line 984 · unverified · axioms unavailable

```lean
theorem batch_ok : certify 30 batch ≠ 0 ∧ Nat.factorial 1000 ∣ (certify 30 batch)^1000
```

- `lower` · line 987 · unverified · axioms unavailable

```lean
theorem lower {s : Finset ℕ} (hs : core s) {p : ℕ} (hp : p ∈ s) : 1000 < p
```

- `narrow_estimate` · line 993 · unverified · axioms unavailable

```lean
theorem narrow_estimate {x y D E T : ℕ}
    (ho : Odd x) (hd : Even D) (hl : (T+2)^3 < x)
    (h₁ : x < y+T) (h₂ : y < x+T)
    (he : y^2+1+D=D*x+E) (hu : y^2+1 ≤ D*x+D) :
    D+x=2*y+1 ∧ E ≤ (T+1)^2+1 ∧ T*((T+1)^2+1) < D
```

- `close_step` · line 1018 · unverified · axioms unavailable

```lean
theorem close_step {x y z d m : ℕ} (ho : Odd x) (hc : offset x z)
    (he : y^2+1=d*z) (hd : Even d)
    (hl : (2^m+2)^3 < x) (h₁ : x < y+2^m) (h₂ : y < x+2^m) :
    ∃ D : ℕ, 2^m ∣ D ∧ D+(x+1)=2*(y+1)
```

- `has_jump` · line 1038 · unverified · axioms unavailable

```lean
theorem has_jump {s : Finset ℕ} (hs : closed s) {x : ℕ} (hx : x ∈ s) :
    ∃ y, jump s x y
```

- `far_jump` · line 1045 · unverified · axioms unavailable

```lean
theorem far_jump {s : Finset ℕ} (hs : closed s) (m : ℕ)
    (hl : ∀ x ∈ s, x%4=3 → (2^m+2)^3 < x) :
    ∃ x ∈ s, x%4=3 ∧ ∃ y, jump s x y ∧ (y+2^m ≤ x ∨ x+2^m ≤ y)
```

- `only_large` · line 1074 · unverified · axioms unavailable

```lean
theorem only_large {m z r x : ℕ} (hz : z.Prime) (hr : r.Prime)
    (hx : x < z) (hy : x < r) (hm : 0 < m) (hb : m ≤ x^2+1)
    (hd : z ∣ m) (hd' : r ∣ m) (hl : 1 ≤ x) : r = z
```

- `least_core` · line 1082 · unverified · axioms unavailable

```lean
theorem least_core {s : Finset ℕ} (hs : core s) {x : ℕ} (hx : x ∈ s)
    (hm : ∀ p ∈ s, x ≤ p) :
    x%4=3 ∧ ∃ z ∈ s, edge z x ∧ z%4=1 ∧ 2*x+1 ≤ z ∧
      (∀ p ∈ s, edge p x → p=z) ∧
      (∀ r ∈ s, edge r z → x < r) ∧
      ∃ d : ℕ, 2 ≤ d ∧ 2*d < x ∧ d%8=2 ∧ x^2+1=d*z
```

- `square_cofactor` · line 1130 · unverified · axioms unavailable

```lean
theorem square_cofactor {x z r d a : ℕ} (hx : regular x) (hr : regular r)
    (hxr : x < r) (hd : d%8=2) (hsmall : 2*d < x)
    (he : x^2+1=d*z) (ha : d=a^2+1) : ¬ r ∣ z-1
```

- `unique_branch` · line 1157 · unverified · axioms unavailable

```lean
theorem unique_branch {s : Finset ℕ} (hs : core s) {x z d a : ℕ} (hx : x ∈ s)
    (hz : z ∈ s) (hz' : z%4=1) (hr : ∀ r ∈ s, edge r z → x < r)
    (hd : 2 ≤ d) (hl : 2*d < x) (hmod : d%8=2)
    (he : x^2+1=d*z) (ha : d=a^2+1) :
    ∃ r ∈ s, r ∣ z+1 ∧ r ∣ x^2+1+d ∧ ∀ u ∈ s, edge u z → u=r
```

- `four_primes` · line 1181 · unverified · axioms unavailable

```lean
theorem four_primes {s : Finset ℕ} (hs : core s) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, ∃ w ∈ s, x%4=3 ∧ y%4=3 ∧ z%4=1 ∧ w%4=1 ∧
      x < y ∧ z ≠ w ∧ 2*x+1 ≤ z ∧ 2*x ≤ w+1
```

- `core_bound` · line 1203 · unverified · axioms unavailable

```lean
theorem core_bound {n : ℕ} {s : Finset ℕ} (hs : core s) (hn : 0 < n)
    (hd : ∀ p ∈ s, p ∣ n) : 4000000000000 < n
```

- `bounded` · line 1220 · unverified · axioms unavailable

```lean
theorem bounded {n : ℕ} (hl : 45 < n) (hu : n ≤ 4000000000000)
    (ho : Odd n) (hz : vanishes n) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p-3)/2)
```

- `Route.cover` · line 1232 · unverified · axioms unavailable

```lean
theorem Route.cover {x z : ℕ} (h : Route x z) :
    ∃ s : Finset ℕ, x ∈ s ∧ z ∈ s ∧
      ∀ p ∈ s, regular p ∧ (p=z ∨ ∃ q ∈ s, edge p q)
```

- `first_return` · line 1254 · unverified · axioms unavailable

```lean
theorem first_return : ¬ OMA.R_oeis_a198245_R1.H1 ↔
    ∃ x z d : ℕ, 1000 < x ∧ x%4=3 ∧ 2*x+1 ≤ z ∧ z%4=1 ∧
      2 ≤ d ∧ 2*d < x ∧ d%8=2 ∧ x^2+1=d*z ∧ Route x z
```

- `Route.last_three` · line 1294 · unverified · axioms unavailable

```lean
theorem Route.last_three {x z : ℕ} (h : Route x z) (h3 : x%4=3) :
    regular z ∧ ∃ y, x ≤ y ∧ y%4=3 ∧ regular y ∧ Route x y ∧
      chain y z ∧ offset y z ∧ (y=z ∨ 2*y ≤ z+1)
```

- `last_segment` · line 1311 · unverified · axioms unavailable

```lean
theorem last_segment {x z d : ℕ} (h : Route x z) (h3 : x%4=3) (hz : z%4=1)
    (hd : 2 ≤ d) (hm : d%8=2) (he : x^2+1=d*z) :
    ∃ y, x < y ∧ y%4=3 ∧ regular y ∧ Route x y ∧ chain y z ∧ offset y z ∧
      2*y ≤ z+1 ∧ d*(2*y) ≤ x^2+1+d
```

- `OMA.solution` · line 1323 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a198245_R1.H1
```

### [`test.lean`](lean/test.lean)

**verified.**

- `QuarterEuler.project_eq` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.project_eq {n p : ℕ} (hd : p ∣ n) :
  QuarterEuler.pref p n (n / 4) = (ZMod.castHom hd (ZMod p)) (QuarterEuler.total n)
```

- `QuarterEuler.project` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.project {n p : ℕ} (hd : p ∣ n) (hz : ∑ j ∈ Finset.Icc 1 (n / 4) with j.Coprime n, (↑j)⁻¹ ^ 2 = 0) :
  QuarterEuler.pref p n (n / 4) = 0
```

- `QuarterEuler.term_period` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.term_period {n p : ℕ} (hd : p ∣ n) (i : ℕ) : QuarterEuler.term p n (i + n) = QuarterEuler.term p n i
```

- `QuarterEuler.term_refl` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.term_refl {n p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) {i j : ℕ} (he : i + j = n) :
  QuarterEuler.term p n i = QuarterEuler.term p n j
```

- `QuarterEuler.pref_period` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.pref_period {n p : ℕ} (hd : p ∣ n) (hz : QuarterEuler.pref p n n = 0) (k t : ℕ) :
  QuarterEuler.pref p n (n * k + t) = QuarterEuler.pref p n t
```

- `QuarterEuler.mult_sum` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.mult_sum {n p q : ℕ} [Fact (Nat.Prime p)] (hq : 0 < q) (hc : q.Coprime n) (t : ℕ) :
  ∑ i ∈ Finset.range t with q ∣ i + 1, QuarterEuler.term p n (i + 1) = (↑q)⁻¹ ^ 2 * QuarterEuler.pref p n (t / q)
```

- `QuarterEuler.pref_split` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.pref_split {n p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) {a b : ℕ} (h : a + b + 1 = n) :
  QuarterEuler.pref p n (n - 1) = QuarterEuler.pref p n a + QuarterEuler.pref p n b
```

- `QuarterEuler.small_units` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.small_units {p : ℕ} (hp : 5 ≤ p) : 2 ≠ 0 ∧ 3 ≠ 0
```

- `QuarterEuler.halves` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.halves {n p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) (ho : Odd n) (hp : 5 ≤ p) :
  QuarterEuler.pref p n (n / 2) = 0 ∧ QuarterEuler.pref p n (n - 1) = 0 ∧ QuarterEuler.pref p n n = 0
```

- `QuarterEuler.blocks` · line 147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.blocks {n m p : ℕ} (hd : p ∣ n) (hz : QuarterEuler.pref p n n = 0) (ho : Odd m) :
  QuarterEuler.pref p n (n * m / 4) =
    if m % 4 = 1 then QuarterEuler.pref p n (n / 4) else QuarterEuler.pref p n (n * 3 / 4)
```

- `QuarterEuler.scale` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.scale {n q p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) (hp : 5 ≤ p) (ho : Odd n) (hq : Odd q) :
  QuarterEuler.pref p n (n * q / 4) = (if q % 4 = 1 then 1 else -1) * QuarterEuler.pref p n (n / 4)
```

- `QuarterEuler.peel` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.peel {n q p : ℕ} [Fact (Nat.Prime p)] (hq : Nat.Prime q) (t : ℕ) (hc : q.Coprime n) :
  QuarterEuler.pref p n t = (↑q)⁻¹ ^ 2 * QuarterEuler.pref p n (t / q) + QuarterEuler.pref p (n * q) t
```

- `QuarterEuler.peel_repeat` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.peel_repeat {n q p : ℕ} (hd : q ∣ n) (t : ℕ) : QuarterEuler.pref p (n * q) t = QuarterEuler.pref p n t
```

- `QuarterEuler.local_step` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.local_step {n q p : ℕ} [Fact (Nat.Prime p)] (hd : p ∣ n) (hp : 5 ≤ p) (ho : Odd n) (hq : Nat.Prime q)
  (hoq : Odd q) (hz : QuarterEuler.pref p (n * q) (n * q / 4) = 0) :
  QuarterEuler.pref p n (n / 4) = 0 ∨ QuarterEuler.edge p q
```

- `QuarterEuler.reduce_prime` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.reduce_prime {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (m : ℕ) (ho : Odd (p * m))
  (hz : QuarterEuler.pref p (p * m) (p * m / 4) = 0) :
  QuarterEuler.pref p p (p / 4) = 0 ∨ ∃ q, Nat.Prime q ∧ q ∣ p * m ∧ QuarterEuler.edge p q
```

- `QuarterEuler.table_len` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.table_len (k : ℕ) : (OMA.S_oeis_a198245.eulerTable k).length = k + 1
```

- `QuarterEuler.table_entry` · line 237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.table_entry {k i : ℕ} (hi : i ≤ k) :
  (OMA.S_oeis_a198245.eulerTable k).getD i 0 = OMA.S_oeis_a198245.eulerE i
```

- `QuarterEuler.euler_rec` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.euler_rec (k : ℕ) :
  OMA.S_oeis_a198245.eulerE (k + 1) =
    -∑ i ∈ Finset.range (k + 1), ↑((2 * (k + 1)).choose (2 * i)) * OMA.S_oeis_a198245.eulerE i
```

- `QuarterEuler.even_part` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.even_part {R : Type} [CommRing R] (f : ℕ → R) (k : ℕ) (h : ∀ j < k, f (2 * j + 1) = 0) :
  ∑ i ∈ Finset.range (2 * k + 1), f i = ∑ j ∈ Finset.range (k + 1), f (2 * j)
```

- `QuarterEuler.binom_even` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.binom_even {R : Type} [CommRing R] (x : R) (k : ℕ) :
  (x + 1) ^ (2 * k) + (x - 1) ^ (2 * k) = 2 * ∑ i ∈ Finset.range (k + 1), ↑((2 * k).choose (2 * i)) * x ^ (2 * i)
```

- `QuarterEuler.moment_zero` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.moment_zero {p : ℕ} (ho : Odd p) : QuarterEuler.moment p 0 = 1
```

- `QuarterEuler.moment_rel` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.moment_rel {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (k : ℕ) (hk : 0 < k) :
  ∑ i ∈ Finset.range (k + 1), ↑((2 * k).choose (2 * i)) * QuarterEuler.moment p i = 0
```

- `QuarterEuler.moment_euler` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.moment_euler {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p) (k : ℕ) :
  QuarterEuler.moment p k = ↑(OMA.S_oeis_a198245.eulerE k)
```

- `QuarterEuler.alt_zero` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.alt_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p) (hz : QuarterEuler.pref p p (p / 4) = 0) :
  ∑ i ∈ Finset.range (p / 2), (-1) ^ (i + 1) * QuarterEuler.term p p (i + 1) = 0
```

- `QuarterEuler.power_term` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.power_term {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p) {i : ℕ} (hi : i < p / 2) :
  (2 * (↑i + 1)) ^ (2 * ((p - 3) / 2)) = 2⁻¹ ^ 2 * QuarterEuler.term p p (i + 1)
```

- `QuarterEuler.sum_halves` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.sum_halves {R : Type} [CommRing R] (f : ℕ → R) {p : ℕ} (ho : Odd p) (hc : f (p / 2) = 0)
  (hr : ∀ i < p / 2, f (p / 2 - 1 - i) = f (p / 2 + (i + 1))) :
  ∑ j ∈ Finset.range p, f j = 2 * ∑ i ∈ Finset.range (p / 2), f (p / 2 + (i + 1))
```

- `QuarterEuler.lehmer_zero` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.lehmer_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (ho : Odd p)
  (hz : QuarterEuler.pref p p (p / 4) = 0) : ↑p ∣ OMA.S_oeis_a198245.eulerE ((p - 3) / 2)
```

- `QuarterEuler.exclude` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.exclude {n d p : ℕ} (ho : Odd n) (hz : QuarterEuler.vanishes n) (hd : d ∣ n)
  (hs : ∀ (q : ℕ), Nat.Prime q → q ∣ n → q ∣ d) (hp : p ∣ d) (hper : QuarterEuler.pref p d d = 0)
  (h₁ : QuarterEuler.pref p d (d / 4) ≠ 0) (h₃ : QuarterEuler.pref p d (d * 3 / 4) ≠ 0) : False
```

- `QuarterEuler.extra` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.extra {n d : ℕ} (hd : d ∣ n) (hl : d < n) : ∃ q, Nat.Prime q ∧ q ∣ n ∧ d * q ∣ n
```

- `QuarterEuler.small_case` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.small_case {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : QuarterEuler.vanishes n)
  (hs : ∀ (q : ℕ), Nat.Prime q → q ∣ n → q = 3 ∨ q = 5) : False
```

- `QuarterEuler.odd_small` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.odd_small {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hl : p < 7) : p = 3 ∨ p = 5
```

- `QuarterEuler.edge_large` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_large {p q : ℕ} (hp : Nat.Prime p) (hl : 7 ≤ p) (hq : Nat.Prime q) (ho : Odd q)
  (he : QuarterEuler.edge p q) : 7 ≤ q
```

- `QuarterEuler.supported` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.supported {n : ℕ} (hl : 45 < n) (ho : Odd n) (hz : QuarterEuler.vanishes n)
  (hn : ∀ (p : ℕ), Nat.Prime p → 3 ≤ p → p ∣ n → ¬↑p ∣ OMA.S_oeis_a198245.eulerE ((p - 3) / 2)) :
  ∃ s, (∀ p ∈ s, p ∣ n) ∧ QuarterEuler.closed s
```

- `QuarterEuler.obstruction` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.obstruction (hc : ¬OMA.R_oeis_a198245_R1.H1) : ∃ s, QuarterEuler.closed s
```

- `QuarterEuler.regular.odd` · line 540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.regular.odd {p : ℕ} (h : QuarterEuler.regular p) : Odd p
```

- `QuarterEuler.linear_edge` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.linear_edge {p q : ℕ} (hp : QuarterEuler.regular p) (hq : QuarterEuler.regular q)
  (he : QuarterEuler.edge p q) (h : q % 4 = 1) : ∃ b, 2 ≤ b ∧ (q + 1 = b * p ∨ q = b * p + 1)
```

- `QuarterEuler.square_edge` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.square_edge {p q : ℕ} (hp : QuarterEuler.regular p) (hq : QuarterEuler.regular q)
  (he : QuarterEuler.edge p q) (h : q % 4 ≠ 1) : p % 4 = 1 ∧ q % 4 = 3 ∧ ∃ d, Even d ∧ 2 ≤ d ∧ q ^ 2 + 1 = d * p
```

- `QuarterEuler.chain.base` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain.base {x : ℕ} (hx : QuarterEuler.regular x) : QuarterEuler.chain x x
```

- `QuarterEuler.chain.step` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain.step {x p q b : ℕ} (hc : QuarterEuler.chain x p) (hx : QuarterEuler.regular x)
  (hq : QuarterEuler.regular q) (hb : 2 ≤ b) (he : q + 1 = b * p ∨ q = b * p + 1) : QuarterEuler.chain x q
```

- `QuarterEuler.offset.base` · line 628 · verified · axioms `propext`

```lean
QuarterEuler.offset.base (x : ℕ) : QuarterEuler.offset x x
```

- `QuarterEuler.offset.step` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.offset.step {x p q b : ℕ} (hc : QuarterEuler.offset x p) (hp : QuarterEuler.regular p)
  (hq : QuarterEuler.regular q) (hb : 2 ≤ b) (he : q + 1 = b * p ∨ q = b * p + 1) : QuarterEuler.offset x q
```

- `QuarterEuler.next_three` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.next_three {s : Finset ℕ} (hs : QuarterEuler.closed s) {x : ℕ} (hx : x ∈ s) :
  ∃ z ∈ s,
    ∃ y ∈ s,
      QuarterEuler.chain x z ∧ QuarterEuler.offset x z ∧ z % 4 = 1 ∧ y % 4 = 3 ∧ ∃ d, Even d ∧ 2 ≤ d ∧ y ^ 2 + 1 = d * z
```

- `QuarterEuler.chain_loop` · line 673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain_loop {x z d : ℕ} (hx : QuarterEuler.regular x) (hc : QuarterEuler.chain x z) (hd : Even d)
  (hl : 2 ≤ d) (he : x ^ 2 + 1 = d * z) : ∃ k, x + 1 = 2 ^ (k + 1) ∧ ∀ i ≤ k, Nat.Prime (2 ^ i * (x - 1) + 1)
```

- `QuarterEuler.no_chain_short` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.no_chain_short {x k : ℕ} (hx : QuarterEuler.regular x) (hk : k < 10) (he : x + 1 = 2 ^ (k + 1))
  (ht : ∀ i ≤ k, Nat.Prime (2 ^ i * (x - 1) + 1)) : False
```

- `QuarterEuler.chain_factor` · line 706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.chain_factor {x k i d : ℕ} (he : x + 1 = 2 ^ (k + 1)) (ht : ∀ j ≤ k, Nat.Prime (2 ^ j * (x - 1) + 1))
  (hi : i ≤ k) (hd : 1 < d) (hsmall : d < x) (hf : d ∣ 2 ^ i * (x - 1) + 1) : False
```

- `QuarterEuler.no_chain_five` · line 715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.no_chain_five {x s : ℕ} (hs : 2 ≤ s) (he : x + 1 = 2 ^ (5 * s + 1))
  (ht : ∀ i ≤ 5 * s, Nat.Prime (2 ^ i * (x - 1) + 1)) : False
```

- `QuarterEuler.no_loop` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.no_loop {x z d : ℕ} (hx : QuarterEuler.regular x) (hc : QuarterEuler.chain x z) (hd : Even d) (hl : 2 ≤ d)
  (he : x ^ 2 + 1 = d * z) : False
```

- `QuarterEuler.many_three` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.many_three (hc : ¬OMA.R_oeis_a198245_R1.H1) :
  ∃ s,
    QuarterEuler.closed s ∧
      {p ∈ s | p % 4 = 3}.Nonempty ∧
        ∀ x ∈ s, x % 4 = 3 → ∃ y ∈ s, y % 4 = 3 ∧ y ≠ x ∧ ∃ z ∈ s, QuarterEuler.chain x z ∧ z % 4 = 1 ∧ z ∣ y ^ 2 + 1
```

- `QuarterEuler.prod_divides` · line 786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.prod_divides {s : Finset ℕ} {m : ℕ} (h : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ m) : ∏ p ∈ s, p ∣ m
```

- `QuarterEuler.edge_ne` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_ne {p q : ℕ} (hp : Nat.Prime p) (he : QuarterEuler.edge p q) : p ≠ q
```

- `QuarterEuler.edge_vanish` · line 804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_vanish {s : Finset ℕ} (hs : QuarterEuler.closed s) {p : ℕ} (hp : p ∈ s) :
  QuarterEuler.pref p (∏ i ∈ s, i) ((∏ i ∈ s, i) / 4) = 0
```

- `QuarterEuler.converse` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.converse {s : Finset ℕ} (hs : QuarterEuler.closed s) : ¬OMA.R_oeis_a198245_R1.H1
```

- `QuarterEuler.characterization` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.characterization : OMA.R_oeis_a198245_R1.H1 ↔ ∀ (s : Finset ℕ), ¬QuarterEuler.closed s
```

- `QuarterEuler.minimal_core` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.minimal_core {t : Finset ℕ} (ht : QuarterEuler.closed t) :
  ∃ s ⊆ t, QuarterEuler.core s ∧ ∀ u ⊆ s, QuarterEuler.closed u → s ⊆ u
```

- `QuarterEuler.extract_core` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.extract_core {t : Finset ℕ} (ht : QuarterEuler.closed t) : ∃ s ⊆ t, QuarterEuler.core s
```

- `QuarterEuler.core_exists` · line 894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.core_exists (hc : ¬OMA.R_oeis_a198245_R1.H1) : ∃ s, QuarterEuler.core s
```

- `QuarterEuler.edge_factor` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.edge_factor {p q : ℕ} (hq : QuarterEuler.regular q) (he : QuarterEuler.edge p q) :
  p ∣ QuarterEuler.factor q
```

- `QuarterEuler.seed` · line 914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.seed {s : Finset ℕ} (hs : QuarterEuler.core s) : QuarterEuler.avoids s 30
```

- `QuarterEuler.extend` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.extend {s : Finset ℕ} (hs : QuarterEuler.core s) {B q k : ℕ} (ha : QuarterEuler.avoids s B)
  (hq : Nat.Prime q) (hf : QuarterEuler.factor q ∣ B ^ k) : QuarterEuler.avoids s (B * q)
```

- `QuarterEuler.trial_prime` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.trial_prime {q : ℕ}
  (h : 2 ≤ q ∧ q < (QuarterEuler.trialBound q + 1) ^ 2 ∧ q.gcd (QuarterEuler.trialBound q).factorial = 1) : Nat.Prime q
```

- `QuarterEuler.certify_sound` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.certify_sound {s : Finset ℕ} (hs : QuarterEuler.core s) (qs : List ℕ) {B : ℕ}
  (ha : QuarterEuler.avoids s B) (hn : QuarterEuler.certify B qs ≠ 0) :
  QuarterEuler.avoids s (QuarterEuler.certify B qs)
```

- `QuarterEuler.batch_ok` · line 984 · verified · axioms `propext`

```lean
QuarterEuler.batch_ok :
  QuarterEuler.certify 30 QuarterEuler.batch ≠ 0 ∧
    Nat.factorial 1000 ∣ QuarterEuler.certify 30 QuarterEuler.batch ^ 1000
```

- `QuarterEuler.lower` · line 987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.lower {s : Finset ℕ} (hs : QuarterEuler.core s) {p : ℕ} (hp : p ∈ s) : 1000 < p
```

- `QuarterEuler.narrow_estimate` · line 993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.narrow_estimate {x y D E T : ℕ} (ho : Odd x) (hd : Even D) (hl : (T + 2) ^ 3 < x) (h₁ : x < y + T)
  (h₂ : y < x + T) (he : y ^ 2 + 1 + D = D * x + E) (hu : y ^ 2 + 1 ≤ D * x + D) :
  D + x = 2 * y + 1 ∧ E ≤ (T + 1) ^ 2 + 1 ∧ T * ((T + 1) ^ 2 + 1) < D
```

- `QuarterEuler.close_step` · line 1018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.close_step {x y z d m : ℕ} (ho : Odd x) (hc : QuarterEuler.offset x z) (he : y ^ 2 + 1 = d * z)
  (hd : Even d) (hl : (2 ^ m + 2) ^ 3 < x) (h₁ : x < y + 2 ^ m) (h₂ : y < x + 2 ^ m) :
  ∃ D, 2 ^ m ∣ D ∧ D + (x + 1) = 2 * (y + 1)
```

- `QuarterEuler.has_jump` · line 1038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.has_jump {s : Finset ℕ} (hs : QuarterEuler.closed s) {x : ℕ} (hx : x ∈ s) : ∃ y, QuarterEuler.jump s x y
```

- `QuarterEuler.far_jump` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.far_jump {s : Finset ℕ} (hs : QuarterEuler.closed s) (m : ℕ)
  (hl : ∀ x ∈ s, x % 4 = 3 → (2 ^ m + 2) ^ 3 < x) :
  ∃ x ∈ s, x % 4 = 3 ∧ ∃ y, QuarterEuler.jump s x y ∧ (y + 2 ^ m ≤ x ∨ x + 2 ^ m ≤ y)
```

- `QuarterEuler.only_large` · line 1074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.only_large {m z r x : ℕ} (hz : Nat.Prime z) (hr : Nat.Prime r) (hx : x < z) (hy : x < r) (hm : 0 < m)
  (hb : m ≤ x ^ 2 + 1) (hd : z ∣ m) (hd' : r ∣ m) (hl : 1 ≤ x) : r = z
```

- `QuarterEuler.least_core` · line 1082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.least_core {s : Finset ℕ} (hs : QuarterEuler.core s) {x : ℕ} (hx : x ∈ s) (hm : ∀ p ∈ s, x ≤ p) :
  x % 4 = 3 ∧
    ∃ z ∈ s,
      QuarterEuler.edge z x ∧
        z % 4 = 1 ∧
          2 * x + 1 ≤ z ∧
            (∀ p ∈ s, QuarterEuler.edge p x → p = z) ∧
              (∀ r ∈ s, QuarterEuler.edge r z → x < r) ∧ ∃ d, 2 ≤ d ∧ 2 * d < x ∧ d % 8 = 2 ∧ x ^ 2 + 1 = d * z
```

- `QuarterEuler.square_cofactor` · line 1130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.square_cofactor {x z r d a : ℕ} (hx : QuarterEuler.regular x) (hr : QuarterEuler.regular r) (hxr : x < r)
  (hd : d % 8 = 2) (hsmall : 2 * d < x) (he : x ^ 2 + 1 = d * z) (ha : d = a ^ 2 + 1) : ¬r ∣ z - 1
```

- `QuarterEuler.unique_branch` · line 1157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.unique_branch {s : Finset ℕ} (hs : QuarterEuler.core s) {x z d a : ℕ} (hx : x ∈ s) (hz : z ∈ s)
  (hz' : z % 4 = 1) (hr : ∀ r ∈ s, QuarterEuler.edge r z → x < r) (hd : 2 ≤ d) (hl : 2 * d < x) (hmod : d % 8 = 2)
  (he : x ^ 2 + 1 = d * z) (ha : d = a ^ 2 + 1) :
  ∃ r ∈ s, r ∣ z + 1 ∧ r ∣ x ^ 2 + 1 + d ∧ ∀ u ∈ s, QuarterEuler.edge u z → u = r
```

- `QuarterEuler.four_primes` · line 1181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.four_primes {s : Finset ℕ} (hs : QuarterEuler.core s) :
  ∃ x ∈ s,
    ∃ y ∈ s,
      ∃ z ∈ s, ∃ w ∈ s, x % 4 = 3 ∧ y % 4 = 3 ∧ z % 4 = 1 ∧ w % 4 = 1 ∧ x < y ∧ z ≠ w ∧ 2 * x + 1 ≤ z ∧ 2 * x ≤ w + 1
```

- `QuarterEuler.core_bound` · line 1203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.core_bound {n : ℕ} {s : Finset ℕ} (hs : QuarterEuler.core s) (hn : 0 < n) (hd : ∀ p ∈ s, p ∣ n) :
  4000000000000 < n
```

- `QuarterEuler.bounded` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.bounded {n : ℕ} (hl : 45 < n) (hu : n ≤ 4000000000000) (ho : Odd n) (hz : QuarterEuler.vanishes n) :
  ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ n ∧ ↑p ∣ OMA.S_oeis_a198245.eulerE ((p - 3) / 2)
```

- `QuarterEuler.Route.cover` · line 1232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.Route.cover {x z : ℕ} (h : QuarterEuler.Route x z) :
  ∃ s, x ∈ s ∧ z ∈ s ∧ ∀ p ∈ s, QuarterEuler.regular p ∧ (p = z ∨ ∃ q ∈ s, QuarterEuler.edge p q)
```

- `QuarterEuler.first_return` · line 1254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.first_return :
  ¬OMA.R_oeis_a198245_R1.H1 ↔
    ∃ x z d,
      1000 < x ∧
        x % 4 = 3 ∧
          2 * x + 1 ≤ z ∧ z % 4 = 1 ∧ 2 ≤ d ∧ 2 * d < x ∧ d % 8 = 2 ∧ x ^ 2 + 1 = d * z ∧ QuarterEuler.Route x z
```

- `QuarterEuler.Route.last_three` · line 1294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.Route.last_three {x z : ℕ} (h : QuarterEuler.Route x z) (h3 : x % 4 = 3) :
  QuarterEuler.regular z ∧
    ∃ y,
      x ≤ y ∧
        y % 4 = 3 ∧
          QuarterEuler.regular y ∧
            QuarterEuler.Route x y ∧ QuarterEuler.chain y z ∧ QuarterEuler.offset y z ∧ (y = z ∨ 2 * y ≤ z + 1)
```

- `QuarterEuler.last_segment` · line 1311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarterEuler.last_segment {x z d : ℕ} (h : QuarterEuler.Route x z) (h3 : x % 4 = 3) (hz : z % 4 = 1) (hd : 2 ≤ d)
  (hm : d % 8 = 2) (he : x ^ 2 + 1 = d * z) :
  ∃ y,
    x < y ∧
      y % 4 = 3 ∧
        QuarterEuler.regular y ∧
          QuarterEuler.Route x y ∧
            QuarterEuler.chain y z ∧ QuarterEuler.offset y z ∧ 2 * y ≤ z + 1 ∧ d * (2 * y) ≤ x ^ 2 + 1 + d
```
