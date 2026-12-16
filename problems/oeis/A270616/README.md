# oeis-a270616

A270616: Number of ordered ways to write n as the sum of a positive square, the square of a triangular number, and a generalized pentagonal

[Left to Solve](https://lefttosolve.com/p/oeis-a270616) · [OEIS A270616](https://oeis.org/A270616)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T11:22:25Z
- Time spent · 15 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T11:22:28Z · released · 15m

**Lean files.** [`q.lean`](lean/unverified/q.lean), [`test.lean`](lean/test.lean)

## Lemma index

### [`q.lean`](lean/unverified/q.lean)

**unverified — fails.**

First error

> Unknown constant `Int.chineseRemainder`

No named theorems or lemmas found.

### [`test.lean`](lean/test.lean)

**verified.**

- `Sun270616.merge` · line 56 · verified · axioms `Quot.sound`, `propext`

```lean
Sun270616.merge {α : Type} {a b : Masks} {R S : ℕ → α → Prop} (ha : Sound a R) (hb : Sound b S)
  (h : ∀ (m : ℕ) (x : α), R m x → S m x → False) : Sound (a.join b) fun m x => R m x ∨ S m x
```

- `Sun270616.Sound.mono` · line 76 · verified · axioms `propext`

```lean
Sun270616.Sound.mono {α : Type} {a : Masks} {R S : ℕ → α → Prop} (ha : Sound a R)
  (h : ∀ (m : ℕ) (x : α), R m x → S m x) : Sound a S
```

- `Sun270616.extend` · line 90 · verified · axioms `Quot.sound`, `propext`

```lean
Sun270616.extend {α : Type} {a : Masks} {R : ℕ → α → Prop} (ha : Sound a R) (d : ℕ) : Sound (a.shift d) (Extend R d)
```

- `Sun270616.adjoin_sound` · line 106 · verified · axioms `Quot.sound`, `propext`

```lean
Sun270616.adjoin_sound {α : Type} {a : Masks} {R : ℕ → α → Prop} (ha : Sound a R) {f : ℕ → ℕ} (hf : StrictMono f)
  (r : ℕ) : Sound (adjoin a f r) fun m x => ∃ i < r, Extend R (f i) m x
```

- `Sun270616.pent_nonneg` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.pent_nonneg (z : ℤ) : 0 ≤ pent z
```

- `Sun270616.seed_sound` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.seed_sound (r : ℕ) : Sound { one := seed r, two := 0 } fun m g => m = g ∧ ∃ z, ↑g = pent z
```

- `Sun270616.quartic_inc` · line 155 · verified · axioms `Quot.sound`, `propext`

```lean
Sun270616.quartic_inc : StrictMono quartic
```

- `Sun270616.sq_inc` · line 162 · verified · axioms `propext`

```lean
Sun270616.sq_inc : StrictMono positiveSq
```

- `Sun270616.cert_sound` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.cert_sound (p t s : ℕ) : Sound (cert p t s) fun n x => P n x.1 x.2.1 x.2.2
```

- `Sun270616.finite_reps` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.finite_reps (n : ℕ) : {x | P n x.1 x.2.1 x.2.2}.Finite
```

- `Sun270616.bit_excluded` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.bit_excluded {n : ℕ} (hn : 0 < n) (he : excluded.testBit n = true) : n ∈ exceptional
```

- `Sun270616.certify` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.certify {b : Masks} {N : ℕ} (hs : Sound b fun n x => P n x.1 x.2.1 x.2.2) (hc : check b N = true) {n : ℕ}
  (hn : 0 < n) (hlt : n < N) : Statement n
```

- `Sun270616.rectangle` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.rectangle (q : ℕ) : q < ((2 * q).sqrt + 1) * ((q / 2).sqrt + 1)
```

- `Sun270616.sq_diff` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.sq_diff {a b c : ℕ} (ha : a < c.sqrt + 1) (hb : b < c.sqrt + 1) : (↑a - ↑b) ^ 2 ≤ ↑c
```

- `Sun270616.short_vector` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.short_vector {q : ℕ} (hq : q % 24 = 1) (r : ℤ) :
  ∃ u v, ↑q ∣ u - r * v ∧ 0 < u ^ 2 + 6 * v ^ 2 ∧ u ^ 2 + 6 * v ^ 2 < 5 * ↑q
```

- `Sun270616.norm_mod` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.norm_mod (u v : ℤ) :
  (u ^ 2 + 6 * v ^ 2) % 3 ≠ 2 ∧
    (u ^ 2 + 6 * v ^ 2) % 8 ≠ 3 ∧
      ((u ^ 2 + 6 * v ^ 2) % 4 = 0 → u % 2 = 0 ∧ v % 2 = 0) ∧ ((u ^ 2 + 6 * v ^ 2) % 4 = 1 → v % 2 = 0)
```

- `Sun270616.vector` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.vector {q : ℕ} (hq : q % 24 = 1) {r : ℤ} (hr : ↑q ∣ r ^ 2 + 6) :
  ∃ u v, ↑q ∣ u - r * v ∧ u ^ 2 + 6 * v ^ 2 = ↑q
```

- `Sun270616.vector_coprime` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.vector_coprime {q r u v : ℤ} (hq : 1 < q) (hr : q ∣ r ^ 2 + 6) (hu : q ∣ u - r * v)
  (hn : u ^ 2 + 6 * v ^ 2 = q) : IsCoprime q v
```

- `Sun270616.canonical_pent` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.canonical_pent {m : ℕ} {w : ℤ} (h : 24 * ↑m + 1 = w ^ 2) : ∃ z, ↑m = pent z
```

- `Sun270616.Root.large` · line 343 · verified · axioms `propext`

```lean
Sun270616.Root.large {n : ℕ} (self : Root n) : 1 < self.q
```

- `Sun270616.Root.residue` · line 344 · verified · axioms `propext`

```lean
Sun270616.Root.residue {n : ℕ} (self : Root n) : self.q % 24 = 1
```

- `Sun270616.Root.root` · line 345 · verified · axioms `propext`

```lean
Sun270616.Root.root {n : ℕ} (self : Root n) : ↑self.q ∣ self.r ^ 2 + 6
```

- `Sun270616.Root.factor` · line 346 · verified · axioms `propext`

```lean
Sun270616.Root.factor {n : ℕ} (self : Root n) : ∃ d, 0 < d ∧ 24 * n + 1 = 24 * quartic self.j + d ^ 2 * self.q
```

- `Sun270616.Root.witness` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.Root.witness {n : ℕ} (a : Root n) : ∃ x, Link a x
```

- `Sun270616.same_den` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.same_den {q p : ℕ} {u v m s : ℤ} (hm : 0 < m) (hv : IsCoprime (↑q) v) (hu : IsCoprime (↑p) u)
  (he : s * ↑q = m * v ^ 2) (hf : s * ↑p = m * u ^ 2) : q = p
```

- `Sun270616.same_signed` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.same_signed {q u v w z r s : ℤ} (hc : IsCoprime q v) (h : q ∣ u - r * v) (k : q ∣ w - s * z)
  (hu : u ^ 2 = w ^ 2) (hv : v ^ 2 = z ^ 2) : q ∣ r - s ∨ q ∣ r + s
```

- `Sun270616.matching` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.matching {n : ℕ} {a b : Root n} {x : ℕ × ℕ × ℕ} (h : Link a x) (k : Link b x) : MatchRoot a b
```

- `Sun270616.two_of_roots` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.two_of_roots {n : ℕ} (a b : Root n) (hd : ¬MatchRoot a b) : Statement n
```

- `Sun270616.det_zero` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.det_zero {q u v w z r : ℤ} (hq : 0 < q) (he : u ^ 2 + 6 * v ^ 2 = q) (hf : w ^ 2 + 6 * z ^ 2 = q)
  (h : q ∣ u - r * v) (k : q ∣ w - r * z) : v ^ 2 = z ^ 2
```

- `Sun270616.single_link` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.single_link {n : ℕ} {a b : Root n} {x y : ℕ × ℕ × ℕ} (h : Link a x) (k : Link b y) (he : MatchRoot a b) :
  x = y
```

- `Sun270616.of_primitive` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.of_primitive {q u v : ℤ} (he : u ^ 2 + 6 * v ^ 2 = q) (h : IsCoprime u v) : ∃ r, q ∣ r ^ 2 + 6 ∧ q ∣ u - r * v
```

- `Sun270616.scale_out` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.scale_out {x y : ℤ} (hy : y ≠ 0) : ∃ d u v, 0 < d ∧ IsCoprime u v ∧ x = ↑d * u ∧ y = ↑d * v
```

- `Sun270616.residue_of_scale` · line 507 · verified · axioms `Quot.sound`, `propext`

```lean
Sun270616.residue_of_scale {d q : ℕ} (h : d ^ 2 * q % 24 = 1) : q % 24 = 1
```

- `Sun270616.pent_disc` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.pent_disc (z : ℤ) : 24 * pent z + 1 = (6 * z - 1) ^ 2
```

- `Sun270616.linked` · line 534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.linked {n : ℕ} {x : ℕ × ℕ × ℕ} (hp : P n x.1 x.2.1 x.2.2) : ∃ a, Link a x
```

- `Sun270616.criterion` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.criterion (n : ℕ) : 1 < a n ↔ ∃ b c, ¬MatchRoot b c
```

- `Sun270616.coprime_cast` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.coprime_cast {a b : ℕ} (h : a.Coprime b) : IsCoprime ↑a ↑b
```

- `Sun270616.lift_sq` · line 581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.lift_sq {m : ℕ} (hm : m.Coprime 24) (hr : HasRoot m) : HasRoot (m ^ 2)
```

- `Sun270616.combine_roots` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.combine_roots {p k : ℕ} {u v : ℤ} (hc : p.Coprime k) (hu : ↑p ∣ u ^ 2 + 6) (hv : ↑k ∣ v ^ 2 + 6) :
  ∃ r, ↑(p * k) ∣ r ^ 2 + 6 ∧ ↑p ∣ r - u ∧ ↑k ∣ r - v
```

- `Sun270616.root_prime` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.root_prime {p : ℕ} (hp : Nat.Prime p) (h : jacobiSym (-6) p = 1) : HasRoot p
```

- `Sun270616.root_of_pass` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270616.root_of_pass {m : ℕ} (hm : 0 < m) (hc : m.Coprime 24) (hj : jacobiSym (-6) m = 1) (hs : Pass m) : HasRoot m
```

## Beaten and unfiled work

- [`oeis-a270616.lean`](unfiled/oeis-a270616.lean) · unfiled · Proof attempt for A270616: Number of ordered ways to write n as the sum of a positive square, the square of a triangular number, and a generalized pentagonal · `type_of% @OMA.S_oeis_a270616.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
