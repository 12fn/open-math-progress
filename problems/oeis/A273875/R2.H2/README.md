# oeis-a273875.R2.H2

[Left to Solve](https://lefttosolve.com/p/oeis-a273875.R2.H2) · [OEIS A273875](https://oeis.org/A273875)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T12:13:46Z
- Time spent · 30 min
- Outcome · checkpoint → promoted

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 12/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-15T12:13:46Z · checkpoint · round 1 · closeness 12 · new-lemmas 66 · continue 1 · stall 0 · 29m
- 2026-12-15T12:14:13Z · promoted · 30m · closeness 12 · lemmas 66

**Lean files.** [`check.lean`](lean/check.lean), [`queries.lean`](lean/unverified/queries.lean), [`Salvage.lean`](lean/Salvage.lean), [`scout-oeis-a273875.R2.H2.lean`](lean/unverified/scout-oeis-a273875.R2.H2.lean)

## Lemma index

### [`check.lean`](lean/check.lean)

**verified.**

- `TwiceCube.zero_sq_mod_three` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.zero_sq_mod_three (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1
```

- `TwiceCube.three_sq` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.three_sq {a : ℤ} (h : 3 ∣ a ^ 2) : 3 ∣ a
```

- `TwiceCube.root_unit` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.root_unit {w x y z s : ℤ} {m c : ℕ} (hm : 3 ∣ m) (h9 : ¬9 ∣ m) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑m)
  (hc : x * y + 2 * y * z + 4 * z * x = s * ↑c ^ 3) : ¬3 ∣ c
```

- `TwiceCube.sq_parity` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sq_parity (v : ℤ) : v ^ 2 % 4 = v % 2
```

- `TwiceCube.halve_iff` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.halve_iff (n : ℕ) : TwiceCube.Rep 2 (4 * n) ↔ TwiceCube.Rep 4 n
```

- `TwiceCube.split_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.split_iff : OMA.R_oeis_a273875_R2.H2 ↔ ∀ (n : ℕ), Odd n → TwiceCube.Rep 2 (2 * n) ∧ TwiceCube.Rep 4 n
```

- `TwiceCube.small_lattice_vector` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.small_lattice_vector {n : ℕ} (hn : 0 < n) {D : ℤ} (hd : 0 < D) (hr : IsSquare (-↑D)) {k l : ℕ}
  (hk : n < (k + 1) * (l + 1)) :
  ∃ a b, 0 < a ^ 2 + D * b ^ 2 ∧ ↑n ∣ a ^ 2 + D * b ^ 2 ∧ a ^ 2 + D * b ^ 2 ≤ ↑k ^ 2 + D * ↑l ^ 2
```

- `TwiceCube.norm_two` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.norm_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-2)) : ∃ a b, a ^ 2 + 2 * b ^ 2 = ↑n
```

- `TwiceCube.of_signed` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_signed {s w x y z : ℤ} {n c : ℕ} (hx : x ≠ 0) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑n)
  (hc : x * y + 2 * y * z + 4 * z * x = s * ↑c ^ 3) : TwiceCube.Rep s n
```

- `TwiceCube.of_pair` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_pair {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ} (he : a ^ 2 + b ^ 2 = ↑n) : TwiceCube.Rep s n
```

- `TwiceCube.of_norm_two` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_norm_two {s : ℤ} {n : ℕ} (hn : 0 < n) (h3 : n % 3 = 1) {a b : ℤ} (he : a ^ 2 + 2 * b ^ 2 = ↑n) :
  TwiceCube.Rep s n
```

- `TwiceCube.of_neg_two_square` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_neg_two_square {s : ℤ} {n : ℕ} (h3 : n % 3 = 1) (hr : IsSquare (-2)) : TwiceCube.Rep s n
```

- `TwiceCube.aniso_dvd` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.aniso_dvd {p : ℕ} (hp : TwiceCube.Aniso p) {a b : ℤ} (h : ↑p ∣ a ^ 2 + 22 * b ^ 2) : ↑p ∣ a ∧ ↑p ∣ b
```

- `TwiceCube.aniso_absent` · line 198 · verified · axioms `Quot.sound`, `propext`

```lean
TwiceCube.aniso_absent {p n : ℕ} (hp : TwiceCube.Aniso p) (h1 : 1 < p) (hr : IsSquare (-22)) : ¬p ∣ n
```

- `TwiceCube.aniso_sq_dvd` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.aniso_sq_dvd {p : ℕ} (hp : TwiceCube.Aniso p) {t a b : ℤ} (he : a ^ 2 + 22 * b ^ 2 = t) (h : ↑p ∣ t) :
  ↑p ^ 2 ∣ t
```

- `TwiceCube.rect_bound` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.rect_bound (n : ℕ) : n < ((4 * n).sqrt + 1) * ((n / 4).sqrt + 1)
```

- `TwiceCube.norm_twenty_two` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.norm_twenty_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-22)) :
  ∃ a b, a ^ 2 + 22 * b ^ 2 = ↑n ∨ a ^ 2 + 22 * b ^ 2 = 2 * ↑n
```

- `TwiceCube.sq_sixteen` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sq_sixteen (a : ℤ) : a ^ 2 % 16 = 0 ∨ a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 4 ∨ a ^ 2 % 16 = 9
```

- `TwiceCube.of_norm_twenty_two` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_norm_twenty_two {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ} (he : a ^ 2 + 22 * b ^ 2 = ↑n) : TwiceCube.Rep s n
```

- `TwiceCube.of_neg_twenty_two_square` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 7) (hr : IsSquare (-22)) :
  TwiceCube.Rep s n
```

- `TwiceCube.twice_of_neg_twenty_two_square` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.twice_of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 5) (hr : IsSquare (-22)) :
  TwiceCube.Rep s (2 * n)
```

- `TwiceCube.twice_prime` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.twice_prime {p : ℕ} (hp : Nat.Prime p) (h : p % 4 = 1 ∨ p % 24 = 11) : TwiceCube.Rep 2 (2 * p)
```

- `TwiceCube.four_prime` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.four_prime {p : ℕ} (hp : Nat.Prime p) (h : p % 4 = 1 ∨ p % 24 = 19) : TwiceCube.Rep 2 (4 * p)
```

- `TwiceCube.lift_odd_sq` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.lift_odd_sq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {a N : ℤ} (ha : ↑a ≠ 0) (h : ↑p ∣ N - a ^ 2) (j : ℕ) :
  ∃ w, ↑p ^ j ∣ N - w ^ 2
```

- `TwiceCube.lift_two_sq` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.lift_two_sq {N : ℤ} (h : N % 8 = 1) (j : ℕ) : ∃ w, 2 ^ j ∣ N - w ^ 2
```

- `TwiceCube.field_norm` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.field_norm {p : ℕ} [Fact (Nat.Prime p)] (d b N : ZMod p) (hd : d ≠ 0) (hb : b ≠ 0) :
  ∃ w r v, w ≠ 0 ∧ w ^ 2 + (d * r) ^ 2 + (b * r ^ 2 * v ^ 3) ^ 2 = N
```

- `TwiceCube.odd_prime_sol` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.odd_prime_sol {d b e N : ℤ} {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hd : ↑d ≠ 0) (hb : ↑b ≠ 0) (j : ℕ) :
  TwiceCube.SolMod d b e N (p ^ j)
```

- `TwiceCube.two_prime_sol` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.two_prime_sol {d b e N : ℤ} {r v k : ℕ} (h : (N - TwiceCube.form d b e r v k) % 8 = 1) (j : ℕ) :
  TwiceCube.SolMod d b e N (2 ^ j)
```

- `TwiceCube.form_congr` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.form_congr {d b e : ℤ} {q w r v k W R V K : ℕ} (hw : w ≡ W [MOD q]) (hr : r ≡ R [MOD q]) (hv : v ≡ V [MOD q])
  (hk : k ≡ K [MOD q]) : ↑w ^ 2 + TwiceCube.form d b e r v k ≡ ↑W ^ 2 + TwiceCube.form d b e R V K [ZMOD ↑q]
```

- `TwiceCube.sol_mul` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sol_mul {d b e N : ℤ} {p q : ℕ} (h : p.Coprime q) (hp : TwiceCube.SolMod d b e N p)
  (hq : TwiceCube.SolMod d b e N q) : TwiceCube.SolMod d b e N (p * q)
```

- `TwiceCube.sol_all` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sol_all {d b e N : ℤ} (hdb : d * b = 2 ∨ d * b = 4) {r v k : ℕ} (h : (N - TwiceCube.form d b e r v k) % 8 = 1)
  (q : ℕ) (hq : 0 < q) : TwiceCube.SolMod d b e N q
```

- `TwiceCube.make_local` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.make_local {d b e s : ℤ} {n q : ℕ} (hsol : TwiceCube.SolMod d b e (↑n) q) (hq : 0 < q) (hdb : d * b = s)
  (hde : d * e = 8) (hd : d ≤ 4) : TwiceCube.LocalRep s n q
```

- `TwiceCube.local_twice` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.local_twice {n q : ℕ} (hn : n % 4 = 2) (hq : 0 < q) : TwiceCube.LocalRep 2 n q
```

- `TwiceCube.local_four` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.local_four {n q : ℕ} (hn : n % 2 = 1) (hq : 0 < q) : TwiceCube.LocalRep 4 n q
```

- `TwiceCube.local_solubility` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.local_solubility (m : ℕ) (hm : 2 ∣ m) (h8 : ¬8 ∣ m) (q : ℕ) (hq : 0 < q) : TwiceCube.LocalRep 2 m q
```

- `TwiceCube.mask_hit` · line 544 · verified · axioms `Quot.sound`, `propext`

```lean
TwiceCube.mask_hit {n : ℕ} (he : 2 ∣ n) (h8 : ¬8 ∣ n) (j : ℕ) (hn : n < 8 * 2 ^ j) : (TwiceCube.mask j).testBit n = true
```

- `TwiceCube.square_hit` · line 563 · verified · axioms `Quot.sound`, `propext`

```lean
TwiceCube.square_hit {n i : ℕ} (h : (TwiceCube.squares i).testBit n = true) : ∃ w, n = w ^ 2
```

- `TwiceCube.cover_hit` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cover_hit {i n : ℕ} {L : List ℕ} (h : (TwiceCube.cover (TwiceCube.squares i) L).testBit n = true) :
  TwiceCube.Rep 2 n
```

- `TwiceCube.certify` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.certify {i j : ℕ} {L : List ℕ}
  (h : TwiceCube.cover (TwiceCube.squares i) L &&& TwiceCube.mask j = TwiceCube.mask j) {n : ℕ} (he : 2 ∣ n)
  (h8 : ¬8 ∣ n) (hn : n < 8 * 2 ^ j) : TwiceCube.Rep 2 n
```

- `TwiceCube.exact_small` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.exact_small {m : ℕ} (h2 : 2 ∣ m) (h8 : ¬8 ∣ m) (hm : m < 131072) : TwiceCube.Rep 2 m
```

- `TwiceCube.last_le` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.last_le {P : ℕ → ℕ} {R : ℕ} (h0 : P 0 ≤ R) (h : R < P (R + 1)) : ∃ k, P k ≤ R ∧ R < P (k + 1)
```

- `TwiceCube.greedy_poly` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.greedy_poly {a b c d e f T R : ℕ} (hT : 0 < T) (hr : R ≤ T ^ 3) (ha : 1 ≤ a) (ha' : a ≤ 1024) (hb : b ≤ 1536)
  (hc : c ≤ 768) (hd : 64 ≤ d) (hd' : d ≤ 1024) (he : e ≤ 256) (hf : f ≤ R) :
  ∃ j t, TwiceCube.poly a b c d e f j t ≤ R ∧ R ≤ TwiceCube.poly a b c d e f j t + 30000 * T ∧ t ≤ 14 * T
```

- `TwiceCube.fill_square` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.fill_square {T L a : ℕ} (hT : 0 < T) (h : L ≤ 120003 * T ^ 4) (ha : a = 1 ∨ a = 2) :
  ∃ i, L < (4 * i + a) ^ 2 ∧ (4 * i + a) ^ 2 ≤ L + 5000 * T ^ 2
```

- `TwiceCube.near_norm` · line 861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.near_norm {T m x y z u : ℕ} (hT : 0 < T) (hm : m ≤ T ^ 6) (hlo : x + y + z + 2 ≤ m.sqrt)
  (hhi : m.sqrt ≤ x + y + z + 2 + 30000 * T) (hxz : x + z + 2 ≤ 2000 * T) (hu : u = 1 ∨ u = 2) :
  ∃ i, m < (4 * i + u) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ (4 * i + u) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ≤ m + 5000 * T ^ 2
```

- `TwiceCube.above_poly` · line 896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.above_poly {T m : ℕ} (hT : 0 < T) (hm : m ≤ T ^ 6) (hm0 : 131072 ≤ m) (a b c d e f g h l s u p q : ℕ)
  (hcoef :
    1 ≤ a ∧
      a ≤ 1024 ∧
        b ≤ 1536 ∧
          c ≤ 768 ∧
            64 ≤ d ∧ d ≤ 1024 ∧ e + g + l ≤ 256 ∧ f + h + s + 2 ≤ 200 ∧ g + l ≤ 96 ∧ 0 < h ∧ 0 < q ∧ (u = 1 ∨ u = 2))
  (hres :
    ∀ (i j t : ℕ),
      ((4 * i + u) ^ 2 + (g * t + h) ^ 2 + TwiceCube.poly a b c d e f j t ^ 2 + (l * t + s) ^ 2) % 8 = m % 8)
  (hcube :
    ∀ (j t : ℕ),
      have x := ↑(g * t + h);
      have y := ↑(TwiceCube.poly a b c d e f j t);
      have z := -↑(l * t + s);
      x * y + 2 * y * z + 4 * z * x = 2 * ↑(p * j + q) ^ 3) :
  TwiceCube.Above m T
```

- `TwiceCube.approximate` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.approximate {T m : ℕ} (hT : 0 < T) (hm : m ≤ T ^ 6) (hm0 : 131072 ≤ m) (h2 : 2 ∣ m) (h8 : ¬8 ∣ m) :
  TwiceCube.Above m T
```

- `TwiceCube.gcd_split` · line 987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.gcd_split {x y : ℤ} (hn : x ≠ 0 ∨ y ≠ 0) : ∃ g a b, 0 < g ∧ x = g * a ∧ y = g * b ∧ IsCoprime a b
```

- `TwiceCube.root_matrix` · line 1003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.root_matrix {a g h B : ℤ} (ha : 0 < a) (hh : IsCoprime h B) (hd : a ∣ g * h ^ 3 + B ^ 2) :
  ∃ k t j, 0 ≤ k ∧ k < a ∧ B = k * h + a * t ∧ a * j = g * h + k ^ 2
```

- `TwiceCube.determinant_descent` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.determinant_descent {u v z c : ℤ} (hu : 0 < u) (hc : 0 ≤ c) (he : u * v = 2 * (c ^ 3 + (2 * z) ^ 2)) :
  TwiceCube.MatrixData u v z c
```

- `TwiceCube.determinant_ascent` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.determinant_ascent {u v z c : ℤ} (h : TwiceCube.MatrixData u v z c) : u * v = 2 * (c ^ 3 + (2 * z) ^ 2)
```

- `TwiceCube.cubic_bound` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cubic_bound {m : ℕ} {w x y z c : ℤ} (hx : x ≠ 0) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑m)
  (hc : x * y + 2 * y * z + 4 * z * x = 2 * c ^ 3) : 4 * c ^ 3 < 5 * ↑m
```

- `TwiceCube.search_of_rep` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.search_of_rep {m : ℕ} (h : TwiceCube.Rep 2 m) : TwiceCube.Search m
```

- `TwiceCube.search_iff` · line 1108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.search_iff {m : ℕ} : TwiceCube.Rep 2 m ↔ TwiceCube.Search m
```

- `TwiceCube.sixth_multiple` · line 1120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sixth_multiple {m r : ℕ} (hr : 0 < r) (h : TwiceCube.Rep 2 m) : TwiceCube.Rep 2 (r ^ 6 * m)
```

- `TwiceCube.shift_sixth` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.shift_sixth {s x y z : ℤ} {c w r m : ℕ} (hx : 0 < x) (hr : 0 < r)
  (hc : x * y + 2 * y * z + 4 * z * x = s * ↑c ^ 3) (hn : ↑m = ↑w ^ 2 + ↑r ^ 6 * (x ^ 2 + y ^ 2 + z ^ 2)) :
  TwiceCube.Rep s m
```

- `TwiceCube.of_square_scaled` · line 1138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_square_scaled {n r : ℕ} {D : ℤ} (hr : 0 < r) (hs : ∀ (s : ℤ), TwiceCube.Rep s n) :
  TwiceCube.Rep D (r ^ 2 * n)
```

- `TwiceCube.binary_rep` · line 1154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.binary_rep {m : ℕ} (hm : 0 < m) (h : TwiceCube.Binary m) : TwiceCube.Rep 2 m
```

- `TwiceCube.reduction` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.reduction : OMA.R_oeis_a273875_R2.H2 ↔ ∀ (m : ℕ), TwiceCube.Residual m → TwiceCube.Search m
```

- `TwiceCube.cone_of_zero` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cone_of_zero {m : ℕ} {u v z : ℤ} (hu : 0 < u) (hne : u ≠ 2 * z) (he : u * v = 2 * (0 ^ 3 + (2 * z) ^ 2))
  (hs : IsSquare (↑m - (u - 2 * z) ^ 2 - (v - 4 * z) ^ 2 - z ^ 2)) : TwiceCube.Cone m
```

- `TwiceCube.cone_rep` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cone_rep {m : ℕ} (h : TwiceCube.Cone m) (b : ℤ) : TwiceCube.Rep b m
```

- `TwiceCube.positive_iff` · line 1260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.positive_iff {m : ℕ} (hz : ¬TwiceCube.Cone m) : TwiceCube.Search m ↔ TwiceCube.PositiveSearch m
```

- `TwiceCube.remaining_iff` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.remaining_iff :
  OMA.R_oeis_a273875_R2.H2 ↔ ∀ (m : ℕ), TwiceCube.Residual m → ¬TwiceCube.Cone m → TwiceCube.PositiveSearch m
```

- `TwiceCube.simple_product` · line 1299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.simple_product {d b u v l : ℤ} {c : ℕ} (h : TwiceCube.SimplePair d b u v l c) :
  u * v = d * (b * ↑c ^ 3 + l ^ 2)
```

- `TwiceCube.simple_rep` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.simple_rep {m : ℕ} (h : TwiceCube.Simple m) : TwiceCube.Rep 2 m
```

- `TwiceCube.final_reduction` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.final_reduction :
  OMA.R_oeis_a273875_R2.H2 ↔
    ∀ (m : ℕ), TwiceCube.Residual m → ¬TwiceCube.Cone m → ¬TwiceCube.Simple m → TwiceCube.PositiveSearch m
```

- `TwiceCube.sporadic_rep` · line 1338 · verified · axioms `propext`

```lean
TwiceCube.sporadic_rep {m : ℕ} (hm : m ∈ TwiceCube.sporadic) : TwiceCube.Rep 2 m
```

### [`queries.lean`](lean/unverified/queries.lean)

**unverified — fails.**

First error

> Unknown constant `IsCoprime.of_dvd_left`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `TwiceCube.zero_sq_mod_three` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.zero_sq_mod_three (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1
```

- `TwiceCube.three_sq` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.three_sq {a : ℤ} (h : 3 ∣ a ^ 2) : 3 ∣ a
```

- `TwiceCube.root_unit` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.root_unit {w x y z s : ℤ} {m c : ℕ} (hm : 3 ∣ m) (h9 : ¬9 ∣ m) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑m)
  (hc : x * y + 2 * y * z + 4 * z * x = s * ↑c ^ 3) : ¬3 ∣ c
```

- `TwiceCube.sq_parity` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sq_parity (v : ℤ) : v ^ 2 % 4 = v % 2
```

- `TwiceCube.halve_iff` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.halve_iff (n : ℕ) : TwiceCube.Rep 2 (4 * n) ↔ TwiceCube.Rep 4 n
```

- `TwiceCube.split_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.split_iff : OMA.R_oeis_a273875_R2.H2 ↔ ∀ (n : ℕ), Odd n → TwiceCube.Rep 2 (2 * n) ∧ TwiceCube.Rep 4 n
```

- `TwiceCube.small_lattice_vector` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.small_lattice_vector {n : ℕ} (hn : 0 < n) {D : ℤ} (hd : 0 < D) (hr : IsSquare (-↑D)) {k l : ℕ}
  (hk : n < (k + 1) * (l + 1)) :
  ∃ a b, 0 < a ^ 2 + D * b ^ 2 ∧ ↑n ∣ a ^ 2 + D * b ^ 2 ∧ a ^ 2 + D * b ^ 2 ≤ ↑k ^ 2 + D * ↑l ^ 2
```

- `TwiceCube.norm_two` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.norm_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-2)) : ∃ a b, a ^ 2 + 2 * b ^ 2 = ↑n
```

- `TwiceCube.of_signed` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_signed {s w x y z : ℤ} {n c : ℕ} (hx : x ≠ 0) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑n)
  (hc : x * y + 2 * y * z + 4 * z * x = s * ↑c ^ 3) : TwiceCube.Rep s n
```

- `TwiceCube.of_pair` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_pair {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ} (he : a ^ 2 + b ^ 2 = ↑n) : TwiceCube.Rep s n
```

- `TwiceCube.of_norm_two` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_norm_two {s : ℤ} {n : ℕ} (hn : 0 < n) (h3 : n % 3 = 1) {a b : ℤ} (he : a ^ 2 + 2 * b ^ 2 = ↑n) :
  TwiceCube.Rep s n
```

- `TwiceCube.of_neg_two_square` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_neg_two_square {s : ℤ} {n : ℕ} (h3 : n % 3 = 1) (hr : IsSquare (-2)) : TwiceCube.Rep s n
```

- `TwiceCube.aniso_dvd` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.aniso_dvd {p : ℕ} (hp : TwiceCube.Aniso p) {a b : ℤ} (h : ↑p ∣ a ^ 2 + 22 * b ^ 2) : ↑p ∣ a ∧ ↑p ∣ b
```

- `TwiceCube.aniso_absent` · line 198 · verified · axioms `Quot.sound`, `propext`

```lean
TwiceCube.aniso_absent {p n : ℕ} (hp : TwiceCube.Aniso p) (h1 : 1 < p) (hr : IsSquare (-22)) : ¬p ∣ n
```

- `TwiceCube.aniso_sq_dvd` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.aniso_sq_dvd {p : ℕ} (hp : TwiceCube.Aniso p) {t a b : ℤ} (he : a ^ 2 + 22 * b ^ 2 = t) (h : ↑p ∣ t) :
  ↑p ^ 2 ∣ t
```

- `TwiceCube.rect_bound` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.rect_bound (n : ℕ) : n < ((4 * n).sqrt + 1) * ((n / 4).sqrt + 1)
```

- `TwiceCube.norm_twenty_two` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.norm_twenty_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-22)) :
  ∃ a b, a ^ 2 + 22 * b ^ 2 = ↑n ∨ a ^ 2 + 22 * b ^ 2 = 2 * ↑n
```

- `TwiceCube.sq_sixteen` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sq_sixteen (a : ℤ) : a ^ 2 % 16 = 0 ∨ a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 4 ∨ a ^ 2 % 16 = 9
```

- `TwiceCube.of_norm_twenty_two` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_norm_twenty_two {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ} (he : a ^ 2 + 22 * b ^ 2 = ↑n) : TwiceCube.Rep s n
```

- `TwiceCube.of_neg_twenty_two_square` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 7) (hr : IsSquare (-22)) :
  TwiceCube.Rep s n
```

- `TwiceCube.twice_of_neg_twenty_two_square` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.twice_of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 5) (hr : IsSquare (-22)) :
  TwiceCube.Rep s (2 * n)
```

- `TwiceCube.twice_prime` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.twice_prime {p : ℕ} (hp : Nat.Prime p) (h : p % 4 = 1 ∨ p % 24 = 11) : TwiceCube.Rep 2 (2 * p)
```

- `TwiceCube.four_prime` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.four_prime {p : ℕ} (hp : Nat.Prime p) (h : p % 4 = 1 ∨ p % 24 = 19) : TwiceCube.Rep 2 (4 * p)
```

- `TwiceCube.lift_odd_sq` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.lift_odd_sq {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {a N : ℤ} (ha : ↑a ≠ 0) (h : ↑p ∣ N - a ^ 2) (j : ℕ) :
  ∃ w, ↑p ^ j ∣ N - w ^ 2
```

- `TwiceCube.lift_two_sq` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.lift_two_sq {N : ℤ} (h : N % 8 = 1) (j : ℕ) : ∃ w, 2 ^ j ∣ N - w ^ 2
```

- `TwiceCube.field_norm` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.field_norm {p : ℕ} [Fact (Nat.Prime p)] (d b N : ZMod p) (hd : d ≠ 0) (hb : b ≠ 0) :
  ∃ w r v, w ≠ 0 ∧ w ^ 2 + (d * r) ^ 2 + (b * r ^ 2 * v ^ 3) ^ 2 = N
```

- `TwiceCube.odd_prime_sol` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.odd_prime_sol {d b e N : ℤ} {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hd : ↑d ≠ 0) (hb : ↑b ≠ 0) (j : ℕ) :
  TwiceCube.SolMod d b e N (p ^ j)
```

- `TwiceCube.two_prime_sol` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.two_prime_sol {d b e N : ℤ} {r v k : ℕ} (h : (N - TwiceCube.form d b e r v k) % 8 = 1) (j : ℕ) :
  TwiceCube.SolMod d b e N (2 ^ j)
```

- `TwiceCube.form_congr` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.form_congr {d b e : ℤ} {q w r v k W R V K : ℕ} (hw : w ≡ W [MOD q]) (hr : r ≡ R [MOD q]) (hv : v ≡ V [MOD q])
  (hk : k ≡ K [MOD q]) : ↑w ^ 2 + TwiceCube.form d b e r v k ≡ ↑W ^ 2 + TwiceCube.form d b e R V K [ZMOD ↑q]
```

- `TwiceCube.sol_mul` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sol_mul {d b e N : ℤ} {p q : ℕ} (h : p.Coprime q) (hp : TwiceCube.SolMod d b e N p)
  (hq : TwiceCube.SolMod d b e N q) : TwiceCube.SolMod d b e N (p * q)
```

- `TwiceCube.sol_all` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sol_all {d b e N : ℤ} (hdb : d * b = 2 ∨ d * b = 4) {r v k : ℕ} (h : (N - TwiceCube.form d b e r v k) % 8 = 1)
  (q : ℕ) (hq : 0 < q) : TwiceCube.SolMod d b e N q
```

- `TwiceCube.make_local` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.make_local {d b e s : ℤ} {n q : ℕ} (hsol : TwiceCube.SolMod d b e (↑n) q) (hq : 0 < q) (hdb : d * b = s)
  (hde : d * e = 8) (hd : d ≤ 4) : TwiceCube.LocalRep s n q
```

- `TwiceCube.local_twice` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.local_twice {n q : ℕ} (hn : n % 4 = 2) (hq : 0 < q) : TwiceCube.LocalRep 2 n q
```

- `TwiceCube.local_four` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.local_four {n q : ℕ} (hn : n % 2 = 1) (hq : 0 < q) : TwiceCube.LocalRep 4 n q
```

- `TwiceCube.local_solubility` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.local_solubility (m : ℕ) (hm : 2 ∣ m) (h8 : ¬8 ∣ m) (q : ℕ) (hq : 0 < q) : TwiceCube.LocalRep 2 m q
```

- `TwiceCube.mask_hit` · line 544 · verified · axioms `Quot.sound`, `propext`

```lean
TwiceCube.mask_hit {n : ℕ} (he : 2 ∣ n) (h8 : ¬8 ∣ n) (j : ℕ) (hn : n < 8 * 2 ^ j) : (TwiceCube.mask j).testBit n = true
```

- `TwiceCube.square_hit` · line 563 · verified · axioms `Quot.sound`, `propext`

```lean
TwiceCube.square_hit {n i : ℕ} (h : (TwiceCube.squares i).testBit n = true) : ∃ w, n = w ^ 2
```

- `TwiceCube.cover_hit` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cover_hit {i n : ℕ} {L : List ℕ} (h : (TwiceCube.cover (TwiceCube.squares i) L).testBit n = true) :
  TwiceCube.Rep 2 n
```

- `TwiceCube.certify` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.certify {i j : ℕ} {L : List ℕ}
  (h : TwiceCube.cover (TwiceCube.squares i) L &&& TwiceCube.mask j = TwiceCube.mask j) {n : ℕ} (he : 2 ∣ n)
  (h8 : ¬8 ∣ n) (hn : n < 8 * 2 ^ j) : TwiceCube.Rep 2 n
```

- `TwiceCube.exact_small` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.exact_small {m : ℕ} (h2 : 2 ∣ m) (h8 : ¬8 ∣ m) (hm : m < 131072) : TwiceCube.Rep 2 m
```

- `TwiceCube.last_le` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.last_le {P : ℕ → ℕ} {R : ℕ} (h0 : P 0 ≤ R) (h : R < P (R + 1)) : ∃ k, P k ≤ R ∧ R < P (k + 1)
```

- `TwiceCube.greedy_poly` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.greedy_poly {a b c d e f T R : ℕ} (hT : 0 < T) (hr : R ≤ T ^ 3) (ha : 1 ≤ a) (ha' : a ≤ 1024) (hb : b ≤ 1536)
  (hc : c ≤ 768) (hd : 64 ≤ d) (hd' : d ≤ 1024) (he : e ≤ 256) (hf : f ≤ R) :
  ∃ j t, TwiceCube.poly a b c d e f j t ≤ R ∧ R ≤ TwiceCube.poly a b c d e f j t + 30000 * T ∧ t ≤ 14 * T
```

- `TwiceCube.fill_square` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.fill_square {T L a : ℕ} (hT : 0 < T) (h : L ≤ 120003 * T ^ 4) (ha : a = 1 ∨ a = 2) :
  ∃ i, L < (4 * i + a) ^ 2 ∧ (4 * i + a) ^ 2 ≤ L + 5000 * T ^ 2
```

- `TwiceCube.near_norm` · line 861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.near_norm {T m x y z u : ℕ} (hT : 0 < T) (hm : m ≤ T ^ 6) (hlo : x + y + z + 2 ≤ m.sqrt)
  (hhi : m.sqrt ≤ x + y + z + 2 + 30000 * T) (hxz : x + z + 2 ≤ 2000 * T) (hu : u = 1 ∨ u = 2) :
  ∃ i, m < (4 * i + u) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ (4 * i + u) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ≤ m + 5000 * T ^ 2
```

- `TwiceCube.above_poly` · line 896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.above_poly {T m : ℕ} (hT : 0 < T) (hm : m ≤ T ^ 6) (hm0 : 131072 ≤ m) (a b c d e f g h l s u p q : ℕ)
  (hcoef :
    1 ≤ a ∧
      a ≤ 1024 ∧
        b ≤ 1536 ∧
          c ≤ 768 ∧
            64 ≤ d ∧ d ≤ 1024 ∧ e + g + l ≤ 256 ∧ f + h + s + 2 ≤ 200 ∧ g + l ≤ 96 ∧ 0 < h ∧ 0 < q ∧ (u = 1 ∨ u = 2))
  (hres :
    ∀ (i j t : ℕ),
      ((4 * i + u) ^ 2 + (g * t + h) ^ 2 + TwiceCube.poly a b c d e f j t ^ 2 + (l * t + s) ^ 2) % 8 = m % 8)
  (hcube :
    ∀ (j t : ℕ),
      have x := ↑(g * t + h);
      have y := ↑(TwiceCube.poly a b c d e f j t);
      have z := -↑(l * t + s);
      x * y + 2 * y * z + 4 * z * x = 2 * ↑(p * j + q) ^ 3) :
  TwiceCube.Above m T
```

- `TwiceCube.approximate` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.approximate {T m : ℕ} (hT : 0 < T) (hm : m ≤ T ^ 6) (hm0 : 131072 ≤ m) (h2 : 2 ∣ m) (h8 : ¬8 ∣ m) :
  TwiceCube.Above m T
```

- `TwiceCube.gcd_split` · line 987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.gcd_split {x y : ℤ} (hn : x ≠ 0 ∨ y ≠ 0) : ∃ g a b, 0 < g ∧ x = g * a ∧ y = g * b ∧ IsCoprime a b
```

- `TwiceCube.root_matrix` · line 1003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.root_matrix {a g h B : ℤ} (ha : 0 < a) (hh : IsCoprime h B) (hd : a ∣ g * h ^ 3 + B ^ 2) :
  ∃ k t j, 0 ≤ k ∧ k < a ∧ B = k * h + a * t ∧ a * j = g * h + k ^ 2
```

- `TwiceCube.determinant_descent` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.determinant_descent {u v z c : ℤ} (hu : 0 < u) (hc : 0 ≤ c) (he : u * v = 2 * (c ^ 3 + (2 * z) ^ 2)) :
  TwiceCube.MatrixData u v z c
```

- `TwiceCube.determinant_ascent` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.determinant_ascent {u v z c : ℤ} (h : TwiceCube.MatrixData u v z c) : u * v = 2 * (c ^ 3 + (2 * z) ^ 2)
```

- `TwiceCube.cubic_bound` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cubic_bound {m : ℕ} {w x y z c : ℤ} (hx : x ≠ 0) (hn : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑m)
  (hc : x * y + 2 * y * z + 4 * z * x = 2 * c ^ 3) : 4 * c ^ 3 < 5 * ↑m
```

- `TwiceCube.search_of_rep` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.search_of_rep {m : ℕ} (h : TwiceCube.Rep 2 m) : TwiceCube.Search m
```

- `TwiceCube.search_iff` · line 1108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.search_iff {m : ℕ} : TwiceCube.Rep 2 m ↔ TwiceCube.Search m
```

- `TwiceCube.sixth_multiple` · line 1120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.sixth_multiple {m r : ℕ} (hr : 0 < r) (h : TwiceCube.Rep 2 m) : TwiceCube.Rep 2 (r ^ 6 * m)
```

- `TwiceCube.shift_sixth` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.shift_sixth {s x y z : ℤ} {c w r m : ℕ} (hx : 0 < x) (hr : 0 < r)
  (hc : x * y + 2 * y * z + 4 * z * x = s * ↑c ^ 3) (hn : ↑m = ↑w ^ 2 + ↑r ^ 6 * (x ^ 2 + y ^ 2 + z ^ 2)) :
  TwiceCube.Rep s m
```

- `TwiceCube.of_square_scaled` · line 1138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.of_square_scaled {n r : ℕ} {D : ℤ} (hr : 0 < r) (hs : ∀ (s : ℤ), TwiceCube.Rep s n) :
  TwiceCube.Rep D (r ^ 2 * n)
```

- `TwiceCube.binary_rep` · line 1154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.binary_rep {m : ℕ} (hm : 0 < m) (h : TwiceCube.Binary m) : TwiceCube.Rep 2 m
```

- `TwiceCube.reduction` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.reduction : OMA.R_oeis_a273875_R2.H2 ↔ ∀ (m : ℕ), TwiceCube.Residual m → TwiceCube.Search m
```

- `TwiceCube.cone_of_zero` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cone_of_zero {m : ℕ} {u v z : ℤ} (hu : 0 < u) (hne : u ≠ 2 * z) (he : u * v = 2 * (0 ^ 3 + (2 * z) ^ 2))
  (hs : IsSquare (↑m - (u - 2 * z) ^ 2 - (v - 4 * z) ^ 2 - z ^ 2)) : TwiceCube.Cone m
```

- `TwiceCube.cone_rep` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.cone_rep {m : ℕ} (h : TwiceCube.Cone m) (b : ℤ) : TwiceCube.Rep b m
```

- `TwiceCube.positive_iff` · line 1260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.positive_iff {m : ℕ} (hz : ¬TwiceCube.Cone m) : TwiceCube.Search m ↔ TwiceCube.PositiveSearch m
```

- `TwiceCube.remaining_iff` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.remaining_iff :
  OMA.R_oeis_a273875_R2.H2 ↔ ∀ (m : ℕ), TwiceCube.Residual m → ¬TwiceCube.Cone m → TwiceCube.PositiveSearch m
```

- `TwiceCube.simple_product` · line 1299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.simple_product {d b u v l : ℤ} {c : ℕ} (h : TwiceCube.SimplePair d b u v l c) :
  u * v = d * (b * ↑c ^ 3 + l ^ 2)
```

- `TwiceCube.simple_rep` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.simple_rep {m : ℕ} (h : TwiceCube.Simple m) : TwiceCube.Rep 2 m
```

- `TwiceCube.final_reduction` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwiceCube.final_reduction :
  OMA.R_oeis_a273875_R2.H2 ↔
    ∀ (m : ℕ), TwiceCube.Residual m → ¬TwiceCube.Cone m → ¬TwiceCube.Simple m → TwiceCube.PositiveSearch m
```

- `TwiceCube.sporadic_rep` · line 1338 · verified · axioms `propext`

```lean
TwiceCube.sporadic_rep {m : ℕ} (hm : m ∈ TwiceCube.sporadic) : TwiceCube.Rep 2 m
```

### [`scout-oeis-a273875.R2.H2.lean`](lean/unverified/scout-oeis-a273875.R2.H2.lean)

**unverified — fails.**

First error

> unsolved goals
> m : ℕ
> hcone : ¬TwiceCube.Cone m
> hsimple : ¬TwiceCube.Simple m
> he : 2 ∣ m
> h8 : ¬8 ∣ m
> hlarge : 131072 ≤ m
> hbinary : ¬TwiceCube.Binary m
> hfree : ∀ (r : ℕ), 1 < r → ¬r ^ 6 ∣ m
> ⊢ TwiceCube.PositiveSearch m

- `zero_sq_mod_three` · line 16 · unverified · axioms unavailable

```lean
lemma zero_sq_mod_three (a : ℤ) : a^2 % 3 = 0 ∨ a^2 % 3 = 1
```

- `three_sq` · line 22 · unverified · axioms unavailable

```lean
lemma three_sq {a : ℤ} (h : 3 ∣ a^2) : 3 ∣ a
```

- `root_unit` · line 25 · unverified · axioms unavailable

```lean
lemma root_unit {w x y z s : ℤ} {m c : ℕ}
    (hm : 3 ∣ m) (h9 : ¬9 ∣ m) (hn : w^2+x^2+y^2+z^2 = (m:ℤ))
    (hc : x*y+2*y*z+4*z*x = s*(c:ℤ)^3) : ¬3 ∣ c
```

- `sq_parity` · line 51 · unverified · axioms unavailable

```lean
lemma sq_parity (v : ℤ) : v^2 % 4 = v % 2
```

- `halve_iff` · line 54 · unverified · axioms unavailable

```lean
lemma halve_iff (n : ℕ) : Rep 2 (4*n) ↔ Rep 4 n
```

- `split_iff` · line 85 · unverified · axioms unavailable

```lean
lemma split_iff : OMA.R_oeis_a273875_R2.H2 ↔
    ∀ n : ℕ, Odd n → Rep 2 (2*n) ∧ Rep 4 n
```

- `small_lattice_vector` · line 99 · unverified · axioms unavailable

```lean
lemma small_lattice_vector {n : ℕ} (hn : 0 < n) {D : ℤ} (hd : 0 < D)
    (hr : IsSquare (-(D : ZMod n))) {k l : ℕ} (hk : n < (k+1)*(l+1)) :
    ∃ a b : ℤ, 0 < a^2+D*b^2 ∧ (n:ℤ) ∣ a^2+D*b^2 ∧
      a^2+D*b^2 ≤ (k:ℤ)^2+D*(l:ℤ)^2
```

- `norm_two` · line 135 · unverified · axioms unavailable

```lean
lemma norm_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-2 : ZMod n)) :
    ∃ a b : ℤ, a^2+2*b^2 = (n:ℤ)
```

- `of_signed` · line 155 · unverified · axioms unavailable

```lean
lemma of_signed {s w x y z : ℤ} {n c : ℕ} (hx : x ≠ 0)
    (hn : w^2+x^2+y^2+z^2 = (n:ℤ))
    (hc : x*y+2*y*z+4*z*x = s*(c:ℤ)^3) : Rep s n
```

- `of_pair` · line 162 · unverified · axioms unavailable

```lean
lemma of_pair {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (he : a^2+b^2 = (n:ℤ)) : Rep s n
```

- `of_norm_two` · line 173 · unverified · axioms unavailable

```lean
lemma of_norm_two {s : ℤ} {n : ℕ} (hn : 0 < n) (h3 : n % 3 = 1) {a b : ℤ}
    (he : a^2+2*b^2 = (n:ℤ)) : Rep s n
```

- `of_neg_two_square` · line 184 · unverified · axioms unavailable

```lean
lemma of_neg_two_square {s : ℤ} {n : ℕ} (h3 : n % 3 = 1)
    (hr : IsSquare (-2 : ZMod n)) : Rep s n
```

- `aniso_dvd` · line 192 · unverified · axioms unavailable

```lean
lemma aniso_dvd {p : ℕ} (hp : Aniso p) {a b : ℤ} (h : (p:ℤ) ∣ a^2+22*b^2) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b
```

- `aniso_absent` · line 199 · unverified · axioms unavailable

```lean
lemma aniso_absent {p n : ℕ} (hp : Aniso p) (h1 : 1 < p)
    (hr : IsSquare (-22 : ZMod n)) : ¬ p ∣ n
```

- `aniso_sq_dvd` · line 209 · unverified · axioms unavailable

```lean
lemma aniso_sq_dvd {p : ℕ} (hp : Aniso p) {t a b : ℤ}
    (he : a^2+22*b^2 = t) (h : (p:ℤ) ∣ t) : (p:ℤ)^2 ∣ t
```

- `rect_bound` · line 216 · unverified · axioms unavailable

```lean
lemma rect_bound (n : ℕ) : n < ((4*n).sqrt+1)*((n/4).sqrt+1)
```

- `norm_twenty_two` · line 224 · unverified · axioms unavailable

```lean
lemma norm_twenty_two {n : ℕ} (hn : 0 < n) (hr : IsSquare (-22 : ZMod n)) :
    ∃ a b : ℤ, a^2+22*b^2 = (n:ℤ) ∨ a^2+22*b^2 = 2*(n:ℤ)
```

- `sq_sixteen` · line 262 · unverified · axioms unavailable

```lean
lemma sq_sixteen (a : ℤ) :
    a^2%16 = 0 ∨ a^2%16 = 1 ∨ a^2%16 = 4 ∨ a^2%16 = 9
```

- `of_norm_twenty_two` · line 269 · unverified · axioms unavailable

```lean
lemma of_norm_twenty_two {s : ℤ} {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (he : a^2+22*b^2 = (n:ℤ)) : Rep s n
```

- `of_neg_twenty_two_square` · line 277 · unverified · axioms unavailable

```lean
lemma of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n%8 = 1 ∨ n%8 = 7)
    (hr : IsSquare (-22 : ZMod n)) : Rep s n
```

- `twice_of_neg_twenty_two_square` · line 283 · unverified · axioms unavailable

```lean
lemma twice_of_neg_twenty_two_square {s : ℤ} {n : ℕ} (hn : n%8 = 3 ∨ n%8 = 5)
    (hr : IsSquare (-22 : ZMod n)) : Rep s (2*n)
```

- `twice_prime` · line 290 · unverified · axioms unavailable

```lean
lemma twice_prime {p : ℕ} (hp : Nat.Prime p) (h : p%4 = 1 ∨ p%24 = 11) :
    Rep 2 (2*p)
```

- `four_prime` · line 305 · unverified · axioms unavailable

```lean
lemma four_prime {p : ℕ} (hp : Nat.Prime p) (h : p%4 = 1 ∨ p%24 = 19) :
    Rep 2 (4*p)
```

- `mask_hit` · line 320 · unverified · axioms unavailable

```lean
lemma mask_hit {n : ℕ} (he : 2 ∣ n) (h8 : ¬8 ∣ n) (j : ℕ) (hn : n < 8*2^j) :
    (mask j).testBit n = true
```

- `square_hit` · line 339 · unverified · axioms unavailable

```lean
lemma square_hit {n i : ℕ} (h : (squares i).testBit n = true) : ∃ w : ℕ, n=w^2
```

- `cover_hit` · line 360 · unverified · axioms unavailable

```lean
lemma cover_hit {i n : ℕ} {L : List ℕ}
    (h : (cover (squares i) L).testBit n = true) : Rep 2 n
```

- `certify` · line 381 · unverified · axioms unavailable

```lean
lemma certify {i j : ℕ} {L : List ℕ}
    (h : cover (squares i) L &&& mask j = mask j)
    {n : ℕ} (he : 2 ∣ n) (h8 : ¬8 ∣ n) (hn : n < 8*2^j) : Rep 2 n
```

- `exact_small` · line 573 · unverified · axioms unavailable

```lean
theorem exact_small {m : ℕ} (h2 : 2 ∣ m) (h8 : ¬8 ∣ m) (hm : m < 131072) : Rep 2 m
```

- `gcd_split` · line 578 · unverified · axioms unavailable

```lean
lemma gcd_split {x y : ℤ} (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ g a b : ℤ, 0 < g ∧ x = g*a ∧ y = g*b ∧ IsCoprime a b
```

- `root_matrix` · line 594 · unverified · axioms unavailable

```lean
lemma root_matrix {a g h B : ℤ} (ha : 0 < a) (hh : IsCoprime h B)
    (hd : a ∣ g*h^3+B^2) :
    ∃ k t j : ℤ, 0 ≤ k ∧ k < a ∧ B = k*h+a*t ∧ a*j = g*h+k^2
```

- `determinant_descent` · line 625 · unverified · axioms unavailable

```lean
lemma determinant_descent {u v z c : ℤ} (hu : 0 < u) (hc : 0 ≤ c)
    (he : u*v = 2*(c^3+(2*z)^2)) : MatrixData u v z c
```

- `determinant_ascent` · line 651 · unverified · axioms unavailable

```lean
lemma determinant_ascent {u v z c : ℤ} (h : MatrixData u v z c) :
    u*v = 2*(c^3+(2*z)^2)
```

- `cubic_bound` · line 657 · unverified · axioms unavailable

```lean
lemma cubic_bound {m : ℕ} {w x y z c : ℤ} (hx : x ≠ 0)
    (hn : w^2+x^2+y^2+z^2 = (m:ℤ)) (hc : x*y+2*y*z+4*z*x = 2*c^3) :
    4*c^3 < 5*(m:ℤ)
```

- `search_of_rep` · line 677 · unverified · axioms unavailable

```lean
lemma search_of_rep {m : ℕ} (h : Rep 2 m) : Search m
```

- `search_iff` · line 699 · unverified · axioms unavailable

```lean
lemma search_iff {m : ℕ} : Rep 2 m ↔ Search m
```

- `sixth_multiple` · line 711 · unverified · axioms unavailable

```lean
lemma sixth_multiple {m r : ℕ} (hr : 0 < r) (h : Rep 2 m) : Rep 2 (r^6*m)
```

- `shift_sixth` · line 720 · unverified · axioms unavailable

```lean
lemma shift_sixth {s x y z : ℤ} {c w r m : ℕ} (hx : 0 < x) (hr : 0 < r)
    (hc : x*y+2*y*z+4*z*x=s*(c:ℤ)^3)
    (hn : (m:ℤ)=(w:ℤ)^2+(r:ℤ)^6*(x^2+y^2+z^2)) : Rep s m
```

- `of_square_scaled` · line 729 · unverified · axioms unavailable

```lean
lemma of_square_scaled {n r : ℕ} {D : ℤ} (hr : 0 < r)
    (hs : ∀ s : ℤ, Rep s n) : Rep D (r^2*n)
```

- `binary_rep` · line 745 · unverified · axioms unavailable

```lean
lemma binary_rep {m : ℕ} (hm : 0 < m) (h : Binary m) : Rep 2 m
```

- `reduction` · line 760 · unverified · axioms unavailable

```lean
theorem reduction : OMA.R_oeis_a273875_R2.H2 ↔ ∀ m : ℕ, Residual m → Search m
```

- `cone_of_zero` · line 800 · unverified · axioms unavailable

```lean
lemma cone_of_zero {m : ℕ} {u v z : ℤ} (hu : 0 < u) (hne : u ≠ 2*z)
    (he : u*v = 2*((0:ℤ)^3+(2*z)^2))
    (hs : IsSquare ((m:ℤ)-(u-2*z)^2-(v-4*z)^2-z^2)) : Cone m
```

- `cone_rep` · line 828 · unverified · axioms unavailable

```lean
lemma cone_rep {m : ℕ} (h : Cone m) (b : ℤ) : Rep b m
```

- `positive_iff` · line 851 · unverified · axioms unavailable

```lean
lemma positive_iff {m : ℕ} (hz : ¬Cone m) : Search m ↔ PositiveSearch m
```

- `remaining_iff` · line 872 · unverified · axioms unavailable

```lean
theorem remaining_iff : OMA.R_oeis_a273875_R2.H2 ↔
    ∀ m : ℕ, Residual m → ¬ Cone m → PositiveSearch m
```

- `simple_product` · line 890 · unverified · axioms unavailable

```lean
lemma simple_product {d b u v l : ℤ} {c : ℕ} (h : SimplePair d b u v l c) :
    u*v = d*(b*(c:ℤ)^3+l^2)
```

- `simple_rep` · line 903 · unverified · axioms unavailable

```lean
lemma simple_rep {m : ℕ} (h : Simple m) : Rep 2 m
```

- `final_reduction` · line 912 · unverified · axioms unavailable

```lean
theorem final_reduction : OMA.R_oeis_a273875_R2.H2 ↔
    ∀ m : ℕ, Residual m → ¬ Cone m → ¬ Simple m → PositiveSearch m
```

- `OMA.solution` · line 924 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a273875_R2.H2
```
