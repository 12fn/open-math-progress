# oeis-a274721

A274721: a(n) is the least k such that A051903(k^2+1) = n.

[Left to Solve](https://lefttosolve.com/p/oeis-a274721) · [OEIS A274721](https://oeis.org/A274721)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:34:21Z
- Time spent · 119 min
- Outcome · checkpoint

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 48/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T13:34:21Z · checkpoint · round 1 · closeness 48 · new-lemmas 169 · continue 1 · stall 0 · 119m

**Lean files.** [`All.lean`](lean/All.lean), [`Anchor.lean`](lean/unverified/Anchor.lean), [`Api.lean`](lean/unverified/Api.lean), [`Check.lean`](lean/unverified/Check.lean), [`Check2.lean`](lean/Check2.lean), [`Checked.lean`](lean/Checked.lean), [`Det.lean`](lean/Det.lean), [`IDs.lean`](lean/unverified/IDs.lean), [`Inter.lean`](lean/Inter.lean), [`MatrixAux.lean`](lean/MatrixAux.lean), [`PellAux.lean`](lean/unverified/PellAux.lean), [`Prefix.lean`](lean/unverified/Prefix.lean), [`Q.lean`](lean/unverified/Q.lean), [`QQ.lean`](lean/unverified/QQ.lean), [`Quality.lean`](lean/Quality.lean), [`Run.lean`](lean/Run.lean), [`Square.lean`](lean/unverified/Square.lean), [`T.lean`](lean/unverified/T.lean), [`T2.lean`](lean/T2.lean), [`TaylorAux.lean`](lean/TaylorAux.lean), [`Test.lean`](lean/unverified/Test.lean), [`Trial.lean`](lean/unverified/Trial.lean), [`WCheck.lean`](lean/unverified/WCheck.lean), [`WTest.lean`](lean/WTest.lean), [`Weight.lean`](lean/unverified/Weight.lean), [`base.lean`](lean/unverified/base.lean), [`columns.lean`](lean/unverified/columns.lean), [`faster.lean`](lean/unverified/faster.lean), [`intervals.lean`](lean/unverified/intervals.lean), [`Salvage.lean`](lean/Salvage.lean), [`stage2.lean`](lean/stage2.lean)

## Lemma index

### [`All.lean`](lean/All.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

- `OMA.A274721.exclude13` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude13 {n : ℕ} (hn : 1 < n) (hd : 13 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : False
```

- `OMA.A274721.small17` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.small17 {n : ℕ} (hn : 1 < n) (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 6568 < n
```

- `OMA.A274721.reduction` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.reduction (h17 : ∀ (n x : ℕ), 6568 < n → x < 5 ^ n → 17 ^ n ∣ x ^ 2 + 1 → ¬17 ^ (n + 1) ∣ x ^ 2 + 1 → False)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.margin_nat` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin_nat {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.margin` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.oriented` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented {x n : ℕ} (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  ∃ z, z.natAbs = x ∧ OMA.A274721.J ^ n ∣ ↑z - OMA.A274721.I ∧ star OMA.A274721.J ^ n ∣ ↑z + OMA.A274721.I
```

- `OMA.A274721.oriented_dvd` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_dvd {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b) (h1 : j + s ≤ M)
  (h2 : s ≤ j + d + 1) (h3 : h ≤ n * s) (h4 : h ≤ m) : 17 ^ h ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j
```

- `OMA.A274721.oriented_bound` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_bound {X Y a b : GaussianInt} {n m M d j : ℕ} (hn : 0 < n) (hx : OMA.A274721.mag X ≤ 5 ^ n)
  (hy : OMA.A274721.mag Y ≤ 5 ^ n) (hxy : OMA.A274721.mag (X - Y) ≤ 2) (ha : OMA.A274721.mag a ≤ 5 ^ m)
  (hb : OMA.A274721.mag b ≤ 2) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j) ≤
    2 ^ (j + 2 * M) * 5 ^ (m + n * d) + 2 ^ (1 + j + d + M) * 5 ^ (n * M)
```

- `OMA.A274721.oriented_zero` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_zero {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hn : 0 < n) (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b)
  (xs : OMA.A274721.mag X ≤ 5 ^ n) (ys : OMA.A274721.mag Y ≤ 5 ^ n) (ds : OMA.A274721.mag (X - Y) ≤ 2)
  (as' : OMA.A274721.mag a ≤ 5 ^ m) (bs : OMA.A274721.mag b ≤ 2) (hs : 0 < s) (h1 : j + s ≤ M) (h2 : s ≤ j + d + 1)
  (h3 : h ≤ n * s) (h4 : h ≤ m) (h5 : 480 * s ≤ h) (h6 : 4 * (m + n * d) ≤ 7 * h) (h7 : 4 * (n * M) ≤ 7 * h)
  (h8 : M ≤ 2 * s) (h9 : j + d ≤ s) : OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j = 0
```

- `OMA.A274721.mag_sub_I` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub_I (x : ℤ) : OMA.A274721.mag (↑x - OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.mag_add_I` · line 827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_add_I (x : ℤ) : OMA.A274721.mag (↑x + OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.nonzero_plus` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.nonzero_plus (x : ℤ) : ↑x + OMA.A274721.I ≠ 0
```

- `OMA.A274721.single_identity` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_identity (X Y a b : GaussianInt) :
  OMA.A274721.tr X Y (OMA.A274721.weights a b 1) 4 1 =
    a * (X - Y) ^ 3 * (2 * X + 2 * Y) - b * (2 * X ^ 4 - 4 * Y * X ^ 3)
```

- `OMA.A274721.single_nonzero` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
  OMA.A274721.tr (↑x - OMA.A274721.I) (↑x + OMA.A274721.I)
      (OMA.A274721.weights (↑y - OMA.A274721.I) (-2 * OMA.A274721.I) 1) 4 1 ≠
    0
```

- `OMA.A274721.parameters` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.parameters {n m : ℕ} (hn : 6568 < n) (hm : 7 * n < 4 * m) (out : 2 * m < 5 * n ∨ 3 * n ≤ m) :
  ∃ s d h, 0 < s ∧ d < s ∧ h ≤ n * s ∧ h ≤ m ∧ 480 * s ≤ h ∧ 4 * (m + n * d) ≤ 7 * h ∧ 4 * (n * (2 * s - d)) ≤ 7 * h
```

- `OMA.A274721.separated17` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) (ne : x ≠ y) : 7 * n < 4 * m
```

- `OMA.A274721.unique17` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) : x = y
```

- `OMA.A274721.exception17` · line 954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception17 {n : ℕ} (e : OMA.A274721.Exception n) :
  6568 < n ∧
    OMA.S_oeis_a274721.a n < 5 ^ n ∧
      17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ OMA.S_oeis_a274721.a n ^ 2 + 1
```

- `OMA.A274721.at_most_one` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.at_most_one {n m : ℕ} (en : OMA.A274721.Exception n) (em : OMA.A274721.Exception m) : n = m
```

- `OMA.A274721.total_eq` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.total_eq (f : ℕ → ℕ) (i : ℕ) : OMA.A274721.total f i = ∑ j ∈ Finset.range i, f j
```

- `OMA.A274721.square_columns` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
  ∑ i ∈ Finset.range k, B ^ i * OMA.A274721.column d i ≡ OMA.A274721.value B d k ^ 2 [MOD B ^ k]
```

- `OMA.A274721.block_root` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ∣ OMA.A274721.value B d k ^ 2 + 1
```

- `OMA.A274721.block_size` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k) (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ≤ 1024 * OMA.A274721.value B d k ∧ 1024 * OMA.A274721.value B d k + B ^ k ≤ 1024 * B ^ k
```

- `OMA.A274721.prefix_ok` · line 1080 · verified · axioms `propext`

```lean
OMA.A274721.prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l) (ok : OMA.A274721.balanced B d l = true) :
  OMA.A274721.balanced B d k = true
```

- `OMA.A274721.block_range` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_range {d : ℕ → ℕ} {n : ℕ} (ok : OMA.A274721.balanced (17 ^ 6000000) d 10 = true) (hn : 12000000 < n)
  (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 105000000 < n
```

- `OMA.A274721.testBalanced` · line 1106 · verified · axioms `propext`

```lean
OMA.A274721.testBalanced : OMA.A274721.balanced (17 ^ 6000000) OMA.A274721.testDigits 10 = true
```

- `OMA.A274721.initial` · line 1107 · verified · axioms `propext`

```lean
OMA.A274721.initial :
  OMA.A274721.checks 17
      [2, 4, 7, 13, 23, 40, 71, 125, 220, 388, 684, 1204, 2119, 3731, 6568, 11167, 18985, 32276, 54870, 93280, 158577,
        269582, 458291, 779096, 1324464, 2251590, 3827704, 4200000, 7000000, 12000000]
      2 38 =
    true
```

- `OMA.A274721.exception_large` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_large {n : ℕ} (e : OMA.A274721.Exception n) : 105000000 < n
```

- `OMA.A274721.verified` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.limit_min` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5 ^ n) (d : 5 ^ n ∣ x ^ 2 + 1)
  (h : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n) : OMA.A274721.limit5 n ≤ x
```

- `OMA.A274721.limit_eq` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_eq {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n ↔
    OMA.S_oeis_a274721.a n = OMA.A274721.limit5 n
```

- `OMA.A274721.eligible17` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1)
  (he : ¬17 ^ (n + 1) ∣ x ^ 2 + 1) : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.exception_iff_short` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_iff_short {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ ∃ x < OMA.A274721.limit5 n, 17 ^ n ∣ x ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ x ^ 2 + 1
```

- `OMA.A274721.norm_power` · line 1205 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.norm_power (n : ℕ) : Zsqrtd.norm (OMA.A274721.J ^ n) = 17 ^ n
```

- `OMA.A274721.norm_quot` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt} (e : ↑x - OMA.A274721.I = OMA.A274721.J ^ n * c) :
  x.natAbs ^ 2 + 1 = 17 ^ n * (Zsqrtd.norm c).natAbs
```

- `OMA.A274721.criterion` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.criterion {n : ℕ} (hn : 1 < n) : OMA.A274721.Exception n ↔ ∃ c, OMA.A274721.Short n c
```

- `OMA.A274721.bezout_criterion` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.bezout_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔
    ∃ u v,
      (OMA.A274721.J ^ n).re * v + (OMA.A274721.J ^ n).im * u = -1 ∧
        ¬17 ∣ u ^ 2 + v ^ 2 ∧ 17 ^ n * (u ^ 2 + v ^ 2) ≤ ↑(OMA.A274721.limit5 n) ^ 2
```

- `OMA.A274721.PellAux.norm_sq_pow` · line 1279 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.norm_sq_pow {d : ℤ} {z : ℤ√d} (h : z.norm = -1) (n : ℕ) : (z ^ n).norm ^ 2 = 1
```

- `OMA.A274721.PellAux.im_dvd` · line 1284 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.im_dvd {d : ℤ} (z : ℤ√d) (n : ℕ) : z.im ∣ (z ^ n).im
```

- `OMA.A274721.PellAux.growth` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.growth {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
  1 ≤ (z ^ k).re ∧ ↑k * z.im ≤ (z ^ k).im
```

- `OMA.A274721.PellAux.scalar_real` · line 1305 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_real {d : ℤ} {z : ℤ√d} (h : z.norm ^ 2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `OMA.A274721.PellAux.diff_dvd` · line 1314 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.diff_dvd {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
  (eq : 17 ∣ (z ^ i).re * (z ^ j).im - (z ^ i).im * (z ^ j).re) : 17 ∣ (z ^ (j - i)).im
```

- `OMA.A274721.PellAux.scalar_index` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_index {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z ^ k).im) :
  ∃ t, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z ^ t).im
```

- `OMA.A274721.PellAux.first_terms` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.first_terms {d : ℤ} {z : ℤ√d} (hy : 17 ∣ z.im) (n : ℕ) :
  289 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧ 289 * z.im ∣ (z ^ (n + 1)).im - (↑n + 1) * z.re ^ n * z.im
```

- `OMA.A274721.PellAux.prime_step` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.prime_step {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm ^ 2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
  (div : 17 ∣ z.im) {p s : ℕ} (hp : Nat.Prime p) (eq : (z ^ p).im = 17 ^ s) : False
```

- `OMA.A274721.PellAux.index_bound` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.index_bound {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z ^ k).im = 17 ^ s) : k ≤ 18
```

- `OMA.A274721.PellAux.coe_power` · line 1463 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.coe_power {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) : ↑(g ^ n) = ↑g ^ n
```

- `OMA.A274721.PellAux.generator` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.generator {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
  ∃ g w k, Pell.IsFundamental g ∧ w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w ^ 2 = ↑g ∧ w ^ k = z
```

- `OMA.A274721.PellAux.Reduced.lo` · line 1543 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lo {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : 0 ≤ self.p
```

- `OMA.A274721.PellAux.Reduced.hi` · line 1544 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.hi {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.p ≤ a
```

- `OMA.A274721.PellAux.Reduced.lower` · line 1545 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lower {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : a - self.p < self.q
```

- `OMA.A274721.PellAux.Reduced.upper` · line 1546 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.upper {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ≤ a + self.p
```

- `OMA.A274721.PellAux.Reduced.factor` · line 1547 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.factor {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ∣ d - self.p ^ 2
```

- `OMA.A274721.PellAux.Reduced.pos` · line 1552 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.pos {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 0 < s.q
```

- `OMA.A274721.PellAux.Reduced.digit_bounds` · line 1563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2 * a
```

- `OMA.A274721.PellAux.Reduced.nxt_eq` · line 1575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.nxt = s.q * s.digit - s.p
```

- `OMA.A274721.PellAux.Reduced.nxt_bounds` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a - s.nxt < s.q ∧ s.q ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.nxt_dvd` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_dvd {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.q ∣ d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_eq` · line 1598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.den * s.q = d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_bounds` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) (hl : a ^ 2 < d)
  (hu : d < (a + 1) ^ 2) : a - s.nxt < s.den ∧ s.den ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.unique` · line 1618 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (p : s.p = t.p) (q : s.q = t.q) :
  s = t
```

- `OMA.A274721.PellAux.Reduced.digit_unique` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (e : s.nxt = t.nxt)
  (f : s.q = t.q) : s.digit ≤ t.digit
```

- `OMA.A274721.PellAux.Reduced.step_inj` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.step_inj {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  Function.Injective (OMA.A274721.PellAux.Reduced.step hl hu)
```

- `OMA.A274721.PellAux.Reduced.code_inj` · line 1648 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.code_inj {d a : ℤ} : Function.Injective OMA.A274721.PellAux.Reduced.code
```

- `OMA.A274721.PellAux.Reduced.returns` · line 1655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.returns {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n, 0 < n ∧ n ≤ (a.toNat + 1) * (2 * a.toNat) ∧ (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s
```

- `OMA.A274721.PellAux.Reduced.Rep.re` · line 1675 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.re {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 < w.re
```

- `OMA.A274721.PellAux.Reduced.Rep.im` · line 1676 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.im {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 ≤ w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.norm` · line 1677 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.norm {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  w.norm ^ 2 = s.q ^ 2
```

- `OMA.A274721.PellAux.Reduced.Rep.left` · line 1678 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ w.re - s.p * w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.right` · line 1679 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ d * w.im - s.p * w.re
```

- `OMA.A274721.PellAux.Reduced.advance` · line 1681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.advance {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧ s.q * OMA.A274721.PellAux.Reduced.size a v ≤ (2 * a + 1) * OMA.A274721.PellAux.Reduced.size a w
```

- `OMA.A274721.PellAux.Reduced.orbit` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.orbit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧ OMA.A274721.PellAux.Reduced.size a w ≤ (2 * a + 1) ^ n
```

- `OMA.A274721.PellAux.Reduced.fund_bound` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.fund_bound {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {g : Pell.Solution₁ d} (hg : Pell.IsFundamental g) : g.x ≤ ((2 * a + 1) ^ ((a.toNat + 1) * (2 * a.toNat))) ^ 2
```

- `OMA.A274721.PellAux.lucas_eq` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_eq {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ} (ha : z.re ≡ ↑a [ZMOD 289])
  (n : ℕ) :
  (z ^ n).im ≡ ↑(OMA.A274721.PellAux.lucas a n).1 [ZMOD 289] ∧
    (z ^ (n + 1)).im ≡ ↑(OMA.A274721.PellAux.lucas a n).2 [ZMOD 289]
```

- `OMA.A274721.PellAux.tiny_rank` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.tiny_rank (p : Fin 19) :
  Nat.Prime ↑p → 2 < ↑p → ↑p ≠ 3 → ∀ (a : Fin 289), (OMA.A274721.PellAux.lucas ↑a ↑p).1 ≠ 0
```

- `OMA.A274721.PellAux.lucas_small` · line 1799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_small (a n : ℕ) :
  (OMA.A274721.PellAux.lucas a n).1 < 289 ∧ (OMA.A274721.PellAux.lucas a n).2 < 289
```

- `OMA.A274721.PellAux.rank_three_dvd` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three_dvd {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : 17 ^ s ∣ (z ^ p).im) : p = 3
```

- `OMA.A274721.PellAux.rank_three` · line 1820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (e : (z ^ p).im = 17 ^ s) : p = 3
```

- `OMA.A274721.PellAux.not17` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
  ({ re := 4, im := 1 } ^ k).im ≠ 17 ^ s
```

- `OMA.A274721.PellAux.no17pell` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 0 < s) (hi : z.im = 17 ^ s) :
  False
```

- `OMA.A274721.PellAux.not17power` · line 1859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = 17 ^ s) : False
```

- `OMA.A274721.PellAux.exact_index` · line 1875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.exact_index {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z ^ k).im = 17 ^ s) : k = 1
```

- `OMA.A274721.PellAux.fundamental` · line 1913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.fundamental {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 2 ≤ s)
  (hy : z.im = 17 ^ s) : ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.PellAux.pell_bound` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  17 ^ s ≤ (2 * D.sqrt + 1) ^ ((D.sqrt + 1) * (2 * D.sqrt))
```

- `OMA.A274721.PellAux.cofactor_bound` · line 1962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  have t := (17 ^ (n % 2) * M).sqrt;
  n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.PellAux.numeric_bound` · line 1982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  6500000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.Weight.split_mod` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.split_mod {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ e f, e * f = s.q.toNat ∧ ↑e ∣ s.p - OMA.A274721.Weight.base d s.q ∧ ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.gpos` · line 2023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.1
```

- `OMA.A274721.Weight.Encodes.ipos` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.ipos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.1
```

- `OMA.A274721.Weight.Encodes.kpos` · line 2025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.kpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.2
```

- `OMA.A274721.Weight.Encodes.eq` · line 2026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.eq {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : c.1 * c.2.1 * f = s.q.toNat
```

- `OMA.A274721.Weight.Encodes.gcd` · line 2027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gcd {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : (c.1 * c.2.1).gcd f = c.1
```

- `OMA.A274721.Weight.Encodes.left` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑(c.1 * c.2.1) ∣ s.p - OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.right` · line 2029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.rem` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.rem {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r = (a - s.p).toNat / (c.1 * c.2.1).lcm f
```

- `OMA.A274721.Weight.Encodes.low` · line 2031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.low {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r < c.1
```

- `OMA.A274721.Weight.Encodes.last` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.last {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : f = c.2.2 + r
```

- `OMA.A274721.Weight.enc` · line 2034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.enc {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : ∃ c f r, OMA.A274721.Weight.Encodes s c f r
```

- `OMA.A274721.Weight.same` · line 2058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.same {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f u r v : ℕ}
  (h : OMA.A274721.Weight.Encodes s c f r) (j : OMA.A274721.Weight.Encodes t c u v) : s = t
```

- `OMA.A274721.Weight.triple_inj` · line 2102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.triple_inj {d a : ℤ} : Function.Injective OMA.A274721.Weight.triple
```

- `OMA.A274721.Weight.in_box` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.in_box {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  OMA.A274721.Weight.triple s ∈ OMA.A274721.Weight.box (2 * a.toNat + 1) ∧
    OMA.A274721.Weight.mass (OMA.A274721.Weight.triple s) ≤ s.q.toNat
```

- `OMA.A274721.Weight.log_aux` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.log (y / x) ≤ y - x
```

- `OMA.A274721.Weight.sum_cost_aux` · line 2142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
  ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ R ∧
    (↑n ≤ R → ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ ↑n * Real.log (R / ↑n) + ↑n)
```

- `OMA.A274721.Weight.fee_total` · line 2175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.fee_total (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.Weight.box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.step_cost` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.step_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a v) ≤
          Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) +
            OMA.A274721.Weight.fee (2 * a.toNat + 1) (OMA.A274721.Weight.triple s)
```

- `OMA.A274721.Weight.first_period` · line 2228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.first_period {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n,
    0 < n ∧
      (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s ∧
        Set.InjOn (fun i => OMA.A274721.Weight.triple ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] s))
          ↑(Finset.range n)
```

- `OMA.A274721.Weight.orbit_cost` · line 2249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.orbit_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤
          ∑ i ∈ Finset.range n,
            OMA.A274721.Weight.fee (2 * a.toNat + 1)
              (OMA.A274721.Weight.triple
                ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] (OMA.A274721.PellAux.Reduced.start ha d)))
```

- `OMA.A274721.Weight.short_unit` · line 2264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.short_unit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧ 0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.height` · line 2284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑s * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.log17` · line 2336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log17 : 8 < 3 * Real.log 17
```

- `OMA.A274721.Weight.logB` · line 2346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.logB : Real.log 600001 < 14
```

- `OMA.A274721.Weight.cofactor` · line 2355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  90000000000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.exceptional_cofactor` · line 2381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_cofactor {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ M,
    OMA.S_oeis_a274721.a n ^ 2 + 1 = 17 ^ n * M ∧
      ¬17 ∣ M ∧
        90000000000 < 17 ^ (n % 2) * M ∧
          17 ^ n * M ≤ OMA.A274721.limit5 n ^ 2 ∧
            have t := (17 ^ (n % 2) * M).sqrt;
            n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.KernelBound.shrink_pow` · line 2417 · verified · axioms `propext`

```lean
OMA.A274721.KernelBound.shrink_pow {d : ℤ} (z : ℤ√d) (n : ℕ) :
  (z ^ n).re = (OMA.A274721.KernelBound.shrink z ^ n).re ∧ (z ^ n).im = z.im * (OMA.A274721.KernelBound.shrink z ^ n).im
```

- `OMA.A274721.KernelBound.not_double` · line 2426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.not_double {d : ℤ} {z : ℤ√d} {p : ℕ} (hp : Nat.Prime p) (hz : z.norm = -1) (hy : 0 < z.im)
  (hb : 17 ∣ z.im) : ¬289 ∣ (OMA.A274721.KernelBound.shrink z ^ p).im
```

- `OMA.A274721.KernelBound.drop_factor` · line 2445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s) (div : 17 ^ s ∣ b * c) :
  17 ^ (s - 1) ∣ b
```

- `OMA.A274721.KernelBound.prime_factor_bound` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.prime_factor_bound {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (pe : 2 < p)
  (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) :
  17 ^ s ≤ 4 * z.re ^ 2 + 1
```

- `OMA.A274721.KernelBound.long_power` · line 2488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.long_power {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (hz : z.norm = -1)
  (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) (hn : (z ^ p).norm = -1) :
  17 ^ (3 * s) ≤ 16 * (z ^ p).re ^ 2
```

- `OMA.A274721.KernelBound.no_power` · line 2517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.no_power {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ k).im) (hn : (z ^ k).norm = -1)
  (short : 16 * (z ^ k).re ^ 2 < 17 ^ (3 * s)) : k = 1
```

- `OMA.A274721.KernelBound.minimal` · line 2543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.minimal {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ z.im) (short : 16 * z.re ^ 2 < 17 ^ (3 * s)) :
  ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.KernelBound.short_enough` · line 2553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5 ^ n) : 16 * ↑x ^ 2 < 17 ^ (3 * (n / 2))
```

- `OMA.A274721.KernelBound.gcd_small` · line 2570 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.gcd_small {D g : ℕ} (hd : Squarefree D) (h : g ^ 2 ∣ 2 ^ 2 * D) : g ≤ 2
```

- `OMA.A274721.KernelBound.first_coord` · line 2585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : OMA.A274721.PellAux.Reduced (↑D) a) :
  (OMA.A274721.Weight.triple s).1 ≤ 2
```

- `OMA.A274721.KernelBound.smaller_fee` · line 2610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.smaller_fee (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.KernelBound.small_box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.small_unit` · line 2634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a ^ 2 < ↑D) (hu : ↑D < (a + 1) ^ 2)
  (hd : Squarefree D) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧
      0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_height` · line 2655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n) (hx : x < 5 ^ n) (hD : Squarefree D)
  (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_large` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n) (hx : x < 5 ^ n)
  (hD : Squarefree D) (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) : 6250000000000 < D
```

- `OMA.A274721.exceptional_squarefree` · line 2750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_squarefree {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ D b,
    Squarefree D ∧
      6250000000000 < D ∧
        OMA.S_oeis_a274721.a n ^ 2 + 1 = D * (17 ^ (n / 2) * b) ^ 2 ∧
          D * (17 ^ (n / 2) * b) ^ 2 ≤ OMA.A274721.limit5 n ^ 2 ∧
            have B := 2 * D.sqrt + 1;
            ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.Quality.block_power` · line 2779 · verified · axioms `propext`

```lean
OMA.A274721.Quality.block_power {a b : ℕ} (h : 17 * a ^ 1000 < b ^ 1000) : 17 ^ 121 * a ^ 121000 < b ^ 121000
```

- `OMA.A274721.Quality.quality_base` · line 2787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.quality_base {n : ℕ} (hn : 121000 ≤ n) : 17 ^ 121 * (5 ^ 213) ^ n < (17 ^ 121) ^ n
```

- `OMA.A274721.Quality.rad_bound` · line 2795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.rad_bound {n x M : ℕ} (eq : x ^ 2 + 1 = 17 ^ n * M) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ∣ x * (17 * M)
```

- `OMA.A274721.Quality.high` · line 2802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5 ^ n) (dx : 17 ^ n ∣ x ^ 2 + 1) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121 < (x ^ 2 + 1) ^ 75
```

- `OMA.A274721.exceptional_quality` · line 2836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_quality {n : ℕ} (e : OMA.A274721.Exception n) :
  UniqueFactorizationMonoid.radical (OMA.S_oeis_a274721.a n ^ 2 * (OMA.S_oeis_a274721.a n ^ 2 + 1)) ^ 121 <
    (OMA.S_oeis_a274721.a n ^ 2 + 1) ^ 75
```

- `OMA.A274721.from_quality` · line 2842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_quality
  (h :
    ∀ (x k : ℕ),
      105000000 < k →
        17 ^ k ∣ x ^ 2 + 1 → (x ^ 2 + 1) ^ 75 ≤ UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.cancel_two` · line 2856 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.cancel_two {j x : ℕ} : 17 ^ j ∣ 2 * (↑x ^ 2 + 1) ↔ 17 ^ j ∣ x ^ 2 + 1
```

- `OMA.A274721.pell_criterion` · line 2863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.pell_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ 105000000 < n ∧ ∃ D g, OMA.A274721.PellObstruction n D g
```

- `OMA.A274721.Interpolation.theta_coeff` · line 2922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 2927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 2934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 2945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 2962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 2973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 2980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 2989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 2995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 3011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 3020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`Anchor.lean`](lean/unverified/Anchor.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `f_zero` · line 43 · unverified · axioms unavailable

```lean
theorem f_zero (j : ℤ) : f 0 j = 1
```

- `f_pascal` · line 45 · unverified · axioms unavailable

```lean
theorem f_pascal (d : ℕ) (j : ℤ) : f (d+1) j - f (d+1) (j-1) = f d j
```

- `f_rec` · line 48 · unverified · axioms unavailable

```lean
theorem f_rec (d : ℕ) (j : ℤ) : (j : GaussianInt) * f d j = (j + (d : GaussianInt)) * f d (j-1)
```

- `tr_lin` · line 71 · unverified · axioms unavailable

```lean
theorem tr_lin (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (fun i => a * g i + b * h i) m j =
    a * tr X Y g m j + b * tr X Y h m j
```

- `u_rec` · line 81 · unverified · axioms unavailable

```lean
theorem u_rec (d : ℕ) : Rec d (u d)
```

- `tr_rec` · line 88 · unverified · axioms unavailable

```lean
theorem tr_rec {d : ℕ} (hg : Rec d g) (m : ℕ) (j : ℤ) :
    (j : GaussianInt) * tr X Y g (m+1) j - (j+(d : GaussianInt)) * tr X Y g (m+1) (j-1) =
      -(↑(m+1 : ℕ) : GaussianInt) * Y * (tr X Y g m (j-1) - tr X Y g m (j-1-1))
```

- `tr_no_pair` · line 104 · unverified · axioms unavailable

```lean
theorem tr_no_pair {d : ℕ} (hg : Rec d g) (h0 : g 0 ≠ 0)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ)
    (lo : 0 ≤ j) (hi : j ≤ m) (a : tr X Y g m j = 0)
    (b : tr X Y g m (j-1) = 0) : False
```

- `tr_u_dvd` · line 128 · unverified · axioms unavailable

```lean
theorem tr_u_dvd (d m s : ℕ) (j : ℤ) (hj : j+s ≤ m) :
    X^s ∣ tr X Y (u d) m j
```

- `tr_v_dvd` · line 145 · unverified · axioms unavailable

```lean
theorem tr_v_dvd (d m s : ℕ) (j : ℤ) (hj : s ≤ j+d+1) :
    Y^s ∣ tr X Y (v d) m j
```

- `tr_pascal` · line 167 · unverified · axioms unavailable

```lean
theorem tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
    tr X Y (f (d+1)) m j - tr X Y (f (d+1)) m (j-1) = tr X Y (f d) m j
```

- `tr_constant` · line 176 · unverified · axioms unavailable

```lean
theorem tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (f 0) m j = (X-Y)^m
```

- `mag_mul` · line 184 · unverified · axioms unavailable

```lean
theorem mag_mul (a b : GaussianInt) : mag (a*b) = mag a * mag b
```

- `mag_sub` · line 187 · unverified · axioms unavailable

```lean
theorem mag_sub (a b : GaussianInt) : mag (a-b) ≤ mag a + mag b
```

- `mag_sq` · line 192 · unverified · axioms unavailable

```lean
theorem mag_sq (a : GaussianInt) : mag a ^ 2 = (a.norm : ℝ)
```

- `mag_lb` · line 196 · unverified · axioms unavailable

```lean
theorem mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ mag a
```

- `f_bound` · line 202 · unverified · axioms unavailable

```lean
theorem f_bound (d j : ℕ) : mag (f d j) ≤ (2:ℝ)^j * 2^d
```

- `tr_f_bound` · line 210 · unverified · axioms unavailable

```lean
theorem tr_f_bound {D E L : ℝ}
    (hx : mag (X-Y) ≤ D) (hy : mag Y ≤ E) (he : 2 ≤ L)
    (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D*L + E = L * (D+E/L))
    (m d j : ℕ) : mag (tr X Y (f d) m j) ≤ 2^j * L^d * (D+E/L)^m
```

- `tr_u_neg` · line 240 · unverified · axioms unavailable

```lean
theorem tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) :
    tr X Y (u d) m j = 0
```

- `tr_u_bound` · line 246 · unverified · axioms unavailable

```lean
theorem tr_u_bound {Q R : ℝ} (hx : mag X ≤ Q) (hy : mag Y ≤ Q)
    (hq : 0 ≤ Q) (hr : 3*Q ≤ 2*R)
    (m d j : ℕ) : mag (tr X Y (u d) m j) ≤ 2^j * 2^d * R^m
```

- `weights_rec` · line 270 · unverified · axioms unavailable

```lean
theorem weights_rec (a b : GaussianInt) (d : ℕ) : Rec d (weights a b d)
```

- `weights_dvd` · line 275 · unverified · axioms unavailable

```lean
theorem weights_dvd {a b : GaussianInt} {d m s : ℕ} {j : ℤ}
    (hx : X^s ∣ a) (hy : Y^s ∣ a-b) (h1 : j+s ≤ m) (h2 : s ≤ j+d+1) :
    (X*Y)^s ∣ tr X Y (weights a b d) m j
```

- `weights_bound` · line 286 · unverified · axioms unavailable

```lean
theorem weights_bound {a b : GaussianInt} (hx : mag X ≤ 169) (hy : mag Y ≤ 169)
    (hxy : mag (X-Y) ≤ 3/2) (n : ℕ) (ha : mag a ≤ 5^n) (hb : mag b ≤ 2)
    (k j : ℕ) (hj : j ≤ 2*k) :
    mag (tr X Y (weights a b k) (5*k) j) ≤
    5^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k))
```

- `rates` · line 303 · unverified · axioms unavailable

```lean
theorem rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11) :
    (5:ℝ)^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k)) <
      13^(12*k)
```

- `no_small_pair` · line 318 · unverified · axioms unavailable

```lean
theorem no_small_pair {a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (xsz : mag X ≤ 169) (ysz : mag Y ≤ 169) (dsz : mag (X-Y) ≤ 3/2)
    (prod : mag (X*Y) = 13^4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y)
    (hx : X^(3*k) ∣ a) (hy : Y^(3*k) ∣ a-b)
    (ha : mag a ≤ 5^n) (hb : mag b ≤ 2) (hab : a-b ≠ 0) : False
```

- `div_A` · line 348 · unverified · axioms unavailable

```lean
theorem div_A {x : ℤ} {k : ℕ} (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : A^(3*k) ∣ (x:GaussianInt)-I
```

- `div_B` · line 366 · unverified · axioms unavailable

```lean
theorem div_B {x : ℤ} {k : ℕ} (h : A^(3*k) ∣ (x:GaussianInt)-I) :
    B^(3*k) ∣ (x:GaussianInt)+I
```

- `mag_A` · line 375 · unverified · axioms unavailable

```lean
theorem mag_A : mag A = 169
```

- `mag_B` · line 381 · unverified · axioms unavailable

```lean
theorem mag_B : mag B = 169
```

- `exclude_signed` · line 387 · unverified · axioms unavailable

```lean
theorem exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (hx : x.natAbs < 5^n) (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : False
```

- `tail13` · line 419 · unverified · axioms unavailable

```lean
theorem tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5^n) (hd : 13^n ∣ x^2+1) :
    False
```

- `possible_prime` · line 442 · unverified · axioms unavailable

```lean
theorem possible_prime {p n x : ℕ} (hp : p.Prime) (hn : 1 < n)
    (hx : x < 5^n) (h : p^n ∣ x^2+1) : p = 5 ∨ p = 13 ∨ p = 17
```

- `max_witness` · line 463 · unverified · axioms unavailable

```lean
theorem max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0)
    (h : maxExp m = n) : ∃ p : ℕ, p.Prime ∧ p^n ∣ m ∧ ¬p^(n+1) ∣ m
```

- `eligible` · line 475 · unverified · axioms unavailable

```lean
theorem eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5^n)
    (hd : 5^n ∣ x^2+1) (he : ¬5^(n+1) ∣ x^2+1) : maxExp (x^2+1) = n
```

- `root_sum` · line 498 · unverified · axioms unavailable

```lean
theorem root_sum {p n x y : ℕ} (pr : p.Prime) (odd : 2 < p) (hn : 0 < n)
    (hx : p^n ∣ x^2+1) (hy : p^n ∣ y^2+1) (hne : x ≠ y)
    (lx : x < p^n) (ly : y < p^n) : x+y = p^n
```

- `root_exists` · line 529 · unverified · axioms unavailable

```lean
theorem root_exists (n : ℕ) : ∃ x : ℕ, 5^n ∣ x^2+1
```

- `first_root` · line 550 · unverified · axioms unavailable

```lean
theorem first_root (n : ℕ) (hn : 0 < n) :
    0 < A034939 n ∧ A034939 n < 5^n ∧ 5^n ∣ (A034939 n)^2+1
```

- `exact_five` · line 564 · unverified · axioms unavailable

```lean
theorem exact_five {n : ℕ} (hn : 1 < n) :
    ∃ x : ℕ, x < 5^n ∧ maxExp (x^2+1) = n
```

- `least_properties` · line 591 · unverified · axioms unavailable

```lean
theorem least_properties {n : ℕ} (hn : 1 < n) :
    a n < 5^n ∧ maxExp ((a n)^2+1) = n ∧ (n = 4 → a n ≤ 182)
```

- `from_five` · line 602 · unverified · axioms unavailable

```lean
theorem from_five {n : ℕ} (hn : 1 < n) (hd : 5^n ∣ (a n)^2+1) :
    a n = A034939 n ∨ a n = 5^n - A034939 n
```

- `checks_sound` · line 618 · unverified · axioms unavailable

```lean
theorem checks_sound {p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    {n : ℕ} (hn : 1 < n) (hd : p^n ∣ (a n)^2+1) (es : List ℕ)
    (s r : ℕ) (start : s ≤ n) (ok : checks p es s r = true) : ∀ e ∈ es, e < n
```

- `exclude13` · line 638 · unverified · axioms unavailable

```lean
theorem exclude13 {n : ℕ} (hn : 1 < n) (hd : 13^n ∣ (a n)^2+1) : False
```

- `small17` · line 644 · unverified · axioms unavailable

```lean
theorem small17 {n : ℕ} (hn : 1 < n) (hd : 17^n ∣ (a n)^2+1) : 6568 < n
```

- `reduction` · line 649 · unverified · axioms unavailable

```lean
theorem reduction (h17 : ∀ n x : ℕ, 6568 < n → x < 5^n → 17^n ∣ x^2+1 →
      ¬17^(n+1) ∣ x^2+1 → False) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n
```

### [`Api.lean`](lean/unverified/Api.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Check.lean`](lean/unverified/Check.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Check2.lean`](lean/Check2.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

- `OMA.A274721.exclude13` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude13 {n : ℕ} (hn : 1 < n) (hd : 13 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : False
```

- `OMA.A274721.small17` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.small17 {n : ℕ} (hn : 1 < n) (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 6568 < n
```

- `OMA.A274721.reduction` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.reduction (h17 : ∀ (n x : ℕ), 6568 < n → x < 5 ^ n → 17 ^ n ∣ x ^ 2 + 1 → ¬17 ^ (n + 1) ∣ x ^ 2 + 1 → False)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.margin_nat` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin_nat {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.margin` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.oriented` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented {x n : ℕ} (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  ∃ z, z.natAbs = x ∧ OMA.A274721.J ^ n ∣ ↑z - OMA.A274721.I ∧ star OMA.A274721.J ^ n ∣ ↑z + OMA.A274721.I
```

- `OMA.A274721.oriented_dvd` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_dvd {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b) (h1 : j + s ≤ M)
  (h2 : s ≤ j + d + 1) (h3 : h ≤ n * s) (h4 : h ≤ m) : 17 ^ h ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j
```

- `OMA.A274721.oriented_bound` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_bound {X Y a b : GaussianInt} {n m M d j : ℕ} (hn : 0 < n) (hx : OMA.A274721.mag X ≤ 5 ^ n)
  (hy : OMA.A274721.mag Y ≤ 5 ^ n) (hxy : OMA.A274721.mag (X - Y) ≤ 2) (ha : OMA.A274721.mag a ≤ 5 ^ m)
  (hb : OMA.A274721.mag b ≤ 2) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j) ≤
    2 ^ (j + 2 * M) * 5 ^ (m + n * d) + 2 ^ (1 + j + d + M) * 5 ^ (n * M)
```

- `OMA.A274721.oriented_zero` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_zero {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hn : 0 < n) (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b)
  (xs : OMA.A274721.mag X ≤ 5 ^ n) (ys : OMA.A274721.mag Y ≤ 5 ^ n) (ds : OMA.A274721.mag (X - Y) ≤ 2)
  (as' : OMA.A274721.mag a ≤ 5 ^ m) (bs : OMA.A274721.mag b ≤ 2) (hs : 0 < s) (h1 : j + s ≤ M) (h2 : s ≤ j + d + 1)
  (h3 : h ≤ n * s) (h4 : h ≤ m) (h5 : 480 * s ≤ h) (h6 : 4 * (m + n * d) ≤ 7 * h) (h7 : 4 * (n * M) ≤ 7 * h)
  (h8 : M ≤ 2 * s) (h9 : j + d ≤ s) : OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j = 0
```

- `OMA.A274721.mag_sub_I` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub_I (x : ℤ) : OMA.A274721.mag (↑x - OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.mag_add_I` · line 827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_add_I (x : ℤ) : OMA.A274721.mag (↑x + OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.nonzero_plus` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.nonzero_plus (x : ℤ) : ↑x + OMA.A274721.I ≠ 0
```

- `OMA.A274721.single_identity` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_identity (X Y a b : GaussianInt) :
  OMA.A274721.tr X Y (OMA.A274721.weights a b 1) 4 1 =
    a * (X - Y) ^ 3 * (2 * X + 2 * Y) - b * (2 * X ^ 4 - 4 * Y * X ^ 3)
```

- `OMA.A274721.single_nonzero` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
  OMA.A274721.tr (↑x - OMA.A274721.I) (↑x + OMA.A274721.I)
      (OMA.A274721.weights (↑y - OMA.A274721.I) (-2 * OMA.A274721.I) 1) 4 1 ≠
    0
```

- `OMA.A274721.parameters` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.parameters {n m : ℕ} (hn : 6568 < n) (hm : 7 * n < 4 * m) (out : 2 * m < 5 * n ∨ 3 * n ≤ m) :
  ∃ s d h, 0 < s ∧ d < s ∧ h ≤ n * s ∧ h ≤ m ∧ 480 * s ≤ h ∧ 4 * (m + n * d) ≤ 7 * h ∧ 4 * (n * (2 * s - d)) ≤ 7 * h
```

- `OMA.A274721.separated17` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) (ne : x ≠ y) : 7 * n < 4 * m
```

- `OMA.A274721.unique17` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) : x = y
```

- `OMA.A274721.exception17` · line 954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception17 {n : ℕ} (e : OMA.A274721.Exception n) :
  6568 < n ∧
    OMA.S_oeis_a274721.a n < 5 ^ n ∧
      17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ OMA.S_oeis_a274721.a n ^ 2 + 1
```

- `OMA.A274721.at_most_one` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.at_most_one {n m : ℕ} (en : OMA.A274721.Exception n) (em : OMA.A274721.Exception m) : n = m
```

- `OMA.A274721.total_eq` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.total_eq (f : ℕ → ℕ) (i : ℕ) : OMA.A274721.total f i = ∑ j ∈ Finset.range i, f j
```

- `OMA.A274721.square_columns` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
  ∑ i ∈ Finset.range k, B ^ i * OMA.A274721.column d i ≡ OMA.A274721.value B d k ^ 2 [MOD B ^ k]
```

- `OMA.A274721.block_root` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ∣ OMA.A274721.value B d k ^ 2 + 1
```

- `OMA.A274721.block_size` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k) (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ≤ 1024 * OMA.A274721.value B d k ∧ 1024 * OMA.A274721.value B d k + B ^ k ≤ 1024 * B ^ k
```

- `OMA.A274721.prefix_ok` · line 1080 · verified · axioms `propext`

```lean
OMA.A274721.prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l) (ok : OMA.A274721.balanced B d l = true) :
  OMA.A274721.balanced B d k = true
```

- `OMA.A274721.block_range` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_range {d : ℕ → ℕ} {n : ℕ} (ok : OMA.A274721.balanced (17 ^ 6000000) d 10 = true) (hn : 12000000 < n)
  (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 105000000 < n
```

- `OMA.A274721.testBalanced` · line 1106 · verified · axioms `propext`

```lean
OMA.A274721.testBalanced : OMA.A274721.balanced (17 ^ 6000000) OMA.A274721.testDigits 10 = true
```

- `OMA.A274721.initial` · line 1107 · verified · axioms `propext`

```lean
OMA.A274721.initial :
  OMA.A274721.checks 17
      [2, 4, 7, 13, 23, 40, 71, 125, 220, 388, 684, 1204, 2119, 3731, 6568, 11167, 18985, 32276, 54870, 93280, 158577,
        269582, 458291, 779096, 1324464, 2251590, 3827704, 4200000, 7000000, 12000000]
      2 38 =
    true
```

- `OMA.A274721.exception_large` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_large {n : ℕ} (e : OMA.A274721.Exception n) : 105000000 < n
```

- `OMA.A274721.verified` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.limit_min` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5 ^ n) (d : 5 ^ n ∣ x ^ 2 + 1)
  (h : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n) : OMA.A274721.limit5 n ≤ x
```

- `OMA.A274721.limit_eq` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_eq {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n ↔
    OMA.S_oeis_a274721.a n = OMA.A274721.limit5 n
```

- `OMA.A274721.eligible17` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1)
  (he : ¬17 ^ (n + 1) ∣ x ^ 2 + 1) : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.exception_iff_short` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_iff_short {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ ∃ x < OMA.A274721.limit5 n, 17 ^ n ∣ x ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ x ^ 2 + 1
```

- `OMA.A274721.norm_power` · line 1205 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.norm_power (n : ℕ) : Zsqrtd.norm (OMA.A274721.J ^ n) = 17 ^ n
```

- `OMA.A274721.norm_quot` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt} (e : ↑x - OMA.A274721.I = OMA.A274721.J ^ n * c) :
  x.natAbs ^ 2 + 1 = 17 ^ n * (Zsqrtd.norm c).natAbs
```

- `OMA.A274721.criterion` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.criterion {n : ℕ} (hn : 1 < n) : OMA.A274721.Exception n ↔ ∃ c, OMA.A274721.Short n c
```

- `OMA.A274721.bezout_criterion` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.bezout_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔
    ∃ u v,
      (OMA.A274721.J ^ n).re * v + (OMA.A274721.J ^ n).im * u = -1 ∧
        ¬17 ∣ u ^ 2 + v ^ 2 ∧ 17 ^ n * (u ^ 2 + v ^ 2) ≤ ↑(OMA.A274721.limit5 n) ^ 2
```

- `OMA.A274721.PellAux.norm_sq_pow` · line 1279 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.norm_sq_pow {d : ℤ} {z : ℤ√d} (h : z.norm = -1) (n : ℕ) : (z ^ n).norm ^ 2 = 1
```

- `OMA.A274721.PellAux.im_dvd` · line 1284 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.im_dvd {d : ℤ} (z : ℤ√d) (n : ℕ) : z.im ∣ (z ^ n).im
```

- `OMA.A274721.PellAux.growth` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.growth {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
  1 ≤ (z ^ k).re ∧ ↑k * z.im ≤ (z ^ k).im
```

- `OMA.A274721.PellAux.scalar_real` · line 1305 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_real {d : ℤ} {z : ℤ√d} (h : z.norm ^ 2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `OMA.A274721.PellAux.diff_dvd` · line 1314 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.diff_dvd {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
  (eq : 17 ∣ (z ^ i).re * (z ^ j).im - (z ^ i).im * (z ^ j).re) : 17 ∣ (z ^ (j - i)).im
```

- `OMA.A274721.PellAux.scalar_index` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_index {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z ^ k).im) :
  ∃ t, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z ^ t).im
```

- `OMA.A274721.PellAux.first_terms` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.first_terms {d : ℤ} {z : ℤ√d} (hy : 17 ∣ z.im) (n : ℕ) :
  289 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧ 289 * z.im ∣ (z ^ (n + 1)).im - (↑n + 1) * z.re ^ n * z.im
```

- `OMA.A274721.PellAux.prime_step` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.prime_step {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm ^ 2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
  (div : 17 ∣ z.im) {p s : ℕ} (hp : Nat.Prime p) (eq : (z ^ p).im = 17 ^ s) : False
```

- `OMA.A274721.PellAux.index_bound` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.index_bound {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z ^ k).im = 17 ^ s) : k ≤ 18
```

- `OMA.A274721.PellAux.coe_power` · line 1463 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.coe_power {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) : ↑(g ^ n) = ↑g ^ n
```

- `OMA.A274721.PellAux.generator` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.generator {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
  ∃ g w k, Pell.IsFundamental g ∧ w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w ^ 2 = ↑g ∧ w ^ k = z
```

- `OMA.A274721.PellAux.Reduced.lo` · line 1543 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lo {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : 0 ≤ self.p
```

- `OMA.A274721.PellAux.Reduced.hi` · line 1544 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.hi {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.p ≤ a
```

- `OMA.A274721.PellAux.Reduced.lower` · line 1545 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lower {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : a - self.p < self.q
```

- `OMA.A274721.PellAux.Reduced.upper` · line 1546 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.upper {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ≤ a + self.p
```

- `OMA.A274721.PellAux.Reduced.factor` · line 1547 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.factor {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ∣ d - self.p ^ 2
```

- `OMA.A274721.PellAux.Reduced.pos` · line 1552 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.pos {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 0 < s.q
```

- `OMA.A274721.PellAux.Reduced.digit_bounds` · line 1563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2 * a
```

- `OMA.A274721.PellAux.Reduced.nxt_eq` · line 1575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.nxt = s.q * s.digit - s.p
```

- `OMA.A274721.PellAux.Reduced.nxt_bounds` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a - s.nxt < s.q ∧ s.q ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.nxt_dvd` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_dvd {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.q ∣ d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_eq` · line 1598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.den * s.q = d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_bounds` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) (hl : a ^ 2 < d)
  (hu : d < (a + 1) ^ 2) : a - s.nxt < s.den ∧ s.den ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.unique` · line 1618 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (p : s.p = t.p) (q : s.q = t.q) :
  s = t
```

- `OMA.A274721.PellAux.Reduced.digit_unique` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (e : s.nxt = t.nxt)
  (f : s.q = t.q) : s.digit ≤ t.digit
```

- `OMA.A274721.PellAux.Reduced.step_inj` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.step_inj {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  Function.Injective (OMA.A274721.PellAux.Reduced.step hl hu)
```

- `OMA.A274721.PellAux.Reduced.code_inj` · line 1648 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.code_inj {d a : ℤ} : Function.Injective OMA.A274721.PellAux.Reduced.code
```

- `OMA.A274721.PellAux.Reduced.returns` · line 1655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.returns {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n, 0 < n ∧ n ≤ (a.toNat + 1) * (2 * a.toNat) ∧ (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s
```

- `OMA.A274721.PellAux.Reduced.Rep.re` · line 1675 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.re {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 < w.re
```

- `OMA.A274721.PellAux.Reduced.Rep.im` · line 1676 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.im {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 ≤ w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.norm` · line 1677 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.norm {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  w.norm ^ 2 = s.q ^ 2
```

- `OMA.A274721.PellAux.Reduced.Rep.left` · line 1678 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ w.re - s.p * w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.right` · line 1679 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ d * w.im - s.p * w.re
```

- `OMA.A274721.PellAux.Reduced.advance` · line 1681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.advance {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧ s.q * OMA.A274721.PellAux.Reduced.size a v ≤ (2 * a + 1) * OMA.A274721.PellAux.Reduced.size a w
```

- `OMA.A274721.PellAux.Reduced.orbit` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.orbit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧ OMA.A274721.PellAux.Reduced.size a w ≤ (2 * a + 1) ^ n
```

- `OMA.A274721.PellAux.Reduced.fund_bound` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.fund_bound {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {g : Pell.Solution₁ d} (hg : Pell.IsFundamental g) : g.x ≤ ((2 * a + 1) ^ ((a.toNat + 1) * (2 * a.toNat))) ^ 2
```

- `OMA.A274721.PellAux.lucas_eq` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_eq {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ} (ha : z.re ≡ ↑a [ZMOD 289])
  (n : ℕ) :
  (z ^ n).im ≡ ↑(OMA.A274721.PellAux.lucas a n).1 [ZMOD 289] ∧
    (z ^ (n + 1)).im ≡ ↑(OMA.A274721.PellAux.lucas a n).2 [ZMOD 289]
```

- `OMA.A274721.PellAux.tiny_rank` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.tiny_rank (p : Fin 19) :
  Nat.Prime ↑p → 2 < ↑p → ↑p ≠ 3 → ∀ (a : Fin 289), (OMA.A274721.PellAux.lucas ↑a ↑p).1 ≠ 0
```

- `OMA.A274721.PellAux.lucas_small` · line 1799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_small (a n : ℕ) :
  (OMA.A274721.PellAux.lucas a n).1 < 289 ∧ (OMA.A274721.PellAux.lucas a n).2 < 289
```

- `OMA.A274721.PellAux.rank_three_dvd` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three_dvd {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : 17 ^ s ∣ (z ^ p).im) : p = 3
```

- `OMA.A274721.PellAux.rank_three` · line 1820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (e : (z ^ p).im = 17 ^ s) : p = 3
```

- `OMA.A274721.PellAux.not17` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
  ({ re := 4, im := 1 } ^ k).im ≠ 17 ^ s
```

- `OMA.A274721.PellAux.no17pell` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 0 < s) (hi : z.im = 17 ^ s) :
  False
```

- `OMA.A274721.PellAux.not17power` · line 1859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = 17 ^ s) : False
```

- `OMA.A274721.PellAux.exact_index` · line 1875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.exact_index {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z ^ k).im = 17 ^ s) : k = 1
```

- `OMA.A274721.PellAux.fundamental` · line 1913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.fundamental {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 2 ≤ s)
  (hy : z.im = 17 ^ s) : ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.PellAux.pell_bound` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  17 ^ s ≤ (2 * D.sqrt + 1) ^ ((D.sqrt + 1) * (2 * D.sqrt))
```

- `OMA.A274721.PellAux.cofactor_bound` · line 1962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  have t := (17 ^ (n % 2) * M).sqrt;
  n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.PellAux.numeric_bound` · line 1982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  6500000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.Weight.split_mod` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.split_mod {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ e f, e * f = s.q.toNat ∧ ↑e ∣ s.p - OMA.A274721.Weight.base d s.q ∧ ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.gpos` · line 2023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.1
```

- `OMA.A274721.Weight.Encodes.ipos` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.ipos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.1
```

- `OMA.A274721.Weight.Encodes.kpos` · line 2025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.kpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.2
```

- `OMA.A274721.Weight.Encodes.eq` · line 2026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.eq {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : c.1 * c.2.1 * f = s.q.toNat
```

- `OMA.A274721.Weight.Encodes.gcd` · line 2027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gcd {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : (c.1 * c.2.1).gcd f = c.1
```

- `OMA.A274721.Weight.Encodes.left` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑(c.1 * c.2.1) ∣ s.p - OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.right` · line 2029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.rem` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.rem {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r = (a - s.p).toNat / (c.1 * c.2.1).lcm f
```

- `OMA.A274721.Weight.Encodes.low` · line 2031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.low {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r < c.1
```

- `OMA.A274721.Weight.Encodes.last` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.last {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : f = c.2.2 + r
```

- `OMA.A274721.Weight.enc` · line 2034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.enc {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : ∃ c f r, OMA.A274721.Weight.Encodes s c f r
```

- `OMA.A274721.Weight.same` · line 2058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.same {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f u r v : ℕ}
  (h : OMA.A274721.Weight.Encodes s c f r) (j : OMA.A274721.Weight.Encodes t c u v) : s = t
```

- `OMA.A274721.Weight.triple_inj` · line 2102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.triple_inj {d a : ℤ} : Function.Injective OMA.A274721.Weight.triple
```

- `OMA.A274721.Weight.in_box` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.in_box {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  OMA.A274721.Weight.triple s ∈ OMA.A274721.Weight.box (2 * a.toNat + 1) ∧
    OMA.A274721.Weight.mass (OMA.A274721.Weight.triple s) ≤ s.q.toNat
```

- `OMA.A274721.Weight.log_aux` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.log (y / x) ≤ y - x
```

- `OMA.A274721.Weight.sum_cost_aux` · line 2142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
  ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ R ∧
    (↑n ≤ R → ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ ↑n * Real.log (R / ↑n) + ↑n)
```

- `OMA.A274721.Weight.fee_total` · line 2175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.fee_total (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.Weight.box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.step_cost` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.step_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a v) ≤
          Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) +
            OMA.A274721.Weight.fee (2 * a.toNat + 1) (OMA.A274721.Weight.triple s)
```

- `OMA.A274721.Weight.first_period` · line 2228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.first_period {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n,
    0 < n ∧
      (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s ∧
        Set.InjOn (fun i => OMA.A274721.Weight.triple ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] s))
          ↑(Finset.range n)
```

- `OMA.A274721.Weight.orbit_cost` · line 2249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.orbit_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤
          ∑ i ∈ Finset.range n,
            OMA.A274721.Weight.fee (2 * a.toNat + 1)
              (OMA.A274721.Weight.triple
                ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] (OMA.A274721.PellAux.Reduced.start ha d)))
```

- `OMA.A274721.Weight.short_unit` · line 2264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.short_unit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧ 0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.height` · line 2284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑s * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.log17` · line 2336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log17 : 8 < 3 * Real.log 17
```

- `OMA.A274721.Weight.logB` · line 2346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.logB : Real.log 600001 < 14
```

- `OMA.A274721.Weight.cofactor` · line 2355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  90000000000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.exceptional_cofactor` · line 2381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_cofactor {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ M,
    OMA.S_oeis_a274721.a n ^ 2 + 1 = 17 ^ n * M ∧
      ¬17 ∣ M ∧
        90000000000 < 17 ^ (n % 2) * M ∧
          17 ^ n * M ≤ OMA.A274721.limit5 n ^ 2 ∧
            have t := (17 ^ (n % 2) * M).sqrt;
            n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.KernelBound.shrink_pow` · line 2417 · verified · axioms `propext`

```lean
OMA.A274721.KernelBound.shrink_pow {d : ℤ} (z : ℤ√d) (n : ℕ) :
  (z ^ n).re = (OMA.A274721.KernelBound.shrink z ^ n).re ∧ (z ^ n).im = z.im * (OMA.A274721.KernelBound.shrink z ^ n).im
```

- `OMA.A274721.KernelBound.not_double` · line 2426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.not_double {d : ℤ} {z : ℤ√d} {p : ℕ} (hp : Nat.Prime p) (hz : z.norm = -1) (hy : 0 < z.im)
  (hb : 17 ∣ z.im) : ¬289 ∣ (OMA.A274721.KernelBound.shrink z ^ p).im
```

- `OMA.A274721.KernelBound.drop_factor` · line 2445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s) (div : 17 ^ s ∣ b * c) :
  17 ^ (s - 1) ∣ b
```

- `OMA.A274721.KernelBound.prime_factor_bound` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.prime_factor_bound {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (pe : 2 < p)
  (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) :
  17 ^ s ≤ 4 * z.re ^ 2 + 1
```

- `OMA.A274721.KernelBound.long_power` · line 2488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.long_power {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (hz : z.norm = -1)
  (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) (hn : (z ^ p).norm = -1) :
  17 ^ (3 * s) ≤ 16 * (z ^ p).re ^ 2
```

- `OMA.A274721.KernelBound.no_power` · line 2517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.no_power {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ k).im) (hn : (z ^ k).norm = -1)
  (short : 16 * (z ^ k).re ^ 2 < 17 ^ (3 * s)) : k = 1
```

- `OMA.A274721.KernelBound.minimal` · line 2543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.minimal {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ z.im) (short : 16 * z.re ^ 2 < 17 ^ (3 * s)) :
  ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.KernelBound.short_enough` · line 2553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5 ^ n) : 16 * ↑x ^ 2 < 17 ^ (3 * (n / 2))
```

- `OMA.A274721.KernelBound.gcd_small` · line 2570 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.gcd_small {D g : ℕ} (hd : Squarefree D) (h : g ^ 2 ∣ 2 ^ 2 * D) : g ≤ 2
```

- `OMA.A274721.KernelBound.first_coord` · line 2585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : OMA.A274721.PellAux.Reduced (↑D) a) :
  (OMA.A274721.Weight.triple s).1 ≤ 2
```

- `OMA.A274721.KernelBound.smaller_fee` · line 2610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.smaller_fee (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.KernelBound.small_box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.small_unit` · line 2634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a ^ 2 < ↑D) (hu : ↑D < (a + 1) ^ 2)
  (hd : Squarefree D) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧
      0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_height` · line 2655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n) (hx : x < 5 ^ n) (hD : Squarefree D)
  (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_large` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n) (hx : x < 5 ^ n)
  (hD : Squarefree D) (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) : 6250000000000 < D
```

- `OMA.A274721.exceptional_squarefree` · line 2750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_squarefree {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ D b,
    Squarefree D ∧
      6250000000000 < D ∧
        OMA.S_oeis_a274721.a n ^ 2 + 1 = D * (17 ^ (n / 2) * b) ^ 2 ∧
          D * (17 ^ (n / 2) * b) ^ 2 ≤ OMA.A274721.limit5 n ^ 2 ∧
            have B := 2 * D.sqrt + 1;
            ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.Quality.block_power` · line 2779 · verified · axioms `propext`

```lean
OMA.A274721.Quality.block_power {a b : ℕ} (h : 17 * a ^ 1000 < b ^ 1000) : 17 ^ 121 * a ^ 121000 < b ^ 121000
```

- `OMA.A274721.Quality.quality_base` · line 2787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.quality_base {n : ℕ} (hn : 121000 ≤ n) : 17 ^ 121 * (5 ^ 213) ^ n < (17 ^ 121) ^ n
```

- `OMA.A274721.Quality.rad_bound` · line 2795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.rad_bound {n x M : ℕ} (eq : x ^ 2 + 1 = 17 ^ n * M) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ∣ x * (17 * M)
```

- `OMA.A274721.Quality.high` · line 2802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5 ^ n) (dx : 17 ^ n ∣ x ^ 2 + 1) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121 < (x ^ 2 + 1) ^ 75
```

- `OMA.A274721.exceptional_quality` · line 2836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_quality {n : ℕ} (e : OMA.A274721.Exception n) :
  UniqueFactorizationMonoid.radical (OMA.S_oeis_a274721.a n ^ 2 * (OMA.S_oeis_a274721.a n ^ 2 + 1)) ^ 121 <
    (OMA.S_oeis_a274721.a n ^ 2 + 1) ^ 75
```

- `OMA.A274721.from_quality` · line 2842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_quality
  (h :
    ∀ (x k : ℕ),
      105000000 < k →
        17 ^ k ∣ x ^ 2 + 1 → (x ^ 2 + 1) ^ 75 ≤ UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.cancel_two` · line 2856 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.cancel_two {j x : ℕ} : 17 ^ j ∣ 2 * (↑x ^ 2 + 1) ↔ 17 ^ j ∣ x ^ 2 + 1
```

- `OMA.A274721.pell_criterion` · line 2863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.pell_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ 105000000 < n ∧ ∃ D g, OMA.A274721.PellObstruction n D g
```

- `OMA.A274721.Interpolation.theta_coeff` · line 2916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 2921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 2928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 2939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 2956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 2967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 2974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 2983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 2989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 3005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 3014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

- `OMA.A274721.Interpolation.q_monic` · line 3049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_monic : OMA.A274721.Interpolation.q.Monic
```

- `OMA.A274721.Interpolation.q_deg` · line 3054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_deg : OMA.A274721.Interpolation.q.natDegree = 2
```

- `OMA.A274721.Interpolation.pi_star` · line 3058 · verified · axioms `propext`

```lean
OMA.A274721.Interpolation.pi_star : OMA.A274721.J * star OMA.A274721.J = 17
```

- `OMA.A274721.Interpolation.pi_ne` · line 3060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pi_ne : OMA.A274721.Interpolation.ι OMA.A274721.J ≠ 0
```

- `OMA.A274721.Interpolation.pibar_ne` · line 3064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pibar_ne : OMA.A274721.Interpolation.ι (star OMA.A274721.J) ≠ 0
```

- `OMA.A274721.Interpolation.alpha_ne` · line 3068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.alpha_ne : OMA.A274721.Interpolation.α ≠ 0
```

- `OMA.A274721.Interpolation.map_I` · line 3070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_I : OMA.A274721.Interpolation.ι OMA.A274721.I = Complex.I
```

- `OMA.A274721.Interpolation.map_q` · line 3074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_q :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q =
    Polynomial.X ^ 2 - (Polynomial.C Complex.I * Polynomial.X + 1)
```

- `OMA.A274721.Interpolation.roots_zeta` · line 3077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.roots_zeta {u : ℂ} (h : u ^ 2 = 3) :
  Polynomial.X - Polynomial.C (OMA.A274721.Interpolation.zeta u) ∣
    Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q
```

- `OMA.A274721.Interpolation.q_alpha` · line 3083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_alpha :
  OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ 2 *
      Polynomial.eval OMA.A274721.Interpolation.α
        (Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q) =
    -Complex.I
```

- `OMA.A274721.Interpolation.zeta_ne` · line 3094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne {u : ℂ} (h : u ^ 2 = 3) : OMA.A274721.Interpolation.zeta u ≠ 0
```

- `OMA.A274721.Interpolation.zeta_ne_alpha` · line 3100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne_alpha {u : ℂ} (h : u ^ 2 = 3) :
  OMA.A274721.Interpolation.zeta u ≠ OMA.A274721.Interpolation.α
```

- `OMA.A274721.Interpolation.inject_q` · line 3108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.inject_q {n l K D : ℕ} {c : ℂ} {F G : Polynomial ℂ} (hc : c ≠ 0) (hl : l ≤ n)
  (hf : F.natDegree < l) (hg : G.natDegree < l) (hk : 0 < K) (hd : 0 < D) (hcount : 2 * l + 2 ≤ 2 * K + D)
  (hq : Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ K ∣ F + Polynomial.X ^ n * G)
  (ha : (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣ F + Polynomial.C c * Polynomial.X ^ n * G) :
  F = 0 ∧ G = 0
```

- `OMA.A274721.Interpolation.block_deg` · line 3135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_deg {l : ℕ} (v : Fin l → ℂ) (hl : 0 < l) :
  (OMA.A274721.Interpolation.block v).natDegree < l
```

- `OMA.A274721.Interpolation.block_coeff` · line 3143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_coeff {l : ℕ} (v : Fin l → ℂ) (j : Fin l) :
  (OMA.A274721.Interpolation.block v).coeff ↑j = v j
```

- `OMA.A274721.Interpolation.minor_exists` · line 3148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_exists {m r : Type} [Fintype m] [DecidableEq m] [Fintype r] (A : Matrix r m GaussianInt)
  (hi : ∀ (v : m → ℂ), (A.map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0 → v = 0) : ∃ f, (A.submatrix (⇑f) id).det ≠ 0
```

- `OMA.A274721.Interpolation.remq_deg` · line 3176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_deg {k : ℕ} (hk : 0 < k) (e : ℕ) : (OMA.A274721.Interpolation.remq k e).natDegree < 2 * k
```

- `OMA.A274721.Interpolation.remq_sub` · line 3186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_sub (k e : ℕ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ e - Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.remq k e)
```

- `OMA.A274721.Interpolation.remBlock_dvd` · line 3197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_dvd {l : ℕ} (k b : ℕ) (v : Fin l → ℂ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ b * OMA.A274721.Interpolation.block v - OMA.A274721.Interpolation.remBlock k b v
```

- `OMA.A274721.Interpolation.remBlock_coeff` · line 3206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_coeff {l : ℕ} (k b h : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h =
    ∑ i, OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.remq k (b + ↑i)).coeff h) * v i
```

- `OMA.A274721.Interpolation.remBlock_high` · line 3211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_high {l k h : ℕ} (hk : 0 < k) (hh : 2 * k ≤ h) (b : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h = 0
```

- `OMA.A274721.Interpolation.blocks_dvd` · line 3218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.blocks_dvd {l k : ℕ} (hk : 0 < k) (n : ℕ) (f g : Fin l → ℂ)
  (h :
    ∀ (j : Fin (2 * k)),
      (OMA.A274721.Interpolation.remBlock k 0 f).coeff ↑j + (OMA.A274721.Interpolation.remBlock k n g).coeff ↑j = 0) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    OMA.A274721.Interpolation.block f + Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.jet_id` · line 3233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_id {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (i : Fin l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ (b + ↑i))).coeff h
```

- `OMA.A274721.Interpolation.jet_sum` · line 3252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_sum {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (v : Fin l → ℂ) :
  (∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * v i) *
      OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ b * OMA.A274721.Interpolation.block v)).coeff h
```

- `OMA.A274721.Interpolation.twist_ne` · line 3265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : OMA.A274721.Interpolation.twist n c ≠ 0
```

- `OMA.A274721.Interpolation.jets_dvd` · line 3270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jets_dvd {l n D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (f g : Fin l → ℂ)
  (hj :
    ∀ (h : Fin D),
      ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c ↑h ↑i) * f i +
          ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) ↑h ↑i) * g i =
        0) :
  (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣
    OMA.A274721.Interpolation.block f +
      Polynomial.C (OMA.A274721.Interpolation.twist n c) * Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.mat_inj` · line 3306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_inj {l n k D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k)
  (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) (v : OMA.A274721.Interpolation.Col l → ℂ)
  (hv : ((OMA.A274721.Interpolation.mat n l k D c).map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0) : v = 0
```

- `OMA.A274721.Interpolation.deficit_sum` · line 3332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.deficit_sum (l d : ℕ) (hd : d ≤ l) : ∑ i, (d - OMA.A274721.Interpolation.idx i) = d * (d + 1)
```

- `OMA.A274721.Interpolation.exponent_bound` · line 3357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.exponent_bound {l : ℕ} (s : Finset (OMA.A274721.Interpolation.Col l))
  (σ : Equiv.Perm (OMA.A274721.Interpolation.Col l)) :
  OMA.A274721.Interpolation.fee s.card ≤ ∑ i ∈ s, OMA.A274721.Interpolation.idx (σ i)
```

- `OMA.A274721.Interpolation.idx_mirror` · line 3374 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.idx_mirror {l : ℕ} (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) = l - 1 - OMA.A274721.Interpolation.idx i
```

- `OMA.A274721.Interpolation.mat_cell` · line 3388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_cell {l n k D : ℕ} (c : GaussianInt) (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) (h : OMA.A274721.Interpolation.weighted r = true) :
  OMA.A274721.J ^ OMA.A274721.Interpolation.idx i *
      star OMA.A274721.J ^ OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) ∣
    OMA.A274721.Interpolation.mat n l k D c r i
```

- `OMA.A274721.Interpolation.det_factor` · line 3397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_factor {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ∣
    ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.det_bound` · line 3420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_bound {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D)
  (ne : ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det ≠ 0) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.large_minor` · line 3436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.large_minor {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.no_short_from_minors` · line 3443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_short_from_minors {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D)
  (small :
    ∀ (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D),
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det <
        17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card) :
  ¬OMA.A274721.Short n c
```

- `OMA.A274721.Interpolation.cell_deg` · line 3475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_deg {l k D n : ℕ} (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) :
  (OMA.A274721.Interpolation.model n l k D r i).natDegree ≤ if OMA.A274721.Interpolation.weighted r = true then 1 else 0
```

- `OMA.A274721.Interpolation.minor_deg` · line 3483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_deg {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  (OMA.A274721.Interpolation.minorPoly n f).natDegree ≤ (OMA.A274721.Interpolation.selected f).card
```

- `OMA.A274721.Interpolation.jet_scale` · line 3499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale {l n : ℕ} (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      (OMA.A274721.Interpolation.entry (n + ↑i) h * (1 + OMA.A274721.Interpolation.delta n c))
```

- `OMA.A274721.Interpolation.jet_scale_base` · line 3516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale_base {l : ℕ} (i : Fin l) (h : ℕ) (c : GaussianInt) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      OMA.A274721.Interpolation.entry (↑i) h
```

- `OMA.A274721.Interpolation.cell_scale` · line 3526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_scale {l k D n : ℕ} {c : GaussianInt} (hc : c ≠ 0)
  (r : OMA.A274721.Interpolation.Row k D) (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.mat n l k D c r i) =
    (if OMA.A274721.Interpolation.weighted r = true then
        OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c
      else 1) *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.model n l k D r i)
```

- `OMA.A274721.Interpolation.minor_scale` · line 3537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_scale {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det =
    (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c) ^
        (OMA.A274721.Interpolation.selected f).card *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.minorPoly n f)
```

- `OMA.A274721.Interpolation.delta_identity` · line 3548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.delta_identity (n : ℕ) {c : GaussianInt} (h : OMA.A274721.Short n c) :
  OMA.A274721.Interpolation.delta n c * OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c) = 2 * Complex.I
```

- `OMA.A274721.Interpolation.length_bound` · line 3567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_bound {n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c)‖ ≤ 5 ^ n
```

- `OMA.A274721.Interpolation.length_star` · line 3578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_star :
  ‖OMA.A274721.Interpolation.ι (star OMA.A274721.J)‖ = ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖
```

- `OMA.A274721.Interpolation.length_eq` · line 3582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_eq : ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖ = √17
```

- `OMA.A274721.Interpolation.weight_bound` · line 3591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.weight_bound {n : ℕ} {P : Polynomial ℂ} {t : ℕ} (hd : P.natDegree ≤ t) {B : ℝ} {z : ℂ}
  (hb : 0 ≤ B) (hb' : B ≤ 5 ^ n) (hz : ‖z‖ * B = 2) :
  ‖Polynomial.eval z P‖ * B ^ t ≤ OMA.A274721.Interpolation.weight P t n
```

- `OMA.A274721.Interpolation.minor_upper` · line 3610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_upper {l k D n : ℕ}
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt}
  (h : OMA.A274721.Short n c) (hn : 1 < n) :
  OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det *
      (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.necessary_minor` · line 3628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.necessary_minor {l k D n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n)
  (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card *
        (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.no_exception` · line 3644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_exception {l k D n : ℕ} (hn : 1 < n) (hg : OMA.A274721.Interpolation.Good n l k D) :
  ¬OMA.A274721.Exception n
```

- `OMA.A274721.Interpolation.from_interpolation` · line 3653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.from_interpolation
  (cover : ∀ (n : ℕ), 105000000 < n → ∃ l k D, OMA.A274721.Interpolation.Good n l k D) (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

### [`Checked.lean`](lean/Checked.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

- `OMA.A274721.exclude13` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude13 {n : ℕ} (hn : 1 < n) (hd : 13 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : False
```

- `OMA.A274721.small17` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.small17 {n : ℕ} (hn : 1 < n) (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 6568 < n
```

- `OMA.A274721.reduction` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.reduction (h17 : ∀ (n x : ℕ), 6568 < n → x < 5 ^ n → 17 ^ n ∣ x ^ 2 + 1 → ¬17 ^ (n + 1) ∣ x ^ 2 + 1 → False)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.margin_nat` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin_nat {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.margin` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.oriented` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented {x n : ℕ} (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  ∃ z, z.natAbs = x ∧ OMA.A274721.J ^ n ∣ ↑z - OMA.A274721.I ∧ star OMA.A274721.J ^ n ∣ ↑z + OMA.A274721.I
```

- `OMA.A274721.oriented_dvd` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_dvd {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b) (h1 : j + s ≤ M)
  (h2 : s ≤ j + d + 1) (h3 : h ≤ n * s) (h4 : h ≤ m) : 17 ^ h ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j
```

- `OMA.A274721.oriented_bound` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_bound {X Y a b : GaussianInt} {n m M d j : ℕ} (hn : 0 < n) (hx : OMA.A274721.mag X ≤ 5 ^ n)
  (hy : OMA.A274721.mag Y ≤ 5 ^ n) (hxy : OMA.A274721.mag (X - Y) ≤ 2) (ha : OMA.A274721.mag a ≤ 5 ^ m)
  (hb : OMA.A274721.mag b ≤ 2) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j) ≤
    2 ^ (j + 2 * M) * 5 ^ (m + n * d) + 2 ^ (1 + j + d + M) * 5 ^ (n * M)
```

- `OMA.A274721.oriented_zero` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_zero {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hn : 0 < n) (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b)
  (xs : OMA.A274721.mag X ≤ 5 ^ n) (ys : OMA.A274721.mag Y ≤ 5 ^ n) (ds : OMA.A274721.mag (X - Y) ≤ 2)
  (as' : OMA.A274721.mag a ≤ 5 ^ m) (bs : OMA.A274721.mag b ≤ 2) (hs : 0 < s) (h1 : j + s ≤ M) (h2 : s ≤ j + d + 1)
  (h3 : h ≤ n * s) (h4 : h ≤ m) (h5 : 480 * s ≤ h) (h6 : 4 * (m + n * d) ≤ 7 * h) (h7 : 4 * (n * M) ≤ 7 * h)
  (h8 : M ≤ 2 * s) (h9 : j + d ≤ s) : OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j = 0
```

- `OMA.A274721.mag_sub_I` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub_I (x : ℤ) : OMA.A274721.mag (↑x - OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.mag_add_I` · line 827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_add_I (x : ℤ) : OMA.A274721.mag (↑x + OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.nonzero_plus` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.nonzero_plus (x : ℤ) : ↑x + OMA.A274721.I ≠ 0
```

- `OMA.A274721.single_identity` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_identity (X Y a b : GaussianInt) :
  OMA.A274721.tr X Y (OMA.A274721.weights a b 1) 4 1 =
    a * (X - Y) ^ 3 * (2 * X + 2 * Y) - b * (2 * X ^ 4 - 4 * Y * X ^ 3)
```

- `OMA.A274721.single_nonzero` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
  OMA.A274721.tr (↑x - OMA.A274721.I) (↑x + OMA.A274721.I)
      (OMA.A274721.weights (↑y - OMA.A274721.I) (-2 * OMA.A274721.I) 1) 4 1 ≠
    0
```

- `OMA.A274721.parameters` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.parameters {n m : ℕ} (hn : 6568 < n) (hm : 7 * n < 4 * m) (out : 2 * m < 5 * n ∨ 3 * n ≤ m) :
  ∃ s d h, 0 < s ∧ d < s ∧ h ≤ n * s ∧ h ≤ m ∧ 480 * s ≤ h ∧ 4 * (m + n * d) ≤ 7 * h ∧ 4 * (n * (2 * s - d)) ≤ 7 * h
```

- `OMA.A274721.separated17` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) (ne : x ≠ y) : 7 * n < 4 * m
```

- `OMA.A274721.unique17` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) : x = y
```

- `OMA.A274721.exception17` · line 954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception17 {n : ℕ} (e : OMA.A274721.Exception n) :
  6568 < n ∧
    OMA.S_oeis_a274721.a n < 5 ^ n ∧
      17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ OMA.S_oeis_a274721.a n ^ 2 + 1
```

- `OMA.A274721.at_most_one` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.at_most_one {n m : ℕ} (en : OMA.A274721.Exception n) (em : OMA.A274721.Exception m) : n = m
```

- `OMA.A274721.total_eq` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.total_eq (f : ℕ → ℕ) (i : ℕ) : OMA.A274721.total f i = ∑ j ∈ Finset.range i, f j
```

- `OMA.A274721.square_columns` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
  ∑ i ∈ Finset.range k, B ^ i * OMA.A274721.column d i ≡ OMA.A274721.value B d k ^ 2 [MOD B ^ k]
```

- `OMA.A274721.block_root` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ∣ OMA.A274721.value B d k ^ 2 + 1
```

- `OMA.A274721.block_size` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k) (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ≤ 1024 * OMA.A274721.value B d k ∧ 1024 * OMA.A274721.value B d k + B ^ k ≤ 1024 * B ^ k
```

- `OMA.A274721.prefix_ok` · line 1080 · verified · axioms `propext`

```lean
OMA.A274721.prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l) (ok : OMA.A274721.balanced B d l = true) :
  OMA.A274721.balanced B d k = true
```

- `OMA.A274721.block_range` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_range {d : ℕ → ℕ} {n : ℕ} (ok : OMA.A274721.balanced (17 ^ 6000000) d 10 = true) (hn : 12000000 < n)
  (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 105000000 < n
```

- `OMA.A274721.testBalanced` · line 1106 · verified · axioms `propext`

```lean
OMA.A274721.testBalanced : OMA.A274721.balanced (17 ^ 6000000) OMA.A274721.testDigits 10 = true
```

- `OMA.A274721.initial` · line 1107 · verified · axioms `propext`

```lean
OMA.A274721.initial :
  OMA.A274721.checks 17
      [2, 4, 7, 13, 23, 40, 71, 125, 220, 388, 684, 1204, 2119, 3731, 6568, 11167, 18985, 32276, 54870, 93280, 158577,
        269582, 458291, 779096, 1324464, 2251590, 3827704, 4200000, 7000000, 12000000]
      2 38 =
    true
```

- `OMA.A274721.exception_large` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_large {n : ℕ} (e : OMA.A274721.Exception n) : 105000000 < n
```

- `OMA.A274721.verified` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.limit_min` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5 ^ n) (d : 5 ^ n ∣ x ^ 2 + 1)
  (h : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n) : OMA.A274721.limit5 n ≤ x
```

- `OMA.A274721.limit_eq` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_eq {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n ↔
    OMA.S_oeis_a274721.a n = OMA.A274721.limit5 n
```

- `OMA.A274721.eligible17` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1)
  (he : ¬17 ^ (n + 1) ∣ x ^ 2 + 1) : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.exception_iff_short` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_iff_short {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ ∃ x < OMA.A274721.limit5 n, 17 ^ n ∣ x ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ x ^ 2 + 1
```

- `OMA.A274721.norm_power` · line 1205 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.norm_power (n : ℕ) : Zsqrtd.norm (OMA.A274721.J ^ n) = 17 ^ n
```

- `OMA.A274721.norm_quot` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt} (e : ↑x - OMA.A274721.I = OMA.A274721.J ^ n * c) :
  x.natAbs ^ 2 + 1 = 17 ^ n * (Zsqrtd.norm c).natAbs
```

- `OMA.A274721.criterion` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.criterion {n : ℕ} (hn : 1 < n) : OMA.A274721.Exception n ↔ ∃ c, OMA.A274721.Short n c
```

- `OMA.A274721.bezout_criterion` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.bezout_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔
    ∃ u v,
      (OMA.A274721.J ^ n).re * v + (OMA.A274721.J ^ n).im * u = -1 ∧
        ¬17 ∣ u ^ 2 + v ^ 2 ∧ 17 ^ n * (u ^ 2 + v ^ 2) ≤ ↑(OMA.A274721.limit5 n) ^ 2
```

- `OMA.A274721.PellAux.norm_sq_pow` · line 1279 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.norm_sq_pow {d : ℤ} {z : ℤ√d} (h : z.norm = -1) (n : ℕ) : (z ^ n).norm ^ 2 = 1
```

- `OMA.A274721.PellAux.im_dvd` · line 1284 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.im_dvd {d : ℤ} (z : ℤ√d) (n : ℕ) : z.im ∣ (z ^ n).im
```

- `OMA.A274721.PellAux.growth` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.growth {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
  1 ≤ (z ^ k).re ∧ ↑k * z.im ≤ (z ^ k).im
```

- `OMA.A274721.PellAux.scalar_real` · line 1305 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_real {d : ℤ} {z : ℤ√d} (h : z.norm ^ 2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `OMA.A274721.PellAux.diff_dvd` · line 1314 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.diff_dvd {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
  (eq : 17 ∣ (z ^ i).re * (z ^ j).im - (z ^ i).im * (z ^ j).re) : 17 ∣ (z ^ (j - i)).im
```

- `OMA.A274721.PellAux.scalar_index` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_index {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z ^ k).im) :
  ∃ t, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z ^ t).im
```

- `OMA.A274721.PellAux.first_terms` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.first_terms {d : ℤ} {z : ℤ√d} (hy : 17 ∣ z.im) (n : ℕ) :
  289 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧ 289 * z.im ∣ (z ^ (n + 1)).im - (↑n + 1) * z.re ^ n * z.im
```

- `OMA.A274721.PellAux.prime_step` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.prime_step {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm ^ 2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
  (div : 17 ∣ z.im) {p s : ℕ} (hp : Nat.Prime p) (eq : (z ^ p).im = 17 ^ s) : False
```

- `OMA.A274721.PellAux.index_bound` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.index_bound {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z ^ k).im = 17 ^ s) : k ≤ 18
```

- `OMA.A274721.PellAux.coe_power` · line 1463 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.coe_power {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) : ↑(g ^ n) = ↑g ^ n
```

- `OMA.A274721.PellAux.generator` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.generator {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
  ∃ g w k, Pell.IsFundamental g ∧ w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w ^ 2 = ↑g ∧ w ^ k = z
```

- `OMA.A274721.PellAux.Reduced.lo` · line 1543 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lo {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : 0 ≤ self.p
```

- `OMA.A274721.PellAux.Reduced.hi` · line 1544 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.hi {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.p ≤ a
```

- `OMA.A274721.PellAux.Reduced.lower` · line 1545 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lower {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : a - self.p < self.q
```

- `OMA.A274721.PellAux.Reduced.upper` · line 1546 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.upper {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ≤ a + self.p
```

- `OMA.A274721.PellAux.Reduced.factor` · line 1547 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.factor {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ∣ d - self.p ^ 2
```

- `OMA.A274721.PellAux.Reduced.pos` · line 1552 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.pos {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 0 < s.q
```

- `OMA.A274721.PellAux.Reduced.digit_bounds` · line 1563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2 * a
```

- `OMA.A274721.PellAux.Reduced.nxt_eq` · line 1575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.nxt = s.q * s.digit - s.p
```

- `OMA.A274721.PellAux.Reduced.nxt_bounds` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a - s.nxt < s.q ∧ s.q ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.nxt_dvd` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_dvd {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.q ∣ d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_eq` · line 1598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.den * s.q = d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_bounds` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) (hl : a ^ 2 < d)
  (hu : d < (a + 1) ^ 2) : a - s.nxt < s.den ∧ s.den ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.unique` · line 1618 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (p : s.p = t.p) (q : s.q = t.q) :
  s = t
```

- `OMA.A274721.PellAux.Reduced.digit_unique` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (e : s.nxt = t.nxt)
  (f : s.q = t.q) : s.digit ≤ t.digit
```

- `OMA.A274721.PellAux.Reduced.step_inj` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.step_inj {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  Function.Injective (OMA.A274721.PellAux.Reduced.step hl hu)
```

- `OMA.A274721.PellAux.Reduced.code_inj` · line 1648 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.code_inj {d a : ℤ} : Function.Injective OMA.A274721.PellAux.Reduced.code
```

- `OMA.A274721.PellAux.Reduced.returns` · line 1655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.returns {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n, 0 < n ∧ n ≤ (a.toNat + 1) * (2 * a.toNat) ∧ (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s
```

- `OMA.A274721.PellAux.Reduced.Rep.re` · line 1675 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.re {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 < w.re
```

- `OMA.A274721.PellAux.Reduced.Rep.im` · line 1676 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.im {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 ≤ w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.norm` · line 1677 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.norm {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  w.norm ^ 2 = s.q ^ 2
```

- `OMA.A274721.PellAux.Reduced.Rep.left` · line 1678 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ w.re - s.p * w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.right` · line 1679 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ d * w.im - s.p * w.re
```

- `OMA.A274721.PellAux.Reduced.advance` · line 1681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.advance {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧ s.q * OMA.A274721.PellAux.Reduced.size a v ≤ (2 * a + 1) * OMA.A274721.PellAux.Reduced.size a w
```

- `OMA.A274721.PellAux.Reduced.orbit` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.orbit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧ OMA.A274721.PellAux.Reduced.size a w ≤ (2 * a + 1) ^ n
```

- `OMA.A274721.PellAux.Reduced.fund_bound` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.fund_bound {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {g : Pell.Solution₁ d} (hg : Pell.IsFundamental g) : g.x ≤ ((2 * a + 1) ^ ((a.toNat + 1) * (2 * a.toNat))) ^ 2
```

- `OMA.A274721.PellAux.lucas_eq` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_eq {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ} (ha : z.re ≡ ↑a [ZMOD 289])
  (n : ℕ) :
  (z ^ n).im ≡ ↑(OMA.A274721.PellAux.lucas a n).1 [ZMOD 289] ∧
    (z ^ (n + 1)).im ≡ ↑(OMA.A274721.PellAux.lucas a n).2 [ZMOD 289]
```

- `OMA.A274721.PellAux.tiny_rank` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.tiny_rank (p : Fin 19) :
  Nat.Prime ↑p → 2 < ↑p → ↑p ≠ 3 → ∀ (a : Fin 289), (OMA.A274721.PellAux.lucas ↑a ↑p).1 ≠ 0
```

- `OMA.A274721.PellAux.lucas_small` · line 1799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_small (a n : ℕ) :
  (OMA.A274721.PellAux.lucas a n).1 < 289 ∧ (OMA.A274721.PellAux.lucas a n).2 < 289
```

- `OMA.A274721.PellAux.rank_three_dvd` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three_dvd {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : 17 ^ s ∣ (z ^ p).im) : p = 3
```

- `OMA.A274721.PellAux.rank_three` · line 1820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (e : (z ^ p).im = 17 ^ s) : p = 3
```

- `OMA.A274721.PellAux.not17` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
  ({ re := 4, im := 1 } ^ k).im ≠ 17 ^ s
```

- `OMA.A274721.PellAux.no17pell` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 0 < s) (hi : z.im = 17 ^ s) :
  False
```

- `OMA.A274721.PellAux.not17power` · line 1859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = 17 ^ s) : False
```

- `OMA.A274721.PellAux.exact_index` · line 1875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.exact_index {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z ^ k).im = 17 ^ s) : k = 1
```

- `OMA.A274721.PellAux.fundamental` · line 1913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.fundamental {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 2 ≤ s)
  (hy : z.im = 17 ^ s) : ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.PellAux.pell_bound` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  17 ^ s ≤ (2 * D.sqrt + 1) ^ ((D.sqrt + 1) * (2 * D.sqrt))
```

- `OMA.A274721.PellAux.cofactor_bound` · line 1962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  have t := (17 ^ (n % 2) * M).sqrt;
  n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.PellAux.numeric_bound` · line 1982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  6500000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.Weight.split_mod` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.split_mod {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ e f, e * f = s.q.toNat ∧ ↑e ∣ s.p - OMA.A274721.Weight.base d s.q ∧ ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.gpos` · line 2023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.1
```

- `OMA.A274721.Weight.Encodes.ipos` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.ipos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.1
```

- `OMA.A274721.Weight.Encodes.kpos` · line 2025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.kpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.2
```

- `OMA.A274721.Weight.Encodes.eq` · line 2026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.eq {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : c.1 * c.2.1 * f = s.q.toNat
```

- `OMA.A274721.Weight.Encodes.gcd` · line 2027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gcd {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : (c.1 * c.2.1).gcd f = c.1
```

- `OMA.A274721.Weight.Encodes.left` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑(c.1 * c.2.1) ∣ s.p - OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.right` · line 2029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.rem` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.rem {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r = (a - s.p).toNat / (c.1 * c.2.1).lcm f
```

- `OMA.A274721.Weight.Encodes.low` · line 2031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.low {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r < c.1
```

- `OMA.A274721.Weight.Encodes.last` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.last {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : f = c.2.2 + r
```

- `OMA.A274721.Weight.enc` · line 2034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.enc {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : ∃ c f r, OMA.A274721.Weight.Encodes s c f r
```

- `OMA.A274721.Weight.same` · line 2058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.same {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f u r v : ℕ}
  (h : OMA.A274721.Weight.Encodes s c f r) (j : OMA.A274721.Weight.Encodes t c u v) : s = t
```

- `OMA.A274721.Weight.triple_inj` · line 2102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.triple_inj {d a : ℤ} : Function.Injective OMA.A274721.Weight.triple
```

- `OMA.A274721.Weight.in_box` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.in_box {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  OMA.A274721.Weight.triple s ∈ OMA.A274721.Weight.box (2 * a.toNat + 1) ∧
    OMA.A274721.Weight.mass (OMA.A274721.Weight.triple s) ≤ s.q.toNat
```

- `OMA.A274721.Weight.log_aux` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.log (y / x) ≤ y - x
```

- `OMA.A274721.Weight.sum_cost_aux` · line 2142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
  ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ R ∧
    (↑n ≤ R → ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ ↑n * Real.log (R / ↑n) + ↑n)
```

- `OMA.A274721.Weight.fee_total` · line 2175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.fee_total (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.Weight.box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.step_cost` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.step_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a v) ≤
          Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) +
            OMA.A274721.Weight.fee (2 * a.toNat + 1) (OMA.A274721.Weight.triple s)
```

- `OMA.A274721.Weight.first_period` · line 2228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.first_period {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n,
    0 < n ∧
      (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s ∧
        Set.InjOn (fun i => OMA.A274721.Weight.triple ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] s))
          ↑(Finset.range n)
```

- `OMA.A274721.Weight.orbit_cost` · line 2249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.orbit_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤
          ∑ i ∈ Finset.range n,
            OMA.A274721.Weight.fee (2 * a.toNat + 1)
              (OMA.A274721.Weight.triple
                ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] (OMA.A274721.PellAux.Reduced.start ha d)))
```

- `OMA.A274721.Weight.short_unit` · line 2264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.short_unit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧ 0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.height` · line 2284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑s * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.log17` · line 2336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log17 : 8 < 3 * Real.log 17
```

- `OMA.A274721.Weight.logB` · line 2346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.logB : Real.log 600001 < 14
```

- `OMA.A274721.Weight.cofactor` · line 2355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  90000000000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.exceptional_cofactor` · line 2381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_cofactor {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ M,
    OMA.S_oeis_a274721.a n ^ 2 + 1 = 17 ^ n * M ∧
      ¬17 ∣ M ∧
        90000000000 < 17 ^ (n % 2) * M ∧
          17 ^ n * M ≤ OMA.A274721.limit5 n ^ 2 ∧
            have t := (17 ^ (n % 2) * M).sqrt;
            n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.KernelBound.shrink_pow` · line 2417 · verified · axioms `propext`

```lean
OMA.A274721.KernelBound.shrink_pow {d : ℤ} (z : ℤ√d) (n : ℕ) :
  (z ^ n).re = (OMA.A274721.KernelBound.shrink z ^ n).re ∧ (z ^ n).im = z.im * (OMA.A274721.KernelBound.shrink z ^ n).im
```

- `OMA.A274721.KernelBound.not_double` · line 2426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.not_double {d : ℤ} {z : ℤ√d} {p : ℕ} (hp : Nat.Prime p) (hz : z.norm = -1) (hy : 0 < z.im)
  (hb : 17 ∣ z.im) : ¬289 ∣ (OMA.A274721.KernelBound.shrink z ^ p).im
```

- `OMA.A274721.KernelBound.drop_factor` · line 2445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s) (div : 17 ^ s ∣ b * c) :
  17 ^ (s - 1) ∣ b
```

- `OMA.A274721.KernelBound.prime_factor_bound` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.prime_factor_bound {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (pe : 2 < p)
  (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) :
  17 ^ s ≤ 4 * z.re ^ 2 + 1
```

- `OMA.A274721.KernelBound.long_power` · line 2488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.long_power {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (hz : z.norm = -1)
  (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) (hn : (z ^ p).norm = -1) :
  17 ^ (3 * s) ≤ 16 * (z ^ p).re ^ 2
```

- `OMA.A274721.KernelBound.no_power` · line 2517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.no_power {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ k).im) (hn : (z ^ k).norm = -1)
  (short : 16 * (z ^ k).re ^ 2 < 17 ^ (3 * s)) : k = 1
```

- `OMA.A274721.KernelBound.minimal` · line 2543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.minimal {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ z.im) (short : 16 * z.re ^ 2 < 17 ^ (3 * s)) :
  ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.KernelBound.short_enough` · line 2553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5 ^ n) : 16 * ↑x ^ 2 < 17 ^ (3 * (n / 2))
```

- `OMA.A274721.KernelBound.gcd_small` · line 2570 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.gcd_small {D g : ℕ} (hd : Squarefree D) (h : g ^ 2 ∣ 2 ^ 2 * D) : g ≤ 2
```

- `OMA.A274721.KernelBound.first_coord` · line 2585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : OMA.A274721.PellAux.Reduced (↑D) a) :
  (OMA.A274721.Weight.triple s).1 ≤ 2
```

- `OMA.A274721.KernelBound.smaller_fee` · line 2610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.smaller_fee (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.KernelBound.small_box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.small_unit` · line 2634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a ^ 2 < ↑D) (hu : ↑D < (a + 1) ^ 2)
  (hd : Squarefree D) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧
      0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_height` · line 2655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n) (hx : x < 5 ^ n) (hD : Squarefree D)
  (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_large` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n) (hx : x < 5 ^ n)
  (hD : Squarefree D) (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) : 6250000000000 < D
```

- `OMA.A274721.exceptional_squarefree` · line 2750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_squarefree {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ D b,
    Squarefree D ∧
      6250000000000 < D ∧
        OMA.S_oeis_a274721.a n ^ 2 + 1 = D * (17 ^ (n / 2) * b) ^ 2 ∧
          D * (17 ^ (n / 2) * b) ^ 2 ≤ OMA.A274721.limit5 n ^ 2 ∧
            have B := 2 * D.sqrt + 1;
            ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

### [`Det.lean`](lean/Det.lean)

**verified.**

- `OMA.A274721.Interpolation.theta_coeff` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`IDs.lean`](lean/unverified/IDs.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Inter.lean`](lean/Inter.lean)

**verified (not standalone, imports `Checked.lean`).**

- `OMA.A274721.Interpolation.theta_coeff` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`MatrixAux.lean`](lean/MatrixAux.lean)

**verified (not standalone, imports `Inter.lean`).**

- `OMA.A274721.Interpolation.q_monic` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_monic : OMA.A274721.Interpolation.q.Monic
```

- `OMA.A274721.Interpolation.q_deg` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_deg : OMA.A274721.Interpolation.q.natDegree = 2
```

- `OMA.A274721.Interpolation.pi_star` · line 22 · verified · axioms `propext`

```lean
OMA.A274721.Interpolation.pi_star : OMA.A274721.J * star OMA.A274721.J = 17
```

- `OMA.A274721.Interpolation.pi_ne` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pi_ne : OMA.A274721.Interpolation.ι OMA.A274721.J ≠ 0
```

- `OMA.A274721.Interpolation.pibar_ne` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pibar_ne : OMA.A274721.Interpolation.ι (star OMA.A274721.J) ≠ 0
```

- `OMA.A274721.Interpolation.alpha_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.alpha_ne : OMA.A274721.Interpolation.α ≠ 0
```

- `OMA.A274721.Interpolation.map_I` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_I : OMA.A274721.Interpolation.ι OMA.A274721.I = Complex.I
```

- `OMA.A274721.Interpolation.map_q` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_q :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q =
    Polynomial.X ^ 2 - (Polynomial.C Complex.I * Polynomial.X + 1)
```

- `OMA.A274721.Interpolation.roots_zeta` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.roots_zeta {u : ℂ} (h : u ^ 2 = 3) :
  Polynomial.X - Polynomial.C (OMA.A274721.Interpolation.zeta u) ∣
    Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q
```

- `OMA.A274721.Interpolation.q_alpha` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_alpha :
  OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ 2 *
      Polynomial.eval OMA.A274721.Interpolation.α
        (Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q) =
    -Complex.I
```

- `OMA.A274721.Interpolation.zeta_ne` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne {u : ℂ} (h : u ^ 2 = 3) : OMA.A274721.Interpolation.zeta u ≠ 0
```

- `OMA.A274721.Interpolation.zeta_ne_alpha` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne_alpha {u : ℂ} (h : u ^ 2 = 3) :
  OMA.A274721.Interpolation.zeta u ≠ OMA.A274721.Interpolation.α
```

- `OMA.A274721.Interpolation.inject_q` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.inject_q {n l K D : ℕ} {c : ℂ} {F G : Polynomial ℂ} (hc : c ≠ 0) (hl : l ≤ n)
  (hf : F.natDegree < l) (hg : G.natDegree < l) (hk : 0 < K) (hd : 0 < D) (hcount : 2 * l + 2 ≤ 2 * K + D)
  (hq : Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ K ∣ F + Polynomial.X ^ n * G)
  (ha : (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣ F + Polynomial.C c * Polynomial.X ^ n * G) :
  F = 0 ∧ G = 0
```

- `OMA.A274721.Interpolation.block_deg` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_deg {l : ℕ} (v : Fin l → ℂ) (hl : 0 < l) :
  (OMA.A274721.Interpolation.block v).natDegree < l
```

- `OMA.A274721.Interpolation.block_coeff` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_coeff {l : ℕ} (v : Fin l → ℂ) (j : Fin l) :
  (OMA.A274721.Interpolation.block v).coeff ↑j = v j
```

- `OMA.A274721.Interpolation.minor_exists` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_exists {m r : Type} [Fintype m] [DecidableEq m] [Fintype r] (A : Matrix r m GaussianInt)
  (hi : ∀ (v : m → ℂ), (A.map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0 → v = 0) : ∃ f, (A.submatrix (⇑f) id).det ≠ 0
```

- `OMA.A274721.Interpolation.remq_deg` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_deg {k : ℕ} (hk : 0 < k) (e : ℕ) : (OMA.A274721.Interpolation.remq k e).natDegree < 2 * k
```

- `OMA.A274721.Interpolation.remq_sub` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_sub (k e : ℕ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ e - Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.remq k e)
```

- `OMA.A274721.Interpolation.remBlock_dvd` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_dvd {l : ℕ} (k b : ℕ) (v : Fin l → ℂ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ b * OMA.A274721.Interpolation.block v - OMA.A274721.Interpolation.remBlock k b v
```

- `OMA.A274721.Interpolation.remBlock_coeff` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_coeff {l : ℕ} (k b h : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h =
    ∑ i, OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.remq k (b + ↑i)).coeff h) * v i
```

- `OMA.A274721.Interpolation.remBlock_high` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_high {l k h : ℕ} (hk : 0 < k) (hh : 2 * k ≤ h) (b : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h = 0
```

- `OMA.A274721.Interpolation.blocks_dvd` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.blocks_dvd {l k : ℕ} (hk : 0 < k) (n : ℕ) (f g : Fin l → ℂ)
  (h :
    ∀ (j : Fin (2 * k)),
      (OMA.A274721.Interpolation.remBlock k 0 f).coeff ↑j + (OMA.A274721.Interpolation.remBlock k n g).coeff ↑j = 0) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    OMA.A274721.Interpolation.block f + Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.jet_id` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_id {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (i : Fin l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ (b + ↑i))).coeff h
```

- `OMA.A274721.Interpolation.jet_sum` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_sum {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (v : Fin l → ℂ) :
  (∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * v i) *
      OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ b * OMA.A274721.Interpolation.block v)).coeff h
```

- `OMA.A274721.Interpolation.twist_ne` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : OMA.A274721.Interpolation.twist n c ≠ 0
```

- `OMA.A274721.Interpolation.jets_dvd` · line 234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jets_dvd {l n D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (f g : Fin l → ℂ)
  (hj :
    ∀ (h : Fin D),
      ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c ↑h ↑i) * f i +
          ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) ↑h ↑i) * g i =
        0) :
  (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣
    OMA.A274721.Interpolation.block f +
      Polynomial.C (OMA.A274721.Interpolation.twist n c) * Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.mat_inj` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_inj {l n k D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k)
  (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) (v : OMA.A274721.Interpolation.Col l → ℂ)
  (hv : ((OMA.A274721.Interpolation.mat n l k D c).map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0) : v = 0
```

- `OMA.A274721.Interpolation.deficit_sum` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.deficit_sum (l d : ℕ) (hd : d ≤ l) : ∑ i, (d - OMA.A274721.Interpolation.idx i) = d * (d + 1)
```

- `OMA.A274721.Interpolation.exponent_bound` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.exponent_bound {l : ℕ} (s : Finset (OMA.A274721.Interpolation.Col l))
  (σ : Equiv.Perm (OMA.A274721.Interpolation.Col l)) :
  OMA.A274721.Interpolation.fee s.card ≤ ∑ i ∈ s, OMA.A274721.Interpolation.idx (σ i)
```

- `OMA.A274721.Interpolation.idx_mirror` · line 338 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.idx_mirror {l : ℕ} (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) = l - 1 - OMA.A274721.Interpolation.idx i
```

- `OMA.A274721.Interpolation.mat_cell` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_cell {l n k D : ℕ} (c : GaussianInt) (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) (h : OMA.A274721.Interpolation.weighted r = true) :
  OMA.A274721.J ^ OMA.A274721.Interpolation.idx i *
      star OMA.A274721.J ^ OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) ∣
    OMA.A274721.Interpolation.mat n l k D c r i
```

- `OMA.A274721.Interpolation.det_factor` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_factor {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ∣
    ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.det_bound` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_bound {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D)
  (ne : ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det ≠ 0) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.large_minor` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.large_minor {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.no_short_from_minors` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_short_from_minors {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D)
  (small :
    ∀ (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D),
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det <
        17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card) :
  ¬OMA.A274721.Short n c
```

### [`PellAux.lean`](lean/unverified/PellAux.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `norm_sq_pow` · line 6 · unverified · axioms unavailable

```lean
theorem norm_sq_pow (h : z.norm = -1) (n : ℕ) : (z^n).norm ^ 2 = 1
```

- `im_dvd` · line 11 · unverified · axioms unavailable

```lean
theorem im_dvd (z : ℤ√d) (n : ℕ) : z.im ∣ (z^n).im
```

- `growth` · line 18 · unverified · axioms unavailable

```lean
theorem growth (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
    1 ≤ (z^k).re ∧ k * z.im ≤ (z^k).im
```

- `scalar_real` · line 32 · unverified · axioms unavailable

```lean
theorem scalar_real (h : z.norm^2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `diff_dvd` · line 41 · unverified · axioms unavailable

```lean
theorem diff_dvd (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
    (eq : 17 ∣ (z^i).re * (z^j).im - (z^i).im * (z^j).re) :
    17 ∣ (z^(j-i)).im
```

- `scalar_index` · line 54 · unverified · axioms unavailable

```lean
theorem scalar_index (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z^k).im) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z^t).im
```

- `first_terms` · line 92 · unverified · axioms unavailable

```lean
theorem first_terms (hy : 17 ∣ z.im) (n : ℕ) :
    289 ∣ (z^(n+1)).re - z.re^(n+1) ∧
    289*z.im ∣ (z^(n+1)).im - ((n:ℤ)+1)*z.re^n*z.im
```

- `prime_step` · line 112 · unverified · axioms unavailable

```lean
theorem prime_step (hd : 0 < d) (hz : z.norm^2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
    (div : 17 ∣ z.im) {p s : ℕ} (hp : p.Prime) (eq : (z^p).im = 17^s) : False
```

- `index_bound` · line 172 · unverified · axioms unavailable

```lean
theorem index_bound (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z^k).im = 17^s) : k ≤ 18
```

- `coe_power` · line 190 · unverified · axioms unavailable

```lean
theorem coe_power (g : Solution₁ d) (n : ℕ) :
    ((g^n : Solution₁ d) : ℤ√d) = (g : ℤ√d)^n
```

- `generator` · line 197 · unverified · axioms unavailable

```lean
theorem generator (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
    ∃ (g : Solution₁ d) (w : ℤ√d) (k : ℕ), IsFundamental g ∧
      w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w^2 = g ∧ w^k = z
```

- `pos` · line 279 · unverified · axioms unavailable

```lean
theorem pos (s : Reduced d a) : 0 < s.q
```

- `digit_bounds` · line 290 · unverified · axioms unavailable

```lean
theorem digit_bounds (s : Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2*a
```

- `nxt_eq` · line 302 · unverified · axioms unavailable

```lean
theorem nxt_eq (s : Reduced d a) : s.nxt = s.q*s.digit-s.p
```

- `nxt_bounds` · line 306 · unverified · axioms unavailable

```lean
theorem nxt_bounds (s : Reduced d a) :
    0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a-s.nxt < s.q ∧ s.q ≤ a+s.nxt
```

- `nxt_dvd` · line 317 · unverified · axioms unavailable

```lean
theorem nxt_dvd (s : Reduced d a) : s.q ∣ d-s.nxt^2
```

- `den_eq` · line 325 · unverified · axioms unavailable

```lean
theorem den_eq (s : Reduced d a) : s.den*s.q = d-s.nxt^2
```

- `den_bounds` · line 328 · unverified · axioms unavailable

```lean
theorem den_bounds (s : Reduced d a) (hl : a^2 < d) (hu : d < (a+1)^2) :
    a-s.nxt < s.den ∧ s.den ≤ a+s.nxt
```

- `unique` · line 345 · unverified · axioms unavailable

```lean
theorem unique {s t : Reduced d a} (p : s.p = t.p) (q : s.q = t.q) : s=t
```

- `digit_unique` · line 348 · unverified · axioms unavailable

```lean
theorem digit_unique {s t : Reduced d a} (e : s.nxt = t.nxt) (f : s.q = t.q) :
    s.digit ≤ t.digit
```

- `step_inj` · line 358 · unverified · axioms unavailable

```lean
theorem step_inj (hl : a^2 < d) (hu : d < (a+1)^2) :
    Function.Injective (step hl hu)
```

- `code_inj` · line 375 · unverified · axioms unavailable

```lean
theorem code_inj : Function.Injective (code (d:=d) (a:=a))
```

- `returns` · line 382 · unverified · axioms unavailable

```lean
theorem returns (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (a.toNat+1)*(2*a.toNat) ∧ (step hl hu)^[n] s = s
```

- `advance` · line 408 · unverified · axioms unavailable

```lean
theorem advance (hl : a^2 < d) (hu : d < (a+1)^2) {s : Reduced d a} {w : ℤ√d}
    (h : Rep s w) :
    ∃ v, Rep (step hl hu s) v ∧ 0 < v.im ∧ s.q * size a v ≤ (2*a+1)*size a w
```

- `orbit` · line 457 · unverified · axioms unavailable

```lean
theorem orbit (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) (n : ℕ) :
    ∃ w, Rep ((step hl hu)^[n] (start ha d)) w ∧
      (0 < n → 0 < w.im) ∧ size a w ≤ (2*a+1)^n
```

- `fund_bound` · line 473 · unverified · axioms unavailable

```lean
theorem fund_bound (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2)
    {g : Solution₁ d} (hg : IsFundamental g) :
    g.x ≤ ((2*a+1)^((a.toNat+1)*(2*a.toNat)))^2
```

- `lucas_eq` · line 507 · unverified · axioms unavailable

```lean
theorem lucas_eq (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ}
    (ha : z.re ≡ a [ZMOD 289]) (n : ℕ) :
    (z^n).im ≡ (lucas a n).1 [ZMOD 289] ∧
    (z^(n+1)).im ≡ (lucas a n).2 [ZMOD 289]
```

- `tiny_rank` · line 523 · unverified · axioms unavailable

```lean
theorem tiny_rank : ∀ p : Fin 19, p.val.Prime → 2 < p.val → p.val ≠ 3 →
    ∀ a : Fin 289, (lucas a.val p.val).1 ≠ 0
```

- `lucas_small` · line 526 · unverified · axioms unavailable

```lean
theorem lucas_small (a n : ℕ) : (lucas a n).1 < 289 ∧ (lucas a n).2 < 289
```

- `rank_three_dvd` · line 531 · unverified · axioms unavailable

```lean
theorem rank_three_dvd {p s : ℕ} (hp : p.Prime) (le : p ≤ 18)
    (hz : z.norm = -1) (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : (17:ℤ)^s ∣ (z^p).im) : p=3
```

- `rank_three` · line 547 · unverified · axioms unavailable

```lean
theorem rank_three {p s : ℕ} (hp : p.Prime) (le : p ≤ 18)
    (hz : z.norm = -1) (hy : z.im = 1) (hs : 2 ≤ s) (e : (z^p).im = 17^s) : p=3
```

- `not17` · line 558 · unverified · axioms unavailable

```lean
theorem not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
    ((⟨4,1⟩ : ℤ√17)^k).im ≠ 17^s
```

- `no17pell` · line 569 · unverified · axioms unavailable

```lean
theorem no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re)
    {s : ℕ} (hs : 0 < s) (hi : z.im = 17^s) : False
```

- `not17power` · line 586 · unverified · axioms unavailable

```lean
theorem not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = 17^s) : False
```

- `exact_index` · line 602 · unverified · axioms unavailable

```lean
theorem exact_index (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z^k).im = 17^s) : k = 1
```

- `fundamental` · line 640 · unverified · axioms unavailable

```lean
theorem fundamental (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
    {s : ℕ} (hs : 2 ≤ s) (hy : z.im = 17^s) :
    ∃ g : Solution₁ d, IsFundamental g ∧ (g : ℤ√d) = z^2
```

- `pell_bound` · line 650 · unverified · axioms unavailable

```lean
theorem pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = D * (17^s)^2) :
    17^s ≤ (2*D.sqrt+1)^((D.sqrt+1)*(2*D.sqrt))
```

- `cofactor_bound` · line 689 · unverified · axioms unavailable

```lean
theorem cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n)
    (eq : x^2+1 = 17^n * M) :
    let t
```

- `numeric_bound` · line 709 · unverified · axioms unavailable

```lean
theorem numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n)
    (eq : x^2+1 = 17^n * M) : 6500000 < 17^(n%2)*M
```

### [`Prefix.lean`](lean/unverified/Prefix.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `f_zero` · line 43 · unverified · axioms unavailable

```lean
theorem f_zero (j : ℤ) : f 0 j = 1
```

- `f_pascal` · line 45 · unverified · axioms unavailable

```lean
theorem f_pascal (d : ℕ) (j : ℤ) : f (d+1) j - f (d+1) (j-1) = f d j
```

- `f_rec` · line 48 · unverified · axioms unavailable

```lean
theorem f_rec (d : ℕ) (j : ℤ) : (j : GaussianInt) * f d j = (j + (d : GaussianInt)) * f d (j-1)
```

- `tr_lin` · line 71 · unverified · axioms unavailable

```lean
theorem tr_lin (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (fun i => a * g i + b * h i) m j =
    a * tr X Y g m j + b * tr X Y h m j
```

- `u_rec` · line 81 · unverified · axioms unavailable

```lean
theorem u_rec (d : ℕ) : Rec d (u d)
```

- `tr_rec` · line 88 · unverified · axioms unavailable

```lean
theorem tr_rec {d : ℕ} (hg : Rec d g) (m : ℕ) (j : ℤ) :
    (j : GaussianInt) * tr X Y g (m+1) j - (j+(d : GaussianInt)) * tr X Y g (m+1) (j-1) =
      -(↑(m+1 : ℕ) : GaussianInt) * Y * (tr X Y g m (j-1) - tr X Y g m (j-1-1))
```

- `tr_no_pair` · line 104 · unverified · axioms unavailable

```lean
theorem tr_no_pair {d : ℕ} (hg : Rec d g) (h0 : g 0 ≠ 0)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ)
    (lo : 0 ≤ j) (hi : j ≤ m) (a : tr X Y g m j = 0)
    (b : tr X Y g m (j-1) = 0) : False
```

- `tr_u_dvd` · line 128 · unverified · axioms unavailable

```lean
theorem tr_u_dvd (d m s : ℕ) (j : ℤ) (hj : j+s ≤ m) :
    X^s ∣ tr X Y (u d) m j
```

- `tr_v_dvd` · line 145 · unverified · axioms unavailable

```lean
theorem tr_v_dvd (d m s : ℕ) (j : ℤ) (hj : s ≤ j+d+1) :
    Y^s ∣ tr X Y (v d) m j
```

- `tr_pascal` · line 167 · unverified · axioms unavailable

```lean
theorem tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
    tr X Y (f (d+1)) m j - tr X Y (f (d+1)) m (j-1) = tr X Y (f d) m j
```

- `tr_constant` · line 176 · unverified · axioms unavailable

```lean
theorem tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (f 0) m j = (X-Y)^m
```

- `mag_mul` · line 184 · unverified · axioms unavailable

```lean
theorem mag_mul (a b : GaussianInt) : mag (a*b) = mag a * mag b
```

- `mag_sub` · line 187 · unverified · axioms unavailable

```lean
theorem mag_sub (a b : GaussianInt) : mag (a-b) ≤ mag a + mag b
```

- `mag_sq` · line 192 · unverified · axioms unavailable

```lean
theorem mag_sq (a : GaussianInt) : mag a ^ 2 = (a.norm : ℝ)
```

- `mag_lb` · line 196 · unverified · axioms unavailable

```lean
theorem mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ mag a
```

- `f_bound` · line 202 · unverified · axioms unavailable

```lean
theorem f_bound (d j : ℕ) : mag (f d j) ≤ (2:ℝ)^j * 2^d
```

- `tr_f_bound` · line 210 · unverified · axioms unavailable

```lean
theorem tr_f_bound {D E L : ℝ}
    (hx : mag (X-Y) ≤ D) (hy : mag Y ≤ E) (he : 2 ≤ L)
    (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D*L + E = L * (D+E/L))
    (m d j : ℕ) : mag (tr X Y (f d) m j) ≤ 2^j * L^d * (D+E/L)^m
```

- `tr_u_neg` · line 240 · unverified · axioms unavailable

```lean
theorem tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) :
    tr X Y (u d) m j = 0
```

- `tr_u_bound` · line 246 · unverified · axioms unavailable

```lean
theorem tr_u_bound {Q R : ℝ} (hx : mag X ≤ Q) (hy : mag Y ≤ Q)
    (hq : 0 ≤ Q) (hr : 3*Q ≤ 2*R)
    (m d j : ℕ) : mag (tr X Y (u d) m j) ≤ 2^j * 2^d * R^m
```

- `weights_rec` · line 270 · unverified · axioms unavailable

```lean
theorem weights_rec (a b : GaussianInt) (d : ℕ) : Rec d (weights a b d)
```

- `weights_dvd` · line 275 · unverified · axioms unavailable

```lean
theorem weights_dvd {a b : GaussianInt} {d m s : ℕ} {j : ℤ}
    (hx : X^s ∣ a) (hy : Y^s ∣ a-b) (h1 : j+s ≤ m) (h2 : s ≤ j+d+1) :
    (X*Y)^s ∣ tr X Y (weights a b d) m j
```

- `weights_bound` · line 286 · unverified · axioms unavailable

```lean
theorem weights_bound {a b : GaussianInt} (hx : mag X ≤ 169) (hy : mag Y ≤ 169)
    (hxy : mag (X-Y) ≤ 3/2) (n : ℕ) (ha : mag a ≤ 5^n) (hb : mag b ≤ 2)
    (k j : ℕ) (hj : j ≤ 2*k) :
    mag (tr X Y (weights a b k) (5*k) j) ≤
    5^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k))
```

- `rates` · line 303 · unverified · axioms unavailable

```lean
theorem rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11) :
    (5:ℝ)^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k)) <
      13^(12*k)
```

- `no_small_pair` · line 318 · unverified · axioms unavailable

```lean
theorem no_small_pair {a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (xsz : mag X ≤ 169) (ysz : mag Y ≤ 169) (dsz : mag (X-Y) ≤ 3/2)
    (prod : mag (X*Y) = 13^4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y)
    (hx : X^(3*k) ∣ a) (hy : Y^(3*k) ∣ a-b)
    (ha : mag a ≤ 5^n) (hb : mag b ≤ 2) (hab : a-b ≠ 0) : False
```

- `div_A` · line 348 · unverified · axioms unavailable

```lean
theorem div_A {x : ℤ} {k : ℕ} (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : A^(3*k) ∣ (x:GaussianInt)-I
```

- `div_B` · line 366 · unverified · axioms unavailable

```lean
theorem div_B {x : ℤ} {k : ℕ} (h : A^(3*k) ∣ (x:GaussianInt)-I) :
    B^(3*k) ∣ (x:GaussianInt)+I
```

- `mag_A` · line 375 · unverified · axioms unavailable

```lean
theorem mag_A : mag A = 169
```

- `mag_B` · line 381 · unverified · axioms unavailable

```lean
theorem mag_B : mag B = 169
```

- `exclude_signed` · line 387 · unverified · axioms unavailable

```lean
theorem exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (hx : x.natAbs < 5^n) (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : False
```

- `tail13` · line 419 · unverified · axioms unavailable

```lean
theorem tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5^n) (hd : 13^n ∣ x^2+1) :
    False
```

- `possible_prime` · line 442 · unverified · axioms unavailable

```lean
theorem possible_prime {p n x : ℕ} (hp : p.Prime) (hn : 1 < n)
    (hx : x < 5^n) (h : p^n ∣ x^2+1) : p = 5 ∨ p = 13 ∨ p = 17
```

- `max_witness` · line 463 · unverified · axioms unavailable

```lean
theorem max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0)
    (h : maxExp m = n) : ∃ p : ℕ, p.Prime ∧ p^n ∣ m ∧ ¬p^(n+1) ∣ m
```

- `eligible` · line 475 · unverified · axioms unavailable

```lean
theorem eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5^n)
    (hd : 5^n ∣ x^2+1) (he : ¬5^(n+1) ∣ x^2+1) : maxExp (x^2+1) = n
```

- `root_sum` · line 498 · unverified · axioms unavailable

```lean
theorem root_sum {p n x y : ℕ} (pr : p.Prime) (odd : 2 < p) (hn : 0 < n)
    (hx : p^n ∣ x^2+1) (hy : p^n ∣ y^2+1) (hne : x ≠ y)
    (lx : x < p^n) (ly : y < p^n) : x+y = p^n
```

- `root_exists` · line 529 · unverified · axioms unavailable

```lean
theorem root_exists (n : ℕ) : ∃ x : ℕ, 5^n ∣ x^2+1
```

- `first_root` · line 550 · unverified · axioms unavailable

```lean
theorem first_root (n : ℕ) (hn : 0 < n) :
    0 < A034939 n ∧ A034939 n < 5^n ∧ 5^n ∣ (A034939 n)^2+1
```

- `exact_five` · line 564 · unverified · axioms unavailable

```lean
theorem exact_five {n : ℕ} (hn : 1 < n) :
    ∃ x : ℕ, x < 5^n ∧ maxExp (x^2+1) = n
```

- `least_properties` · line 591 · unverified · axioms unavailable

```lean
theorem least_properties {n : ℕ} (hn : 1 < n) :
    a n < 5^n ∧ maxExp ((a n)^2+1) = n ∧ (n = 4 → a n ≤ 182)
```

- `from_five` · line 602 · unverified · axioms unavailable

```lean
theorem from_five {n : ℕ} (hn : 1 < n) (hd : 5^n ∣ (a n)^2+1) :
    a n = A034939 n ∨ a n = 5^n - A034939 n
```

- `checks_sound` · line 618 · unverified · axioms unavailable

```lean
theorem checks_sound {p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    {n : ℕ} (hn : 1 < n) (hd : p^n ∣ (a n)^2+1) (es : List ℕ)
    (s r : ℕ) (start : s ≤ n) (ok : checks p es s r = true) : ∀ e ∈ es, e < n
```

- `exclude13` · line 638 · unverified · axioms unavailable

```lean
theorem exclude13 {n : ℕ} (hn : 1 < n) (hd : 13^n ∣ (a n)^2+1) : False
```

- `small17` · line 644 · unverified · axioms unavailable

```lean
theorem small17 {n : ℕ} (hn : 1 < n) (hd : 17^n ∣ (a n)^2+1) : 6568 < n
```

- `reduction` · line 649 · unverified · axioms unavailable

```lean
theorem reduction (h17 : ∀ n x : ℕ, 6568 < n → x < 5^n → 17^n ∣ x^2+1 →
      ¬17^(n+1) ∣ x^2+1 → False) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n
```

- `margin_nat` · line 666 · unverified · axioms unavailable

```lean
theorem margin_nat {a s h : ℕ} (hh : 480*s ≤ h) (ha : 4*a ≤ 7*h) (hs : 0 < s) :
    2^(10*s) * 5^a < 17^h
```

- `margin` · line 681 · unverified · axioms unavailable

```lean
theorem margin {a s h : ℕ} (hh : 480*s ≤ h) (ha : 4*a ≤ 7*h) (hs : 0 < s) :
    (2:ℝ)^(10*s) * 5^a < 17^h
```

- `oriented` · line 686 · unverified · axioms unavailable

```lean
theorem oriented {x : ℕ} {n : ℕ} (hn : 0 < n) (hd : 17^n ∣ x^2+1) :
    ∃ z : ℤ, z.natAbs = x ∧ J^n ∣ (z:GaussianInt)-I ∧ (star J)^n ∣ (z:GaussianInt)+I
```

- `oriented_dvd` · line 724 · unverified · axioms unavailable

```lean
theorem oriented_dvd {n m M d j s h : ℕ}
    (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ a) (hb : (star J)^m ∣ a-b)
    (h1 : j+s ≤ M) (h2 : s ≤ j+d+1) (h3 : h ≤ n*s) (h4 : h ≤ m) :
    (17:GaussianInt)^h ∣ tr X Y (weights a b d) M j
```

- `oriented_bound` · line 746 · unverified · axioms unavailable

```lean
theorem oriented_bound {n m M d j : ℕ} (hn : 0 < n)
    (hx : mag X ≤ 5^n) (hy : mag Y ≤ 5^n) (hxy : mag (X-Y) ≤ 2)
    (ha : mag a ≤ 5^m) (hb : mag b ≤ 2) :
    mag (tr X Y (weights a b d) M j) ≤
      2^(j+2*M) * 5^(m+n*d) + 2^(1+j+d+M) * 5^(n*M)
```

- `oriented_zero` · line 772 · unverified · axioms unavailable

```lean
theorem oriented_zero {n m M d j s h : ℕ} (hn : 0 < n)
    (hx : J^n ∣ X) (hy : (star J)^n ∣ Y)
    (ha : J^m ∣ a) (hb : (star J)^m ∣ a-b)
    (xs : mag X ≤ 5^n) (ys : mag Y ≤ 5^n) (ds : mag (X-Y) ≤ 2)
    (as' : mag a ≤ 5^m) (bs : mag b ≤ 2)
    (hs : 0 < s) (h1 : j+s ≤ M) (h2 : s ≤ j+d+1) (h3 : h ≤ n*s) (h4 : h ≤ m)
    (h5 : 480*s ≤ h) (h6 : 4*(m+n*d) ≤ 7*h) (h7 : 4*(n*M) ≤ 7*h)
    (h8 : M ≤ 2*s) (h9 : j+d ≤ s) :
    tr X Y (weights a b d) M j = 0
```

- `mag_sub_I` · line 801 · unverified · axioms unavailable

```lean
theorem mag_sub_I (x : ℤ) : mag ((x:GaussianInt)-I) ≤ x.natAbs + 1
```

- `mag_add_I` · line 809 · unverified · axioms unavailable

```lean
theorem mag_add_I (x : ℤ) : mag ((x:GaussianInt)+I) ≤ x.natAbs + 1
```

- `nonzero_plus` · line 814 · unverified · axioms unavailable

```lean
theorem nonzero_plus (x : ℤ) : (x:GaussianInt)+I ≠ 0
```

- `single_identity` · line 819 · unverified · axioms unavailable

```lean
theorem single_identity (X Y a b : GaussianInt) :
    tr X Y (weights a b 1) 4 1 =
    a*(X-Y)^3*(2*X+2*Y) - b*(2*X^4-4*Y*X^3)
```

- `single_nonzero` · line 828 · unverified · axioms unavailable

```lean
theorem single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
    tr ((x:GaussianInt)-I) (x+I) (weights (y-I) (-2*I) 1) 4 1 ≠ 0
```

- `parameters` · line 845 · unverified · axioms unavailable

```lean
theorem parameters {n m : ℕ} (hn : 6568 < n) (hm : 7*n < 4*m)
    (out : 2*m < 5*n ∨ 3*n ≤ m) :
    ∃ s d h : ℕ, 0 < s ∧ d < s ∧ h ≤ n*s ∧ h ≤ m ∧ 480*s ≤ h ∧
      4*(m+n*d) ≤ 7*h ∧ 4*(n*(2*s-d)) ≤ 7*h
```

- `separated17` · line 871 · unverified · axioms unavailable

```lean
theorem separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m)
    (hx : x < 5^n) (hy : y < 5^m) (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1)
    (ne : x ≠ y) : 7*n < 4*m
```

- `unique17` · line 882 · unverified · axioms unavailable

```lean
theorem unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m)
    (hx : x < 5^n) (hy : y < 5^m) (dx : 17^n ∣ x^2+1) (dy : 17^m ∣ y^2+1) :
    x = y
```

- `exception17` · line 936 · unverified · axioms unavailable

```lean
theorem exception17 {n : ℕ} (e : Exception n) :
    6568 < n ∧ a n < 5^n ∧ 17^n ∣ (a n)^2+1 ∧ ¬17^(n+1) ∣ (a n)^2+1
```

- `at_most_one` · line 946 · unverified · axioms unavailable

```lean
theorem at_most_one {n m : ℕ} (en : Exception n) (em : Exception m) : n = m
```

### [`Q.lean`](lean/unverified/Q.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`QQ.lean`](lean/unverified/QQ.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Quality.lean`](lean/Quality.lean)

**verified.**

- `OMA.A274721.Quality.block_power` · line 5 · verified · axioms `propext`

```lean
OMA.A274721.Quality.block_power {a b : ℕ} (h : 17 * a ^ 1000 < b ^ 1000) : 17 ^ 121 * a ^ 121000 < b ^ 121000
```

- `OMA.A274721.Quality.quality_base` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.quality_base {n : ℕ} (hn : 121000 ≤ n) : 17 ^ 121 * (5 ^ 213) ^ n < (17 ^ 121) ^ n
```

- `OMA.A274721.Quality.rad_bound` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.rad_bound {n x M : ℕ} (eq : x ^ 2 + 1 = 17 ^ n * M) : radical (x ^ 2 * (x ^ 2 + 1)) ∣ x * (17 * M)
```

- `OMA.A274721.Quality.high` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5 ^ n) (dx : 17 ^ n ∣ x ^ 2 + 1) :
  radical (x ^ 2 * (x ^ 2 + 1)) ^ 121 < (x ^ 2 + 1) ^ 75
```

### [`Run.lean`](lean/Run.lean)

**verified.**

- `OMA.A274721.f_zero` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 71 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

- `OMA.A274721.exclude13` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude13 {n : ℕ} (hn : 1 < n) (hd : 13 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : False
```

- `OMA.A274721.small17` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.small17 {n : ℕ} (hn : 1 < n) (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 6568 < n
```

- `OMA.A274721.reduction` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.reduction (h17 : ∀ (n x : ℕ), 6568 < n → x < 5 ^ n → 17 ^ n ∣ x ^ 2 + 1 → ¬17 ^ (n + 1) ∣ x ^ 2 + 1 → False)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.margin_nat` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin_nat {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.margin` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.oriented` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented {x n : ℕ} (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  ∃ z, z.natAbs = x ∧ OMA.A274721.J ^ n ∣ ↑z - OMA.A274721.I ∧ star OMA.A274721.J ^ n ∣ ↑z + OMA.A274721.I
```

- `OMA.A274721.oriented_dvd` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_dvd {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b) (h1 : j + s ≤ M)
  (h2 : s ≤ j + d + 1) (h3 : h ≤ n * s) (h4 : h ≤ m) : 17 ^ h ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j
```

- `OMA.A274721.oriented_bound` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_bound {X Y a b : GaussianInt} {n m M d j : ℕ} (hn : 0 < n) (hx : OMA.A274721.mag X ≤ 5 ^ n)
  (hy : OMA.A274721.mag Y ≤ 5 ^ n) (hxy : OMA.A274721.mag (X - Y) ≤ 2) (ha : OMA.A274721.mag a ≤ 5 ^ m)
  (hb : OMA.A274721.mag b ≤ 2) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j) ≤
    2 ^ (j + 2 * M) * 5 ^ (m + n * d) + 2 ^ (1 + j + d + M) * 5 ^ (n * M)
```

- `OMA.A274721.oriented_zero` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_zero {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hn : 0 < n) (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b)
  (xs : OMA.A274721.mag X ≤ 5 ^ n) (ys : OMA.A274721.mag Y ≤ 5 ^ n) (ds : OMA.A274721.mag (X - Y) ≤ 2)
  (as' : OMA.A274721.mag a ≤ 5 ^ m) (bs : OMA.A274721.mag b ≤ 2) (hs : 0 < s) (h1 : j + s ≤ M) (h2 : s ≤ j + d + 1)
  (h3 : h ≤ n * s) (h4 : h ≤ m) (h5 : 480 * s ≤ h) (h6 : 4 * (m + n * d) ≤ 7 * h) (h7 : 4 * (n * M) ≤ 7 * h)
  (h8 : M ≤ 2 * s) (h9 : j + d ≤ s) : OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j = 0
```

- `OMA.A274721.mag_sub_I` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub_I (x : ℤ) : OMA.A274721.mag (↑x - OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.mag_add_I` · line 827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_add_I (x : ℤ) : OMA.A274721.mag (↑x + OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.nonzero_plus` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.nonzero_plus (x : ℤ) : ↑x + OMA.A274721.I ≠ 0
```

- `OMA.A274721.single_identity` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_identity (X Y a b : GaussianInt) :
  OMA.A274721.tr X Y (OMA.A274721.weights a b 1) 4 1 =
    a * (X - Y) ^ 3 * (2 * X + 2 * Y) - b * (2 * X ^ 4 - 4 * Y * X ^ 3)
```

- `OMA.A274721.single_nonzero` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
  OMA.A274721.tr (↑x - OMA.A274721.I) (↑x + OMA.A274721.I)
      (OMA.A274721.weights (↑y - OMA.A274721.I) (-2 * OMA.A274721.I) 1) 4 1 ≠
    0
```

- `OMA.A274721.parameters` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.parameters {n m : ℕ} (hn : 6568 < n) (hm : 7 * n < 4 * m) (out : 2 * m < 5 * n ∨ 3 * n ≤ m) :
  ∃ s d h, 0 < s ∧ d < s ∧ h ≤ n * s ∧ h ≤ m ∧ 480 * s ≤ h ∧ 4 * (m + n * d) ≤ 7 * h ∧ 4 * (n * (2 * s - d)) ≤ 7 * h
```

- `OMA.A274721.separated17` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) (ne : x ≠ y) : 7 * n < 4 * m
```

- `OMA.A274721.unique17` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) : x = y
```

- `OMA.A274721.exception17` · line 954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception17 {n : ℕ} (e : OMA.A274721.Exception n) :
  6568 < n ∧
    OMA.S_oeis_a274721.a n < 5 ^ n ∧
      17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ OMA.S_oeis_a274721.a n ^ 2 + 1
```

- `OMA.A274721.at_most_one` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.at_most_one {n m : ℕ} (en : OMA.A274721.Exception n) (em : OMA.A274721.Exception m) : n = m
```

- `OMA.A274721.total_eq` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.total_eq (f : ℕ → ℕ) (i : ℕ) : OMA.A274721.total f i = ∑ j ∈ Finset.range i, f j
```

- `OMA.A274721.square_columns` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
  ∑ i ∈ Finset.range k, B ^ i * OMA.A274721.column d i ≡ OMA.A274721.value B d k ^ 2 [MOD B ^ k]
```

- `OMA.A274721.block_root` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ∣ OMA.A274721.value B d k ^ 2 + 1
```

- `OMA.A274721.block_size` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k) (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ≤ 1024 * OMA.A274721.value B d k ∧ 1024 * OMA.A274721.value B d k + B ^ k ≤ 1024 * B ^ k
```

- `OMA.A274721.prefix_ok` · line 1080 · verified · axioms `propext`

```lean
OMA.A274721.prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l) (ok : OMA.A274721.balanced B d l = true) :
  OMA.A274721.balanced B d k = true
```

- `OMA.A274721.block_range` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_range {d : ℕ → ℕ} {n : ℕ} (ok : OMA.A274721.balanced (17 ^ 6000000) d 10 = true) (hn : 12000000 < n)
  (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 105000000 < n
```

- `OMA.A274721.testBalanced` · line 1106 · verified · axioms `propext`

```lean
OMA.A274721.testBalanced : OMA.A274721.balanced (17 ^ 6000000) OMA.A274721.testDigits 10 = true
```

- `OMA.A274721.initial` · line 1107 · verified · axioms `propext`

```lean
OMA.A274721.initial :
  OMA.A274721.checks 17
      [2, 4, 7, 13, 23, 40, 71, 125, 220, 388, 684, 1204, 2119, 3731, 6568, 11167, 18985, 32276, 54870, 93280, 158577,
        269582, 458291, 779096, 1324464, 2251590, 3827704, 4200000, 7000000, 12000000]
      2 38 =
    true
```

- `OMA.A274721.exception_large` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_large {n : ℕ} (e : OMA.A274721.Exception n) : 105000000 < n
```

- `OMA.A274721.verified` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.limit_min` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5 ^ n) (d : 5 ^ n ∣ x ^ 2 + 1)
  (h : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n) : OMA.A274721.limit5 n ≤ x
```

- `OMA.A274721.limit_eq` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_eq {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n ↔
    OMA.S_oeis_a274721.a n = OMA.A274721.limit5 n
```

- `OMA.A274721.eligible17` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1)
  (he : ¬17 ^ (n + 1) ∣ x ^ 2 + 1) : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.exception_iff_short` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_iff_short {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ ∃ x < OMA.A274721.limit5 n, 17 ^ n ∣ x ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ x ^ 2 + 1
```

- `OMA.A274721.norm_power` · line 1205 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.norm_power (n : ℕ) : Zsqrtd.norm (OMA.A274721.J ^ n) = 17 ^ n
```

- `OMA.A274721.norm_quot` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt} (e : ↑x - OMA.A274721.I = OMA.A274721.J ^ n * c) :
  x.natAbs ^ 2 + 1 = 17 ^ n * (Zsqrtd.norm c).natAbs
```

- `OMA.A274721.criterion` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.criterion {n : ℕ} (hn : 1 < n) : OMA.A274721.Exception n ↔ ∃ c, OMA.A274721.Short n c
```

- `OMA.A274721.bezout_criterion` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.bezout_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔
    ∃ u v,
      (OMA.A274721.J ^ n).re * v + (OMA.A274721.J ^ n).im * u = -1 ∧
        ¬17 ∣ u ^ 2 + v ^ 2 ∧ 17 ^ n * (u ^ 2 + v ^ 2) ≤ ↑(OMA.A274721.limit5 n) ^ 2
```

- `OMA.A274721.PellAux.norm_sq_pow` · line 1279 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.norm_sq_pow {d : ℤ} {z : ℤ√d} (h : z.norm = -1) (n : ℕ) : (z ^ n).norm ^ 2 = 1
```

- `OMA.A274721.PellAux.im_dvd` · line 1284 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.im_dvd {d : ℤ} (z : ℤ√d) (n : ℕ) : z.im ∣ (z ^ n).im
```

- `OMA.A274721.PellAux.growth` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.growth {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
  1 ≤ (z ^ k).re ∧ ↑k * z.im ≤ (z ^ k).im
```

- `OMA.A274721.PellAux.scalar_real` · line 1305 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_real {d : ℤ} {z : ℤ√d} (h : z.norm ^ 2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `OMA.A274721.PellAux.diff_dvd` · line 1314 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.diff_dvd {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
  (eq : 17 ∣ (z ^ i).re * (z ^ j).im - (z ^ i).im * (z ^ j).re) : 17 ∣ (z ^ (j - i)).im
```

- `OMA.A274721.PellAux.scalar_index` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_index {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z ^ k).im) :
  ∃ t, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z ^ t).im
```

- `OMA.A274721.PellAux.first_terms` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.first_terms {d : ℤ} {z : ℤ√d} (hy : 17 ∣ z.im) (n : ℕ) :
  289 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧ 289 * z.im ∣ (z ^ (n + 1)).im - (↑n + 1) * z.re ^ n * z.im
```

- `OMA.A274721.PellAux.prime_step` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.prime_step {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm ^ 2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
  (div : 17 ∣ z.im) {p s : ℕ} (hp : Nat.Prime p) (eq : (z ^ p).im = 17 ^ s) : False
```

- `OMA.A274721.PellAux.index_bound` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.index_bound {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z ^ k).im = 17 ^ s) : k ≤ 18
```

- `OMA.A274721.PellAux.coe_power` · line 1463 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.coe_power {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) : ↑(g ^ n) = ↑g ^ n
```

- `OMA.A274721.PellAux.generator` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.generator {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
  ∃ g w k, Pell.IsFundamental g ∧ w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w ^ 2 = ↑g ∧ w ^ k = z
```

- `OMA.A274721.PellAux.Reduced.lo` · line 1543 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lo {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : 0 ≤ self.p
```

- `OMA.A274721.PellAux.Reduced.hi` · line 1544 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.hi {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.p ≤ a
```

- `OMA.A274721.PellAux.Reduced.lower` · line 1545 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lower {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : a - self.p < self.q
```

- `OMA.A274721.PellAux.Reduced.upper` · line 1546 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.upper {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ≤ a + self.p
```

- `OMA.A274721.PellAux.Reduced.factor` · line 1547 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.factor {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ∣ d - self.p ^ 2
```

- `OMA.A274721.PellAux.Reduced.pos` · line 1552 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.pos {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 0 < s.q
```

- `OMA.A274721.PellAux.Reduced.digit_bounds` · line 1563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2 * a
```

- `OMA.A274721.PellAux.Reduced.nxt_eq` · line 1575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.nxt = s.q * s.digit - s.p
```

- `OMA.A274721.PellAux.Reduced.nxt_bounds` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a - s.nxt < s.q ∧ s.q ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.nxt_dvd` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_dvd {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.q ∣ d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_eq` · line 1598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.den * s.q = d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_bounds` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) (hl : a ^ 2 < d)
  (hu : d < (a + 1) ^ 2) : a - s.nxt < s.den ∧ s.den ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.unique` · line 1618 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (p : s.p = t.p) (q : s.q = t.q) :
  s = t
```

- `OMA.A274721.PellAux.Reduced.digit_unique` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (e : s.nxt = t.nxt)
  (f : s.q = t.q) : s.digit ≤ t.digit
```

- `OMA.A274721.PellAux.Reduced.step_inj` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.step_inj {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  Function.Injective (OMA.A274721.PellAux.Reduced.step hl hu)
```

- `OMA.A274721.PellAux.Reduced.code_inj` · line 1648 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.code_inj {d a : ℤ} : Function.Injective OMA.A274721.PellAux.Reduced.code
```

- `OMA.A274721.PellAux.Reduced.returns` · line 1655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.returns {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n, 0 < n ∧ n ≤ (a.toNat + 1) * (2 * a.toNat) ∧ (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s
```

- `OMA.A274721.PellAux.Reduced.Rep.re` · line 1675 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.re {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 < w.re
```

- `OMA.A274721.PellAux.Reduced.Rep.im` · line 1676 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.im {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 ≤ w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.norm` · line 1677 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.norm {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  w.norm ^ 2 = s.q ^ 2
```

- `OMA.A274721.PellAux.Reduced.Rep.left` · line 1678 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ w.re - s.p * w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.right` · line 1679 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ d * w.im - s.p * w.re
```

- `OMA.A274721.PellAux.Reduced.advance` · line 1681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.advance {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧ s.q * OMA.A274721.PellAux.Reduced.size a v ≤ (2 * a + 1) * OMA.A274721.PellAux.Reduced.size a w
```

- `OMA.A274721.PellAux.Reduced.orbit` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.orbit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧ OMA.A274721.PellAux.Reduced.size a w ≤ (2 * a + 1) ^ n
```

- `OMA.A274721.PellAux.Reduced.fund_bound` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.fund_bound {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {g : Pell.Solution₁ d} (hg : Pell.IsFundamental g) : g.x ≤ ((2 * a + 1) ^ ((a.toNat + 1) * (2 * a.toNat))) ^ 2
```

- `OMA.A274721.PellAux.lucas_eq` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_eq {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ} (ha : z.re ≡ ↑a [ZMOD 289])
  (n : ℕ) :
  (z ^ n).im ≡ ↑(OMA.A274721.PellAux.lucas a n).1 [ZMOD 289] ∧
    (z ^ (n + 1)).im ≡ ↑(OMA.A274721.PellAux.lucas a n).2 [ZMOD 289]
```

- `OMA.A274721.PellAux.tiny_rank` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.tiny_rank (p : Fin 19) :
  Nat.Prime ↑p → 2 < ↑p → ↑p ≠ 3 → ∀ (a : Fin 289), (OMA.A274721.PellAux.lucas ↑a ↑p).1 ≠ 0
```

- `OMA.A274721.PellAux.lucas_small` · line 1799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_small (a n : ℕ) :
  (OMA.A274721.PellAux.lucas a n).1 < 289 ∧ (OMA.A274721.PellAux.lucas a n).2 < 289
```

- `OMA.A274721.PellAux.rank_three_dvd` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three_dvd {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : 17 ^ s ∣ (z ^ p).im) : p = 3
```

- `OMA.A274721.PellAux.rank_three` · line 1820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (e : (z ^ p).im = 17 ^ s) : p = 3
```

- `OMA.A274721.PellAux.not17` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
  ({ re := 4, im := 1 } ^ k).im ≠ 17 ^ s
```

- `OMA.A274721.PellAux.no17pell` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 0 < s) (hi : z.im = 17 ^ s) :
  False
```

- `OMA.A274721.PellAux.not17power` · line 1859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = 17 ^ s) : False
```

- `OMA.A274721.PellAux.exact_index` · line 1875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.exact_index {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z ^ k).im = 17 ^ s) : k = 1
```

- `OMA.A274721.PellAux.fundamental` · line 1913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.fundamental {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 2 ≤ s)
  (hy : z.im = 17 ^ s) : ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.PellAux.pell_bound` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  17 ^ s ≤ (2 * D.sqrt + 1) ^ ((D.sqrt + 1) * (2 * D.sqrt))
```

- `OMA.A274721.PellAux.cofactor_bound` · line 1962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  have t := (17 ^ (n % 2) * M).sqrt;
  n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.PellAux.numeric_bound` · line 1982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  6500000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.Weight.split_mod` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.split_mod {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ e f, e * f = s.q.toNat ∧ ↑e ∣ s.p - OMA.A274721.Weight.base d s.q ∧ ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.gpos` · line 2023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.1
```

- `OMA.A274721.Weight.Encodes.ipos` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.ipos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.1
```

- `OMA.A274721.Weight.Encodes.kpos` · line 2025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.kpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.2
```

- `OMA.A274721.Weight.Encodes.eq` · line 2026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.eq {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : c.1 * c.2.1 * f = s.q.toNat
```

- `OMA.A274721.Weight.Encodes.gcd` · line 2027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gcd {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : (c.1 * c.2.1).gcd f = c.1
```

- `OMA.A274721.Weight.Encodes.left` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑(c.1 * c.2.1) ∣ s.p - OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.right` · line 2029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.rem` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.rem {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r = (a - s.p).toNat / (c.1 * c.2.1).lcm f
```

- `OMA.A274721.Weight.Encodes.low` · line 2031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.low {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r < c.1
```

- `OMA.A274721.Weight.Encodes.last` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.last {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : f = c.2.2 + r
```

- `OMA.A274721.Weight.enc` · line 2034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.enc {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : ∃ c f r, OMA.A274721.Weight.Encodes s c f r
```

- `OMA.A274721.Weight.same` · line 2058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.same {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f u r v : ℕ}
  (h : OMA.A274721.Weight.Encodes s c f r) (j : OMA.A274721.Weight.Encodes t c u v) : s = t
```

- `OMA.A274721.Weight.triple_inj` · line 2102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.triple_inj {d a : ℤ} : Function.Injective OMA.A274721.Weight.triple
```

- `OMA.A274721.Weight.in_box` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.in_box {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  OMA.A274721.Weight.triple s ∈ OMA.A274721.Weight.box (2 * a.toNat + 1) ∧
    OMA.A274721.Weight.mass (OMA.A274721.Weight.triple s) ≤ s.q.toNat
```

- `OMA.A274721.Weight.log_aux` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.log (y / x) ≤ y - x
```

- `OMA.A274721.Weight.sum_cost_aux` · line 2142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
  ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ R ∧
    (↑n ≤ R → ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ ↑n * Real.log (R / ↑n) + ↑n)
```

- `OMA.A274721.Weight.fee_total` · line 2175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.fee_total (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.Weight.box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.step_cost` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.step_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a v) ≤
          Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) +
            OMA.A274721.Weight.fee (2 * a.toNat + 1) (OMA.A274721.Weight.triple s)
```

- `OMA.A274721.Weight.first_period` · line 2228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.first_period {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n,
    0 < n ∧
      (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s ∧
        Set.InjOn (fun i => OMA.A274721.Weight.triple ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] s))
          ↑(Finset.range n)
```

- `OMA.A274721.Weight.orbit_cost` · line 2249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.orbit_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤
          ∑ i ∈ Finset.range n,
            OMA.A274721.Weight.fee (2 * a.toNat + 1)
              (OMA.A274721.Weight.triple
                ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] (OMA.A274721.PellAux.Reduced.start ha d)))
```

- `OMA.A274721.Weight.short_unit` · line 2264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.short_unit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧ 0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.height` · line 2284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑s * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.log17` · line 2336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log17 : 8 < 3 * Real.log 17
```

- `OMA.A274721.Weight.logB` · line 2346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.logB : Real.log 600001 < 14
```

- `OMA.A274721.Weight.cofactor` · line 2355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  90000000000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.exceptional_cofactor` · line 2381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_cofactor {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ M,
    OMA.S_oeis_a274721.a n ^ 2 + 1 = 17 ^ n * M ∧
      ¬17 ∣ M ∧
        90000000000 < 17 ^ (n % 2) * M ∧
          17 ^ n * M ≤ OMA.A274721.limit5 n ^ 2 ∧
            have t := (17 ^ (n % 2) * M).sqrt;
            n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.KernelBound.shrink_pow` · line 2417 · verified · axioms `propext`

```lean
OMA.A274721.KernelBound.shrink_pow {d : ℤ} (z : ℤ√d) (n : ℕ) :
  (z ^ n).re = (OMA.A274721.KernelBound.shrink z ^ n).re ∧ (z ^ n).im = z.im * (OMA.A274721.KernelBound.shrink z ^ n).im
```

- `OMA.A274721.KernelBound.not_double` · line 2426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.not_double {d : ℤ} {z : ℤ√d} {p : ℕ} (hp : Nat.Prime p) (hz : z.norm = -1) (hy : 0 < z.im)
  (hb : 17 ∣ z.im) : ¬289 ∣ (OMA.A274721.KernelBound.shrink z ^ p).im
```

- `OMA.A274721.KernelBound.drop_factor` · line 2445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s) (div : 17 ^ s ∣ b * c) :
  17 ^ (s - 1) ∣ b
```

- `OMA.A274721.KernelBound.prime_factor_bound` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.prime_factor_bound {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (pe : 2 < p)
  (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) :
  17 ^ s ≤ 4 * z.re ^ 2 + 1
```

- `OMA.A274721.KernelBound.long_power` · line 2488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.long_power {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (hz : z.norm = -1)
  (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) (hn : (z ^ p).norm = -1) :
  17 ^ (3 * s) ≤ 16 * (z ^ p).re ^ 2
```

- `OMA.A274721.KernelBound.no_power` · line 2517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.no_power {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ k).im) (hn : (z ^ k).norm = -1)
  (short : 16 * (z ^ k).re ^ 2 < 17 ^ (3 * s)) : k = 1
```

- `OMA.A274721.KernelBound.minimal` · line 2543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.minimal {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ z.im) (short : 16 * z.re ^ 2 < 17 ^ (3 * s)) :
  ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.KernelBound.short_enough` · line 2553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5 ^ n) : 16 * ↑x ^ 2 < 17 ^ (3 * (n / 2))
```

- `OMA.A274721.KernelBound.gcd_small` · line 2570 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.gcd_small {D g : ℕ} (hd : Squarefree D) (h : g ^ 2 ∣ 2 ^ 2 * D) : g ≤ 2
```

- `OMA.A274721.KernelBound.first_coord` · line 2585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : OMA.A274721.PellAux.Reduced (↑D) a) :
  (OMA.A274721.Weight.triple s).1 ≤ 2
```

- `OMA.A274721.KernelBound.smaller_fee` · line 2610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.smaller_fee (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.KernelBound.small_box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.small_unit` · line 2634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a ^ 2 < ↑D) (hu : ↑D < (a + 1) ^ 2)
  (hd : Squarefree D) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧
      0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_height` · line 2655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n) (hx : x < 5 ^ n) (hD : Squarefree D)
  (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_large` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n) (hx : x < 5 ^ n)
  (hD : Squarefree D) (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) : 6250000000000 < D
```

- `OMA.A274721.exceptional_squarefree` · line 2750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_squarefree {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ D b,
    Squarefree D ∧
      6250000000000 < D ∧
        OMA.S_oeis_a274721.a n ^ 2 + 1 = D * (17 ^ (n / 2) * b) ^ 2 ∧
          D * (17 ^ (n / 2) * b) ^ 2 ≤ OMA.A274721.limit5 n ^ 2 ∧
            have B := 2 * D.sqrt + 1;
            ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.Quality.block_power` · line 2779 · verified · axioms `propext`

```lean
OMA.A274721.Quality.block_power {a b : ℕ} (h : 17 * a ^ 1000 < b ^ 1000) : 17 ^ 121 * a ^ 121000 < b ^ 121000
```

- `OMA.A274721.Quality.quality_base` · line 2787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.quality_base {n : ℕ} (hn : 121000 ≤ n) : 17 ^ 121 * (5 ^ 213) ^ n < (17 ^ 121) ^ n
```

- `OMA.A274721.Quality.rad_bound` · line 2795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.rad_bound {n x M : ℕ} (eq : x ^ 2 + 1 = 17 ^ n * M) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ∣ x * (17 * M)
```

- `OMA.A274721.Quality.high` · line 2802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5 ^ n) (dx : 17 ^ n ∣ x ^ 2 + 1) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121 < (x ^ 2 + 1) ^ 75
```

- `OMA.A274721.exceptional_quality` · line 2836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_quality {n : ℕ} (e : OMA.A274721.Exception n) :
  UniqueFactorizationMonoid.radical (OMA.S_oeis_a274721.a n ^ 2 * (OMA.S_oeis_a274721.a n ^ 2 + 1)) ^ 121 <
    (OMA.S_oeis_a274721.a n ^ 2 + 1) ^ 75
```

- `OMA.A274721.from_quality` · line 2842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_quality
  (h :
    ∀ (x k : ℕ),
      105000000 < k →
        17 ^ k ∣ x ^ 2 + 1 → (x ^ 2 + 1) ^ 75 ≤ UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.cancel_two` · line 2856 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.cancel_two {j x : ℕ} : 17 ^ j ∣ 2 * (↑x ^ 2 + 1) ↔ 17 ^ j ∣ x ^ 2 + 1
```

- `OMA.A274721.pell_criterion` · line 2863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.pell_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ 105000000 < n ∧ ∃ D g, OMA.A274721.PellObstruction n D g
```

### [`Square.lean`](lean/unverified/Square.lean)

**unverified (not standalone, imports `Weight.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Weight'

- `shrink_pow` · line 8 · unverified · axioms unavailable

```lean
theorem shrink_pow (z : ℤ√d) (n : ℕ) :
    (z^n).re = (shrink z ^ n).re ∧ (z^n).im = z.im*(shrink z ^ n).im
```

- `not_double` · line 17 · unverified · axioms unavailable

```lean
theorem not_double {p : ℕ} (hp : p.Prime) (hz : z.norm = -1) (hy : 0 < z.im)
    (hb : 17 ∣ z.im) : ¬289 ∣ (shrink z ^ p).im
```

- `drop_factor` · line 36 · unverified · axioms unavailable

```lean
theorem drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s)
    (div : (17:ℤ)^s ∣ b*c) : (17:ℤ)^(s-1) ∣ b
```

- `prime_factor_bound` · line 48 · unverified · axioms unavailable

```lean
theorem prime_factor_bound {p s : ℕ} (hp : p.Prime) (hd : 0 < d)
    (pe : 2 < p) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^p).im) :
    (17:ℤ)^s ≤ 4*z.re^2+1
```

- `long_power` · line 79 · unverified · axioms unavailable

```lean
theorem long_power {p s : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^p).im) (hn : (z^p).norm = -1) :
    (17:ℤ)^(3*s) ≤ 16*(z^p).re^2
```

- `no_power` · line 108 · unverified · axioms unavailable

```lean
theorem no_power {s : ℕ} (hd : 0 < d)
    (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^k).im)
    (hn : (z^k).norm = -1) (short : 16*(z^k).re^2 < (17:ℤ)^(3*s)) :
    k = 1
```

- `minimal` · line 134 · unverified · axioms unavailable

```lean
theorem minimal {s : ℕ} (hd : 1 < d) (hz : z.norm = -1)
    (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s)
    (div : (17:ℤ)^s ∣ z.im) (short : 16*z.re^2 < (17:ℤ)^(3*s)) :
    ∃ g : Solution₁ d, IsFundamental g ∧ (g : ℤ√d) = z^2
```

- `short_enough` · line 144 · unverified · axioms unavailable

```lean
theorem short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5^n) :
    16*(x:ℤ)^2 < (17:ℤ)^(3*(n/2))
```

- `gcd_small` · line 161 · unverified · axioms unavailable

```lean
theorem gcd_small {D g : ℕ} (hd : Squarefree D) (h : g^2 ∣ 2^2*D) : g ≤ 2
```

- `first_coord` · line 176 · unverified · axioms unavailable

```lean
theorem first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : Reduced (D:ℤ) a) :
    (triple s).1 ≤ 2
```

- `smaller_fee` · line 201 · unverified · axioms unavailable

```lean
theorem smaller_fee (B : ℕ) (h : 0 < B) :
    ∑ c ∈ small_box B, fee B c ≤ B*(1+log B)*(3/2)
```

- `small_unit` · line 225 · unverified · axioms unavailable

```lean
theorem small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a^2 < (D:ℤ))
    (hu : (D:ℤ) < (a+1)^2) (hd : Squarefree D) :
    let B
```

- `squarefree_height` · line 246 · unverified · axioms unavailable

```lean
theorem squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n)
    (hx : x < 5^n) (hD : Squarefree D) (hy : 17^(n/2) ∣ y)
    (eq : x^2+1 = D*y^2) :
    let B
```

- `squarefree_large` · line 310 · unverified · axioms unavailable

```lean
theorem squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n)
    (hx : x < 5^n) (hD : Squarefree D) (hy : 17^(n/2) ∣ y)
    (eq : x^2+1 = D*y^2) : 6250000000000 < D
```

### [`T.lean`](lean/unverified/T.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`T2.lean`](lean/T2.lean)

**verified (not standalone, imports `MatrixAux.lean`).**

- `OMA.A274721.Interpolation.cell_deg` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_deg {l k D n : ℕ} (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) :
  (OMA.A274721.Interpolation.model n l k D r i).natDegree ≤ if OMA.A274721.Interpolation.weighted r = true then 1 else 0
```

- `OMA.A274721.Interpolation.minor_deg` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_deg {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  (OMA.A274721.Interpolation.minorPoly n f).natDegree ≤ (OMA.A274721.Interpolation.selected f).card
```

- `OMA.A274721.Interpolation.jet_scale` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale {l n : ℕ} (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      (OMA.A274721.Interpolation.entry (n + ↑i) h * (1 + OMA.A274721.Interpolation.delta n c))
```

- `OMA.A274721.Interpolation.jet_scale_base` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale_base {l : ℕ} (i : Fin l) (h : ℕ) (c : GaussianInt) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      OMA.A274721.Interpolation.entry (↑i) h
```

- `OMA.A274721.Interpolation.cell_scale` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_scale {l k D n : ℕ} {c : GaussianInt} (hc : c ≠ 0)
  (r : OMA.A274721.Interpolation.Row k D) (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.mat n l k D c r i) =
    (if OMA.A274721.Interpolation.weighted r = true then
        OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c
      else 1) *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.model n l k D r i)
```

- `OMA.A274721.Interpolation.minor_scale` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_scale {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det =
    (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c) ^
        (OMA.A274721.Interpolation.selected f).card *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.minorPoly n f)
```

- `OMA.A274721.Interpolation.delta_identity` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.delta_identity (n : ℕ) {c : GaussianInt} (h : OMA.A274721.Short n c) :
  OMA.A274721.Interpolation.delta n c * OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c) = 2 * Complex.I
```

- `OMA.A274721.Interpolation.length_bound` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_bound {n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c)‖ ≤ 5 ^ n
```

- `OMA.A274721.Interpolation.length_star` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_star :
  ‖OMA.A274721.Interpolation.ι (star OMA.A274721.J)‖ = ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖
```

- `OMA.A274721.Interpolation.length_eq` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_eq : ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖ = √17
```

- `OMA.A274721.Interpolation.weight_bound` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.weight_bound {n : ℕ} {P : Polynomial ℂ} {t : ℕ} (hd : P.natDegree ≤ t) {B : ℝ} {z : ℂ}
  (hb : 0 ≤ B) (hb' : B ≤ 5 ^ n) (hz : ‖z‖ * B = 2) :
  ‖Polynomial.eval z P‖ * B ^ t ≤ OMA.A274721.Interpolation.weight P t n
```

- `OMA.A274721.Interpolation.minor_upper` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_upper {l k D n : ℕ}
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt}
  (h : OMA.A274721.Short n c) (hn : 1 < n) :
  OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det *
      (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.necessary_minor` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.necessary_minor {l k D n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n)
  (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card *
        (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.no_exception` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_exception {l k D n : ℕ} (hn : 1 < n) (hg : OMA.A274721.Interpolation.Good n l k D) :
  ¬OMA.A274721.Exception n
```

- `OMA.A274721.Interpolation.from_interpolation` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.from_interpolation
  (cover : ∀ (n : ℕ), 105000000 < n → ∃ l k D, OMA.A274721.Interpolation.Good n l k D) (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

### [`TaylorAux.lean`](lean/TaylorAux.lean)

**verified (not standalone, imports `MatrixAux.lean`).**

- `OMA.A274721.Interpolation.cell_deg` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_deg {l k D n : ℕ} (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) :
  (OMA.A274721.Interpolation.model n l k D r i).natDegree ≤ if OMA.A274721.Interpolation.weighted r = true then 1 else 0
```

- `OMA.A274721.Interpolation.minor_deg` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_deg {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  (OMA.A274721.Interpolation.minorPoly n f).natDegree ≤ (OMA.A274721.Interpolation.selected f).card
```

- `OMA.A274721.Interpolation.jet_scale` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale {l n : ℕ} (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      (OMA.A274721.Interpolation.entry (n + ↑i) h * (1 + OMA.A274721.Interpolation.delta n c))
```

- `OMA.A274721.Interpolation.jet_scale_base` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale_base {l : ℕ} (i : Fin l) (h : ℕ) (c : GaussianInt) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      OMA.A274721.Interpolation.entry (↑i) h
```

- `OMA.A274721.Interpolation.cell_scale` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_scale {l k D n : ℕ} {c : GaussianInt} (hc : c ≠ 0)
  (r : OMA.A274721.Interpolation.Row k D) (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.mat n l k D c r i) =
    (if OMA.A274721.Interpolation.weighted r = true then
        OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c
      else 1) *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.model n l k D r i)
```

- `OMA.A274721.Interpolation.minor_scale` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_scale {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det =
    (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c) ^
        (OMA.A274721.Interpolation.selected f).card *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.minorPoly n f)
```

- `OMA.A274721.Interpolation.delta_identity` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.delta_identity (n : ℕ) {c : GaussianInt} (h : OMA.A274721.Short n c) :
  OMA.A274721.Interpolation.delta n c * OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c) = 2 * Complex.I
```

- `OMA.A274721.Interpolation.length_bound` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_bound {n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c)‖ ≤ 5 ^ n
```

- `OMA.A274721.Interpolation.length_star` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_star :
  ‖OMA.A274721.Interpolation.ι (star OMA.A274721.J)‖ = ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖
```

- `OMA.A274721.Interpolation.length_eq` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_eq : ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖ = √17
```

- `OMA.A274721.Interpolation.weight_bound` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.weight_bound {n : ℕ} {P : Polynomial ℂ} {t : ℕ} (hd : P.natDegree ≤ t) {B : ℝ} {z : ℂ}
  (hb : 0 ≤ B) (hb' : B ≤ 5 ^ n) (hz : ‖z‖ * B = 2) :
  ‖Polynomial.eval z P‖ * B ^ t ≤ OMA.A274721.Interpolation.weight P t n
```

- `OMA.A274721.Interpolation.minor_upper` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_upper {l k D n : ℕ}
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt}
  (h : OMA.A274721.Short n c) (hn : 1 < n) :
  OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det *
      (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.necessary_minor` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.necessary_minor {l k D n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n)
  (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card *
        (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.no_exception` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_exception {l k D n : ℕ} (hn : 1 < n) (hg : OMA.A274721.Interpolation.Good n l k D) :
  ¬OMA.A274721.Exception n
```

- `OMA.A274721.Interpolation.from_interpolation` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.from_interpolation
  (cover : ∀ (n : ℕ), 105000000 < n → ∃ l k D, OMA.A274721.Interpolation.Good n l k D) (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

### [`Test.lean`](lean/unverified/Test.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Trial.lean`](lean/unverified/Trial.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`WCheck.lean`](lean/unverified/WCheck.lean)

**unverified — fails.**

First error

> Unknown constant `Polynomial.natDegree_derivative_le_sub_one`

No named theorems or lemmas found.

### [`WTest.lean`](lean/WTest.lean)

**verified.**

- `OMA.A274721.Interpolation.theta_coeff` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`Weight.lean`](lean/unverified/Weight.lean)

**unverified (not standalone, imports `PellAux.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'PellAux'

- `split_mod` · line 10 · unverified · axioms unavailable

```lean
theorem split_mod (s : Reduced d a) :
    ∃ e f : ℕ, e*f = s.q.toNat ∧ (e:ℤ) ∣ s.p-base d s.q ∧ (f:ℤ) ∣ s.p+base d s.q
```

- `enc` · line 38 · unverified · axioms unavailable

```lean
theorem enc (s : Reduced d a) : ∃ c : Triple, ∃ f r, Encodes s c f r
```

- `same` · line 62 · unverified · axioms unavailable

```lean
theorem same {s t : Reduced d a} {c : Triple} {f u r v : ℕ}
    (h : Encodes s c f r) (j : Encodes t c u v) : s=t
```

- `triple_inj` · line 106 · unverified · axioms unavailable

```lean
theorem triple_inj : Function.Injective (triple (d:=d) (a:=a))
```

- `in_box` · line 116 · unverified · axioms unavailable

```lean
theorem in_box (s : Reduced d a) :
    triple s ∈ box (2*a.toNat+1) ∧ mass (triple s) ≤ s.q.toNat
```

- `log_aux` · line 141 · unverified · axioms unavailable

```lean
theorem log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*log (y/x) ≤ y-x
```

- `sum_cost_aux` · line 146 · unverified · axioms unavailable

```lean
theorem sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
    (∑ i ∈ Icc 1 n, cost R i) ≤ R ∧
    ((n:ℝ) ≤ R → (∑ i ∈ Icc 1 n, cost R i) ≤ n*log (R/n) + n)
```

- `fee_total` · line 179 · unverified · axioms unavailable

```lean
theorem fee_total (B : ℕ) (h : 0 < B) :
    ∑ c ∈ box B, fee B c ≤ B*(1+log B)^2
```

- `step_cost` · line 203 · unverified · axioms unavailable

```lean
theorem step_cost (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2)
    {s : Reduced d a} {w : ℤ√d} (h : Rep s w) :
    ∃ v, Rep (step hl hu s) v ∧ 0 < v.im ∧
      log (size a v) ≤ log (size a w) + fee (2*a.toNat+1) (triple s)
```

- `first_period` · line 232 · unverified · axioms unavailable

```lean
theorem first_period (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) :
    ∃ n : ℕ, 0 < n ∧ (step hl hu)^[n] s = s ∧
      Set.InjOn (fun i => triple ((step hl hu)^[i] s)) (↑(range n))
```

- `orbit_cost` · line 253 · unverified · axioms unavailable

```lean
theorem orbit_cost (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) (n : ℕ) :
    ∃ w, Rep ((step hl hu)^[n] (start ha d)) w ∧
      (0 < n → 0 < w.im) ∧ log (size a w) ≤
        ∑ i ∈ range n, fee (2*a.toNat+1) (triple ((step hl hu)^[i] (start ha d)))
```

- `short_unit` · line 268 · unverified · axioms unavailable

```lean
theorem short_unit (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) :
    let B
```

- `height` · line 288 · unverified · axioms unavailable

```lean
theorem height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = D * (17^s)^2) :
    let B
```

- `log17` · line 340 · unverified · axioms unavailable

```lean
theorem log17 : 8 < 3 * log 17
```

- `logB` · line 350 · unverified · axioms unavailable

```lean
theorem logB : log 600001 < 14
```

- `cofactor` · line 359 · unverified · axioms unavailable

```lean
theorem cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n)
    (eq : x^2+1 = 17^n*M) : 90000000000 < 17^(n%2)*M
```

### [`base.lean`](lean/unverified/base.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `f_zero` · line 13 · unverified · axioms unavailable

```lean
theorem f_zero (j : ℤ) : f 0 j = 1
```

- `f_pascal` · line 15 · unverified · axioms unavailable

```lean
theorem f_pascal (d : ℕ) (j : ℤ) : f (d+1) j - f (d+1) (j-1) = f d j
```

- `f_rec` · line 18 · unverified · axioms unavailable

```lean
theorem f_rec (d : ℕ) (j : ℤ) : (j : GaussianInt) * f d j = (j + (d : GaussianInt)) * f d (j-1)
```

- `tr_lin` · line 41 · unverified · axioms unavailable

```lean
theorem tr_lin (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (fun i => a * g i + b * h i) m j =
    a * tr X Y g m j + b * tr X Y h m j
```

- `u_rec` · line 51 · unverified · axioms unavailable

```lean
theorem u_rec (d : ℕ) : Rec d (u d)
```

- `tr_rec` · line 58 · unverified · axioms unavailable

```lean
theorem tr_rec {d : ℕ} (hg : Rec d g) (m : ℕ) (j : ℤ) :
    (j : GaussianInt) * tr X Y g (m+1) j - (j+(d : GaussianInt)) * tr X Y g (m+1) (j-1) =
      -(↑(m+1 : ℕ) : GaussianInt) * Y * (tr X Y g m (j-1) - tr X Y g m (j-1-1))
```

- `tr_no_pair` · line 74 · unverified · axioms unavailable

```lean
theorem tr_no_pair {d : ℕ} (hg : Rec d g) (h0 : g 0 ≠ 0)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ)
    (lo : 0 ≤ j) (hi : j ≤ m) (a : tr X Y g m j = 0)
    (b : tr X Y g m (j-1) = 0) : False
```

- `tr_u_dvd` · line 98 · unverified · axioms unavailable

```lean
theorem tr_u_dvd (d m s : ℕ) (j : ℤ) (hj : j+s ≤ m) :
    X^s ∣ tr X Y (u d) m j
```

- `tr_v_dvd` · line 115 · unverified · axioms unavailable

```lean
theorem tr_v_dvd (d m s : ℕ) (j : ℤ) (hj : s ≤ j+d+1) :
    Y^s ∣ tr X Y (v d) m j
```

- `tr_pascal` · line 137 · unverified · axioms unavailable

```lean
theorem tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
    tr X Y (f (d+1)) m j - tr X Y (f (d+1)) m (j-1) = tr X Y (f d) m j
```

- `tr_constant` · line 146 · unverified · axioms unavailable

```lean
theorem tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) :
    tr X Y (f 0) m j = (X-Y)^m
```

- `mag_mul` · line 154 · unverified · axioms unavailable

```lean
theorem mag_mul (a b : GaussianInt) : mag (a*b) = mag a * mag b
```

- `mag_sub` · line 157 · unverified · axioms unavailable

```lean
theorem mag_sub (a b : GaussianInt) : mag (a-b) ≤ mag a + mag b
```

- `mag_sq` · line 162 · unverified · axioms unavailable

```lean
theorem mag_sq (a : GaussianInt) : mag a ^ 2 = (a.norm : ℝ)
```

- `mag_lb` · line 166 · unverified · axioms unavailable

```lean
theorem mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ mag a
```

- `f_bound` · line 172 · unverified · axioms unavailable

```lean
theorem f_bound (d j : ℕ) : mag (f d j) ≤ (2:ℝ)^j * 2^d
```

- `tr_f_bound` · line 180 · unverified · axioms unavailable

```lean
theorem tr_f_bound {D E L : ℝ}
    (hx : mag (X-Y) ≤ D) (hy : mag Y ≤ E) (he : 2 ≤ L)
    (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D*L + E = L * (D+E/L))
    (m d j : ℕ) : mag (tr X Y (f d) m j) ≤ 2^j * L^d * (D+E/L)^m
```

- `tr_u_neg` · line 210 · unverified · axioms unavailable

```lean
theorem tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) :
    tr X Y (u d) m j = 0
```

- `tr_u_bound` · line 216 · unverified · axioms unavailable

```lean
theorem tr_u_bound {Q R : ℝ} (hx : mag X ≤ Q) (hy : mag Y ≤ Q)
    (hq : 0 ≤ Q) (hr : 3*Q ≤ 2*R)
    (m d j : ℕ) : mag (tr X Y (u d) m j) ≤ 2^j * 2^d * R^m
```

- `weights_rec` · line 240 · unverified · axioms unavailable

```lean
theorem weights_rec (a b : GaussianInt) (d : ℕ) : Rec d (weights a b d)
```

- `weights_dvd` · line 245 · unverified · axioms unavailable

```lean
theorem weights_dvd {a b : GaussianInt} {d m s : ℕ} {j : ℤ}
    (hx : X^s ∣ a) (hy : Y^s ∣ a-b) (h1 : j+s ≤ m) (h2 : s ≤ j+d+1) :
    (X*Y)^s ∣ tr X Y (weights a b d) m j
```

- `weights_bound` · line 256 · unverified · axioms unavailable

```lean
theorem weights_bound {a b : GaussianInt} (hx : mag X ≤ 169) (hy : mag Y ≤ 169)
    (hxy : mag (X-Y) ≤ 3/2) (n : ℕ) (ha : mag a ≤ 5^n) (hb : mag b ≤ 2)
    (k j : ℕ) (hj : j ≤ 2*k) :
    mag (tr X Y (weights a b k) (5*k) j) ≤
    5^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k))
```

- `rates` · line 273 · unverified · axioms unavailable

```lean
theorem rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11) :
    (5:ℝ)^n * (2^(2*k)*338^k*2^(5*k)) + 2*(2^(2*k)*2^k*256^(5*k)) <
      13^(12*k)
```

- `no_small_pair` · line 288 · unverified · axioms unavailable

```lean
theorem no_small_pair {a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (xsz : mag X ≤ 169) (ysz : mag Y ≤ 169) (dsz : mag (X-Y) ≤ 3/2)
    (prod : mag (X*Y) = 13^4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y)
    (hx : X^(3*k) ∣ a) (hy : Y^(3*k) ∣ a-b)
    (ha : mag a ≤ 5^n) (hb : mag b ≤ 2) (hab : a-b ≠ 0) : False
```

- `div_A` · line 318 · unverified · axioms unavailable

```lean
theorem div_A {x : ℤ} {k : ℕ} (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : A^(3*k) ∣ (x:GaussianInt)-I
```

- `div_B` · line 336 · unverified · axioms unavailable

```lean
theorem div_B {x : ℤ} {k : ℕ} (h : A^(3*k) ∣ (x:GaussianInt)-I) :
    B^(3*k) ∣ (x:GaussianInt)+I
```

- `mag_A` · line 345 · unverified · axioms unavailable

```lean
theorem mag_A : mag A = 169
```

- `mag_B` · line 351 · unverified · axioms unavailable

```lean
theorem mag_B : mag B = 169
```

- `exclude_signed` · line 357 · unverified · axioms unavailable

```lean
theorem exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12*k+11)
    (hx : x.natAbs < 5^n) (h : (13:ℤ) ∣ x-5)
    (hd : (13:ℤ)^(12*k) ∣ x^2+1) : False
```

- `tail13` · line 389 · unverified · axioms unavailable

```lean
theorem tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5^n) (hd : 13^n ∣ x^2+1) :
    False
```

- `possible_prime` · line 412 · unverified · axioms unavailable

```lean
theorem possible_prime {p n x : ℕ} (hp : p.Prime) (hn : 1 < n)
    (hx : x < 5^n) (h : p^n ∣ x^2+1) : p = 5 ∨ p = 13 ∨ p = 17
```

- `max_witness` · line 433 · unverified · axioms unavailable

```lean
theorem max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0)
    (h : maxExp m = n) : ∃ p : ℕ, p.Prime ∧ p^n ∣ m ∧ ¬p^(n+1) ∣ m
```

- `eligible` · line 445 · unverified · axioms unavailable

```lean
theorem eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5^n)
    (hd : 5^n ∣ x^2+1) (he : ¬5^(n+1) ∣ x^2+1) : maxExp (x^2+1) = n
```

- `root_sum` · line 468 · unverified · axioms unavailable

```lean
theorem root_sum {p n x y : ℕ} (pr : p.Prime) (odd : 2 < p) (hn : 0 < n)
    (hx : p^n ∣ x^2+1) (hy : p^n ∣ y^2+1) (hne : x ≠ y)
    (lx : x < p^n) (ly : y < p^n) : x+y = p^n
```

- `root_exists` · line 499 · unverified · axioms unavailable

```lean
theorem root_exists (n : ℕ) : ∃ x : ℕ, 5^n ∣ x^2+1
```

- `first_root` · line 520 · unverified · axioms unavailable

```lean
theorem first_root (n : ℕ) (hn : 0 < n) :
    0 < A034939 n ∧ A034939 n < 5^n ∧ 5^n ∣ (A034939 n)^2+1
```

- `exact_five` · line 534 · unverified · axioms unavailable

```lean
theorem exact_five {n : ℕ} (hn : 1 < n) :
    ∃ x : ℕ, x < 5^n ∧ maxExp (x^2+1) = n
```

- `least_properties` · line 561 · unverified · axioms unavailable

```lean
theorem least_properties {n : ℕ} (hn : 1 < n) :
    a n < 5^n ∧ maxExp ((a n)^2+1) = n ∧ (n = 4 → a n ≤ 182)
```

- `from_five` · line 572 · unverified · axioms unavailable

```lean
theorem from_five {n : ℕ} (hn : 1 < n) (hd : 5^n ∣ (a n)^2+1) :
    a n = A034939 n ∨ a n = 5^n - A034939 n
```

- `checks_sound` · line 588 · unverified · axioms unavailable

```lean
theorem checks_sound {p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    {n : ℕ} (hn : 1 < n) (hd : p^n ∣ (a n)^2+1) (es : List ℕ)
    (s r : ℕ) (start : s ≤ n) (ok : checks p es s r = true) : ∀ e ∈ es, e < n
```

- `exclude13` · line 608 · unverified · axioms unavailable

```lean
theorem exclude13 {n : ℕ} (hn : 1 < n) (hd : 13^n ∣ (a n)^2+1) : False
```

- `small17` · line 614 · unverified · axioms unavailable

```lean
theorem small17 {n : ℕ} (hn : 1 < n) (hd : 17^n ∣ (a n)^2+1) : 6568 < n
```

- `reduction` · line 619 · unverified · axioms unavailable

```lean
theorem reduction (h17 : ∀ n x : ℕ, 6568 < n → x < 5^n → 17^n ∣ x^2+1 →
      ¬17^(n+1) ∣ x^2+1 → False) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n
```

### [`columns.lean`](lean/unverified/columns.lean)

**unverified (not standalone, imports `Anchor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Anchor'

- `testBalanced` · line 36 · unverified · axioms unavailable

```lean
theorem testBalanced : balanced (17^6000000) testDigits 10 = true
```

### [`faster.lean`](lean/unverified/faster.lean)

**unverified (not standalone, imports `Anchor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Anchor'

- `testBalanced` · line 36 · unverified · axioms unavailable

```lean
theorem testBalanced : balanced (17^6000000) testDigits 10 = true
```

### [`intervals.lean`](lean/unverified/intervals.lean)

**unverified (not standalone, imports `Anchor.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Anchor'

- `initial` · line 4 · unverified · axioms unavailable

```lean
theorem initial : checks 17 [2,4,7,13,23,40,71,125,220,388,684,1204,2119,3731,6568,
  11167,18985,32276,54870,93280,158577,269582,458291,779096,1324464,2251590,3827704,
  4200000,7000000,12000000] 2 38 = true
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.A274721.f_zero` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 41 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 58 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

- `OMA.A274721.exclude13` · line 626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude13 {n : ℕ} (hn : 1 < n) (hd : 13 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : False
```

- `OMA.A274721.small17` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.small17 {n : ℕ} (hn : 1 < n) (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 6568 < n
```

- `OMA.A274721.reduction` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.reduction (h17 : ∀ (n x : ℕ), 6568 < n → x < 5 ^ n → 17 ^ n ∣ x ^ 2 + 1 → ¬17 ^ (n + 1) ∣ x ^ 2 + 1 → False)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.margin_nat` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin_nat {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.margin` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.oriented` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented {x n : ℕ} (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  ∃ z, z.natAbs = x ∧ OMA.A274721.J ^ n ∣ ↑z - OMA.A274721.I ∧ star OMA.A274721.J ^ n ∣ ↑z + OMA.A274721.I
```

- `OMA.A274721.oriented_dvd` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_dvd {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b) (h1 : j + s ≤ M)
  (h2 : s ≤ j + d + 1) (h3 : h ≤ n * s) (h4 : h ≤ m) : 17 ^ h ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j
```

- `OMA.A274721.oriented_bound` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_bound {X Y a b : GaussianInt} {n m M d j : ℕ} (hn : 0 < n) (hx : OMA.A274721.mag X ≤ 5 ^ n)
  (hy : OMA.A274721.mag Y ≤ 5 ^ n) (hxy : OMA.A274721.mag (X - Y) ≤ 2) (ha : OMA.A274721.mag a ≤ 5 ^ m)
  (hb : OMA.A274721.mag b ≤ 2) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j) ≤
    2 ^ (j + 2 * M) * 5 ^ (m + n * d) + 2 ^ (1 + j + d + M) * 5 ^ (n * M)
```

- `OMA.A274721.oriented_zero` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_zero {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hn : 0 < n) (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b)
  (xs : OMA.A274721.mag X ≤ 5 ^ n) (ys : OMA.A274721.mag Y ≤ 5 ^ n) (ds : OMA.A274721.mag (X - Y) ≤ 2)
  (as' : OMA.A274721.mag a ≤ 5 ^ m) (bs : OMA.A274721.mag b ≤ 2) (hs : 0 < s) (h1 : j + s ≤ M) (h2 : s ≤ j + d + 1)
  (h3 : h ≤ n * s) (h4 : h ≤ m) (h5 : 480 * s ≤ h) (h6 : 4 * (m + n * d) ≤ 7 * h) (h7 : 4 * (n * M) ≤ 7 * h)
  (h8 : M ≤ 2 * s) (h9 : j + d ≤ s) : OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j = 0
```

- `OMA.A274721.mag_sub_I` · line 789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub_I (x : ℤ) : OMA.A274721.mag (↑x - OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.mag_add_I` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_add_I (x : ℤ) : OMA.A274721.mag (↑x + OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.nonzero_plus` · line 802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.nonzero_plus (x : ℤ) : ↑x + OMA.A274721.I ≠ 0
```

- `OMA.A274721.single_identity` · line 807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_identity (X Y a b : GaussianInt) :
  OMA.A274721.tr X Y (OMA.A274721.weights a b 1) 4 1 =
    a * (X - Y) ^ 3 * (2 * X + 2 * Y) - b * (2 * X ^ 4 - 4 * Y * X ^ 3)
```

- `OMA.A274721.single_nonzero` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
  OMA.A274721.tr (↑x - OMA.A274721.I) (↑x + OMA.A274721.I)
      (OMA.A274721.weights (↑y - OMA.A274721.I) (-2 * OMA.A274721.I) 1) 4 1 ≠
    0
```

- `OMA.A274721.parameters` · line 833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.parameters {n m : ℕ} (hn : 6568 < n) (hm : 7 * n < 4 * m) (out : 2 * m < 5 * n ∨ 3 * n ≤ m) :
  ∃ s d h, 0 < s ∧ d < s ∧ h ≤ n * s ∧ h ≤ m ∧ 480 * s ≤ h ∧ 4 * (m + n * d) ≤ 7 * h ∧ 4 * (n * (2 * s - d)) ≤ 7 * h
```

- `OMA.A274721.separated17` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) (ne : x ≠ y) : 7 * n < 4 * m
```

- `OMA.A274721.unique17` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) : x = y
```

- `OMA.A274721.exception17` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception17 {n : ℕ} (e : OMA.A274721.Exception n) :
  6568 < n ∧
    OMA.S_oeis_a274721.a n < 5 ^ n ∧
      17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ OMA.S_oeis_a274721.a n ^ 2 + 1
```

- `OMA.A274721.at_most_one` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.at_most_one {n m : ℕ} (en : OMA.A274721.Exception n) (em : OMA.A274721.Exception m) : n = m
```

- `OMA.A274721.total_eq` · line 981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.total_eq (f : ℕ → ℕ) (i : ℕ) : OMA.A274721.total f i = ∑ j ∈ Finset.range i, f j
```

- `OMA.A274721.square_columns` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
  ∑ i ∈ Finset.range k, B ^ i * OMA.A274721.column d i ≡ OMA.A274721.value B d k ^ 2 [MOD B ^ k]
```

- `OMA.A274721.block_root` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ∣ OMA.A274721.value B d k ^ 2 + 1
```

- `OMA.A274721.block_size` · line 1031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k) (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ≤ 1024 * OMA.A274721.value B d k ∧ 1024 * OMA.A274721.value B d k + B ^ k ≤ 1024 * B ^ k
```

- `OMA.A274721.prefix_ok` · line 1050 · verified · axioms `propext`

```lean
OMA.A274721.prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l) (ok : OMA.A274721.balanced B d l = true) :
  OMA.A274721.balanced B d k = true
```

- `OMA.A274721.block_range` · line 1056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_range {d : ℕ → ℕ} {n : ℕ} (ok : OMA.A274721.balanced (17 ^ 6000000) d 10 = true) (hn : 12000000 < n)
  (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 105000000 < n
```

- `OMA.A274721.testBalanced` · line 1076 · verified · axioms `propext`

```lean
OMA.A274721.testBalanced : OMA.A274721.balanced (17 ^ 6000000) OMA.A274721.testDigits 10 = true
```

- `OMA.A274721.initial` · line 1077 · verified · axioms `propext`

```lean
OMA.A274721.initial :
  OMA.A274721.checks 17
      [2, 4, 7, 13, 23, 40, 71, 125, 220, 388, 684, 1204, 2119, 3731, 6568, 11167, 18985, 32276, 54870, 93280, 158577,
        269582, 458291, 779096, 1324464, 2251590, 3827704, 4200000, 7000000, 12000000]
      2 38 =
    true
```

- `OMA.A274721.exception_large` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_large {n : ℕ} (e : OMA.A274721.Exception n) : 105000000 < n
```

- `OMA.A274721.verified` · line 1087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.limit_min` · line 1098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5 ^ n) (d : 5 ^ n ∣ x ^ 2 + 1)
  (h : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n) : OMA.A274721.limit5 n ≤ x
```

- `OMA.A274721.limit_eq` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_eq {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n ↔
    OMA.S_oeis_a274721.a n = OMA.A274721.limit5 n
```

- `OMA.A274721.eligible17` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1)
  (he : ¬17 ^ (n + 1) ∣ x ^ 2 + 1) : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.exception_iff_short` · line 1163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_iff_short {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ ∃ x < OMA.A274721.limit5 n, 17 ^ n ∣ x ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ x ^ 2 + 1
```

- `OMA.A274721.norm_power` · line 1175 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.norm_power (n : ℕ) : Zsqrtd.norm (OMA.A274721.J ^ n) = 17 ^ n
```

- `OMA.A274721.norm_quot` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt} (e : ↑x - OMA.A274721.I = OMA.A274721.J ^ n * c) :
  x.natAbs ^ 2 + 1 = 17 ^ n * (Zsqrtd.norm c).natAbs
```

- `OMA.A274721.criterion` · line 1194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.criterion {n : ℕ} (hn : 1 < n) : OMA.A274721.Exception n ↔ ∃ c, OMA.A274721.Short n c
```

- `OMA.A274721.bezout_criterion` · line 1222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.bezout_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔
    ∃ u v,
      (OMA.A274721.J ^ n).re * v + (OMA.A274721.J ^ n).im * u = -1 ∧
        ¬17 ∣ u ^ 2 + v ^ 2 ∧ 17 ^ n * (u ^ 2 + v ^ 2) ≤ ↑(OMA.A274721.limit5 n) ^ 2
```

- `OMA.A274721.PellAux.norm_sq_pow` · line 1249 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.norm_sq_pow {d : ℤ} {z : ℤ√d} (h : z.norm = -1) (n : ℕ) : (z ^ n).norm ^ 2 = 1
```

- `OMA.A274721.PellAux.im_dvd` · line 1254 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.im_dvd {d : ℤ} (z : ℤ√d) (n : ℕ) : z.im ∣ (z ^ n).im
```

- `OMA.A274721.PellAux.growth` · line 1261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.growth {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
  1 ≤ (z ^ k).re ∧ ↑k * z.im ≤ (z ^ k).im
```

- `OMA.A274721.PellAux.scalar_real` · line 1275 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_real {d : ℤ} {z : ℤ√d} (h : z.norm ^ 2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `OMA.A274721.PellAux.diff_dvd` · line 1284 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.diff_dvd {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
  (eq : 17 ∣ (z ^ i).re * (z ^ j).im - (z ^ i).im * (z ^ j).re) : 17 ∣ (z ^ (j - i)).im
```

- `OMA.A274721.PellAux.scalar_index` · line 1297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_index {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z ^ k).im) :
  ∃ t, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z ^ t).im
```

- `OMA.A274721.PellAux.first_terms` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.first_terms {d : ℤ} {z : ℤ√d} (hy : 17 ∣ z.im) (n : ℕ) :
  289 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧ 289 * z.im ∣ (z ^ (n + 1)).im - (↑n + 1) * z.re ^ n * z.im
```

- `OMA.A274721.PellAux.prime_step` · line 1355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.prime_step {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm ^ 2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
  (div : 17 ∣ z.im) {p s : ℕ} (hp : Nat.Prime p) (eq : (z ^ p).im = 17 ^ s) : False
```

- `OMA.A274721.PellAux.index_bound` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.index_bound {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z ^ k).im = 17 ^ s) : k ≤ 18
```

- `OMA.A274721.PellAux.coe_power` · line 1433 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.coe_power {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) : ↑(g ^ n) = ↑g ^ n
```

- `OMA.A274721.PellAux.generator` · line 1440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.generator {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
  ∃ g w k, Pell.IsFundamental g ∧ w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w ^ 2 = ↑g ∧ w ^ k = z
```

- `OMA.A274721.PellAux.Reduced.lo` · line 1513 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lo {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : 0 ≤ self.p
```

- `OMA.A274721.PellAux.Reduced.hi` · line 1514 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.hi {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.p ≤ a
```

- `OMA.A274721.PellAux.Reduced.lower` · line 1515 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lower {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : a - self.p < self.q
```

- `OMA.A274721.PellAux.Reduced.upper` · line 1516 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.upper {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ≤ a + self.p
```

- `OMA.A274721.PellAux.Reduced.factor` · line 1517 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.factor {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ∣ d - self.p ^ 2
```

- `OMA.A274721.PellAux.Reduced.pos` · line 1522 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.pos {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 0 < s.q
```

- `OMA.A274721.PellAux.Reduced.digit_bounds` · line 1533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2 * a
```

- `OMA.A274721.PellAux.Reduced.nxt_eq` · line 1545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.nxt = s.q * s.digit - s.p
```

- `OMA.A274721.PellAux.Reduced.nxt_bounds` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a - s.nxt < s.q ∧ s.q ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.nxt_dvd` · line 1560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_dvd {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.q ∣ d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_eq` · line 1568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.den * s.q = d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_bounds` · line 1571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) (hl : a ^ 2 < d)
  (hu : d < (a + 1) ^ 2) : a - s.nxt < s.den ∧ s.den ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.unique` · line 1588 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (p : s.p = t.p) (q : s.q = t.q) :
  s = t
```

- `OMA.A274721.PellAux.Reduced.digit_unique` · line 1591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (e : s.nxt = t.nxt)
  (f : s.q = t.q) : s.digit ≤ t.digit
```

- `OMA.A274721.PellAux.Reduced.step_inj` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.step_inj {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  Function.Injective (OMA.A274721.PellAux.Reduced.step hl hu)
```

- `OMA.A274721.PellAux.Reduced.code_inj` · line 1618 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.code_inj {d a : ℤ} : Function.Injective OMA.A274721.PellAux.Reduced.code
```

- `OMA.A274721.PellAux.Reduced.returns` · line 1625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.returns {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n, 0 < n ∧ n ≤ (a.toNat + 1) * (2 * a.toNat) ∧ (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s
```

- `OMA.A274721.PellAux.Reduced.Rep.re` · line 1645 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.re {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 < w.re
```

- `OMA.A274721.PellAux.Reduced.Rep.im` · line 1646 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.im {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 ≤ w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.norm` · line 1647 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.norm {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  w.norm ^ 2 = s.q ^ 2
```

- `OMA.A274721.PellAux.Reduced.Rep.left` · line 1648 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ w.re - s.p * w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.right` · line 1649 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ d * w.im - s.p * w.re
```

- `OMA.A274721.PellAux.Reduced.advance` · line 1651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.advance {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧ s.q * OMA.A274721.PellAux.Reduced.size a v ≤ (2 * a + 1) * OMA.A274721.PellAux.Reduced.size a w
```

- `OMA.A274721.PellAux.Reduced.orbit` · line 1700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.orbit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧ OMA.A274721.PellAux.Reduced.size a w ≤ (2 * a + 1) ^ n
```

- `OMA.A274721.PellAux.Reduced.fund_bound` · line 1716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.fund_bound {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {g : Pell.Solution₁ d} (hg : Pell.IsFundamental g) : g.x ≤ ((2 * a + 1) ^ ((a.toNat + 1) * (2 * a.toNat))) ^ 2
```

- `OMA.A274721.PellAux.lucas_eq` · line 1750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_eq {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ} (ha : z.re ≡ ↑a [ZMOD 289])
  (n : ℕ) :
  (z ^ n).im ≡ ↑(OMA.A274721.PellAux.lucas a n).1 [ZMOD 289] ∧
    (z ^ (n + 1)).im ≡ ↑(OMA.A274721.PellAux.lucas a n).2 [ZMOD 289]
```

- `OMA.A274721.PellAux.tiny_rank` · line 1766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.tiny_rank (p : Fin 19) :
  Nat.Prime ↑p → 2 < ↑p → ↑p ≠ 3 → ∀ (a : Fin 289), (OMA.A274721.PellAux.lucas ↑a ↑p).1 ≠ 0
```

- `OMA.A274721.PellAux.lucas_small` · line 1769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_small (a n : ℕ) :
  (OMA.A274721.PellAux.lucas a n).1 < 289 ∧ (OMA.A274721.PellAux.lucas a n).2 < 289
```

- `OMA.A274721.PellAux.rank_three_dvd` · line 1774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three_dvd {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : 17 ^ s ∣ (z ^ p).im) : p = 3
```

- `OMA.A274721.PellAux.rank_three` · line 1790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (e : (z ^ p).im = 17 ^ s) : p = 3
```

- `OMA.A274721.PellAux.not17` · line 1801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
  ({ re := 4, im := 1 } ^ k).im ≠ 17 ^ s
```

- `OMA.A274721.PellAux.no17pell` · line 1812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 0 < s) (hi : z.im = 17 ^ s) :
  False
```

- `OMA.A274721.PellAux.not17power` · line 1829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = 17 ^ s) : False
```

- `OMA.A274721.PellAux.exact_index` · line 1845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.exact_index {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z ^ k).im = 17 ^ s) : k = 1
```

- `OMA.A274721.PellAux.fundamental` · line 1883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.fundamental {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 2 ≤ s)
  (hy : z.im = 17 ^ s) : ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.PellAux.pell_bound` · line 1893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  17 ^ s ≤ (2 * D.sqrt + 1) ^ ((D.sqrt + 1) * (2 * D.sqrt))
```

- `OMA.A274721.PellAux.cofactor_bound` · line 1932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  have t := (17 ^ (n % 2) * M).sqrt;
  n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.PellAux.numeric_bound` · line 1952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  6500000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.Weight.split_mod` · line 1976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.split_mod {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ e f, e * f = s.q.toNat ∧ ↑e ∣ s.p - OMA.A274721.Weight.base d s.q ∧ ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.gpos` · line 1993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.1
```

- `OMA.A274721.Weight.Encodes.ipos` · line 1994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.ipos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.1
```

- `OMA.A274721.Weight.Encodes.kpos` · line 1995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.kpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.2
```

- `OMA.A274721.Weight.Encodes.eq` · line 1996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.eq {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : c.1 * c.2.1 * f = s.q.toNat
```

- `OMA.A274721.Weight.Encodes.gcd` · line 1997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gcd {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : (c.1 * c.2.1).gcd f = c.1
```

- `OMA.A274721.Weight.Encodes.left` · line 1998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑(c.1 * c.2.1) ∣ s.p - OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.right` · line 1999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.rem` · line 2000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.rem {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r = (a - s.p).toNat / (c.1 * c.2.1).lcm f
```

- `OMA.A274721.Weight.Encodes.low` · line 2001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.low {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r < c.1
```

- `OMA.A274721.Weight.Encodes.last` · line 2002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.last {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : f = c.2.2 + r
```

- `OMA.A274721.Weight.enc` · line 2004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.enc {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : ∃ c f r, OMA.A274721.Weight.Encodes s c f r
```

- `OMA.A274721.Weight.same` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.same {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f u r v : ℕ}
  (h : OMA.A274721.Weight.Encodes s c f r) (j : OMA.A274721.Weight.Encodes t c u v) : s = t
```

- `OMA.A274721.Weight.triple_inj` · line 2072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.triple_inj {d a : ℤ} : Function.Injective OMA.A274721.Weight.triple
```

- `OMA.A274721.Weight.in_box` · line 2082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.in_box {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  OMA.A274721.Weight.triple s ∈ OMA.A274721.Weight.box (2 * a.toNat + 1) ∧
    OMA.A274721.Weight.mass (OMA.A274721.Weight.triple s) ≤ s.q.toNat
```

- `OMA.A274721.Weight.log_aux` · line 2107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.log (y / x) ≤ y - x
```

- `OMA.A274721.Weight.sum_cost_aux` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
  ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ R ∧
    (↑n ≤ R → ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ ↑n * Real.log (R / ↑n) + ↑n)
```

- `OMA.A274721.Weight.fee_total` · line 2145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.fee_total (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.Weight.box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.step_cost` · line 2169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.step_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a v) ≤
          Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) +
            OMA.A274721.Weight.fee (2 * a.toNat + 1) (OMA.A274721.Weight.triple s)
```

- `OMA.A274721.Weight.first_period` · line 2198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.first_period {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n,
    0 < n ∧
      (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s ∧
        Set.InjOn (fun i => OMA.A274721.Weight.triple ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] s))
          ↑(Finset.range n)
```

- `OMA.A274721.Weight.orbit_cost` · line 2219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.orbit_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤
          ∑ i ∈ Finset.range n,
            OMA.A274721.Weight.fee (2 * a.toNat + 1)
              (OMA.A274721.Weight.triple
                ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] (OMA.A274721.PellAux.Reduced.start ha d)))
```

- `OMA.A274721.Weight.short_unit` · line 2234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.short_unit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧ 0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.height` · line 2254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑s * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.log17` · line 2306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log17 : 8 < 3 * Real.log 17
```

- `OMA.A274721.Weight.logB` · line 2316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.logB : Real.log 600001 < 14
```

- `OMA.A274721.Weight.cofactor` · line 2325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  90000000000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.exceptional_cofactor` · line 2351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_cofactor {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ M,
    OMA.S_oeis_a274721.a n ^ 2 + 1 = 17 ^ n * M ∧
      ¬17 ∣ M ∧
        90000000000 < 17 ^ (n % 2) * M ∧
          17 ^ n * M ≤ OMA.A274721.limit5 n ^ 2 ∧
            have t := (17 ^ (n % 2) * M).sqrt;
            n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.KernelBound.shrink_pow` · line 2387 · verified · axioms `propext`

```lean
OMA.A274721.KernelBound.shrink_pow {d : ℤ} (z : ℤ√d) (n : ℕ) :
  (z ^ n).re = (OMA.A274721.KernelBound.shrink z ^ n).re ∧ (z ^ n).im = z.im * (OMA.A274721.KernelBound.shrink z ^ n).im
```

- `OMA.A274721.KernelBound.not_double` · line 2396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.not_double {d : ℤ} {z : ℤ√d} {p : ℕ} (hp : Nat.Prime p) (hz : z.norm = -1) (hy : 0 < z.im)
  (hb : 17 ∣ z.im) : ¬289 ∣ (OMA.A274721.KernelBound.shrink z ^ p).im
```

- `OMA.A274721.KernelBound.drop_factor` · line 2415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s) (div : 17 ^ s ∣ b * c) :
  17 ^ (s - 1) ∣ b
```

- `OMA.A274721.KernelBound.prime_factor_bound` · line 2427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.prime_factor_bound {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (pe : 2 < p)
  (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) :
  17 ^ s ≤ 4 * z.re ^ 2 + 1
```

- `OMA.A274721.KernelBound.long_power` · line 2458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.long_power {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (hz : z.norm = -1)
  (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) (hn : (z ^ p).norm = -1) :
  17 ^ (3 * s) ≤ 16 * (z ^ p).re ^ 2
```

- `OMA.A274721.KernelBound.no_power` · line 2487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.no_power {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ k).im) (hn : (z ^ k).norm = -1)
  (short : 16 * (z ^ k).re ^ 2 < 17 ^ (3 * s)) : k = 1
```

- `OMA.A274721.KernelBound.minimal` · line 2513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.minimal {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ z.im) (short : 16 * z.re ^ 2 < 17 ^ (3 * s)) :
  ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.KernelBound.short_enough` · line 2523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5 ^ n) : 16 * ↑x ^ 2 < 17 ^ (3 * (n / 2))
```

- `OMA.A274721.KernelBound.gcd_small` · line 2540 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.gcd_small {D g : ℕ} (hd : Squarefree D) (h : g ^ 2 ∣ 2 ^ 2 * D) : g ≤ 2
```

- `OMA.A274721.KernelBound.first_coord` · line 2555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : OMA.A274721.PellAux.Reduced (↑D) a) :
  (OMA.A274721.Weight.triple s).1 ≤ 2
```

- `OMA.A274721.KernelBound.smaller_fee` · line 2580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.smaller_fee (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.KernelBound.small_box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.small_unit` · line 2604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a ^ 2 < ↑D) (hu : ↑D < (a + 1) ^ 2)
  (hd : Squarefree D) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧
      0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_height` · line 2625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n) (hx : x < 5 ^ n) (hD : Squarefree D)
  (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_large` · line 2689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n) (hx : x < 5 ^ n)
  (hD : Squarefree D) (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) : 6250000000000 < D
```

- `OMA.A274721.exceptional_squarefree` · line 2720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_squarefree {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ D b,
    Squarefree D ∧
      6250000000000 < D ∧
        OMA.S_oeis_a274721.a n ^ 2 + 1 = D * (17 ^ (n / 2) * b) ^ 2 ∧
          D * (17 ^ (n / 2) * b) ^ 2 ≤ OMA.A274721.limit5 n ^ 2 ∧
            have B := 2 * D.sqrt + 1;
            ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.Quality.block_power` · line 2749 · verified · axioms `propext`

```lean
OMA.A274721.Quality.block_power {a b : ℕ} (h : 17 * a ^ 1000 < b ^ 1000) : 17 ^ 121 * a ^ 121000 < b ^ 121000
```

- `OMA.A274721.Quality.quality_base` · line 2757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.quality_base {n : ℕ} (hn : 121000 ≤ n) : 17 ^ 121 * (5 ^ 213) ^ n < (17 ^ 121) ^ n
```

- `OMA.A274721.Quality.rad_bound` · line 2765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.rad_bound {n x M : ℕ} (eq : x ^ 2 + 1 = 17 ^ n * M) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ∣ x * (17 * M)
```

- `OMA.A274721.Quality.high` · line 2772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5 ^ n) (dx : 17 ^ n ∣ x ^ 2 + 1) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121 < (x ^ 2 + 1) ^ 75
```

- `OMA.A274721.exceptional_quality` · line 2806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_quality {n : ℕ} (e : OMA.A274721.Exception n) :
  UniqueFactorizationMonoid.radical (OMA.S_oeis_a274721.a n ^ 2 * (OMA.S_oeis_a274721.a n ^ 2 + 1)) ^ 121 <
    (OMA.S_oeis_a274721.a n ^ 2 + 1) ^ 75
```

- `OMA.A274721.from_quality` · line 2812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_quality
  (h :
    ∀ (x k : ℕ),
      105000000 < k →
        17 ^ k ∣ x ^ 2 + 1 → (x ^ 2 + 1) ^ 75 ≤ UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.cancel_two` · line 2826 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.cancel_two {j x : ℕ} : 17 ^ j ∣ 2 * (↑x ^ 2 + 1) ↔ 17 ^ j ∣ x ^ 2 + 1
```

- `OMA.A274721.pell_criterion` · line 2833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.pell_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ 105000000 < n ∧ ∃ D g, OMA.A274721.PellObstruction n D g
```

- `OMA.A274721.Interpolation.theta_coeff` · line 2886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 2891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 2898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 2909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 2926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 2937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 2944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 2953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 2959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 2975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 2984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

### [`stage2.lean`](lean/stage2.lean)

**verified.**

- `OMA.A274721.f_zero` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_zero (j : ℤ) : OMA.A274721.f 0 j = 1
```

- `OMA.A274721.f_pascal` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_pascal (d : ℕ) (j : ℤ) : OMA.A274721.f (d + 1) j - OMA.A274721.f (d + 1) (j - 1) = OMA.A274721.f d j
```

- `OMA.A274721.f_rec` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_rec (d : ℕ) (j : ℤ) : ↑j * OMA.A274721.f d j = (↑j + ↑d) * OMA.A274721.f d (j - 1)
```

- `OMA.A274721.tr_lin` · line 41 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_lin {X Y : GaussianInt} (a b : GaussianInt) (g h : ℤ → GaussianInt) (m : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (fun i => a * g i + b * h i) m j = a * OMA.A274721.tr X Y g m j + b * OMA.A274721.tr X Y h m j
```

- `OMA.A274721.u_rec` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.u_rec (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.u d)
```

- `OMA.A274721.tr_rec` · line 58 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.tr_rec {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (m : ℕ) (j : ℤ) :
  ↑j * OMA.A274721.tr X Y g (m + 1) j - (↑j + ↑d) * OMA.A274721.tr X Y g (m + 1) (j - 1) =
    -↑(m + 1) * Y * (OMA.A274721.tr X Y g m (j - 1) - OMA.A274721.tr X Y g m (j - 1 - 1))
```

- `OMA.A274721.tr_no_pair` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_no_pair {X Y : GaussianInt} {g : ℤ → GaussianInt} {d : ℕ} (hg : OMA.A274721.Rec d g) (h0 : g 0 ≠ 0)
  (hx : X ≠ 0) (hy : Y ≠ 0) (hxy : X ≠ Y) (m : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j ≤ ↑m) (a : OMA.A274721.tr X Y g m j = 0)
  (b : OMA.A274721.tr X Y g m (j - 1) = 0) : False
```

- `OMA.A274721.tr_u_dvd` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : j + ↑s ≤ ↑m) :
  X ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.u d) m j
```

- `OMA.A274721.tr_v_dvd` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_v_dvd {X Y : GaussianInt} (d m s : ℕ) (j : ℤ) (hj : ↑s ≤ j + ↑d + 1) :
  Y ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.v d) m j
```

- `OMA.A274721.tr_pascal` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_pascal (X Y : GaussianInt) (m d : ℕ) (j : ℤ) :
  OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m j - OMA.A274721.tr X Y (OMA.A274721.f (d + 1)) m (j - 1) =
    OMA.A274721.tr X Y (OMA.A274721.f d) m j
```

- `OMA.A274721.tr_constant` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_constant (X Y : GaussianInt) (m : ℕ) (j : ℤ) : OMA.A274721.tr X Y (OMA.A274721.f 0) m j = (X - Y) ^ m
```

- `OMA.A274721.mag_mul` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_mul (a b : GaussianInt) : OMA.A274721.mag (a * b) = OMA.A274721.mag a * OMA.A274721.mag b
```

- `OMA.A274721.mag_sub` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub (a b : GaussianInt) : OMA.A274721.mag (a - b) ≤ OMA.A274721.mag a + OMA.A274721.mag b
```

- `OMA.A274721.mag_sq` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sq (a : GaussianInt) : OMA.A274721.mag a ^ 2 = ↑(Zsqrtd.norm a)
```

- `OMA.A274721.mag_lb` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_lb {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ OMA.A274721.mag a
```

- `OMA.A274721.f_bound` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.f_bound (d j : ℕ) : OMA.A274721.mag (OMA.A274721.f d ↑j) ≤ 2 ^ j * 2 ^ d
```

- `OMA.A274721.tr_f_bound` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_f_bound {X Y : GaussianInt} {D E L : ℝ} (hx : OMA.A274721.mag (X - Y) ≤ D) (hy : OMA.A274721.mag Y ≤ E)
  (he : 2 ≤ L) (hd : 0 ≤ D) (hl : 0 ≤ E) (eq : D * L + E = L * (D + E / L)) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.f d) m ↑j) ≤ 2 ^ j * L ^ d * (D + E / L) ^ m
```

- `OMA.A274721.tr_u_neg` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_neg (X Y : GaussianInt) (m d : ℕ) (j : ℤ) (hj : j < 0) : OMA.A274721.tr X Y (OMA.A274721.u d) m j = 0
```

- `OMA.A274721.tr_u_bound` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tr_u_bound {X Y : GaussianInt} {Q R : ℝ} (hx : OMA.A274721.mag X ≤ Q) (hy : OMA.A274721.mag Y ≤ Q)
  (hq : 0 ≤ Q) (hr : 3 * Q ≤ 2 * R) (m d j : ℕ) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.u d) m ↑j) ≤ 2 ^ j * 2 ^ d * R ^ m
```

- `OMA.A274721.weights_rec` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_rec (a b : GaussianInt) (d : ℕ) : OMA.A274721.Rec d (OMA.A274721.weights a b d)
```

- `OMA.A274721.weights_dvd` · line 245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_dvd {X Y a b : GaussianInt} {d m s : ℕ} {j : ℤ} (hx : X ^ s ∣ a) (hy : Y ^ s ∣ a - b)
  (h1 : j + ↑s ≤ ↑m) (h2 : ↑s ≤ j + ↑d + 1) : (X * Y) ^ s ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) m j
```

- `OMA.A274721.weights_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.weights_bound {X Y a b : GaussianInt} (hx : OMA.A274721.mag X ≤ 169) (hy : OMA.A274721.mag Y ≤ 169)
  (hxy : OMA.A274721.mag (X - Y) ≤ 3 / 2) (n : ℕ) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2)
  (k j : ℕ) (hj : j ≤ 2 * k) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b k) (5 * k) ↑j) ≤
    5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k))
```

- `OMA.A274721.rates` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.rates {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) :
  5 ^ n * (2 ^ (2 * k) * 338 ^ k * 2 ^ (5 * k)) + 2 * (2 ^ (2 * k) * 2 ^ k * 256 ^ (5 * k)) < 13 ^ (12 * k)
```

- `OMA.A274721.no_small_pair` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.no_small_pair {X Y a b : GaussianInt} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11)
  (xsz : OMA.A274721.mag X ≤ 169) (ysz : OMA.A274721.mag Y ≤ 169) (dsz : OMA.A274721.mag (X - Y) ≤ 3 / 2)
  (prod : OMA.A274721.mag (X * Y) = 13 ^ 4) (xn : X ≠ 0) (yn : Y ≠ 0) (ne : X ≠ Y) (hx : X ^ (3 * k) ∣ a)
  (hy : Y ^ (3 * k) ∣ a - b) (ha : OMA.A274721.mag a ≤ 5 ^ n) (hb : OMA.A274721.mag b ≤ 2) (hab : a - b ≠ 0) : False
```

- `OMA.A274721.div_A` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_A {x : ℤ} {k : ℕ} (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) :
  OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I
```

- `OMA.A274721.div_B` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.div_B {x : ℤ} {k : ℕ} (h : OMA.A274721.A ^ (3 * k) ∣ ↑x - OMA.A274721.I) :
  OMA.A274721.B ^ (3 * k) ∣ ↑x + OMA.A274721.I
```

- `OMA.A274721.mag_A` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_A : OMA.A274721.mag OMA.A274721.A = 169
```

- `OMA.A274721.mag_B` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_B : OMA.A274721.mag OMA.A274721.B = 169
```

- `OMA.A274721.exclude_signed` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude_signed {x : ℤ} {k n : ℕ} (hk : 24 ≤ k) (hn : n ≤ 12 * k + 11) (hx : x.natAbs < 5 ^ n)
  (h : 13 ∣ x - 5) (hd : 13 ^ (12 * k) ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.tail13` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.tail13 {n x : ℕ} (hn : 288 ≤ n) (hx : x < 5 ^ n) (hd : 13 ^ n ∣ x ^ 2 + 1) : False
```

- `OMA.A274721.possible_prime` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.possible_prime {p n x : ℕ} (hp : Nat.Prime p) (hn : 1 < n) (hx : x < 5 ^ n) (h : p ^ n ∣ x ^ 2 + 1) :
  p = 5 ∨ p = 13 ∨ p = 17
```

- `OMA.A274721.max_witness` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.max_witness {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0) (h : OMA.S_oeis_a274721.maxExp m = n) :
  ∃ p, Nat.Prime p ∧ p ^ n ∣ m ∧ ¬p ^ (n + 1) ∣ m
```

- `OMA.A274721.eligible` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 5 ^ n ∣ x ^ 2 + 1) (he : ¬5 ^ (n + 1) ∣ x ^ 2 + 1) :
  OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.root_sum` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_sum {p n x y : ℕ} (pr : Nat.Prime p) (odd : 2 < p) (hn : 0 < n) (hx : p ^ n ∣ x ^ 2 + 1)
  (hy : p ^ n ∣ y ^ 2 + 1) (hne : x ≠ y) (lx : x < p ^ n) (ly : y < p ^ n) : x + y = p ^ n
```

- `OMA.A274721.root_exists` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.root_exists (n : ℕ) : ∃ x, 5 ^ n ∣ x ^ 2 + 1
```

- `OMA.A274721.first_root` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.first_root (n : ℕ) (hn : 0 < n) :
  0 < OMA.S_oeis_a274721.A034939 n ∧ OMA.S_oeis_a274721.A034939 n < 5 ^ n ∧ 5 ^ n ∣ OMA.S_oeis_a274721.A034939 n ^ 2 + 1
```

- `OMA.A274721.mate_five` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mate_five {n : ℕ} (hn : 1 < n) : 5 ^ n ∣ (5 ^ n - OMA.S_oeis_a274721.A034939 n) ^ 2 + 1
```

- `OMA.A274721.limit_spec` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_spec {n : ℕ} (hn : 1 < n) :
  OMA.A274721.limit5 n < 5 ^ n ∧ OMA.S_oeis_a274721.maxExp (OMA.A274721.limit5 n ^ 2 + 1) = n
```

- `OMA.A274721.exact_five` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exact_five {n : ℕ} (hn : 1 < n) : ∃ x < 5 ^ n, OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.least_properties` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.least_properties {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n < 5 ^ n ∧
    OMA.S_oeis_a274721.maxExp (OMA.S_oeis_a274721.a n ^ 2 + 1) = n ∧ (n = 4 → OMA.S_oeis_a274721.a n ≤ 182)
```

- `OMA.A274721.from_five` · line 590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_five {n : ℕ} (hn : 1 < n) (hd : 5 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.checks_sound` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.checks_sound {p : ℕ} (hp : Nat.Prime p) (hp' : 2 < p) {n : ℕ} (hn : 1 < n)
  (hd : p ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) (es : List ℕ) (s r : ℕ) (start : s ≤ n)
  (ok : OMA.A274721.checks p es s r = true) (e : ℕ) : e ∈ es → e < n
```

- `OMA.A274721.exclude13` · line 626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exclude13 {n : ℕ} (hn : 1 < n) (hd : 13 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : False
```

- `OMA.A274721.small17` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.small17 {n : ℕ} (hn : 1 < n) (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 6568 < n
```

- `OMA.A274721.reduction` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.reduction (h17 : ∀ (n x : ℕ), 6568 < n → x < 5 ^ n → 17 ^ n ∣ x ^ 2 + 1 → ¬17 ^ (n + 1) ∣ x ^ 2 + 1 → False)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.margin_nat` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin_nat {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.margin` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.margin {a s h : ℕ} (hh : 480 * s ≤ h) (ha : 4 * a ≤ 7 * h) (hs : 0 < s) : 2 ^ (10 * s) * 5 ^ a < 17 ^ h
```

- `OMA.A274721.oriented` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented {x n : ℕ} (hn : 0 < n) (hd : 17 ^ n ∣ x ^ 2 + 1) :
  ∃ z, z.natAbs = x ∧ OMA.A274721.J ^ n ∣ ↑z - OMA.A274721.I ∧ star OMA.A274721.J ^ n ∣ ↑z + OMA.A274721.I
```

- `OMA.A274721.oriented_dvd` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_dvd {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b) (h1 : j + s ≤ M)
  (h2 : s ≤ j + d + 1) (h3 : h ≤ n * s) (h4 : h ≤ m) : 17 ^ h ∣ OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j
```

- `OMA.A274721.oriented_bound` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_bound {X Y a b : GaussianInt} {n m M d j : ℕ} (hn : 0 < n) (hx : OMA.A274721.mag X ≤ 5 ^ n)
  (hy : OMA.A274721.mag Y ≤ 5 ^ n) (hxy : OMA.A274721.mag (X - Y) ≤ 2) (ha : OMA.A274721.mag a ≤ 5 ^ m)
  (hb : OMA.A274721.mag b ≤ 2) :
  OMA.A274721.mag (OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j) ≤
    2 ^ (j + 2 * M) * 5 ^ (m + n * d) + 2 ^ (1 + j + d + M) * 5 ^ (n * M)
```

- `OMA.A274721.oriented_zero` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.oriented_zero {X Y a b : GaussianInt} {n m M d j s h : ℕ} (hn : 0 < n) (hx : OMA.A274721.J ^ n ∣ X)
  (hy : star OMA.A274721.J ^ n ∣ Y) (ha : OMA.A274721.J ^ m ∣ a) (hb : star OMA.A274721.J ^ m ∣ a - b)
  (xs : OMA.A274721.mag X ≤ 5 ^ n) (ys : OMA.A274721.mag Y ≤ 5 ^ n) (ds : OMA.A274721.mag (X - Y) ≤ 2)
  (as' : OMA.A274721.mag a ≤ 5 ^ m) (bs : OMA.A274721.mag b ≤ 2) (hs : 0 < s) (h1 : j + s ≤ M) (h2 : s ≤ j + d + 1)
  (h3 : h ≤ n * s) (h4 : h ≤ m) (h5 : 480 * s ≤ h) (h6 : 4 * (m + n * d) ≤ 7 * h) (h7 : 4 * (n * M) ≤ 7 * h)
  (h8 : M ≤ 2 * s) (h9 : j + d ≤ s) : OMA.A274721.tr X Y (OMA.A274721.weights a b d) M ↑j = 0
```

- `OMA.A274721.mag_sub_I` · line 789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_sub_I (x : ℤ) : OMA.A274721.mag (↑x - OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.mag_add_I` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.mag_add_I (x : ℤ) : OMA.A274721.mag (↑x + OMA.A274721.I) ≤ ↑x.natAbs + 1
```

- `OMA.A274721.nonzero_plus` · line 802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.nonzero_plus (x : ℤ) : ↑x + OMA.A274721.I ≠ 0
```

- `OMA.A274721.single_identity` · line 807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_identity (X Y a b : GaussianInt) :
  OMA.A274721.tr X Y (OMA.A274721.weights a b 1) 4 1 =
    a * (X - Y) ^ 3 * (2 * X + 2 * Y) - b * (2 * X ^ 4 - 4 * Y * X ^ 3)
```

- `OMA.A274721.single_nonzero` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.single_nonzero (x y : ℤ) (hx : 3 < x.natAbs) :
  OMA.A274721.tr (↑x - OMA.A274721.I) (↑x + OMA.A274721.I)
      (OMA.A274721.weights (↑y - OMA.A274721.I) (-2 * OMA.A274721.I) 1) 4 1 ≠
    0
```

- `OMA.A274721.parameters` · line 833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.parameters {n m : ℕ} (hn : 6568 < n) (hm : 7 * n < 4 * m) (out : 2 * m < 5 * n ∨ 3 * n ≤ m) :
  ∃ s d h, 0 < s ∧ d < s ∧ h ≤ n * s ∧ h ≤ m ∧ 480 * s ≤ h ∧ 4 * (m + n * d) ≤ 7 * h ∧ 4 * (n * (2 * s - d)) ≤ 7 * h
```

- `OMA.A274721.separated17` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.separated17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) (ne : x ≠ y) : 7 * n < 4 * m
```

- `OMA.A274721.unique17` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.unique17 {n m x y : ℕ} (hn : 6568 < n) (hl : n < m) (hx : x < 5 ^ n) (hy : y < 5 ^ m)
  (dx : 17 ^ n ∣ x ^ 2 + 1) (dy : 17 ^ m ∣ y ^ 2 + 1) : x = y
```

- `OMA.A274721.exception17` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception17 {n : ℕ} (e : OMA.A274721.Exception n) :
  6568 < n ∧
    OMA.S_oeis_a274721.a n < 5 ^ n ∧
      17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ OMA.S_oeis_a274721.a n ^ 2 + 1
```

- `OMA.A274721.at_most_one` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.at_most_one {n m : ℕ} (en : OMA.A274721.Exception n) (em : OMA.A274721.Exception m) : n = m
```

- `OMA.A274721.total_eq` · line 981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.total_eq (f : ℕ → ℕ) (i : ℕ) : OMA.A274721.total f i = ∑ j ∈ Finset.range i, f j
```

- `OMA.A274721.square_columns` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.square_columns (B : ℕ) (d : ℕ → ℕ) (k : ℕ) :
  ∑ i ∈ Finset.range k, B ^ i * OMA.A274721.column d i ≡ OMA.A274721.value B d k ^ 2 [MOD B ^ k]
```

- `OMA.A274721.block_root` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_root {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ∣ OMA.A274721.value B d k ^ 2 + 1
```

- `OMA.A274721.block_size` · line 1031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_size {B : ℕ} {d : ℕ → ℕ} {k : ℕ} (pos : 0 < k) (ok : OMA.A274721.balanced B d k = true) :
  B ^ k ≤ 1024 * OMA.A274721.value B d k ∧ 1024 * OMA.A274721.value B d k + B ^ k ≤ 1024 * B ^ k
```

- `OMA.A274721.prefix_ok` · line 1050 · verified · axioms `propext`

```lean
OMA.A274721.prefix_ok {B : ℕ} {d : ℕ → ℕ} {k l : ℕ} (hl : k ≤ l) (ok : OMA.A274721.balanced B d l = true) :
  OMA.A274721.balanced B d k = true
```

- `OMA.A274721.block_range` · line 1056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.block_range {d : ℕ → ℕ} {n : ℕ} (ok : OMA.A274721.balanced (17 ^ 6000000) d 10 = true) (hn : 12000000 < n)
  (hd : 17 ^ n ∣ OMA.S_oeis_a274721.a n ^ 2 + 1) : 105000000 < n
```

- `OMA.A274721.testBalanced` · line 1076 · verified · axioms `propext`

```lean
OMA.A274721.testBalanced : OMA.A274721.balanced (17 ^ 6000000) OMA.A274721.testDigits 10 = true
```

- `OMA.A274721.initial` · line 1077 · verified · axioms `propext`

```lean
OMA.A274721.initial :
  OMA.A274721.checks 17
      [2, 4, 7, 13, 23, 40, 71, 125, 220, 388, 684, 1204, 2119, 3731, 6568, 11167, 18985, 32276, 54870, 93280, 158577,
        269582, 458291, 779096, 1324464, 2251590, 3827704, 4200000, 7000000, 12000000]
      2 38 =
    true
```

- `OMA.A274721.exception_large` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_large {n : ℕ} (e : OMA.A274721.Exception n) : 105000000 < n
```

- `OMA.A274721.verified` · line 1087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.verified {n : ℕ} (hn : 1 < n) (he : n ≤ 105000000) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨ OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.limit_min` · line 1098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_min {n x : ℕ} (hn : 1 < n) (lt : x < 5 ^ n) (d : 5 ^ n ∣ x ^ 2 + 1)
  (h : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n) : OMA.A274721.limit5 n ≤ x
```

- `OMA.A274721.limit_eq` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.limit_eq {n : ℕ} (hn : 1 < n) :
  OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n ↔
    OMA.S_oeis_a274721.a n = OMA.A274721.limit5 n
```

- `OMA.A274721.eligible17` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.eligible17 {x n : ℕ} (hn : 1 < n) (hx : x < 5 ^ n) (hd : 17 ^ n ∣ x ^ 2 + 1)
  (he : ¬17 ^ (n + 1) ∣ x ^ 2 + 1) : OMA.S_oeis_a274721.maxExp (x ^ 2 + 1) = n
```

- `OMA.A274721.exception_iff_short` · line 1163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exception_iff_short {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ ∃ x < OMA.A274721.limit5 n, 17 ^ n ∣ x ^ 2 + 1 ∧ ¬17 ^ (n + 1) ∣ x ^ 2 + 1
```

- `OMA.A274721.norm_power` · line 1175 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.norm_power (n : ℕ) : Zsqrtd.norm (OMA.A274721.J ^ n) = 17 ^ n
```

- `OMA.A274721.norm_quot` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.norm_quot {n : ℕ} {x : ℤ} {c : GaussianInt} (e : ↑x - OMA.A274721.I = OMA.A274721.J ^ n * c) :
  x.natAbs ^ 2 + 1 = 17 ^ n * (Zsqrtd.norm c).natAbs
```

- `OMA.A274721.criterion` · line 1194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.criterion {n : ℕ} (hn : 1 < n) : OMA.A274721.Exception n ↔ ∃ c, OMA.A274721.Short n c
```

- `OMA.A274721.bezout_criterion` · line 1222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.bezout_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔
    ∃ u v,
      (OMA.A274721.J ^ n).re * v + (OMA.A274721.J ^ n).im * u = -1 ∧
        ¬17 ∣ u ^ 2 + v ^ 2 ∧ 17 ^ n * (u ^ 2 + v ^ 2) ≤ ↑(OMA.A274721.limit5 n) ^ 2
```

- `OMA.A274721.PellAux.norm_sq_pow` · line 1249 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.norm_sq_pow {d : ℤ} {z : ℤ√d} (h : z.norm = -1) (n : ℕ) : (z ^ n).norm ^ 2 = 1
```

- `OMA.A274721.PellAux.im_dvd` · line 1254 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.im_dvd {d : ℤ} (z : ℤ√d) (n : ℕ) : z.im ∣ (z ^ n).im
```

- `OMA.A274721.PellAux.growth` · line 1261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.growth {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
  1 ≤ (z ^ k).re ∧ ↑k * z.im ≤ (z ^ k).im
```

- `OMA.A274721.PellAux.scalar_real` · line 1275 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_real {d : ℤ} {z : ℤ√d} (h : z.norm ^ 2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re
```

- `OMA.A274721.PellAux.diff_dvd` · line 1284 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.diff_dvd {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
  (eq : 17 ∣ (z ^ i).re * (z ^ j).im - (z ^ i).im * (z ^ j).re) : 17 ∣ (z ^ (j - i)).im
```

- `OMA.A274721.PellAux.scalar_index` · line 1297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.scalar_index {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z ^ k).im) :
  ∃ t, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z ^ t).im
```

- `OMA.A274721.PellAux.first_terms` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.first_terms {d : ℤ} {z : ℤ√d} (hy : 17 ∣ z.im) (n : ℕ) :
  289 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧ 289 * z.im ∣ (z ^ (n + 1)).im - (↑n + 1) * z.re ^ n * z.im
```

- `OMA.A274721.PellAux.prime_step` · line 1355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.prime_step {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm ^ 2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
  (div : 17 ∣ z.im) {p s : ℕ} (hp : Nat.Prime p) (eq : (z ^ p).im = 17 ^ s) : False
```

- `OMA.A274721.PellAux.index_bound` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.index_bound {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z ^ k).im = 17 ^ s) : k ≤ 18
```

- `OMA.A274721.PellAux.coe_power` · line 1433 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.coe_power {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) : ↑(g ^ n) = ↑g ^ n
```

- `OMA.A274721.PellAux.generator` · line 1440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.generator {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
  ∃ g w k, Pell.IsFundamental g ∧ w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w ^ 2 = ↑g ∧ w ^ k = z
```

- `OMA.A274721.PellAux.Reduced.lo` · line 1513 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lo {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : 0 ≤ self.p
```

- `OMA.A274721.PellAux.Reduced.hi` · line 1514 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.hi {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.p ≤ a
```

- `OMA.A274721.PellAux.Reduced.lower` · line 1515 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.lower {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : a - self.p < self.q
```

- `OMA.A274721.PellAux.Reduced.upper` · line 1516 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.upper {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ≤ a + self.p
```

- `OMA.A274721.PellAux.Reduced.factor` · line 1517 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.factor {d a : ℤ} (self : OMA.A274721.PellAux.Reduced d a) : self.q ∣ d - self.p ^ 2
```

- `OMA.A274721.PellAux.Reduced.pos` · line 1522 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.pos {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 0 < s.q
```

- `OMA.A274721.PellAux.Reduced.digit_bounds` · line 1533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2 * a
```

- `OMA.A274721.PellAux.Reduced.nxt_eq` · line 1545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.nxt = s.q * s.digit - s.p
```

- `OMA.A274721.PellAux.Reduced.nxt_bounds` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a - s.nxt < s.q ∧ s.q ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.nxt_dvd` · line 1560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.nxt_dvd {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.q ∣ d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_eq` · line 1568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_eq {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : s.den * s.q = d - s.nxt ^ 2
```

- `OMA.A274721.PellAux.Reduced.den_bounds` · line 1571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.den_bounds {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) (hl : a ^ 2 < d)
  (hu : d < (a + 1) ^ 2) : a - s.nxt < s.den ∧ s.den ≤ a + s.nxt
```

- `OMA.A274721.PellAux.Reduced.unique` · line 1588 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (p : s.p = t.p) (q : s.q = t.q) :
  s = t
```

- `OMA.A274721.PellAux.Reduced.digit_unique` · line 1591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.digit_unique {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} (e : s.nxt = t.nxt)
  (f : s.q = t.q) : s.digit ≤ t.digit
```

- `OMA.A274721.PellAux.Reduced.step_inj` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.step_inj {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  Function.Injective (OMA.A274721.PellAux.Reduced.step hl hu)
```

- `OMA.A274721.PellAux.Reduced.code_inj` · line 1618 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.code_inj {d a : ℤ} : Function.Injective OMA.A274721.PellAux.Reduced.code
```

- `OMA.A274721.PellAux.Reduced.returns` · line 1625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.returns {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n, 0 < n ∧ n ≤ (a.toNat + 1) * (2 * a.toNat) ∧ (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s
```

- `OMA.A274721.PellAux.Reduced.Rep.re` · line 1645 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.re {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 < w.re
```

- `OMA.A274721.PellAux.Reduced.Rep.im` · line 1646 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.im {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) : 0 ≤ w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.norm` · line 1647 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.norm {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  w.norm ^ 2 = s.q ^ 2
```

- `OMA.A274721.PellAux.Reduced.Rep.left` · line 1648 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ w.re - s.p * w.im
```

- `OMA.A274721.PellAux.Reduced.Rep.right` · line 1649 · verified · axioms `propext`

```lean
OMA.A274721.PellAux.Reduced.Rep.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (self : s.Rep w) :
  s.q ∣ d * w.im - s.p * w.re
```

- `OMA.A274721.PellAux.Reduced.advance` · line 1651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.advance {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧ s.q * OMA.A274721.PellAux.Reduced.size a v ≤ (2 * a + 1) * OMA.A274721.PellAux.Reduced.size a w
```

- `OMA.A274721.PellAux.Reduced.orbit` · line 1700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.orbit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧ OMA.A274721.PellAux.Reduced.size a w ≤ (2 * a + 1) ^ n
```

- `OMA.A274721.PellAux.Reduced.fund_bound` · line 1716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.Reduced.fund_bound {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {g : Pell.Solution₁ d} (hg : Pell.IsFundamental g) : g.x ≤ ((2 * a + 1) ^ ((a.toNat + 1) * (2 * a.toNat))) ^ 2
```

- `OMA.A274721.PellAux.lucas_eq` · line 1750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_eq {d : ℤ} {z : ℤ√d} (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ} (ha : z.re ≡ ↑a [ZMOD 289])
  (n : ℕ) :
  (z ^ n).im ≡ ↑(OMA.A274721.PellAux.lucas a n).1 [ZMOD 289] ∧
    (z ^ (n + 1)).im ≡ ↑(OMA.A274721.PellAux.lucas a n).2 [ZMOD 289]
```

- `OMA.A274721.PellAux.tiny_rank` · line 1766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.tiny_rank (p : Fin 19) :
  Nat.Prime ↑p → 2 < ↑p → ↑p ≠ 3 → ∀ (a : Fin 289), (OMA.A274721.PellAux.lucas ↑a ↑p).1 ≠ 0
```

- `OMA.A274721.PellAux.lucas_small` · line 1769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.lucas_small (a n : ℕ) :
  (OMA.A274721.PellAux.lucas a n).1 < 289 ∧ (OMA.A274721.PellAux.lucas a n).2 < 289
```

- `OMA.A274721.PellAux.rank_three_dvd` · line 1774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three_dvd {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : 17 ^ s ∣ (z ^ p).im) : p = 3
```

- `OMA.A274721.PellAux.rank_three` · line 1790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.rank_three {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (le : p ≤ 18) (hz : z.norm = -1)
  (hy : z.im = 1) (hs : 2 ≤ s) (e : (z ^ p).im = 17 ^ s) : p = 3
```

- `OMA.A274721.PellAux.not17` · line 1801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
  ({ re := 4, im := 1 } ^ k).im ≠ 17 ^ s
```

- `OMA.A274721.PellAux.no17pell` · line 1812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 0 < s) (hi : z.im = 17 ^ s) :
  False
```

- `OMA.A274721.PellAux.not17power` · line 1829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = 17 ^ s) : False
```

- `OMA.A274721.PellAux.exact_index` · line 1845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.exact_index {d : ℤ} {z : ℤ√d} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
  {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z ^ k).im = 17 ^ s) : k = 1
```

- `OMA.A274721.PellAux.fundamental` · line 1883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.fundamental {d : ℤ} {z : ℤ√d} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) {s : ℕ} (hs : 2 ≤ s)
  (hy : z.im = 17 ^ s) : ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.PellAux.pell_bound` · line 1893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  17 ^ s ≤ (2 * D.sqrt + 1) ^ ((D.sqrt + 1) * (2 * D.sqrt))
```

- `OMA.A274721.PellAux.cofactor_bound` · line 1932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  have t := (17 ^ (n % 2) * M).sqrt;
  n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.PellAux.numeric_bound` · line 1952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.PellAux.numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  6500000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.Weight.split_mod` · line 1976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.split_mod {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ e f, e * f = s.q.toNat ∧ ↑e ∣ s.p - OMA.A274721.Weight.base d s.q ∧ ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.gpos` · line 1993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.1
```

- `OMA.A274721.Weight.Encodes.ipos` · line 1994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.ipos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.1
```

- `OMA.A274721.Weight.Encodes.kpos` · line 1995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.kpos {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : 0 < c.2.2
```

- `OMA.A274721.Weight.Encodes.eq` · line 1996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.eq {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : c.1 * c.2.1 * f = s.q.toNat
```

- `OMA.A274721.Weight.Encodes.gcd` · line 1997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.gcd {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : (c.1 * c.2.1).gcd f = c.1
```

- `OMA.A274721.Weight.Encodes.left` · line 1998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.left {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑(c.1 * c.2.1) ∣ s.p - OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.right` · line 1999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.right {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : ↑f ∣ s.p + OMA.A274721.Weight.base d s.q
```

- `OMA.A274721.Weight.Encodes.rem` · line 2000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.rem {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r = (a - s.p).toNat / (c.1 * c.2.1).lcm f
```

- `OMA.A274721.Weight.Encodes.low` · line 2001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.low {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f r : ℕ}
  (self : OMA.A274721.Weight.Encodes s c f r) : r < c.1
```

- `OMA.A274721.Weight.Encodes.last` · line 2002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.Encodes.last {d a : ℤ} {s : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple}
  {f r : ℕ} (self : OMA.A274721.Weight.Encodes s c f r) : f = c.2.2 + r
```

- `OMA.A274721.Weight.enc` · line 2004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.enc {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) : ∃ c f r, OMA.A274721.Weight.Encodes s c f r
```

- `OMA.A274721.Weight.same` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.same {d a : ℤ} {s t : OMA.A274721.PellAux.Reduced d a} {c : OMA.A274721.Weight.Triple} {f u r v : ℕ}
  (h : OMA.A274721.Weight.Encodes s c f r) (j : OMA.A274721.Weight.Encodes t c u v) : s = t
```

- `OMA.A274721.Weight.triple_inj` · line 2072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.triple_inj {d a : ℤ} : Function.Injective OMA.A274721.Weight.triple
```

- `OMA.A274721.Weight.in_box` · line 2082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.in_box {d a : ℤ} (s : OMA.A274721.PellAux.Reduced d a) :
  OMA.A274721.Weight.triple s ∈ OMA.A274721.Weight.box (2 * a.toNat + 1) ∧
    OMA.A274721.Weight.mass (OMA.A274721.Weight.triple s) ≤ s.q.toNat
```

- `OMA.A274721.Weight.log_aux` · line 2107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x * Real.log (y / x) ≤ y - x
```

- `OMA.A274721.Weight.sum_cost_aux` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
  ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ R ∧
    (↑n ≤ R → ∑ i ∈ Finset.Icc 1 n, OMA.A274721.Weight.cost R i ≤ ↑n * Real.log (R / ↑n) + ↑n)
```

- `OMA.A274721.Weight.fee_total` · line 2145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.fee_total (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.Weight.box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.step_cost` · line 2169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.step_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  {s : OMA.A274721.PellAux.Reduced d a} {w : ℤ√d} (h : s.Rep w) :
  ∃ v,
    (OMA.A274721.PellAux.Reduced.step hl hu s).Rep v ∧
      0 < v.im ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a v) ≤
          Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) +
            OMA.A274721.Weight.fee (2 * a.toNat + 1) (OMA.A274721.Weight.triple s)
```

- `OMA.A274721.Weight.first_period` · line 2198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.first_period {d a : ℤ} (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2)
  (s : OMA.A274721.PellAux.Reduced d a) :
  ∃ n,
    0 < n ∧
      (OMA.A274721.PellAux.Reduced.step hl hu)^[n] s = s ∧
        Set.InjOn (fun i => OMA.A274721.Weight.triple ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] s))
          ↑(Finset.range n)
```

- `OMA.A274721.Weight.orbit_cost` · line 2219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.orbit_cost {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) (n : ℕ) :
  ∃ w,
    ((OMA.A274721.PellAux.Reduced.step hl hu)^[n] (OMA.A274721.PellAux.Reduced.start ha d)).Rep w ∧
      (0 < n → 0 < w.im) ∧
        Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤
          ∑ i ∈ Finset.range n,
            OMA.A274721.Weight.fee (2 * a.toNat + 1)
              (OMA.A274721.Weight.triple
                ((OMA.A274721.PellAux.Reduced.step hl hu)^[i] (OMA.A274721.PellAux.Reduced.start ha d)))
```

- `OMA.A274721.Weight.short_unit` · line 2234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.short_unit {d a : ℤ} (ha : 0 < a) (hl : a ^ 2 < d) (hu : d < (a + 1) ^ 2) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧ 0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.height` · line 2254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s) (eq : x ^ 2 + 1 = D * (17 ^ s) ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑s * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) ^ 2
```

- `OMA.A274721.Weight.log17` · line 2306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.log17 : 8 < 3 * Real.log 17
```

- `OMA.A274721.Weight.logB` · line 2316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.logB : Real.log 600001 < 14
```

- `OMA.A274721.Weight.cofactor` · line 2325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Weight.cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n) (eq : x ^ 2 + 1 = 17 ^ n * M) :
  90000000000 < 17 ^ (n % 2) * M
```

- `OMA.A274721.exceptional_cofactor` · line 2351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_cofactor {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ M,
    OMA.S_oeis_a274721.a n ^ 2 + 1 = 17 ^ n * M ∧
      ¬17 ∣ M ∧
        90000000000 < 17 ^ (n % 2) * M ∧
          17 ^ n * M ≤ OMA.A274721.limit5 n ^ 2 ∧
            have t := (17 ^ (n % 2) * M).sqrt;
            n / 2 < (Nat.log 17 (2 * t + 1) + 1) * ((t + 1) * (2 * t))
```

- `OMA.A274721.KernelBound.shrink_pow` · line 2387 · verified · axioms `propext`

```lean
OMA.A274721.KernelBound.shrink_pow {d : ℤ} (z : ℤ√d) (n : ℕ) :
  (z ^ n).re = (OMA.A274721.KernelBound.shrink z ^ n).re ∧ (z ^ n).im = z.im * (OMA.A274721.KernelBound.shrink z ^ n).im
```

- `OMA.A274721.KernelBound.not_double` · line 2396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.not_double {d : ℤ} {z : ℤ√d} {p : ℕ} (hp : Nat.Prime p) (hz : z.norm = -1) (hy : 0 < z.im)
  (hb : 17 ∣ z.im) : ¬289 ∣ (OMA.A274721.KernelBound.shrink z ^ p).im
```

- `OMA.A274721.KernelBound.drop_factor` · line 2415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s) (div : 17 ^ s ∣ b * c) :
  17 ^ (s - 1) ∣ b
```

- `OMA.A274721.KernelBound.prime_factor_bound` · line 2427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.prime_factor_bound {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (pe : 2 < p)
  (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) :
  17 ^ s ≤ 4 * z.re ^ 2 + 1
```

- `OMA.A274721.KernelBound.long_power` · line 2458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.long_power {d : ℤ} {z : ℤ√d} {p s : ℕ} (hp : Nat.Prime p) (hd : 0 < d) (hz : z.norm = -1)
  (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ p).im) (hn : (z ^ p).norm = -1) :
  17 ^ (3 * s) ≤ 16 * (z ^ p).re ^ 2
```

- `OMA.A274721.KernelBound.no_power` · line 2487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.no_power {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : 17 ^ s ∣ (z ^ k).im) (hn : (z ^ k).norm = -1)
  (short : 16 * (z ^ k).re ^ 2 < 17 ^ (3 * s)) : k = 1
```

- `OMA.A274721.KernelBound.minimal` · line 2513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.minimal {d : ℤ} {z : ℤ√d} {s : ℕ} (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
  (hy : 0 < z.im) (hs : 2 ≤ s) (div : 17 ^ s ∣ z.im) (short : 16 * z.re ^ 2 < 17 ^ (3 * s)) :
  ∃ g, Pell.IsFundamental g ∧ ↑g = z ^ 2
```

- `OMA.A274721.KernelBound.short_enough` · line 2523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5 ^ n) : 16 * ↑x ^ 2 < 17 ^ (3 * (n / 2))
```

- `OMA.A274721.KernelBound.gcd_small` · line 2540 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.gcd_small {D g : ℕ} (hd : Squarefree D) (h : g ^ 2 ∣ 2 ^ 2 * D) : g ≤ 2
```

- `OMA.A274721.KernelBound.first_coord` · line 2555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : OMA.A274721.PellAux.Reduced (↑D) a) :
  (OMA.A274721.Weight.triple s).1 ≤ 2
```

- `OMA.A274721.KernelBound.smaller_fee` · line 2580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.smaller_fee (B : ℕ) (h : 0 < B) :
  ∑ c ∈ OMA.A274721.KernelBound.small_box B, OMA.A274721.Weight.fee B c ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.small_unit` · line 2604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a ^ 2 < ↑D) (hu : ↑D < (a + 1) ^ 2)
  (hd : Squarefree D) :
  have B := 2 * a.toNat + 1;
  ∃ w,
    0 < w.re ∧
      0 < w.im ∧ w.norm ^ 2 = 1 ∧ Real.log ↑(OMA.A274721.PellAux.Reduced.size a w) ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_height` · line 2625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n) (hx : x < 5 ^ n) (hD : Squarefree D)
  (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) :
  have B := 2 * D.sqrt + 1;
  ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.KernelBound.squarefree_large` · line 2689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.KernelBound.squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n) (hx : x < 5 ^ n)
  (hD : Squarefree D) (hy : 17 ^ (n / 2) ∣ y) (eq : x ^ 2 + 1 = D * y ^ 2) : 6250000000000 < D
```

- `OMA.A274721.exceptional_squarefree` · line 2720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_squarefree {n : ℕ} (e : OMA.A274721.Exception n) :
  ∃ D b,
    Squarefree D ∧
      6250000000000 < D ∧
        OMA.S_oeis_a274721.a n ^ 2 + 1 = D * (17 ^ (n / 2) * b) ^ 2 ∧
          D * (17 ^ (n / 2) * b) ^ 2 ≤ OMA.A274721.limit5 n ^ 2 ∧
            have B := 2 * D.sqrt + 1;
            ↑(n / 2) * Real.log 17 ≤ ↑B * (1 + Real.log ↑B) * (3 / 2)
```

- `OMA.A274721.Quality.block_power` · line 2749 · verified · axioms `propext`

```lean
OMA.A274721.Quality.block_power {a b : ℕ} (h : 17 * a ^ 1000 < b ^ 1000) : 17 ^ 121 * a ^ 121000 < b ^ 121000
```

- `OMA.A274721.Quality.quality_base` · line 2757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.quality_base {n : ℕ} (hn : 121000 ≤ n) : 17 ^ 121 * (5 ^ 213) ^ n < (17 ^ 121) ^ n
```

- `OMA.A274721.Quality.rad_bound` · line 2765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.rad_bound {n x M : ℕ} (eq : x ^ 2 + 1 = 17 ^ n * M) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ∣ x * (17 * M)
```

- `OMA.A274721.Quality.high` · line 2772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Quality.high {n x : ℕ} (hn : 121000 ≤ n) (hx : x < 5 ^ n) (dx : 17 ^ n ∣ x ^ 2 + 1) :
  UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121 < (x ^ 2 + 1) ^ 75
```

- `OMA.A274721.exceptional_quality` · line 2806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.exceptional_quality {n : ℕ} (e : OMA.A274721.Exception n) :
  UniqueFactorizationMonoid.radical (OMA.S_oeis_a274721.a n ^ 2 * (OMA.S_oeis_a274721.a n ^ 2 + 1)) ^ 121 <
    (OMA.S_oeis_a274721.a n ^ 2 + 1) ^ 75
```

- `OMA.A274721.from_quality` · line 2812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.from_quality
  (h :
    ∀ (x k : ℕ),
      105000000 < k →
        17 ^ k ∣ x ^ 2 + 1 → (x ^ 2 + 1) ^ 75 ≤ UniqueFactorizationMonoid.radical (x ^ 2 * (x ^ 2 + 1)) ^ 121)
  (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```

- `OMA.A274721.cancel_two` · line 2826 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.cancel_two {j x : ℕ} : 17 ^ j ∣ 2 * (↑x ^ 2 + 1) ↔ 17 ^ j ∣ x ^ 2 + 1
```

- `OMA.A274721.pell_criterion` · line 2833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.pell_criterion {n : ℕ} (hn : 1 < n) :
  OMA.A274721.Exception n ↔ 105000000 < n ∧ ∃ D g, OMA.A274721.PellObstruction n D g
```

- `OMA.A274721.Interpolation.theta_coeff` · line 2886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_coeff (P : Polynomial ℂ) (j : ℕ) :
  (OMA.A274721.Interpolation.theta P).coeff j = P.coeff j * ↑j
```

- `OMA.A274721.Interpolation.theta_le` · line 2891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_le (P : Polynomial ℂ) : (OMA.A274721.Interpolation.theta P).natDegree ≤ P.natDegree
```

- `OMA.A274721.Interpolation.wr_le` · line 2898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_le (n : ℕ) (F G : Polynomial ℂ) :
  (OMA.A274721.Interpolation.wr n F G).natDegree ≤ F.natDegree + G.natDegree
```

- `OMA.A274721.Interpolation.wr_ne` · line 2909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_ne {n : ℕ} {F G : Polynomial ℂ} (hf : F ≠ 0) (hg : G ≠ 0) (hn : F.natDegree < n) :
  OMA.A274721.Interpolation.wr n F G ≠ 0
```

- `OMA.A274721.Interpolation.theta_shift` · line 2926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_shift (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) =
    OMA.A274721.Interpolation.theta F +
      Polynomial.C c * Polynomial.X ^ n * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G)
```

- `OMA.A274721.Interpolation.wr_id` · line 2937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_id (n : ℕ) (c : ℂ) (F G : Polynomial ℂ) :
  OMA.A274721.Interpolation.wr n F G =
    (F + Polynomial.C c * Polynomial.X ^ n * G) * (Polynomial.C ↑n * G + OMA.A274721.Interpolation.theta G) -
      OMA.A274721.Interpolation.theta (F + Polynomial.C c * Polynomial.X ^ n * G) * G
```

- `OMA.A274721.Interpolation.theta_dvd` · line 2944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.theta_dvd {P R : Polynomial ℂ} {k : ℕ} (h : R ^ (k + 1) ∣ P) :
  R ^ k ∣ OMA.A274721.Interpolation.theta P
```

- `OMA.A274721.Interpolation.wr_dvd` · line 2953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.wr_dvd {n k : ℕ} {F G R : Polynomial ℂ} {c : ℂ}
  (h : R ^ (k + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : R ^ k ∣ OMA.A274721.Interpolation.wr n F G
```

- `OMA.A274721.Interpolation.three_roots` · line 2959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.three_roots {P : Polynomial ℂ} {u v w : ℂ} {a b d : ℕ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu : (Polynomial.X - Polynomial.C u) ^ a ∣ P) (hv : (Polynomial.X - Polynomial.C v) ^ b ∣ P)
  (hw : (Polynomial.X - Polynomial.C w) ^ d ∣ P) (h : P.natDegree < a + b + d) : P = 0
```

- `OMA.A274721.Interpolation.strip_shift` · line 2975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.strip_shift {r c : ℂ} {k n : ℕ} {G : Polynomial ℂ} (hr : r ≠ 0) (hc : c ≠ 0)
  (h : (Polynomial.X - Polynomial.C r) ^ k ∣ 0 + Polynomial.C c * Polynomial.X ^ n * G) :
  (Polynomial.X - Polynomial.C r) ^ k ∣ G
```

- `OMA.A274721.Interpolation.interpolation` · line 2984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.interpolation {n l k j : ℕ} {u v w c : ℂ} {F G : Polynomial ℂ} (huv : u ≠ v) (huw : u ≠ w)
  (hvw : v ≠ w) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hc : c ≠ 0) (hl : l ≤ n) (hf : F.natDegree < l)
  (hg : G.natDegree < l) (hcount : 2 * l ≤ 2 * k + j + 1)
  (hu : (Polynomial.X - Polynomial.C u) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hv : (Polynomial.X - Polynomial.C v) ^ (k + 1) ∣ F + Polynomial.C 1 * Polynomial.X ^ n * G)
  (hw : (Polynomial.X - Polynomial.C w) ^ (j + 1) ∣ F + Polynomial.C c * Polynomial.X ^ n * G) : F = 0 ∧ G = 0
```

- `OMA.A274721.Interpolation.q_monic` · line 3019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_monic : OMA.A274721.Interpolation.q.Monic
```

- `OMA.A274721.Interpolation.q_deg` · line 3024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_deg : OMA.A274721.Interpolation.q.natDegree = 2
```

- `OMA.A274721.Interpolation.pi_star` · line 3028 · verified · axioms `propext`

```lean
OMA.A274721.Interpolation.pi_star : OMA.A274721.J * star OMA.A274721.J = 17
```

- `OMA.A274721.Interpolation.pi_ne` · line 3030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pi_ne : OMA.A274721.Interpolation.ι OMA.A274721.J ≠ 0
```

- `OMA.A274721.Interpolation.pibar_ne` · line 3034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.pibar_ne : OMA.A274721.Interpolation.ι (star OMA.A274721.J) ≠ 0
```

- `OMA.A274721.Interpolation.alpha_ne` · line 3038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.alpha_ne : OMA.A274721.Interpolation.α ≠ 0
```

- `OMA.A274721.Interpolation.map_I` · line 3040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_I : OMA.A274721.Interpolation.ι OMA.A274721.I = Complex.I
```

- `OMA.A274721.Interpolation.map_q` · line 3044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.map_q :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q =
    Polynomial.X ^ 2 - (Polynomial.C Complex.I * Polynomial.X + 1)
```

- `OMA.A274721.Interpolation.roots_zeta` · line 3047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.roots_zeta {u : ℂ} (h : u ^ 2 = 3) :
  Polynomial.X - Polynomial.C (OMA.A274721.Interpolation.zeta u) ∣
    Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q
```

- `OMA.A274721.Interpolation.q_alpha` · line 3053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.q_alpha :
  OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ 2 *
      Polynomial.eval OMA.A274721.Interpolation.α
        (Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q) =
    -Complex.I
```

- `OMA.A274721.Interpolation.zeta_ne` · line 3064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne {u : ℂ} (h : u ^ 2 = 3) : OMA.A274721.Interpolation.zeta u ≠ 0
```

- `OMA.A274721.Interpolation.zeta_ne_alpha` · line 3070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.zeta_ne_alpha {u : ℂ} (h : u ^ 2 = 3) :
  OMA.A274721.Interpolation.zeta u ≠ OMA.A274721.Interpolation.α
```

- `OMA.A274721.Interpolation.inject_q` · line 3078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.inject_q {n l K D : ℕ} {c : ℂ} {F G : Polynomial ℂ} (hc : c ≠ 0) (hl : l ≤ n)
  (hf : F.natDegree < l) (hg : G.natDegree < l) (hk : 0 < K) (hd : 0 < D) (hcount : 2 * l + 2 ≤ 2 * K + D)
  (hq : Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ K ∣ F + Polynomial.X ^ n * G)
  (ha : (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣ F + Polynomial.C c * Polynomial.X ^ n * G) :
  F = 0 ∧ G = 0
```

- `OMA.A274721.Interpolation.block_deg` · line 3105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_deg {l : ℕ} (v : Fin l → ℂ) (hl : 0 < l) :
  (OMA.A274721.Interpolation.block v).natDegree < l
```

- `OMA.A274721.Interpolation.block_coeff` · line 3113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.block_coeff {l : ℕ} (v : Fin l → ℂ) (j : Fin l) :
  (OMA.A274721.Interpolation.block v).coeff ↑j = v j
```

- `OMA.A274721.Interpolation.minor_exists` · line 3118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_exists {m r : Type} [Fintype m] [DecidableEq m] [Fintype r] (A : Matrix r m GaussianInt)
  (hi : ∀ (v : m → ℂ), (A.map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0 → v = 0) : ∃ f, (A.submatrix (⇑f) id).det ≠ 0
```

- `OMA.A274721.Interpolation.remq_deg` · line 3146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_deg {k : ℕ} (hk : 0 < k) (e : ℕ) : (OMA.A274721.Interpolation.remq k e).natDegree < 2 * k
```

- `OMA.A274721.Interpolation.remq_sub` · line 3156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remq_sub (k e : ℕ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ e - Polynomial.map OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.remq k e)
```

- `OMA.A274721.Interpolation.remBlock_dvd` · line 3167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_dvd {l : ℕ} (k b : ℕ) (v : Fin l → ℂ) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    Polynomial.X ^ b * OMA.A274721.Interpolation.block v - OMA.A274721.Interpolation.remBlock k b v
```

- `OMA.A274721.Interpolation.remBlock_coeff` · line 3176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_coeff {l : ℕ} (k b h : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h =
    ∑ i, OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.remq k (b + ↑i)).coeff h) * v i
```

- `OMA.A274721.Interpolation.remBlock_high` · line 3181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.remBlock_high {l k h : ℕ} (hk : 0 < k) (hh : 2 * k ≤ h) (b : ℕ) (v : Fin l → ℂ) :
  (OMA.A274721.Interpolation.remBlock k b v).coeff h = 0
```

- `OMA.A274721.Interpolation.blocks_dvd` · line 3188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.blocks_dvd {l k : ℕ} (hk : 0 < k) (n : ℕ) (f g : Fin l → ℂ)
  (h :
    ∀ (j : Fin (2 * k)),
      (OMA.A274721.Interpolation.remBlock k 0 f).coeff ↑j + (OMA.A274721.Interpolation.remBlock k n g).coeff ↑j = 0) :
  Polynomial.map OMA.A274721.Interpolation.ι OMA.A274721.Interpolation.q ^ k ∣
    OMA.A274721.Interpolation.block f + Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.jet_id` · line 3203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_id {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (i : Fin l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ (b + ↑i))).coeff h
```

- `OMA.A274721.Interpolation.jet_sum` · line 3222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_sum {l : ℕ} (b : ℕ) (c : GaussianInt) (h : ℕ) (v : Fin l → ℂ) :
  (∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l b c h ↑i) * v i) *
      OMA.A274721.Interpolation.α ^ b =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
        OMA.A274721.Interpolation.α ^ h *
      ((Polynomial.taylor OMA.A274721.Interpolation.α) (Polynomial.X ^ b * OMA.A274721.Interpolation.block v)).coeff h
```

- `OMA.A274721.Interpolation.twist_ne` · line 3235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.twist_ne (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) : OMA.A274721.Interpolation.twist n c ≠ 0
```

- `OMA.A274721.Interpolation.jets_dvd` · line 3240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jets_dvd {l n D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (f g : Fin l → ℂ)
  (hj :
    ∀ (h : Fin D),
      ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c ↑h ↑i) * f i +
          ∑ i, OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) ↑h ↑i) * g i =
        0) :
  (Polynomial.X - Polynomial.C OMA.A274721.Interpolation.α) ^ D ∣
    OMA.A274721.Interpolation.block f +
      Polynomial.C (OMA.A274721.Interpolation.twist n c) * Polynomial.X ^ n * OMA.A274721.Interpolation.block g
```

- `OMA.A274721.Interpolation.mat_inj` · line 3276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_inj {l n k D : ℕ} {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k)
  (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) (v : OMA.A274721.Interpolation.Col l → ℂ)
  (hv : ((OMA.A274721.Interpolation.mat n l k D c).map ⇑OMA.A274721.Interpolation.ι).mulVec v = 0) : v = 0
```

- `OMA.A274721.Interpolation.deficit_sum` · line 3302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.deficit_sum (l d : ℕ) (hd : d ≤ l) : ∑ i, (d - OMA.A274721.Interpolation.idx i) = d * (d + 1)
```

- `OMA.A274721.Interpolation.exponent_bound` · line 3327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.exponent_bound {l : ℕ} (s : Finset (OMA.A274721.Interpolation.Col l))
  (σ : Equiv.Perm (OMA.A274721.Interpolation.Col l)) :
  OMA.A274721.Interpolation.fee s.card ≤ ∑ i ∈ s, OMA.A274721.Interpolation.idx (σ i)
```

- `OMA.A274721.Interpolation.idx_mirror` · line 3344 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.idx_mirror {l : ℕ} (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) = l - 1 - OMA.A274721.Interpolation.idx i
```

- `OMA.A274721.Interpolation.mat_cell` · line 3358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.mat_cell {l n k D : ℕ} (c : GaussianInt) (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) (h : OMA.A274721.Interpolation.weighted r = true) :
  OMA.A274721.J ^ OMA.A274721.Interpolation.idx i *
      star OMA.A274721.J ^ OMA.A274721.Interpolation.idx ((OMA.A274721.Interpolation.mirror l) i) ∣
    OMA.A274721.Interpolation.mat n l k D c r i
```

- `OMA.A274721.Interpolation.det_factor` · line 3367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_factor {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ∣
    ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.det_bound` · line 3390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.det_bound {l k D : ℕ} (n : ℕ) (c : GaussianInt)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D)
  (ne : ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det ≠ 0) :
  17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.large_minor` · line 3406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.large_minor {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hc : c ≠ 0) (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det
```

- `OMA.A274721.Interpolation.no_short_from_minors` · line 3413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_short_from_minors {l k D : ℕ} (n : ℕ) {c : GaussianInt} (hl : 0 < l) (hln : l ≤ n)
  (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D)
  (small :
    ∀ (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D),
      OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det <
        17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card) :
  ¬OMA.A274721.Short n c
```

- `OMA.A274721.Interpolation.cell_deg` · line 3445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_deg {l k D n : ℕ} (r : OMA.A274721.Interpolation.Row k D)
  (i : OMA.A274721.Interpolation.Col l) :
  (OMA.A274721.Interpolation.model n l k D r i).natDegree ≤ if OMA.A274721.Interpolation.weighted r = true then 1 else 0
```

- `OMA.A274721.Interpolation.minor_deg` · line 3453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_deg {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) :
  (OMA.A274721.Interpolation.minorPoly n f).natDegree ≤ (OMA.A274721.Interpolation.selected f).card
```

- `OMA.A274721.Interpolation.jet_scale` · line 3469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale {l n : ℕ} (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l n (star c) h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      (OMA.A274721.Interpolation.entry (n + ↑i) h * (1 + OMA.A274721.Interpolation.delta n c))
```

- `OMA.A274721.Interpolation.jet_scale_base` · line 3486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.jet_scale_base {l : ℕ} (i : Fin l) (h : ℕ) (c : GaussianInt) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.jet l 0 c h ↑i) =
    OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c *
      OMA.A274721.Interpolation.entry (↑i) h
```

- `OMA.A274721.Interpolation.cell_scale` · line 3496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.cell_scale {l k D n : ℕ} {c : GaussianInt} (hc : c ≠ 0)
  (r : OMA.A274721.Interpolation.Row k D) (i : OMA.A274721.Interpolation.Col l) :
  OMA.A274721.Interpolation.ι (OMA.A274721.Interpolation.mat n l k D c r i) =
    (if OMA.A274721.Interpolation.weighted r = true then
        OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c
      else 1) *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.model n l k D r i)
```

- `OMA.A274721.Interpolation.minor_scale` · line 3507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_scale {l k D : ℕ} (n : ℕ)
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt} (hc : c ≠ 0) :
  OMA.A274721.Interpolation.ι ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det =
    (OMA.A274721.Interpolation.ι (star OMA.A274721.J) ^ (l - 1) * OMA.A274721.Interpolation.ι c) ^
        (OMA.A274721.Interpolation.selected f).card *
      Polynomial.eval (OMA.A274721.Interpolation.delta n c) (OMA.A274721.Interpolation.minorPoly n f)
```

- `OMA.A274721.Interpolation.delta_identity` · line 3518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.delta_identity (n : ℕ) {c : GaussianInt} (h : OMA.A274721.Short n c) :
  OMA.A274721.Interpolation.delta n c * OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c) = 2 * Complex.I
```

- `OMA.A274721.Interpolation.length_bound` · line 3537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_bound {n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n) :
  ‖OMA.A274721.Interpolation.ι (OMA.A274721.J ^ n * c)‖ ≤ 5 ^ n
```

- `OMA.A274721.Interpolation.length_star` · line 3548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_star :
  ‖OMA.A274721.Interpolation.ι (star OMA.A274721.J)‖ = ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖
```

- `OMA.A274721.Interpolation.length_eq` · line 3552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.length_eq : ‖OMA.A274721.Interpolation.ι OMA.A274721.J‖ = √17
```

- `OMA.A274721.Interpolation.weight_bound` · line 3561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.weight_bound {n : ℕ} {P : Polynomial ℂ} {t : ℕ} (hd : P.natDegree ≤ t) {B : ℝ} {z : ℂ}
  (hb : 0 ≤ B) (hb' : B ≤ 5 ^ n) (hz : ‖z‖ * B = 2) :
  ‖Polynomial.eval z P‖ * B ^ t ≤ OMA.A274721.Interpolation.weight P t n
```

- `OMA.A274721.Interpolation.minor_upper` · line 3580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.minor_upper {l k D n : ℕ}
  (f : OMA.A274721.Interpolation.Col l ↪ OMA.A274721.Interpolation.Row k D) {c : GaussianInt}
  (h : OMA.A274721.Short n c) (hn : 1 < n) :
  OMA.A274721.mag ((OMA.A274721.Interpolation.mat n l k D c).submatrix (⇑f) id).det *
      (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
    OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.necessary_minor` · line 3598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.necessary_minor {l k D n : ℕ} {c : GaussianInt} (h : OMA.A274721.Short n c) (hn : 1 < n)
  (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2 * l + 2 ≤ 2 * k + D) :
  ∃ f,
    17 ^ OMA.A274721.Interpolation.fee (OMA.A274721.Interpolation.selected f).card *
        (√17 ^ n) ^ (OMA.A274721.Interpolation.selected f).card ≤
      OMA.A274721.Interpolation.bound n f
```

- `OMA.A274721.Interpolation.no_exception` · line 3614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.no_exception {l k D n : ℕ} (hn : 1 < n) (hg : OMA.A274721.Interpolation.Good n l k D) :
  ¬OMA.A274721.Exception n
```

- `OMA.A274721.Interpolation.from_interpolation` · line 3623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A274721.Interpolation.from_interpolation
  (cover : ∀ (n : ℕ), 105000000 < n → ∃ l k D, OMA.A274721.Interpolation.Good n l k D) (n : ℕ) :
  1 < n →
    OMA.S_oeis_a274721.a n = OMA.S_oeis_a274721.A034939 n ∨
      OMA.S_oeis_a274721.a n = 5 ^ n - OMA.S_oeis_a274721.A034939 n
```
